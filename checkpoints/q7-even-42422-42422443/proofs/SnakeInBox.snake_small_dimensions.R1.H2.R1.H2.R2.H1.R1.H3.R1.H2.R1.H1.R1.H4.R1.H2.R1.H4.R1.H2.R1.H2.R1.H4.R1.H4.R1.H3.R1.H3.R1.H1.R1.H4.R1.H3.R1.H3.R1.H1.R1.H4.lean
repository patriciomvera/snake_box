import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s31754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8321728519) (lf 999902482509824038) (lf 90117)) (node (lf 10846892702916925472774) (lf 6862963501421172195358) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 1035940072937799756) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 6493893502061884063756) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 1026919680013271092) (lf 8560226107782356140102) (lf 11476770955)) (node (lf 103915460059277) (lf 1026907584512950302) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 8456700000) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800663) (lf 990873291411587086) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220755) (lf 8926511194) (lf 1220755) (lf 1220755)) (node (lf 33538930286643) (lf 810743598760230958) (lf 33538930286643) (lf 33538930286643)) (node (lf 14967038163) (lf 124809469132820) (lf 14967038163) (lf 14967038163)) (node (lf 3162407) (lf 990882087907393556) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025429) (lf 95665833492508) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107373) (lf 98964502954036) (lf 12685107373) (lf 12685107373)) (node (lf 128108608413863) (lf 1022425978875985968) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7969732118148251156512) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 86869740339207) (lf 7305793455477668479024) (lf 1597579)) (node (lf 3288670245) (lf 783713204634501150) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 113257751511118) (lf 15638012101) (lf 15638012101)) (node (lf 1941681) (lf 6493947545257412608012) (lf 1941681) (lf 1941681))) (node (node (lf 112711552835723) (lf 1026922978548154426) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502259728) (lf 1022407284762116108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711436586065756220) (lf 7305658328797149446158) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 810731505810817156) (lf 126452763656294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 7896134300734210031662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 124809334964250) (lf 14564384969) (lf 14564384969)) (node (lf 3211577) (lf 999902481301864468) (lf 3211577) (lf 3211577))) (node (node (lf 122606352326799) (lf 102260621656092) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548449) (lf 918836586887086138) (lf 1548449) (lf 1548449)) (node (lf 15638257865) (lf 138003608961080) (lf 15638257865) (lf 15638257865)) (node (lf 3342697) (lf 990895282852429856) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 94566456066055) (lf 122058139222072) (lf 581639)) (node (lf 8560118009301034123428) (lf 837756400431480862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1035945568885276758) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 999887087601975308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124955787) (lf 112158508154885) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953480082833550) (lf 918828890305691692) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134467) (lf 1044959917515800588) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 999907978457432078) (lf 3211529) (lf 3211529))) (node (node (lf 1319065) (lf 918821190502694940) (lf 1319065) (lf 1319065)) (node (lf 1515701) (lf 95665833902126) (lf 1515701) (lf 1515701)) (node (lf 193520556769360) (lf 124809335013408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178821) (lf 999887088541499418) (lf 3178821) (lf 3178821))) (node (node (lf 10805829785) (lf 113258019799068) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 102263037837370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 109412288176133264657432618) (lf 127558583386174) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473785) (lf 122060555943968) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384581) (lf 1035923580733145134) (lf 120959432949822) (lf 1384581)) (node (lf 1417261) (lf 8486466131094915432478) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8456503386) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056518695862450) (lf 990895281510252556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 113258154016775) (lf 3288604689) (lf 3288604689)) (node (lf 1450153) (lf 94566322274348) (lf 1450153) (lf 1450153)) (node (lf 1098999269854691476) (lf 138003608616974) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3178773) (lf 8559982885914686996500) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 94564040146972) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486385306) (lf 918833286070501428) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293521) (lf 936833390257618970) (lf 3293521) (lf 3293521))) (node (node (lf 88253503491431971867082756) (lf 126450683084828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 927853681746493516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 138003474939984) (lf 1941613) (lf 1941613)) (node (lf 3539327) (lf 7969840206738331500580) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286727) (lf 783713199668314119) (lf 999907980068044838) (lf 286727)) (node (lf 11745435815) (lf 774706003769131038) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 963883575995449422) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 5903624713299868942348) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 98964368424965) (lf 8560262142076933308496) (lf 13624270987)) (node (lf 130304007577741) (lf 1035914784036143134) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 1035953267077333092) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023639) (lf 693632412101591054) (lf 2023639) (lf 2023639))) (node (node (lf 1269907) (lf 126452763508832) (lf 1269907) (lf 1269907)) (node (lf 33538661720085) (lf 7896044228741662457902) (lf 33538661720085) (lf 33538661720085)) (node (lf 16577716439) (lf 1130491477735243802) (lf 16577716439) (lf 16577716439)) (node (lf 3375405) (lf 6936768486617095995412) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477261) (lf 927840484519739420) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576082975) (lf 98964503003188) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870067985174806694) (lf 138003474677808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 990883188224344096) (lf 3408225) (lf 3408225)))) (node (node (node (lf 873787397950750852) (lf 810742499852582956) (lf 8560181059691454447664) (lf 873787397950750852)) (node (lf 7046832169) (lf 7600869293167915466782) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1026933973194670158) (lf 1663051) (lf 1663051)) (node (lf 15638077617) (lf 7674539165976971395084) (lf 15638077617) (lf 15638077617))) (node (node (lf 918828891447050372) (lf 102262903357445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 810742498980167724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 1022420478901846028) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529086) (lf 7674638246268285353998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14429708435) (lf 126452763705446) (lf 14429708435) (lf 14429708435)) (node (lf 1515687) (lf 963865983809404974) (lf 1515687) (lf 1515687)) (node (lf 1558312547387064394) (lf 1044959918455324698) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326265) (lf 999907978860085268) (lf 3326265) (lf 3326265))) (node (node (lf 14966579343) (lf 102262634922012) (lf 14966579343) (lf 14966579343)) (node (lf 1450145) (lf 927843786141843514) (lf 1450145) (lf 1450145)) (node (lf 1049465172316979368) (lf 1022431477239513148) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539307) (lf 972865486348337184) (lf 3539307) (lf 3539307)))) (node (node (node (lf 335879) (lf 837765192095219719) (lf 990910677626060856) (lf 335879)) (node (lf 3959791659) (lf 918821193724297246) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1026938370838528086) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 7231862344203410636812) (lf 2007251) (lf 2007251))) (node (node (lf 927828394321764490) (lf 963883578881130574) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11215841098488869093392) (lf 963864884297777196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161584277) (lf 1022407284896333838) (lf 14161584277) (lf 14161584277)) (node (lf 3326217) (lf 999917874062229518) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 86867861291036) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 95665968316462) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 138003608764448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293509) (lf 747682204699901978) (lf 3293509) (lf 3293509))) (node (node (lf 11208532131) (lf 1026938369496236060) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 102262903668794) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 124809335308356) (lf 1941707) (lf 1941707)) (node (lf 3391869) (lf 6789194542823244169252) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646737) (lf 95666438111278) (lf 120960238354494) (lf 1646737)) (node (lf 59926672416805) (lf 86867861782558) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 126452159529050) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131061) (lf 120955674804236) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 1035945570965700694) (lf 10805715087) (lf 10805715087)) (node (lf 3557187619) (lf 1026915281362780204) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 6936696429023057936404) (lf 3293461) (lf 3293461))) (node (node (lf 102815008776339) (lf 94566053412892) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 927840487338524724) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705543946405) (lf 1022424878693253158) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473751) (lf 999906879751094298) (lf 3473751) (lf 3473751))) (node (node (lf 99517413499043) (lf 1035953265466703900) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 963882478765523020) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501005) (lf 124809335472216) (lf 8389501005) (lf 8389501005)) (node (lf 98959536390149) (lf 999906880422182948) (lf 98959536390149) (lf 98959536390149))))) (node (node (node (node (lf 286739) (lf 963857187447488519) (lf 6936804530807277813808) (lf 286739)) (node (lf 15503515811) (lf 774706005782396958) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 963883578008715342) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 6936642381429482881036) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 98964973010996) (lf 1044956074325377112) (lf 1155085)) (node (lf 6936768500368374268044) (lf 86869875327006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 126452159676518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466033208) (lf 6789122473134578204686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 8322285575) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 837765196256067630) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 1022418280818081818) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178801) (lf 7674674278363839266836) (lf 3178801) (lf 3178801))) (node (node (lf 34636831121435) (lf 1026919677798285340) (lf 34636831121435) (lf 34636831121435)) (node (lf 1432179320012783646) (lf 1035926878664048692) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731273498665) (lf 1022420481854636088) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375461) (lf 7969786161343779700768) (lf 3375461) (lf 3375461)))) (node (node (node (lf 303109) (lf 927836090164428844) (lf 999917876343930928) (lf 303109)) (node (lf 12416524455) (lf 810734802398773278) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 113258154360910) (lf 6107521091) (lf 6107521091)) (node (lf 958563) (lf 8559982881516640485388) (lf 958563) (lf 958563))) (node (node (lf 81604190059559036492267526) (lf 102263037575175) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 837764095133827116) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 1022425976460066828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162371) (lf 999900281875922958) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 8456699911) (lf 1253401) (lf 1253401)) (node (lf 135252279705766) (lf 963865985822670894) (lf 135252279705766) (lf 135252279705766)) (node (lf 12765696388194831515674) (lf 1022418281220735008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3506491) (lf 1044957169273602068) (lf 3506491) (lf 3506491))) (node (node (lf 53328528793625) (lf 112156226453532) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277955) (lf 8486466146488078221370) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 124809469460540) (lf 892971) (lf 892971)) (node (lf 3391859) (lf 990899680899006496) (lf 3391859) (lf 3391859)))) (node (node (node (lf 335889) (lf 963865983540641797) (lf 120958896029756) (lf 335889)) (node (lf 12550774955) (lf 927828391100006430) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 1035945570361720918) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 6789194529629104635916) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1035941172919189582) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 963864886579478572) (lf 11879702701) (lf 11879702701)) (node (lf 14564237461) (lf 124804099719182) (lf 14564237461) (lf 14564237461)) (node (lf 3260685) (lf 6493947549655459119124) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 86869740339228) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 7896044232040197341236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811075) (lf 1022418281489170468) (lf 811075) (lf 811075)) (node (lf 3227975) (lf 7969786158045244817434) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 117656200593436) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 1035930176930496570) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 1022431477910601798) (lf 1958091) (lf 1958091)) (node (lf 3506557) (lf 8560081973902582349860) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900812294652559492) (lf 837768495663366196) (lf 14899970110) (lf 900812294652559492)) (node (lf 33538124849165) (lf 86869740830750) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322785372643846045710) (lf 8456732762) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007269) (lf 999913475881435148) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 8926265434) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 94566456688684) (lf 12148170915) (lf 12148170915)) (node (lf 1540295949585891398) (lf 1130506870495608852) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3211553) (lf 990879888884105236) (lf 3211553) (lf 3211553))) (node (node (lf 102265185853586) (lf 837765192095219740) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860077) (lf 963869282746941492) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 124809335062566) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227993) (lf 990910675612794906) (lf 3227993) (lf 3227993))) (node (node (lf 125906229469349) (lf 126451891093532) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 112158642487372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941709) (lf 1044959922616074328) (lf 1941709) (lf 1941709)) (node (lf 112155286536199) (lf 122060555976740) (lf 112155286536199) (lf 112155286536199))))) (node (node (node (node (lf 1204357) (lf 1035914782559158279) (lf 990895283926171696) (lf 1204357)) (node (lf 2751782949) (lf 7895990176750040891422) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 113257751461966) (lf 14564270279) (lf 14564270279)) (node (lf 1958065) (lf 990873291277369356) (lf 1958065) (lf 1958065))) (node (node (lf 81000834017446539126980612) (lf 963872580610506759) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 783720899605282860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1022395190134030348) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 999887087736193038) (lf 1007675) (lf 1007675))) (node (node (lf 10182836931263069331460) (lf 125353252061284) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103915996881045) (lf 918829987535618094) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769369) (lf 1022424877887946778) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 846758097967349780) (lf 3309873) (lf 3309873))) (node (node (lf 88521357615247) (lf 98964502642716) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685090977) (lf 98964503232564) (lf 12685090977) (lf 12685090977)) (node (lf 66527500738601) (lf 1022431476971077688) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 828750296527601696) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1351813) (lf 1035922481221517356) (lf 7674692312553558081592) (lf 1351813)) (node (lf 15637749925) (lf 837756398149779486) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 117655797973078) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 720652910354235404) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 112156629106695) (lf 96217938927759) (lf 96217938927759)) (node (lf 792729753094504590) (lf 837764097147093036) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107586579) (lf 124809334849548) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 122055320649742) (lf 3482023) (lf 3482023))) (node (node (lf 3825475609) (lf 774706000279355420) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 95665565417518) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609909481630) (lf 1022424878290599968) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244351) (lf 720660606935629850) (lf 3244351) (lf 3244351))) (node (node (lf 87046200935750735069642768) (lf 113255738097692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 102261024571450) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 124808529051710) (lf 909355) (lf 909355)) (node (lf 3375481) (lf 999913477223612448) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598057) (lf 95666437832750) (lf 990910677894496316) (lf 598057)) (node (lf 11745452171) (lf 927828392979054622) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 125351037239386) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 999895883695128588) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 113258624155726) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 94566053789740) (lf 11879686313) (lf 11879686313)) (node (lf 16443482261) (lf 1022435872199081998) (lf 16443482261) (lf 16443482261)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 32437539397651) (lf 837764092583575580) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399648939) (lf 837768494790950964) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 1022431475628900388) (lf 1859747) (lf 1859747)) (node (lf 3457359) (lf 990893083426488346) (lf 3457359) (lf 3457359))) (node (node (lf 29140078338083) (lf 8053800988) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 102263038083130) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 138003609075782) (lf 2056395) (lf 2056395)) (node (lf 3408255) (lf 990893084097576996) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2885787659) (lf 927840484519739399) (lf 999917877686108228) (lf 2885787659)) (node (lf 97318390292645) (lf 86869472444446) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 126451891093600) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523817079) (lf 1044957168736731148) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 8926462042) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 810743596478529582) (lf 1466515) (lf 1466515)) (node (lf 135804653084887) (lf 1022431474555158548) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195173) (lf 6936714443421567451156) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 95663551791132) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810909) (lf 98962489688116) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118798918) (lf 1022418282294476848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 6493992592248802672672) (lf 3359067) (lf 3359067))) (node (node (lf 8412526037914533249156) (lf 8456699932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 112158508318796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906480301) (lf 127558584352872) (lf 15906480301) (lf 15906480301)) (node (lf 126450682527751) (lf 999895885439959078) (lf 126450682527751) (lf 126450682527751)))))) (node (node (node (node (node (lf 548869) (lf 8926511132) (lf 120957419634726) (lf 548869)) (node (lf 88859811084653856798556166) (lf 7600833264370896437278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 112158508515404) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 7674485122781442850828) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 98964099989509) (lf 999917877820325958) (lf 13624254603)) (node (lf 103915728511141) (lf 1026907584781385758) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 8456732768) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 999880490666328078) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 8456454151) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 810743598894448686) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134471) (lf 138003608666132) (lf 14430134471) (lf 14430134471)) (node (lf 3211559) (lf 999889287162134548) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025421) (lf 95665967710236) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 1035926877187604532) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143297191) (lf 1022431476434206768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 990882088712699936) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 86869874556935) (lf 7969876242132420296752) (lf 1335443)) (node (lf 3825541157) (lf 783713204902936606) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 113258019946574) (lf 14564335817) (lf 14564335817)) (node (lf 15906513073) (lf 6789095450437302304780) (lf 15906513073) (lf 15906513073))) (node (node (lf 112711552868493) (lf 1035930175722176517) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 7896017206044386557996) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 1022408384273760268) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1711436586065690684) (lf 7969741115451901263886) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1302681) (lf 126452763689062) (lf 1302681) (lf 1302681)) (node (lf 9002857884217955877012) (lf 927837187193028654) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 138003474497562) (lf 14564384921) (lf 14564384921)) (node (lf 3227961) (lf 120956211675156) (lf 3227961) (lf 3227961))) (node (node (lf 10671579279) (lf 102261024309276) (lf 10671579279) (lf 10671579279)) (node (lf 12416589985) (lf 918836587021303866) (lf 12416589985) (lf 12416589985)) (node (lf 15638257833) (lf 1044959920468590648) (lf 15638257833) (lf 15638257833)) (node (lf 3359083) (lf 999902482107170848) (lf 3359083) (lf 3359083)))) (node (node (node (lf 57349) (lf 810743599364210734) (lf 7305793459875714990136) (lf 57349)) (node (lf 1400875) (lf 837756400565698590) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 117655798022230) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 8560009903114404757516) (lf 2023669) (lf 2023669))) (node (node (lf 113811198697611) (lf 112159112527948) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071952929991475342) (lf 918828890439909420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1022398488803180558) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 8560181040999756775438) (lf 3227913) (lf 3227913))) (node (node (lf 1515673) (lf 927828389891653660) (lf 1515673) (lf 1515673)) (node (lf 1515689) (lf 95665968119854) (lf 1515689) (lf 1515689)) (node (lf 193520556769312) (lf 138003474546720) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195205) (lf 8560009910810986151962) (lf 3195205) (lf 3195205))) (node (node (lf 10805829777) (lf 113258154016796) (lf 10805829777) (lf 10805829777)) (node (lf 97926681079912863791333380) (lf 1026922976333529146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 1044956070567280672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646725) (lf 95666438078510) (lf 122058944577598) (lf 1646725)) (node (lf 26941055131685) (lf 963857189729648670) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1035953265466703962) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 999902480764993548) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 117656670388310) (lf 5436088337) (lf 5436088337)) (node (lf 1450129) (lf 94566456492076) (lf 1450129) (lf 1450129)) (node (lf 1098997070428668052) (lf 1044959917650018318) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707979) (lf 94564442800156) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 918833288083767348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342673) (lf 972862187813453850) (lf 3342673) (lf 3342673))) (node (node (lf 88255274378863047984037892) (lf 8053850140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 963882476483821644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501029) (lf 124809469624400) (lf 8389501029) (lf 8389501029)) (node (lf 94566925828124) (lf 990895283120865316) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 548871) (lf 810734797835190279) (lf 999913477626265638) (lf 548871)) (node (lf 15503532199) (lf 8412490003615593103390) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 963883576398102606) (lf 5973286981) (lf 5973286981)) (node (lf 1958095) (lf 6051198665889813790732) (lf 1958095) (lf 1958095))) (node (node (lf 11476885643) (lf 98964972994612) (lf 122060556337232) (lf 11476885643)) (node (lf 103915460010125) (lf 1035914784170360862) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 125352648048740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 999883789201260558) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1728659) (lf 126450683084807) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337380) (lf 837765194242801710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650887) (lf 1022407285701640218) (lf 16577650887) (lf 16577650887)) (node (lf 3457325) (lf 990888684977258516) (lf 3457325) (lf 3457325))) (node (node (lf 33537050976269) (lf 963869282075574300) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705583) (lf 1026919679140855860) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 124809469362224) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 999890387479085088) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 837764097616855084) (lf 990906279042613296) (lf 1089541)) (node (lf 7046897705) (lf 810734800385507358) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1035941172046774350) (lf 5302231115) (lf 5302231115)) (node (lf 1712305) (lf 7969687071156861091852) (lf 1712305) (lf 1712305))) (node (node (lf 918828891648401540) (lf 102263507877946) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957880799342247591950) (lf 810742499248603180) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027448465) (lf 1130506869958737932) (lf 14027448465) (lf 14027448465)) (node (lf 1720444884832141374) (lf 990888684574605326) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1761427) (lf 8926494840) (lf 1761427) (lf 1761427)) (node (lf 2023609) (lf 963865984212058158) (lf 2023609) (lf 2023609)) (node (lf 1558312547387064346) (lf 1022407286104293408) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3359035) (lf 999913476418306068) (lf 3359035) (lf 3359035))) (node (node (lf 999887088878043278) (lf 102262903357468) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 103366442483872) (lf 927843786276061242) (lf 103366442483872) (lf 103366442483872)) (node (lf 909421) (lf 1022435875286089788) (lf 909421) (lf 909421)) (node (lf 3285391) (lf 120957016981536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598023) (lf 918829990421299246) (lf 999917876880801848) (lf 598023)) (node (lf 3959808043) (lf 918821193858514974) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1026938371106963542) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414786698) (lf 113258623877198) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1369121227842879504) (lf 963864884700430380) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832836805) (lf 1022408384407977998) (lf 14832836805) (lf 14832836805)) (node (lf 3178765) (lf 122060555796494) (lf 3178765) (lf 3178765))) (node (node (lf 14563877013) (lf 1026907583170199580) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 95665968349230) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859683) (lf 1044959918857977888) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 999890387076431898) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 1035945568885194780) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 102263037886522) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 124809469526084) (lf 1941675) (lf 1941675)) (node (lf 3416479) (lf 6936768495413189017636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384601) (lf 95665833492487) (lf 122059749982270) (lf 1384601)) (node (lf 33538393350157) (lf 1026907583170691102) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 126452293746778) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 122055186432012) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 117656670634070) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 1026915281496997932) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713788998) (lf 1022408384810631188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326229) (lf 720657308400746516) (lf 3326229) (lf 3326229))) (node (node (lf 102815008776331) (lf 94566321848348) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504349) (lf 927840487606960180) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229124) (lf 1022425978204897318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490135) (lf 999907979262738458) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565667) (lf 125352379449372) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 963882478899740748) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 138003475005528) (lf 8389500973) (lf 8389500973)) (node (lf 98964972404764) (lf 999907979933827108) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 548883) (lf 86870344810526) (lf 990893084902883376) (lf 548883)) (node (lf 15503581351) (lf 6641611579735509680158) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 963883578277150798) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 666609714825691148) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217805837) (lf 98964502642695) (lf 1044957173837004888) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 6862972516317008347180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 126452293894246) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 7674566188674247294990) (lf 1024123) (lf 1024123))) (node (node (lf 83417800140907063963435012) (lf 8456503303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 837765196524503086) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 1022420479841370138) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211569) (lf 7969822183543728963604) (lf 3211569) (lf 3211569))) (node (node (lf 34636831121423) (lf 1035926877187244060) (lf 34636831121423) (lf 34636831121423)) (node (lf 1432213954964701214) (lf 1035926878798266420) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 66527500755017) (lf 124806918291512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 990888685782564896) (lf 3424613) (lf 3424613)))) (node (node (node (lf 565253) (lf 963864887183458348) (lf 122060556075056) (lf 565253)) (node (lf 15637749927) (lf 810734802667208734) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 113258154393678) (lf 6107521035) (lf 6107521035)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547))) (node (node (lf 81605370651179753903570950) (lf 927853682350473292) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 8412553061706957799468) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022431474018287628) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 990895281644470286) (lf 3195139) (lf 3195139))) (node (node (lf 2214797333) (lf 8456732677) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 963865986091106350) (lf 1515577) (lf 1515577)) (node (lf 1810636) (lf 1022420480244023328) (lf 1810636) (lf 1810636)) (node (lf 3522875) (lf 6493974574551758274586) (lf 3522875) (lf 3522875))) (node (node (lf 53328528777241) (lf 112158508154908) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 963872582892437562) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 138003608993852) (lf 909411) (lf 909411)) (node (lf 3424627) (lf 999906880153747488) (lf 3424627) (lf 3424627)))) (node (node (node (lf 598033) (lf 963865986695086126) (lf 122058407657532) (lf 598033)) (node (lf 11611234443) (lf 8412643126002923978782) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 117656066654294) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 1035941170838618119) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 963864886713696300) (lf 11879702701) (lf 11879702701)) (node (lf 16443449493) (lf 1022424877082640398) (lf 16443449493) (lf 16443449493)) (node (lf 3293453) (lf 6789095454835348815892) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 86869874556956) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 837768492777685044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876195) (lf 1022420480512458788) (lf 1876195) (lf 1876195)) (node (lf 3260743) (lf 990888685379911706) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 6443188252) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 1035930177198932026) (lf 15369576645) (lf 15369576645)) (node (lf 1958059) (lf 1022435875957178438) (lf 1958059) (lf 1958059)) (node (lf 3539325) (lf 6936804524210208047140) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 918833288956182580) (lf 127558247841854) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 86869875048478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551566) (lf 125352379449440) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443547829) (lf 990910674673270796) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940557) (lf 6443188231) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 94566456721452) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 124804502372372) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244321) (lf 999887088138846228) (lf 3244321) (lf 3244321))) (node (node (lf 102265185853578) (lf 918829986595848220) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570860061) (lf 963869284357554228) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 124809469280294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277145) (lf 999917874867535898) (lf 3277145) (lf 3277145))) (node (node (lf 125906229502117) (lf 126452159528988) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1026932871938179148) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941677) (lf 15235530972) (lf 1941677) (lf 1941677)) (node (lf 6040027143) (lf 1044957170347343908) (lf 6040027143) (lf 6040027143))))) (node (node (node (node (lf 1335429) (lf 86870345056286) (lf 999902483180912688) (lf 1335429)) (node (lf 3288670247) (lf 783713202621235230) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 113258019897422) (lf 15638012103) (lf 15638012103)) (node (lf 16040730801) (lf 999880490532110348) (lf 16040730801) (lf 16040730801))) (node (node (lf 81000834017453136398098436) (lf 102263507599418) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 8412499018511429255212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395921) (lf 1022398488668962828) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056379) (lf 6936714440123032567822) (lf 2056379) (lf 2056379))) (node (node (lf 10268876947) (lf 125352782102533) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 918829987938271278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438467608) (lf 1022425977399590938) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424565) (lf 7674692292762348781588) (lf 3424565) (lf 3424565))) (node (node (lf 122606352326811) (lf 918836583665713180) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548473) (lf 7896125300132025040954) (lf 1548473) (lf 1548473)) (node (lf 13282128667113555558440) (lf 1022435875017654328) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424615) (lf 7969822190140798730272) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 94566926450732) (lf 7969840217733447778360) (lf 1613957)) (node (lf 12416589993) (lf 837756398552432670) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 117656066408534) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899))) (node (node (lf 113810124972175) (lf 1026932874152804428) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953480082866342) (lf 7896125292435443646508) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761491) (lf 138003474382860) (lf 1761491) (lf 1761491)) (node (lf 3514795) (lf 7305793436785970806798) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 783713199668314140) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 95665833852974) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967029918) (lf 1022425977802244128) (lf 14967029918) (lf 14967029918)) (node (lf 3277119) (lf 7674566195271317061658) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884652056) (lf 1026933971449659420) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8338874188302428700867) (lf 1035930175722438714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 124809065988158) (lf 811083) (lf 811083)) (node (lf 3408249) (lf 8560226086891635212320) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605869320014184452) (lf 95663551791111) (lf 999917877149237308) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 927828393113272350) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 126450683084890) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 828739301411323916) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 113258019799047) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 94566322225196) (lf 11879686289) (lf 11879686289)) (node (lf 16443285653) (lf 124809334865934) (lf 16443285653) (lf 16443285653)) (node (lf 3244303) (lf 7969687075554907602964) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397643) (lf 918828887084204060) (lf 32437539397643) (lf 32437539397643)) (node (lf 103916399583387) (lf 837768495059386420) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1022435873675477028) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 999900282681229338) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 8322236444) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 102263038115898) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 1044959921408114758) (lf 2056363) (lf 2056363)) (node (lf 3441023) (lf 8560118002699601379364) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812062219) (lf 98962086723589) (lf 122060556238916) (lf 1812062219)) (node (lf 97318390292621) (lf 86869740879902) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 126452159529056) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147495) (lf 5903624714399380570126) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252850316) (lf 8322236421) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 810743596881182766) (lf 12550824099) (lf 12550824099)) (node (lf 14967054551) (lf 1022435872601735188) (lf 14967054551) (lf 14967054551)) (node (lf 3227941) (lf 738671706910261268) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1026916379263352860) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570745373) (lf 1026919677798596660) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 1022420481317765168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 6789140497428692369440) (lf 3391835) (lf 3391835))) (node (node (lf 8412526040113556504708) (lf 8456732700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575865450695) (lf 112158642536524) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1957999) (lf 138004280361064) (lf 1957999) (lf 1957999)) (node (lf 8053293063) (lf 8560081975002093977638) (lf 8053293063) (lf 8053293063)))))) (node (node (node (node (node (lf 90119) (lf 774706006252159006) (lf 122056931262502) (lf 90119)) (node (lf 10847144904496058220550) (lf 7895981169550786134046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 112158642733132) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 990869992742436876) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 98964972961844) (lf 8560262136579375169606) (lf 10403045515)) (node (lf 97318390243469) (lf 1026907584915603486) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 1035953266674679908) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577781975) (lf 5903651735997144842254) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 125351037239301) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 7527109347266800336942) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068487) (lf 1044959918052671508) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227943) (lf 747678906165018644) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 837768490630152220) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 98964100350004) (lf 12685058221) (lf 12685058221)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 999889287967440928) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 783720902088310828) (lf 8560172052492199690288) (lf 1597587)) (node (lf 7046766629) (lf 783713205037154334) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 113258154164302) (lf 15638077641) (lf 15638077641)) (node (lf 1908945) (lf 6936669403027247153164) (lf 1908945) (lf 1908945))) (node (node (lf 774698310208405636) (lf 1035930175722176519) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61027123601455) (lf 810742496966901804) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027448525) (lf 1022413881831981068) (lf 14027448525) (lf 14027448525)) (node (lf 14020088513050675347516) (lf 990883187016384526) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1761433) (lf 126452159528967) (lf 1761433) (lf 1761433)) (node (lf 9002857885867424645268) (lf 927837188803641390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 124809469181978) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277113) (lf 122055723302932) (lf 3277113) (lf 3277113))) (node (node (lf 14966579355) (lf 1026922976333217820) (lf 14966579355) (lf 14966579355)) (node (lf 1515697) (lf 7896134307331279798330) (lf 1515697) (lf 1515697)) (node (lf 15638241481) (lf 1022424880169648188) (lf 15638241481) (lf 15638241481)) (node (lf 3391851) (lf 882793492458749984) (lf 3391851) (lf 3391851)))) (node (node (node (lf 139271) (lf 837765192095219717) (lf 999907981276004408) (lf 139271)) (node (lf 3154485291) (lf 7896125284738862252062) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 117656066457686) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 6936714439023520940044) (lf 2056437) (lf 2056437))) (node (node (lf 113811198828687) (lf 112158508154887) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 7896134299634698403884) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 1022401787338113038) (lf 14564352149) (lf 14564352149)) (node (lf 3260681) (lf 990906276760911886) (lf 3260681) (lf 3260681))) (node (node (lf 1777817) (lf 963857187447488540) (lf 1777817) (lf 1777817)) (node (lf 1515673) (lf 8486529190285791756334) (lf 1515673) (lf 1515673)) (node (lf 193520556703776) (lf 122056528912416) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227973) (lf 6936714446720102334490) (lf 3227973) (lf 3227973))) (node (node (lf 88521290481808) (lf 117653784674332) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 1035930175722487866) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731)) (node (lf 3219847) (lf 1044957170078908448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253521) (lf 95665565057031) (lf 122059078811710) (lf 1253521)) (node (lf 33538393350181) (lf 963857189998084126) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 125352647884890) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389599349) (lf 936825693676224524) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 117656670437462) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 1022401787740766228) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3227925) (lf 6493974571253223391252) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126002723126591642) (lf 918833288486420532) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134705812644037) (lf 1022420480646676518) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408215) (lf 120956614328346) (lf 3408215) (lf 3408215))) (node (node (lf 88255274414891845003001860) (lf 8322285596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 963882476886474828) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693645) (lf 138003609157712) (lf 7315693645) (lf 7315693645)) (node (lf 94560953008135) (lf 999902482375606308) (lf 94560953008135) (lf 94560953008135))))) (node (node (node (node (lf 155659) (lf 837756396002066439) (lf 999917875672842278) (lf 155659)) (node (lf 11745419427) (lf 774706005379743774) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 8412679181188222074958) (lf 7047028805) (lf 7047028805)) (node (lf 1958063) (lf 6493920523659648335884) (lf 1958063) (lf 1958063))) (node (node (lf 13624369291) (lf 98964368424967) (lf 1044956073788506192) (lf 13624369291)) (node (lf 130304812884133) (lf 86869741076510) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 125352782266468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496543863466164312) (lf 6125039686479826386958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 8926462048) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 837765194645454894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 1022408385213284378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522861) (lf 999895884231999508) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 98962086723612) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1026919679543509044) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500755045) (lf 138003608895536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 6789194540624220913696) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106501) (lf 837764092583575559) (lf 999913478297354288) (lf 106501)) (node (lf 11342766245) (lf 810734800788160542) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1035941172449427534) (lf 6107537483) (lf 6107537483)) (node (lf 1071986469257216176) (lf 990876589812301836) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1171471) (lf 102262903357447) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 810742499382820908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 124803965501452) (lf 14027432137) (lf 14027432137)) (node (lf 1720444884832075838) (lf 999895883829346318) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1761439) (lf 8456699909) (lf 1761439) (lf 1761439)) (node (lf 1466535) (lf 8412679163596036030510) (lf 1466535) (lf 1466535)) (node (lf 1558312547386998810) (lf 1022408385615937568) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3391803) (lf 999917874464882708) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 102263037575196) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 963872580879171642) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 124809335242812) (lf 893027) (lf 893027)) (node (lf 3482023) (lf 122056528609312) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335877) (lf 927837189676056622) (lf 122060556140600) (lf 335877)) (node (lf 11745468587) (lf 7896134291938117009438) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1026938371241181270) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056439) (lf 999889286625263628) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354318991) (lf 113258623926350) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369121227842846736) (lf 8412679162496524402732) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443482329) (lf 1022413881966198798) (lf 16443482329) (lf 16443482329)) (node (lf 3195149) (lf 1044957168870948878) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 1035914782559158300) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115739) (lf 7527109350565335220276) (lf 34638576115739) (lf 34638576115739)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3162439) (lf 6789194537325686030362) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 117655797940252) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 8486529196882861523002) (lf 15369543875) (lf 15369543875)) (node (lf 1958115) (lf 138003609059396) (lf 1958115) (lf 1958115)) (node (lf 3441021) (lf 990888686051000356) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1646745) (lf 95666438127662) (lf 120960775290942) (lf 1646745)) (node (lf 59927477755949) (lf 1035914782559649822) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523106831) (lf 8322482266) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 999907978323214348) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 117656670666838) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 1035922480751755308) (lf 1482931) (lf 1482931)) (node (lf 1540295949653041234) (lf 1022418280415428628) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 3162395) (lf 7674566191972782178324) (lf 3162395) (lf 3162395))) (node (node (lf 837756402512576650) (lf 94566456066076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 927840487741177908) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 1022431475763118118) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178841) (lf 990906277566218266) (lf 3178841) (lf 3178841))) (node (node (lf 125906229436579) (lf 125352647884828) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 112156629221452) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315497005) (lf 124809469689944) (lf 7315497005) (lf 7315497005)) (node (lf 98959536390151) (lf 999913477492047908) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86867458637831) (lf 999900284157624368) (lf 77978150488493595035746308)) (node (lf 1035923583082487970) (lf 6862972508620426952734) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13490512069) (lf 963883578411368526) (lf 13490512069) (lf 13490512069)) (node (lf 1958121) (lf 7674512144379207122956) (lf 1958121) (lf 1958121))) (node (node (lf 80999653353768227677749252) (lf 918836587491065914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 7895990184446622285868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 126452293927014) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040507) (lf 7969714093854136991758) (lf 1040507) (lf 1040507))) (node (node (lf 10182728842672787832836) (lf 1035953267547095140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 837765196658720814) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 1130506870898262042) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244337) (lf 990893083023835156) (lf 3244337) (lf 3244337))) (node (node (lf 34636696870927) (lf 98964099989532) (lf 34636696870927) (lf 34636696870927)) (node (lf 1432213954964602910) (lf 98964368982068) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 66527500754985) (lf 1022424879901212728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457381) (lf 999895885037305888) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155205) (lf 94566926204972) (lf 1044957171152650288) (lf 1155205)) (node (lf 11879653541) (lf 810734802801426462) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 117654187360342) (lf 13893214411) (lf 13893214411)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515))) (node (node (lf 81605370723237347941498886) (lf 963882479369502796) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 8486340038001930223660) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022435872064864268) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 999902480899211278) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 8926511228) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 963865986225324078) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976598687) (lf 1130506871300915232) (lf 122609976598687) (lf 122609976598687)) (node (lf 3309885) (lf 6789122479731647971354) (lf 3309885) (lf 3309885))) (node (node (lf 53328528777233) (lf 112158642372636) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 963872583160873018) (lf 14161584323) (lf 14161584323)) (node (lf 1007727) (lf 1044959920737026108) (lf 1007727) (lf 1007727)) (node (lf 3506547) (lf 999907979665391648) (lf 3506547) (lf 3506547)))) (node (node (node (lf 335897) (lf 963865983540641799) (lf 990906279847919676) (lf 335897)) (node (lf 11745452195) (lf 8486430102297896402974) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 117656200872022) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 7969786150348663422988) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 113258624122958) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 94564443177004) (lf 11879702697) (lf 11879702697)) (node (lf 16443482309) (lf 1022425976594284558) (lf 16443482309) (lf 16443482309)) (node (lf 3326221) (lf 6936669407425293664276) (lf 3326221) (lf 3326221))) (node (node (lf 32437673631771) (lf 783720896249823260) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178115550791936065562) (lf 837768493180338228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 1022424878559035428) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 999895884634652698) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 125351037190172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1035930177333149754) (lf 15369609413) (lf 15369609413)) (node (lf 1859787) (lf 124809335324742) (lf 1859787) (lf 1859787)) (node (lf 3359103) (lf 828752495550857252) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006739467) (lf 927840484519739397) (lf 7674737355146901635140) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1026907583170740254) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920480632667160590) (lf 125352647884896) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007221) (lf 999917873928011788) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 125353251864666) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 6862999539014284247086) (lf 1532083) (lf 1532083)) (node (lf 14564384979) (lf 1022424877485293588) (lf 14564384979) (lf 14564384979)) (node (lf 3277089) (lf 8560009907512451268628) (lf 3277089) (lf 3277089))) (node (node (lf 102264984453258) (lf 927837185984806940) (lf 102264984453258) (lf 102264984453258)) (node (lf 33538661785629) (lf 963869284625989684) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 138003608813606) (lf 1892455) (lf 1892455)) (node (lf 3293529) (lf 122060555894810) (lf 3293529) (lf 3293529))) (node (node (lf 6641602578041397330052) (lf 126452293746716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583378350274) (lf 1035940071327137868) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15906676941) (lf 16846143708) (lf 15906676941) (lf 15906676941)) (node (lf 6442680327) (lf 6789194543922755797030) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 1204363) (lf 86869471903751) (lf 120958090723376) (lf 1204363)) (node (lf 3825541159) (lf 783713203023888414) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 113258154115150) (lf 14027399365) (lf 14027399365)) (node (lf 1941737) (lf 8559955859918876213260) (lf 1941737) (lf 1941737))) (node (node (lf 95117487743115) (lf 102260621656071) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 783720901484331052) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1022401787203895308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1711436586065756268) (lf 999889286759481358) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12147925139) (lf 125353252077668) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 918829989817319470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 1022431474957811738) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3522869) (lf 7969840197942238478356) (lf 3522869) (lf 3522869))) (node (node (lf 10805829775) (lf 927843783054671900) (lf 10805829775) (lf 10805829775)) (node (lf 12685025441) (lf 918836585008037946) (lf 12685025441) (lf 12685025441)) (node (lf 15638257893) (lf 124809335210040) (lf 15638257893) (lf 15638257893)) (node (lf 3457383) (lf 990893083829141536) (lf 3457383) (lf 3457383)))) (node (node (node (lf 122887) (lf 94566926483500) (lf 990895284463042616) (lf 122887)) (node (lf 15637815465) (lf 8486340030305348829214) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 117656200626262) (lf 13893197963) (lf 13893197963)) (node (lf 811091) (lf 7969714092754625363980) (lf 811091) (lf 811091))) (node (node (lf 113811198713999) (lf 1035940073407561804) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 918828888426643500) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 124809469067276) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 8560172033800502018062) (lf 3383707) (lf 3383707))) (node (node (lf 5973155865) (lf 810734797835190300) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 95665968070702) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14966964382) (lf 1022431475360464928) (lf 14966964382) (lf 14966964382)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 1035941170838618140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 102262635184186) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 16846127166) (lf 811051) (lf 811051)) (node (lf 3424633) (lf 990910676015448096) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1187973) (lf 95663954444295) (lf 122060556173372) (lf 1187973)) (node (lf 12550758539) (lf 963857187716382750) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 8053850202) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859763) (lf 990893082486964236) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 113258154016773) (lf 3288473613) (lf 3288473613)) (node (lf 1450157) (lf 94566456442924) (lf 1450157) (lf 1450157)) (node (lf 1098999269854691524) (lf 138003474399246) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293455) (lf 990876590349172756) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 927836086473162780) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450858) (lf 837768495193604148) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 57731139018789) (lf 124809335046180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 990895282449776666) (lf 3211601) (lf 3211601))) (node (node (lf 55528357437477) (lf 8456454172) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 7896134317226884448332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147)) (node (lf 3473791) (lf 846766894060372004) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9597722763) (lf 98964972716084) (lf 7969930297422576746566) (lf 9597722763)) (node (lf 103915460059301) (lf 86869875097630) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 126452293746784) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147479) (lf 6124985643284297842702) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 8322236423) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8412526041208705155118) (lf 12550824083) (lf 12550824083)) (node (lf 14564384967) (lf 124809334915092) (lf 14564384967) (lf 14564384967)) (node (lf 3260709) (lf 7674584206371291693076) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477275) (lf 1035923578652311580) (lf 33537319477275) (lf 33537319477275)) (node (lf 11658617006051033448476) (lf 98964100300852) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 108203214755541699262988326) (lf 124806381420592) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440987) (lf 6936714450018637217824) (lf 3440987) (lf 3440987))) (node (node (lf 8412526040113757855876) (lf 6420241643651337650206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442498) (lf 1026932873683042380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143)) (node (lf 8321728517) (lf 999900283486535718) (lf 8321728517) (lf 8321728517)))))) (node (node (node (node (node (lf 155655) (lf 774706000279355399) (lf 999906880556400678) (lf 155655)) (node (lf 10847144907794660253702) (lf 774706003366477854) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028807) (lf 112158642765900) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 5682263784414951669772) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 98964099989511) (lf 1044957172629045318) (lf 11476787339)) (node (lf 103915728511117) (lf 1035914783767707678) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 1035953266943115364) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023655) (lf 6125012664882062114830) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 125353251864672) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 7600896323561772761134) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 1022405086678351898) (lf 14967038151) (lf 14967038151)) (node (lf 3309863) (lf 6789194534027151147028) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 918833285130780700) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916332548268) (lf 98964368785460) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870068535266394278) (lf 124809335144496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 6789149504627947126816) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 783720896249823239) (lf 999907980739133488) (lf 1597603)) (node (lf 3825606697) (lf 6862999530218191224862) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1026933972792016974) (lf 15638143177) (lf 15638143177)) (node (lf 1908913) (lf 693631312589963276) (lf 1908913) (lf 1908913))) (node (node (lf 918813498284261508) (lf 102262634921991) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 810742497369554988) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1022418279878557708) (lf 114912858316945) (lf 114912858316945)) (node (lf 1720444884832141422) (lf 999890386271125518) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1302675) (lf 126452293746693) (lf 1302675) (lf 1302675)) (node (lf 1515699) (lf 927837189072076846) (lf 1515699) (lf 1515699)) (node (lf 50033349713947) (lf 138003608715290) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309881) (lf 999906879348441108) (lf 3309881) (lf 3309881))) (node (node (lf 122606218076303) (lf 1035930175722176540) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 927843784262795322) (lf 1515681) (lf 1515681)) (node (lf 15638241449) (lf 1022425979681292348) (lf 15638241449) (lf 15638241449)) (node (lf 3457387) (lf 936836688792502304) (lf 3457387) (lf 3457387)))) (node (node (node (lf 204807) (lf 837765197128482862) (lf 999913478834225208) (lf 204807)) (node (lf 3020251171) (lf 918821191845249054) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531386436) (lf 117656200675414) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 738667308863750156) (lf 2007267) (lf 2007267))) (node (node (lf 783713206245908618) (lf 112159112544332) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11215841098488869093392) (lf 927836089560449068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787605) (lf 1022405085873045518) (lf 14832787605) (lf 14832787605)) (node (lf 3293449) (lf 990910674807488526) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 86867458637852) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 95665834098734) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401054597152) (lf 124809469231136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260741) (lf 999889287564787738) (lf 3260741) (lf 3260741))) (node (node (lf 2617548835) (lf 117654187327516) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 102262635233338) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056429) (lf 1022435875822960708) (lf 2056429) (lf 2056429)) (node (lf 3375485) (lf 6789149506826970382372) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384593) (lf 95665833492485) (lf 1044943972181000254) (lf 1384593)) (node (lf 26941055082509) (lf 963857190132301854) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 125352782102618) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131109) (lf 972854491232059404) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1026938371710943318) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1026915281094344748) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854576788) (lf 1022405086275698708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3277077) (lf 6789122476433113088020) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 7896134304032744914996) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 124805710331942) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 122056125956122) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414894044227608580) (lf 8456503324) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393167559) (lf 963882478497087564) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693613) (lf 1044959922079203408) (lf 7315693613) (lf 7315693613)) (node (lf 95666437472284) (lf 122056797044772) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 286731) (lf 963857190602063902) (lf 1044957170481561638) (lf 286731)) (node (lf 127005338427555) (lf 774706005648179230) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 8486466157483194499150) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 6789068428839538032652) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 98964502642693) (lf 122060556402776) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 86869875294238) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 125352782299236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466164280) (lf 6493974567954688507918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14161240211) (lf 8926494816) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 8412553062806469427246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022413882771505178) (lf 1777753) (lf 1777753)) (node (lf 3457327) (lf 828743699457835028) (lf 3457327) (lf 3457327))) (node (node (lf 18144022454287) (lf 98962489376796) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216607263) (lf 1035926878395613236) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498697) (lf 1044959919931719728) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 918828890909671468) (lf 990910677089189936) (lf 172037)) (node (lf 11879653543) (lf 8486313008707584557086) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 113258020143182) (lf 6107553867) (lf 6107553867)) (node (lf 974965) (lf 999883789067042828) (lf 974965) (lf 974965))) (node (node (lf 43433863667727) (lf 102263507894330) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 7896044227642150830124) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 1022424876948422668) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 7969822180245194080270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117658348617874) (lf 8926511224) (lf 117658348617874) (lf 117658348617874)) (node (lf 2023591) (lf 8486466139891008454702) (lf 2023591) (lf 2023591)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473723) (lf 122060555845652) (lf 3473723) (lf 3473723))) (node (node (lf 53328528793629) (lf 963882476215304220) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 963872581281824826) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 138003474776124) (lf 893003) (lf 893003)) (node (lf 3359091) (lf 1044923081460006944) (lf 3359091) (lf 3359091)))) (node (node (node (lf 204817) (lf 927837185984806919) (lf 1044957171689521208) (lf 204817)) (node (lf 11611234467) (lf 927828390697353246) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1035945570093285462) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 999890386136907788) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354310794) (lf 1026933973664432206) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1369121227708629008) (lf 963864886311043116) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832836757) (lf 1022418280012775438) (lf 14832836757) (lf 14832836757)) (node (lf 3244301) (lf 5903651739295679725588) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 86869471903772) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 7600896326860307644468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875)) (node (lf 3211591) (lf 7674638252865355120666) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 117656066375708) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1026922978078392378) (lf 13758963909) (lf 13758963909)) (node (lf 2056431) (lf 1044959921273897028) (lf 2056431) (lf 2056431)) (node (lf 3473789) (lf 999895885305741348) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646761) (lf 95665967710215) (lf 122060286918718) (lf 1646761)) (node (lf 59926672416781) (lf 86869472395294) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920481182758551622) (lf 8456699994) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7852564533) (lf 990906276626694156) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 117656670683222) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 94566322470956) (lf 12550840499) (lf 12550840499)) (node (lf 1540295949653041222) (lf 1022420479438716948) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785))) (node (node (lf 86871821664394) (lf 810743593928343580) (lf 86871821664394) (lf 86871821664394)) (node (lf 33539064438813) (lf 963869282344288308) (lf 33539064438813) (lf 33539064438813)) (node (lf 8707908163813707907236) (lf 1022435873809694758) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211609) (lf 999913476820959258) (lf 3211609) (lf 3211609))) (node (node (lf 99517413531813) (lf 125352782102556) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 112158508269644) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941733) (lf 138003609223256) (lf 1941733) (lf 1941733)) (node (lf 102263507337244) (lf 999917875538624548) (lf 102263507337244) (lf 102263507337244))))) (node (node (node (node (lf 1138821) (lf 1035914784640122910) (lf 8560118009296671146032) (lf 1138821)) (node (lf 1384489) (lf 7600842271570151194654) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 113256140849230) (lf 14027399367) (lf 14027399367)) (node (lf 1958097) (lf 7969660049559096819724) (lf 1958097) (lf 1958097))) (node (node (lf 81000833945388945089052676) (lf 927843786745823290) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 783720899202629676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412305) (lf 8456732792) (lf 53331750412305) (lf 53331750412305)) (node (lf 1007707) (lf 990879888481452046) (lf 1007707) (lf 1007707))) (node (node (lf 10182836929063844724740) (lf 125353252028516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 7896125293534955274286) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 137999044558874) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 999900282278576148) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 98964368424988) (lf 10805829787) (lf 10805829787)) (node (lf 12685090993) (lf 98964503199796) (lf 12685090993) (lf 12685090993)) (node (lf 66527500738633) (lf 1022425979412856888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 6936804522011184791584) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1220741) (lf 1026915281966759980) (lf 846777889176649784) (lf 1220741)) (node (lf 12416524453) (lf 7896044219945569435678) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 1035945568885227606) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 6936696424625011425292) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590043142) (lf 112159112298572) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 837764097012875308) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151171) (lf 120955675107340) (lf 5839151171) (lf 5839151171)) (node (lf 3416479) (lf 120955809021966) (lf 3416479) (lf 3416479))) (node (node (lf 5972893717) (lf 8456732679) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119897) (lf 95663954804782) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967029966) (lf 124805307678752) (lf 14967029966) (lf 14967029966)) (node (lf 3162431) (lf 6936696432321592819738) (lf 3162431) (lf 3162431))) (node (node (lf 10625473221738958618640) (lf 963883575726948380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 963872583295090746) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 124807723647038) (lf 909387) (lf 909387)) (node (lf 3252619) (lf 990906277968871456) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598041) (lf 95663551791109) (lf 999913479102660668) (lf 598041)) (node (lf 12550791339) (lf 927828392710619166) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 117656200904790) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056403) (lf 990888684440387596) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 113258019799045) (lf 3288473615) (lf 3288473615)) (node (lf 1450159) (lf 1026915279752085548) (lf 1450159) (lf 1450159)) (node (lf 14832672917) (lf 1022431474152505358) (lf 14832672917) (lf 14832672917)) (node (lf 3162383) (lf 693635710636474388) (lf 3162383) (lf 3162383))) (node (node (lf 50029859676187) (lf 810742494416699420) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124557991190806554) (lf 8486340042399976734772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779)) (node (lf 3457357) (lf 828746997992718362) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 126450683035676) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 102262903865402) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 124809469542470) (lf 1859755) (lf 1859755)) (node (lf 3383707) (lf 7674674287159932289060) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 927840488210939956) (lf 999907982081310788) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1035914782559698974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945547) (lf 125352782102624) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023543) (lf 122060555780108) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 126452763508826) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 7896017207143898185774) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 1022425976996937748) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326241) (lf 6493992585651732906004) (lf 3326241) (lf 3326241))) (node (node (lf 837756402512576650) (lf 963865983540641820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 963869284760207412) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1044959919260631078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 1044957169676255258) (lf 3342681) (lf 3342681))) (node (node (lf 8412490009117514285188) (lf 8322482204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035941177416278210) (lf 112158239883340) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15906676909) (lf 127558584336488) (lf 15906676909) (lf 15906676909)) (node (lf 125351036682247) (lf 990888686185218086) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 1335435) (lf 86870345089054) (lf 122057602351152) (lf 1335435)) (node (lf 7046766631) (lf 8486285987109820284958) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1035941170838765646) (lf 14564270277) (lf 14564270277)) (node (lf 1941713) (lf 5903651734897633214476) (lf 1941713) (lf 1941713))) (node (node (lf 112709673787531) (lf 102261024309255) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 6862999537914772619308) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1022405085738827788) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14020088513050675347516) (lf 6789149494732342476814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12147957909) (lf 125352782102535) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 918829989951537198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449987383320) (lf 1022435873004388378) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178809) (lf 990895282047123476) (lf 3178809) (lf 3178809))) (node (node (lf 14966595743) (lf 963872580610506780) (lf 14966595743) (lf 14966595743)) (node (lf 1548465) (lf 918836586618650682) (lf 1548465) (lf 1548465)) (node (lf 128108608659657) (lf 124809469427768) (lf 128108608659657) (lf 128108608659657)) (node (lf 3228009) (lf 999900283083882528) (lf 3228009) (lf 3228009)))) (node (node (node (lf 319495) (lf 94566926499884) (lf 999902483717783608) (lf 319495)) (node (lf 15637881001) (lf 837756400163045406) (lf 15637881001) (lf 15637881001)) (node (lf 927853687049044106) (lf 1026938369496318038) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 990879888347234316) (lf 679987) (lf 679987))) (node (node (lf 96217938911371) (lf 112159112495180) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082866318) (lf 918828890037256236) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728659) (lf 138003608600588) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 990900779202691086) (lf 3178761) (lf 3178761))) (node (node (lf 1253525) (lf 837756396002066460) (lf 1253525) (lf 1253525)) (node (lf 11511308765289616048152) (lf 95665565466670) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 1022435873407041568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 990879889286758426) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164750401552) (lf 113257751363612) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55530505150531) (lf 102262903619642) (lf 55530505150531) (lf 55530505150531)) (node (lf 614443) (lf 16846143550) (lf 614443) (lf 614443)) (node (lf 3449251) (lf 999917875270189088) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253509) (lf 1026916381478387758) (lf 1044957171957956668) (lf 1253509)) (node (lf 6862972516324592599178) (lf 963857188119035934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 8322285658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 999900281741705228) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 113258624172110) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 94566053838892) (lf 11879686289) (lf 11879686289)) (node (lf 990910679371776148) (lf 124809469083662) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326223) (lf 999883789603913748) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 963864884028997660) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 7600977391653600460852) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280644) (lf 124809469263908) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244369) (lf 999902481704517658) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 125351037239324) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 927853679867445324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023323630321834) (lf 124809335406672) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3506559) (lf 7674692301558441803812) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10403029131) (lf 98962086723591) (lf 999913479773749318) (lf 10403029131)) (node (lf 95119232770189) (lf 8486529181489698734110) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 8322482272) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800679) (lf 666610814337318926) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 8456454149) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 810743598491795502) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 138003474448404) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309861) (lf 7969732111551181389844) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 95665565057052) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 98964368736308) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 1022424879364341808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473755) (lf 738678303980027936) (lf 3473755) (lf 3473755))) (node (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1035940072803582028) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 5903597691702104670220) (lf 7449927759) (lf 7449927759)) (node (lf 8926494748) (lf 8560118003799113007142) (lf 8926494748) (lf 8926494748)))))))
set_option maxRecDepth 524288 in
private def p31754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e296852b0b5e18cc34e5155a2aa10a48ad815302d22df434b852d0ef21af43e38b950d2e177434d8885227a0d7417d914108762e5c5b1914d16d144f61b383812279456e2ee9132a2ab45548acc25d02d644ca8aad155226645544428169226a2e5c5be899502a61a5c34d8b9522b2455c55485f30bbe182c3048b69171e10bc8a3867f214a14b28acc69b0bf6180c30285df16d22bfc3d280c50c46123a8aacb7d04a2095c5548aff22aa054c4ca8b970c0a2e548abc6970bd60dec351911d0f8e18e435e87790a5545568aa812d16e545565be8b970d024554851c69b2145455612b8aff0c0a094455491538d2e0d9c5ca911d8bd6447225ec4bd097e00a289ecaa90bd61a8a89dc7bf0fb510ee21e843b005144e634a867f0bfa1aa22bfc54f0afd44be2aa860f07e61a142c45125886a44ba3d1c5550ab208523c0d09f0d4d09a62e087c70fae1e8a0e8cb7d03a209a2352c6bb0f0109a689d842f0c061a5413486a522722e2c35e8b950cd6178c136c7c70d3907465be86030bba44940e8826d0d4e1f543ec86bd0d6e1f1c3bd8b95085e1a5434d91470a5a1a840a9836706c544968928b630d2a10bc2ee913d0a5a17748a8c2f502a6453e34d8364a29b17a48a5513d8d2a1a6c3bc86bd0f8e0bd41ae836707022aa45ca85ed0d4544962ee8885087210dc8a0912522772aa45ca85eb2295449617e842f0c061a5434d9139227a1af43ec87c70d6e1dec892913aa2971a548a3869d22931f1c35e87790faa43228a3c42f0c061a5431786330d4e436c29451458f961dea8a1c2512175450621c84370051436e86d877aa27f00940b75139a272054c86a513ba2760d8a892c367224944f634d88850d4e09b41c0802905fa0d7289dc1530a591c3e38787daa2731a543bc87d50a6244de31c86a6a26b155c2ac8028a2671a6c17a8364a2631a0435347578f5a1d5a897c5f921f144a60ab8994a2431f6435b877b0faa1af43e3869d0c6614a288fc6950d51447635190fb8f8e0aa635e82a88f4b03143cdc257057d1a962a985f721f10aa63ea86a684d3170c2e685cf0ba617ec1348233045a2e54349911f21f61e6c5ac912115521e9457f824504160bd45c7835d0a9e2df41b386a50f8e1af43d185c1085e0aa23d2c20904d11e6e3d28b9704d20e2c3cd50fb84d22e5c3d28b950ba6170c2f58aa921f618341c08aff07162d623d2c5c30b9a09a4119822d172a1e942f1911ca24f44643ea5121870243ea3d2c5c30b9a09a4119822d172a447c5cb87a50d2608bc2fd85d30d521f5435e87c70d3e0d9c1498aa906f6265288fc6630cd615b45c5511da23e2e2a3d2c67f04162e3a3cdc20915fd1c3e3df879a84d309a43068afe8d730f6c2bf4269972e09a4154c60b16d109b633f912084d32df42178697223a07440e485fb03fe18245c7854f0cfe449c554824504d209b45ac86970bf6174c2e78365172a054c2f5852d0b821dfc3d687a684db0d9c894899484d309142fd912d16b20e2c35787d90fba1adc35c87a50e1e1704154826d04d23f72896c5d30b9e0d72893c609171e17ec2e985c3224e44ae16e8292a24f19fc2179126a2531a5c125838b02ba433686686aea24f0d9c35387d50fb21af435b87c70ef644965ca91238d2e14a431986a0a24308445c7511f8ce215b2353c6950d4d447630686090429446e3bc91198fae1f1a88bc7ad0e1d0ab634a824b07160ab4357870f0f5a1f7288ac0cf019a0074032812ea2270cf402d91118e4a1b163d586c4a21f0be40858660a21b0ec41fb4325807208b40e481f886370c6c3258324814b00d414380a4837704cc07f81130376442e37191098f8a1bc2083c0db036d041608381050cc10136028804d00ee02520b2c005000e0592883c2ef06b9441601b82ed05f2048284cc68721313a5609c813d1d2913ce27984f90cc13eee209840f1f75052601b814900e1440e2aa85830bbd44060e481f703ea19cc18f50ff839207da87ec675063d43ee117822d052543e634d82510bbd43de0a8842721e543d611482251ef143ce1188070a1e3040c09050ef844e0ce2282c1030292048227fc50509fe1982876c41b00e143ae87480a70bf20a4a874c03501491be63e286f88e9b1f0c3a650e78d261cac39886bd0d761f1c3c0852b0a5a18cc2d786a4a1cb0d5431f852ea1c7109403850e1a15e16fc22550df8fae1caa86ec7d70f0d436e35b87d8a1b312542158448a1af12542a250d58d3609441c08360a1a7031415f472d8d2a1cb439886b70d761f643c086a70b6e14b2868c333075542be2f690aea19f1a541c5860504961ab4866d0b506a542a62a6866f0bce42a22b5c5530ad5432e3448660a1931a54301842f0d4e18e429450c782be0d5a862d09b0f0d430e0f78070a18307cc85fc55307aa15ca85ec66d0bd60ddc34f50bb8d3642e617a835ca16f1a5435586ad0c5e16ac34f50b18d2a055485886bd0f8e1a8431786350d560d4485ac7d921671f2c39650b18d2a1cac3ea83510c761aaa857c09304ed42b6173834ea1570bd412b835ca153077c2b150a7892a1502852c6950ef21dec35e86b70f8e1f6434e85ab0d4d1d6e36b87c30eb5428e17a835ea1431a5430282450d52427e2e087d90f961e9284ec69702be0d4a84dc7d70fa942662aa86110426162284bc3b707f9425621583db08dd) (ReplayFast.packedGroup 6 0x1e1438c47078f0a1c1a37fc7850dfd1ace3e286b28e6f1f143a146b18f861ac2380c7c30e6d1b263e187008c831ed432046c78f5e19022e0c7a90b81016e364805a8d831b1c02d46bf8d82016a35ac6bf00b5005635a80148d671acc00a47e18716181434a815d04964332399c7330e7e1f8488f47cb871a057c1a8863f0d2a0d4c2df863b0b72447c3bdc7d90f961dec29748878d2a221a1a7c699069d0d5e34c835686a31a641a843558d320d5234ec6930d391a8e34986a28a5b1a5c29645298d2e14a2295c6970a5514be34b852e8ac315342b045638a9a158a8e6c557239947062aa91c0a34712948d150e5849a4392052c0f101491e9630987a4a3d3180c89851078d36441a87fc22d21fd141601b8504a1e300dc87841f7807207da054c0350151029e01a80a683ab15640ea43bb8aae0eea090c037024116262aa8588815700d4055456d8aa615b22b8c5530ae1161e2aa85868b0b15542c241f5807207d20fec03903f907e601c81f883f700e40fd43d780760f5a1aec69b06b90d7e34d835e86c31a6c1b043638d360d8a85ec693217915be2a9856e8ae7154c2b951d98d2647628eac69323a947262f991c88d631ac400a51e7818e021c8f2c0890bbd478e2eb825d04b61984261c4c1098600a28f0c5d723c11dbe09b80330edd47862ea808f2269477e2fe857aa3bb03b423c91db811203228ecc6970d322efa8ebc5e703be09ca8eac6970d2a31c2643c54d0a9e321a8e9c42b092a11ca628c67f0d0231428e8c4bb09c5473e7348f23030a3eaa21ec43d0182023a8e6c419083e0eea8e5c179030a38b28d1c60b086a123a8b4cf2f030a39da742cf851de60c1c7cf4e7b9d0a37fc0bf8e7a8e571a4c3954871806a00e41b39119234621c41bb882aa2330b7414d46a98d261aa2856c66b0bc61a7e349869e9eff0b7412882948e171eb43854f3382fe341a772cf331dca05fc71946a18d261a8279bc24b2159391e01b80350072391a354c69f22321aa23acc7ad0eb138de7128e3702fe3cda712c179030a3892395d1690e55391e77d8f7f030a391a8e4c03500720b4c1268294a38f077c6a951c5843235da8d8d1b100b5026e02d91b10135470e16e8294a38318242c347958f5a1e528dfc5fd0af11b0e3db86c300b5465e8cb805aa33f016c8cf81e0a37b1e4c3df87cca37746ec2838ce0a377063c2838d26a367141c6a447b18f961ec4320476fa36604543b786e38f8a1b8a8dcc5371bb146de55691b586da2ae28d9c40b0a3d46c68d286c0a35f1bcc0df51ad8e321e1436e51ab859a0cf4884c7230e291b3688486cc8f671efc3d986408ee31edc3b851a98dde1b5e3e186d6a34f1dc43db86f28d5f19fc2fe848d07b21abc3878578a34b1f1436651a386e20db441451a181ee01c28cfc6f90d81467628f86c580b61b143b95197a32e1b0a8cdc40f027614fc28f84a323331dc48cbc7b70ebd0b7e16f8070a32b1b6c37dc7b70df5464e48e8070a32303b4038417382a201c20b8c173003a05c28c7c2e305c201c2872c2d321bb183415f453186a61f5429850d38662192608484e7828604ba26fc4df0c92139a84ec3b9076213725c5c2fd05f645023eac7330e7e1e0a3bcd0dd0ef11d9e3df87668f4f1a640ae90e48f3b1cfc399478d8f5a1e720e8c5e10b96170c5cb869503a22d645be85f10c4217cc2f78b6315522e545c5842d06e209248a6854d0f1a2da43e787c70f5a1f5c3d3872b0b82181457f87d521a628c23eac38d21391aa63ea872b0d2a1aa431d834ea30b437c3e3518186e626528bdc4b50a551e3634c85e10d3a1a8c3358371171617dc55446b9896a14a235bc69902be14b21b2c54f0d7107468c28b6903a245ec3bd86b70fb20d9457f82570f1a461c8c08b8f0c220b0c15d918d81d6462e0d39189810a03228c2d17b0ef61adc3ec836515fe095c3099187171e0b5c8c251878cfe17f4353518584260aea8c1c0eb019145ee8bd918186ca2bfc8bfc257226545f61ed8578a2f7054c5ca8b7d226f220c89b515b8c960bec26e83c90051454e2f6809321b144b61ea8466a2530bd489646ad886a117a1b2cb7d06ca28c48a986050d2a1ab43ec86b7172a44a48ad51798dde1bb63e186eca2ef1bd48bac6c500b5455e37987238f6e1c8a8a9c38f14620d96302836504a22aa40968b730d022df43c69153034a428a1b2c2f50c0a1a6c85d83650702054c5ca89951552455c5be47758eea1c9e3c28726a2e712d427651718b0216a28b7c6bd0d4d45b63d385c0a247183415d47c98d6e1f2235ec6970faa1f6435e86b70f8e1dec89185af0d4545ae0a990a2a2431a5c21685e9224145a635e87c70d3d459e34d825706c1459612b85dea2c70314247516187aa117a136c697110609b489b513ba2761d9a8afc64b0cbe1382136c7790d4e1af4317826ca2bb1f5c3bc51378d2e14b429585b7226d456e34b877b0f92456a8aac6950d5944f6034806d038944463c48544a1730fcc84c48878c061ab2441c6930faa1f6435e86b70f8e1dec8ad478d970a2e548aa8a31132a06bc85c869322aa28c45c28887110645741d0839f073644f47cf8f950fa2444435dc6bb0f1945768558aff071e2e5a855c69b215542e68aa8a31170a26540d7869b1f5a0e84829837b1552094485c5111844e15142a180e5081e04f402d9111067d)) (q (ReplayFast.packedGroup 6 0x44427142c98d821c6416446d58e7a1b52994c06b0a494c9e0328524a64b106c1fd53238b86174423252a18bf24a82990c14f0a494c7e20386c288b31a1c30882130b0d0d1e1a383aa889f113c22c85dea63b4c64059531b88fa032a98cc6e50db51bfe1768660839b07340fc46d388fa0fea02bc05700a601640f086ff0dd21b4c984c113001a02527d3c05700a6003c00893189f4b3e9c9848fa4a6230cac19386609f4f3e9c9888fa8a633025496581149f5f03fc0bf81149f4f103c7d384131f5d4c5e03f80a6a62b022c0b753138dfe1ba2988c4cb1f554c3e03a80b3012e469436c530d85f200a2985c07501694c262048fa7081a3ebe3128faea60f01f407380c8a60b447c981d0b5069d4c0611a81f8a5af10ec96b52ff846e07da97ec605166d13ae33e851309d54bee33a84bd09c54be631d834ea5ef035c06a8f8ea5eb01ec05952f381c603647475023881e102481152f18d0e1622977c40f1bcd4bb66e98d6f0aee37c2975cf93205740bc29f902aa12b105484a52e98f0a1f6a973c1c703c14b9614281f6a5c734141848d60a5c3008487452df87b213c296ec37b219717ac35142e98d360bd486541d985d2076418752db81d2033296cc60f0422162296bc60f0bbd4b5603f816ea5a702140b752d181ce02aa967c605223d4b3633286a0a5971b4437352c984ae453a225c42d08954b1e33c86aaa58b1a0435552c38bd21a8a960c109025d4afe31c85b70a514af63ef87d122aa1aac2d5862f0d394aee33c9296a57319d433052b18f061a943ce87df25614ade307868507e61612959c67925654ad60ef866f0ac11ede85987b6a5670e3c35552b1871a455435585b90c760d5a954c38f25514abe1a092ad85da43f2955c36d0f554aa63029154a4a30e0492852a781ea0712952c24d052d4a8e12682bea54309342ef529f82be0d5294ec2ef23c6441a94dd0db0a594a6621d85dea40719cc90152978d3a449c355527386e6057493952958e321d8291dc60f24754a4e339856aa52316ec294528f80fa00a2946c5eb0d39486e336921aa40317a4900528b8cda4a268529136a50f07cc2b6528585de0d7a941c8830d5542c630390b0a50309741b0527f82be0d5c2df86b6a18319c4860527d84ae48e293dc37924f319b435046c78d8e1f1a8bbd177036d49de33291f8a4eb177414b5273a1ce0d42938c0ef08c549be033806b038949b603483d6a4d7138426f867107ad49a625d850ca4cf12ec2705265a23614b2931c3c909b9498688482cea4bf0fbc014525d85de0c7a146c28d0bbd496e37186bea4b307cc2fb8572a4af16bc34e525585ce0d52929c6130bbd1ef61c687bca4a309441ae524f85de1982926c4110456465e8cb849ea4971a943ef86aaa49319e433290faa48f178c335869ca48b021c067524384a248e2920c25b04ba12f291fc08121d148f60f48292a4770fcc245523986fe441a87dd0a50a5216bc2db90fb0d3948de3c48787246b1f2484d92338d3a16ac3535231a13614a42db86a6a45f1e542af522d8d4a14aa915c50f0d1948a6893869ea44f07340fa522587620fd2911d1f9092a46ee8dd87d0a44312ec26e521f8fa21a7290ed1450a51486e1bc869ea4330f0439e805aa42f479c246478f8f1e1ee290ac15306bd0f462fa83d10ad5484e199831c8c831a943205211810a031a907c7c90f754836333858d0d1d482e12b835ca41348042965207810a033a082c1050241481636087190599480e0f9831ca403446c34f4779835e055c3bc51ff8ce215aa8b0c5f522c147f60429182a3f70b9c1ab47798a561de42a151f98bd21a728fbc5f50ce20f542b551f5a2361a823dac4950f6947ce33291f18bd246cc8f7d11b0d3947b68c28352a3d703b406651df81ee07128dfc4f70a4946ee35d8540a36712d48cdc42d0a5145f62c583d90af145ee11a81fca2db10bc294515b85b201c288ec42d0a5944663608719059d4406289868ca1d7092c1ab50cd8ece13aa863c0eb019942c61228792a12b0ec41fc46af8d2a1aba7bfc2fd22b5026e016809a8a631a642984f37a37646ca712c69322391e9e21687a6837705e40dd47d7807244023e2c03521d51f0e071919a8f7f1a0c8be42ad8c0a0ab23dec37321611ede34c90c68f6b17fc84a47af8a9e477a3d6c1871c491eae34c8f368f53153c8df47a18be644623cfc5f31efd1e5e34a917a8d731a5c35c457d8a9e15f21a9c69906a5157e2a6855e822700bc08945798a9e15e20f1c03103c5079601881e483c300c40f043c380660f0a1e0c03307810f1601983c4813300b404c4095805a025204bc02d012d045e0178116816300f405840b5807a02d2059c03d016502de01e80b6840700fc1014205807e0812100c03f040104660178118878f00cc1e341e78062079a103c03f040d0456017811487bf01041ef43e180820f821eec04107b90f8e02083e28d571a54355457b8a9e15ea363c7d70d8d1e3e3eb87968e8f1eac3a346fd8f561bf2368c7ab0da11c5e3d587168ea71eac3a940158f6e00523a8c7b70f3d1d163db87448e0b1edc38246e58f6e1b9239fc7b70ea11c7639f871c8e1b1cfc386476b8f1e1daa3c9c7ad22d91e163df87bc8e371efc38d474b8f7e1e4a39ec73d0e951dde39e87a08ec71cf43bb47558e7a1d8a3a1c73d0ea91cd63c287348e33) (ReplayFast.packedGroup 6 0x1e663d887990afd51ee02083af243151e611f85a88b0f183c2c3532f82664cba087c10f02e9141618a85048103020404185dea8df13eca375477805e06fc37886f30dc61b0c00381148eeb147c3ba833ea75708b49d5547588da02caa1ac02f286951ce0178137081e50d2a38c3af0aee0f7aa37c145258151b607390e8a8d700d40778070890311e424085dea8d3120c24485de855f0abc15985dea8cf0694960546581fe0c1c089409984ce0262a31c21d0671469e0dc91a70a3551860a284fb025d517e360945d8e4e0ce2a2dc03f080e15dc36094598e0e0812280c501021604baa2bc223067151561fd83fd00d200840655453842a007c06347538ea645d400183dca8a303b4211847d09fa032c22c83faa75b03849d6544f810e0abc065544d8372442c08a50e381f2438aa25c2b1042a007c06554498066102c8ba4e0780f602c23d6c7ad1c0e05f4708544792a624fc1c5893aa86350c40c4817d193951162eb85530ab250f4053806701e207e41495443810a44d2a20cd1f0a7e3472a1ec5d72879508ea118d511b220c24676543f81aa335aa1ec29928520a5aa1dc65b0c8e50e61de84e2a8330c1409a8112a38b50646e784091bcd35366a691c51ac14b9e18492e6a86f04ec0998cfaa86b45d43738114a867039c03e80c6a863344c0bd8ca8a84f175c32e85530ab2191c14b82932782509aa10d1750d165082a17cd9102fa3442a16c0db285701dc04a4da79b4e05f468d54298aa615649805427863e07e2a12c65d0c9e0cc2a11d42319de0c0c6745423860a0c1c6a954218e4a0ceaa0fd119008234eaa0ecda90a7e36aaa0dc457014d3536112821f1a995066208840d1b89467e0e3919ea82f505c0c3817d19c9505e67781791a25503ea0786bea82b036c0718cb2a8274fbc4f154118d861afc36793098dc64c22a07c6e302315016a028ca9030a33baa02c1872809503618b93f0a817379c29f8df0a81300fc01e8ccaa80f01f406554058312326aa01d4031b1e086c6bb54038452087c6b153db88324f6aa00cd4727ff378c29f8deca7fb33ec29f8cf8a7f734e40bc8d18a7f334f40bc8d1c8edf05e407f876ea7ef04cc67d93b3827e4eca9fac6d701614fce2a9855903f201ac9d953f18aa615649e353ef8aa615544f0858d13bd4fb665a868b194d4fae6ce868b1bd14fa600e80a6a7cf157469c53e581c244629f1c0a7003a04829f0cddf0a7e37a29efc5530ab208e40fc53dd896a14aa9edc5550aae13dc1fc42c985420b223f5c7eb00e14f66229841d07ad4f5e1198330a78300dc9e053d59ac234141838da2a7a7082412043c780b61cf41e353d19972061467e53cf9aa215746ca53cd9a8232e40c2817b19fa49c469053ad8d864eb29e5c32505754f2607984b0a78f08dc0fc53c59a6234ac1838ce6a78708bc10a53c182064efe03f9134a77b10bc29652878ce64a1a8b8c41b22e11b16362851aa7770cf43ba851ca7731b0439390eea76f170c2e582bea76b17dc2b553b3820204829d8c37f214545c61199170a75f1d1c3b9450b8a06142c33053ad8de606f29d5c1c903e94ea607890e889d712d427553a785f6096c1ae539f8ae608e42b54f459e8a39140bf8ef8a70f17d41e58572a6a317e414c5271829643c28a1ce631fca099c80d497f81ee49c24bec62b075525ee9a885428c4703a4908461b8c46186c2ef4973896a14ba154c2a90f7125564c1869b273e25dc8a182ef26de25f433f918706fe26044bf936f12fa19d49b187d90f9249dc4b9921312f643049468954a427178c2c69212a6df155434292b8a28725bc4c093870c9619c44bd936f0fb21f2485e90ad06ce450a9b7c9810bc6260c4bf8679273e25dc9b191870d4e25f4301897524a24adc4aa858b217a077c9b787cea70f4e7c4bb84bb13064e9c8c39386a74f1f643e490bd26f625529d2c4e308b6138295cc4bb25714e7e9cf8982a7471a0425a90faa40348048d953a1a4521a9a9cfc68126c625e425a90fb13014e7625a93968f7f153c3df539b828204ba9ccd11b0a5d4e5e34e911b22d94e5633e851327271a749c8d20f0d194e3e2bc868d07b2143c2865387a70e25f29c6c3f30d0a14328d7c6c3235d4e2e3ec93898f921a729c3c55505d14e160a9852aa7070ef42af53818d424dfe3e3937da136461a85fc671217d4dee128838121754de633981f326ef0e1418e53758d9e02529b9c0dd058e02549b8d1a50e251e3e346878f0af14dbe3ca8560a6db0f6c8f487dd0eb211ba9b5d16d26d31a943e886a2a6cf446c295536584920d3a9b1c9810cca25fa9b0c58b23ed4d7e33c86a6a6bb0a4c14c82db014d43062fc90c0a4271f743ed87950f0a158434781d72425194e329831ca6b707cc2fb8292a6b312ec292522fa45e1f029abc29b052e07a41298028a6ab0dcc3515143a28625529a9c66d06da1a7a9a8d0c50d4d4d3e1ea84e4a50f17dc943529d8d364a729a6c2a704014d2e18381e0a69301f407390e9014e4c1c06392a1886a184c95053478e861b7a9a2c2552687083c9a0c61105754cfe00f80e9033a0834063533d828a13f409744698b861744231446188d21724230533b88ba11442ef533982264cde19c87270dd1080e2bb8202a66b0a7406353338b9617742325331830a0452997c0ff02f20452996c4270b5215cc2f785a8a657))) (q (q (ReplayFast.packedGroup 6 0x54c2adbc0a92a6a56d612e9132ab67031415c55b182be4ac42955541849a17cc1699540ab5f1ecc8a29290ab5b182c252862cab571a1c8e055a9894a562caad4b238c0a2c8aad3d24713bd545686d916c9647180c59147abaa2a1eaaad2c60d22c9549e3069526ab471674316555b8be21294aad55a1894a567e21a8462ab3b062c70f559b81d2479aaccc54f0bfe10bc3c955978d0e0cc2acac59d08b130062c68c00ab27162c316471d8e3a1f4aac8c6570cb65362ac7d1332b1b05ac0b49134a3c71a248f1558ba8da1232ac4c0810151561e03385a8ab0b39841338fe2ab07183c2c2558182be05544ee557fa36252e2abec4110d8555ee0bf8e3eaaf30bbc96455778c0e1e4aabac58b08b155ce2ee8294aae301bc10a556f82a645faab6c1c9042955ae2878690aad346a40dc556781fe044a5abcbcd250e2d5aab2c52f0b7e0d4aab1c07f02e9558610983309eb305e47ac45bb8a5e16ec3d9555f82ba29ca107c255041e0752aaec15502be276aaadc43508c95566a3681aaaaaf024c2f68274aaab3c7c73081851f41554e2f68792aaa3062c7d0554f84a20bbc1c183629cbb3d647ce817b1cb95536216852eaa974d7403f8298aa9303c4055513f804244faaa3cf931e1605e47a943f187e200a2aa2c0f32991485e2e985d70bba485aaa1c145025d4d061099340aa830a5ca4192a2aa7f0aec8c182c2aa7b0084064553b85f654848a755398ae64e7c0fa55378f1a15fa8b1c61322c5170621685c10f261e743bf87a6a43b44c425a921d0fb154d603f80a88ca7190c329523d849e48f2273c2132a4a0cc401284e6aa67084c34384590662162c199868eaa630404097552f8bc619ac2b05265885a4994923552d82ae44daa95c60d049a0b4c2f982bb064a0a4aa94d51d2a271f1c2dc9512aa4f09342f985de8a63057c8aa86ab0b7216dc31c8530aa4b426422c952388360fd29a8d0bd224e4aa2980c5f926a24c0414b5521803e008c0b75209885a4822a8fc09306ea3912386c70d0fa55476914911eaa2f4d4c8c292aaa6cb0b9c1b493648f33153c3cc5477826651da3bac13d0ee94eee09e93baa5af155496b46af8a9e1aba7bfc65f1efd4ebe20593aea8bb088ca2e544d82665132a3dc40128f5516e10f945aa84f1714a13475380821d4a99cc1352671478e34d91e28ce719cca8b5293827a4a4aa7ec41329f952b610f94aca9670364a5954c78cf2531aa22c5c528894db6301936ca65b08fc99641bb805e06ea3ebc22d0fad53de20994f6a9df04d4a7754e5883a53929bbc34126ed519609a9464a96b0364a5a409981ba0262a3ac0d928e951c62069470aa37066c0e252e784324b9a9fbc13b27ed4efe01a93bea89703aca25533182664cc2987c0d3261d080e10f8202a697088c9a5520d8cf6483226dc23909b5540620d95008acf08e42b35519829e51fa97dc11d25f550f62e2943ca85b05eca1647bf8bfe1efa96cc68725b14c2e069930aa5cb08d497252f781b24bda979c0e525e51ebe33f87ae8f5319fc3d453f581ae0b349fa871092e325544b8550381ce540aa36c07d28d9513e075944ea80f039ca0352598ce64962912c4152449443620a910ca1ff00e487f42f38c26031416142f185e60bc2a8bc1f324b2116c9a852a585a64a92a8ac79d0fa61a82a89d0df069d0f462d283d0aa230574296550f8faa0d52a86d0db223d542e2d585b126094de6176834126f15426283909882e708ec0b95507846a07d2a82c0f3015515c63388570a947105c23d83fa89b71084a5144c98992136c330550380fa4c1c30980c6a5271a2c19e51e583ea4a4c0fb46d581d6032ca2791e487871b541e155018b020fda8c5c0ed08fe462aa7fc6130919159e2b381f8a9fb08aca7dc13d0d8553e62f9862ca9ef04f4345851ea9eb002c1e054f381e25322a78c0eb24213e9e2e985dd0921015e7d38056a9df0c1c08c54ed8d9a06faa75c0f308ae4c5aa74c18f1c0d539e2e185d30525539601d94e381e601c2a70c7170de9537e07680caa1c708f487154dd811a022c2ef42f185e200a2a6dc47f01da12c2a6cc60b086a17c42ef51a1828246829d7d3af0781493e34d924ea9af17c421a91a3055e535607591e6888f10ac223537785da4dda993c41707ed0b06034932685730b042e982b8a98b531422f54d3a6f6258aa68c3711345533e3e787950ac553360749188a9970ea431654c980fe43a2a63c665274153162fc90e908c1530e3048584a983182431654bf8a0e04baa5ec5ef0ad952ee13081faa97301d4a5c50bf8bea42faa56c2a7295952e60698096a96f106403854b580f651d2a59c19528e952c60cf81c4a95f105c23e83f4a83703cca0d54ad8aee081aa55c419029e46fa14dc30728ad0a4614885cb053552a60209434a94f051427e8524a94b0bfc19c52fb803a006401192faa947159c2d453afa75e146aa50c41b07f1527e2138524a93b19c40fc549b83ea4ed40fc549988b6029aa4bc0ef014d442e089910b036d525622a84b0a927037c2228096a92301dc04b548f88060f72a46c1972581522e03a80d301655226887812ea2af06dc8ab833ca90f10641fa54858de206faa41c07d01ce029aa40c23921d951fe21185248f8b01fc3e2531f80824c7aa3ec01900e151be00b8070a6130694a3747b1a34a4c221d9c3b307ad) (ReplayFast.packedGroup 6 0x2cfcaca8c730cd6310a981cc81121a2f1c354824b04922cfc56f96850f8e426c89c95bf18f11aa635496870c6a4c0ab43d11f0c5e1aa2b42c9e3121a4d545e3568386e217ac12487310fa2057434f863506a95a062f2866b0d3d588631a869eab971f7c398890d178e320463f95cb167e0e2c967863b24765882ae5d68115be32043ef890d178e56fc63c867f22720e3453c960b2b963082b40cc7f0fa224345e385eb06e21a8ab3fc23903ed59f617d825b229d3e6604080a49cb7396c0bd8f98acf70bd433a834106fe0c72b06c437177548a61e684e4988748a444391550d56461c61086050d0231e459f90b9188557f610982f2978b426c8ae84b52c1a44c21b2c5ff06c92436afe8b8505de317493e8b3f178a054c91c8675121a478c64095eb188559e633f93a0abfb57f453c8c8113c631fc9bd8adf18ba42f43e3915d2a5957f662e8c7f190219b409693a31885544e2f4921aa497492c29647338c7e18e41c5873321d5542ea8595fd2a261a7ab3bc675007200dc19056298dca005402381128e2b10d4b1446fb84420b1c38a86fb0d8600240f056758b1a1efa94fc15f253e59ce31f852aace3491c0eb87cf0f2a54ba880c67d220159be20d83f6aac31534ab052a58be64a92b36c5c3091559ae0e5825eacd305541aa538f8cf64e3ab33c37f02e153360cc94cc9d933efc96d8ec8accb116446956638b1a1ea2b30c38b14451e3e2c6878eacbf0ce42cc82232a5d5976b2d854501c2036c13a565b81ca037c13a56598cc6192ca995231a2ba48c2ab0c5e721610fb61f6848a960f180c3028b06aa1b41c40c98ecaa5f3181435352d982ba44da95ec68113994a0e8939154a4bf0e2c8aa523b86e6278a90fc3f324764b64095843aa3df455435585b925f11da6125957689e31da4278510b8266442a5eac60f0422123c24580c124bd2f4e12b934097a3192c3219560978b0dfc1af4bbb8be256925d8c60d05ae18b25abc41128bd1e5ea8687969147228c5dd4a3d866e2d5a452c2dd2b8d228e4518a3d17aa2f4433c8bd30cca42944524b57a40a089c114868e956b17a431c862f23de466a4d3d121257a1aac35286392335220e441913725064554352862f0b56487a0bbc109010a05da452d52d134d228e5e2812d1762228c2898bd091472f4c5e28bd5025a2ec4340818d114a228cb2c85410a86038cb2d87b90f8e491c5e88665251a1a3434886a1156a162c208822b02722d5c1bc9176acb72f540968bb10d02457484d86a70b6e1ae45dd5659a46e19945e85657885e5956301921c8adb19c42b6497b8cf225ea991d323099611a2b29c6330d39594600f802302e9593e245848d018a14ea8cfc219233d593603a80b0ac970a1ca795649883e00ec0758172a45f48342c6922eac8f051c8785645886a129422f56438c320202b20c513244558fe2f892c90cba2e2cad2430ba17a0ddc0ef830b0f99494e12b9252ac7b12d48b6563baa5e46f4923563982ba4472b1bc15d277958d621687928a630e3429855c58bce5712ad2c69b2b4955460c29550aa77096ca9d529384564a4aa59c07b2965568e2f795a2aa6f0e14a9b56338d0258122bfc67f0afd56862f895a0ab1f175cac752b58bce4ad2909c66b242558c61689610ac5f10b4224562d8b3a47da8b4d1691f8112c621184b0ac5751b484a95a08b7b1df43c187b30f3a16f41aa5629894a122a339c3850ce5589e8a286b88adf16742b756259852488c5fe56238f121502b10c24b069d587e8de869cac3b0b4ca7c561b8b1654bab0cc3b107ad4ed633893b4ac2f182c24655538c06554a9b8d371058d568e30495a2a70718b422f858b2705584e2498540a9c353840db522b8ce247dc1ea858b2456137294cc60b25314e3633a84dd09c20f3cb0953878be212b41e7862d084e137a901c535271919ce33981f324b2094c9c383a5240558561de850f09b95456a8a9604ac27047c0385611849a0a4a3e5c4950f95582e06282d10c264a8a3e5d60b21b114c63e590b50a61583e126860d05a60aeab06c5b70a5d582e0bd8544ac130574aa645bb82ba16eab03c60b0be212941cf862cac0b180c88f560386d62c021f5c5a10d0a18241f58584a4070bc49015601817e0afaaffc5db057d57f6a85951ca4b307cc92c845b052157ee0ae8a68abf3449c92355f78e560d3a2b3c24f0acd0c2e38d830a8b130fc42c455f5834e4b4aaf9c3ed077557c659186a6aa6f0b449ad52918f9a1f1c3d9915d25211da6a9b876886af1ccc1ab55ef81ae44629adc24d26b557b634c82492aa710acaa955eb8c0a436e3cb90db226157a6a6e8174ab5f1a5c35387db2b5e1f62ac1c6872b05579e03f9496abcb0b9c1875305871618141259304abc71ecc3be8528a2c7031430991632bc3177415f55df831e45daaeec0ad0585576e1768341066155de2179576abb30b5c15c50cda19a1f6aaebc5d3052d57562f595d38c0a531a2b5c5ef0ad557461068330ab9f17aca6355cd85ba0eaaae5c6030d4d57262c687aeab8f17cc14b55bb85ba17cc872824d2b7557162c692b48aff17f42bf552985ce542ca949352ab870e2c96751eda3da1a82ae0c24b06a94ee611393b88f570db43d546c785ce1b1c9a955bf849a0b449a0544b845e512aadec0e901914c3617b930cab774c1c14b55b9807200dc1915531827e)) (q (ReplayFast.packedGroup 6 0x37c467185192bdd1526327865d0aa615222ccc553185a323a2cac5d70b261974323831f0072196c2a985c50aaa156426d967f04720a5c4f18101084e44d426e80a10a65164e327865d0aa60e142a4d0ff066110ae211865d0c8e0c7c0a5830d8072175c2e2829703de538a16fc45507ad08d62a98559007208d416f81f6836315542ab84fd07f104c6b63858b0b9a154c2e2842b191a1994600862d0a9204c4287842318ee06c40a29192836312bc25596248263162c2e285cd180218b4b6385530856323433285551912193c32d8131082e12a42568c7718522ff48fc87cf0eb21ed4626812d0a7a1432098c5490b1617142e68c010c5a154c2158c8d061a5b1c63b81310d16144c626812d024a464c255853d1b3d04c62c585c50b9a154c3168d85026206c48c941318aa6155464485950b26247c48d864f0cba04c40a08d3f01c2481414e890c8363366c24985550aa632242ca8593123e246c06880f701e612bc69f8cb517fa04e49f281b1012645da2a4cc0108560c342a496c68363154c63b86650aaa32242ca8593123e246c0d893e523764a322a4c5530b1617142e68c7700de18b42498c8d0cca2f3c2878599150a15243c487c90d4230b6b5c89ee8a9315240d789ee979f154c2c585c50b9a01bc3168557179e0f5c22993ea979f154c2c585c50b9a18b4332865b0bae191c2718c7d15d630b494684a50f8e30a44f793b318ce457491c9637179d31f6035864f0cba191c1988101045a4ddc0904c2d8aa62ff457589ef2a0a024c9f64c01861a24a2215c30d125210aa496c23505ba07da494c64f0cba249e17082d7121b1e8c198442b8aaa0c34b63858b0b9a154c2e2862d092610ac2878423248e1f4435d8599125216344868a8f124e1522494c5530aaa31f42a48a8b124f06bcb4a4599825a048c292459192521634497442b8b1617142e6862d0aa6155c215841d07ae114c22a93eb0aaa324c49689310b22163c6ce8cb91bd2361c09e80dd222510ae2c585c50b9a18b42aa85570856110425284ad07ee166461892470f8e45742eb85530aaa5a54637842f0a5a58dc0a9913317b1166624985550b1a249c63e8599248e1f4435d85410a8a1a2c28c8d791b2a365c070947a8857162c2e285cd0c5a124c2f1865b0aa615542ac85570c8e300427191c71aca00dc9f9806f0952491c97d831903ee1f3c9ab8757012211242158c310b1a30b2600cc01180935962c585c50b9a18b433585e30cb6154c2aa85590c8e138c01b92470f9e1e548e381d70ac600cc2068101027e4fcc18c9695218607dca7290ff2a0a085c1bd8d651b2232a46bd8dab007e037409e868b2225430e89a85c50aae4d5c04e90c2a38f191c32d84e3238e4ddc9d951c78c8e196c92387cf0f2a138c33585e30cba154c2aa94e5279e0c748e39696a79f1554a7293cf0456162c2e285cd0c5a0e849f39505276604e417f83390e4a51242ae8d7f04ce32baa24c1390456356c6a785630d1603844989448861b5b1c1d2830d0b8a175c2a985550ab20d0c1a0839b03f25a5c14994e5238f0ddc8e354e595e21634576430d874a5b1c2aa85531912323433d86650b1617142e6862d0666196c2eb85590c8e0d0c1a08345073607e4b4b90bb05262f3c575836d05ce42f46a98d7b0f9a099c38d878519520c3434894e50222143c27156c78aa6323c2aa8c950b1a325a9f3d3e71a555b16b608af306d2354ab61ca9113f606bc64156adad5a0712b60cc8f03be2bcab5fc30726715af61928330ac3f587c2af56bb870a07dab5cc5d70aa60d9c1b990bb179d5ade287865b0c8e138ab5ac0e700e15ace11987a2acdf15542ab966ead63193c32e82b106610a0e2a9855905065abe11a81f6ad5b17342eb819d057d5aae6ae855d1b915aa632d86472d4f107c27056a5801a4cc29e1d3c306615a8e6ab8ddb0aba370ab50c1930322338c69494438212510ab4fc0e9057d5a766718dc10546363ab4dc305060e3f8ab49c5532d255a6621289e2ad2f2e5c5c6858d17255a564fc89ef0b1a27d294ec6752b724a723cdc60d0f355a4e25d867105d1464621191908aff461c387857ead233e0c7c982671c7d5a3e85e91bd2b895a363ff837511155a2e1bb837b0fd55a2625a9248ad0f19c41d95623ac465a168a287c9233618cc8fc536d88564db238ec60326bd0c3e1bc927b0e3a0c3aa40c039290157ce05380ab0be60202828c435079257ca791d0511cd2062c79151ab844e46aab34d15d226d57760ff95dcab971a5c9b5863d2aed4c0e1bf92af214642ec0819314a5030dc4124838b24ab1814354523b8d4a58e2640d15d0c7a45b263fc5eb06f61a7a63cd145277931ce1bc916e98bb19b48f84c43818e48449404c21831e3ae25fbd1390e1e1eba5e3c41707f12e16173866d2bed2cfe1b9872f0f9e5884b3443658d060d9256fc90d18fd29e61b5815d24a909a62a685e304d242b2395c72b06a9278e2aa85530b5124364f1890d178e320462185e917ee178c63985eb15be43045c2836d2b961a9463c8b3f18ba14c40ae93bd14f2582c6104c79921a2f1c1b682e71886178c63985e917ee3204982867f2c5a31e2621c90d178e48ec640890d178e310c1c58b3f260631e49bf86a2a60756fcaca868708b2084c56f8c730b16576c8568b850f9e1e5495a4c4399024c0c2fe8c790c0a) (ReplayFast.packedGroup 6 0x36daa24c0b3092a06e2a1cc3970ab2154c9728d55065235a410286f90dc6369418492e704c24ea403f8d1901fe0604089813328530e8c69c5335840a1be41948d6921c61b8c9a68d55074634e40999335006a01f489a80fd25de3694184818702254cd61948d69040a1be4871934d1aaa32bc99a93cf872e36929a6c23b040a46942a9855900724fc40fb92e5062609846578da5031650aca218d18a66b09c497350e39b8a154c2ac80e501b2037c6bf8cd3195e4bbc97293cf1b4a355413092e6846b0ffc11a420586520812381c5550aae0ffc11a87031b9e101c6e183f708f6372a381c23f2d3108d62a9855528f24712102cd69040a372a103c1a3242108166db87030aa615541028055026604dc69c8dc72956067ca308dc3003a081c6e7842728f1081ea56857719a6081c0749334840b36dc381802f0aa6156411a942921c6373c614941d040a071c6aa803927e208dc0fb8313248636949a68cd301ae034ca1c534d8aaa155ca218d190696228c2bb8dc3090e141c1fe4205a69a08141008cd30aee0a740d480cd090e370a871c2351b6e050c01f8703047e51246aa81c7269a0804669829d053e06a40638d7f002e01f4a378caf07fe438c35f5449847e154c2ac803900e25a641ff8dc50d7e037c0729439995e4b946bf54298436087c6bf86271b9d08d60a180692852086410d8d55046a35faa14c0d100d200fc2a985550d7e30a4a3c8dcea83b00fc10f86bea7e700fc1948d68a1c7037c8718dc4a7db0ea469c53e78b1a373a614c3ff1852101c9ecc1b11b854f5e32e864705060c7ca14493387fe24cc8e253cf80fa4ea2977c07d0149483e141842b1b4a09840c48094a41b0384a7082c6a38f17342eb82bf2d65333606a80e1199946ee11996989803197460051b7acee22428dac0370ab2155c0428103005144aeac0955f12a5444e37781b6a187430c1bc836b17b5430e4fd836d13593cce63e8dd09b2311ac8864d659aca104c2088ddc9acb4bbc6f84c93880e10146f84c898aa6155c9ec4c7d9bce15dc6b64c2d8bc619aca679246985310342098dc6980356349644bcfa7ce352a5c9cb9315e625b41b98ab897272e4c5ed837b13592e4e1b8836f13f52c0e078946f21d12bb621389328afb15f449bc18502f63392499c23d13c510ae2a985592d5d098e69782651a6504c61318131047e175c2a98555068216a4b4c93f1084e0e6c5c690bb08562c0c9f8839b1aa62e342a983a71a66507463b8b8903be2b8a215c26306822e649f885d70aa62e3485d842a8263098c098893715da0d041cd89331b692bb613181310bae2bb41a0839b1b6a42ec5814aed84c6175c2e2834105ba0e6c9f88292926f098c1cd82630262175c32e85531b6a24dc9f88d6115da4f041b18b8d16065b045cc4b03960646da5c6c5d70b8a44aa581c37706e22d72576c13104c64fc46b08db50bae1714660829904e22bcc55690bb236924de1a0826292674fc49718b98924f154c2aa823f124d24b69d283d6924f10842d4491fa39220fa48dd20f2419243664f8d2f04ce34aa3cdc1f706260a5a3a5c2330429165695a85938e961f3485e457d9e66339a1eec42713c50c36034806713c5098e13183a112520f7418685d70cba154c2e28647063a42ec1498b9908575b145ed43dd84c60c34098864f0bae19742a985c50aaa1564323833102820e8418e82932766508c556899906f636d411982150b5201a4b564263861a04c432785d70cba15542ac842b07ba0984494826305fe0e1c899833102124ecc9ea86250466164c10a806300d21e6cac7913501864622131c92907ba0c340988263126a16541318935061a19743238b990642040489a967b17b624a41ee864f0b9a175c2aa85590afa0cc41199601042915f64fd8a9102aa5b0c6958d2f1a0e099c9e08c9e84c70f742158367061a04c432e86470afa59dc13183208e53361c6ae82671971157e6bc890d1aa1098e2f582610c9e17342eb865d0aaa156419881010abe44d42ca86250466278c10a83ff084e0a7415f946d017e54c435184e90f9e1e54385872904c635e4486c267194d098e1318139027a34fa131c59904c60ce2394c5531ab63564695952f0a7e31da2ccc223044e353a131c7250e521c5c3b18599044e0b3413180e51ab116666978d851b0614fc28d426384ce098c166965b196516561308da31b1e35846a58dc1027243bc13396a10e3e3304380946d2d3a0e522bec3dd04c210ac098864f0b9a175c32e8891070e44cc1988109226a02142af82bf16061e8c119969c8abf15542ac859887bb10ac18681310c8e1654486836712361554576855315d6193c32e833103fe19ac2f190ad15e22b8c3e787cd0cf61e543c687850d1a1a3c2af857d0af6440428b813d2cbe0ebc2ff871f0e9a0f7248dc3670cb6154c2aa864726ee2e345c985e30cd64ecc8568b970f9e1f3433d87950f0a1a342af850f287124365cc937715e51ed616b879a8b330b8416b82148b2b1974327833105fe0c34098865b0c8e4ecc9ea823313c6108421384e28b27193c2e6865d0b8a18b42a4d3d713c510ae32e864f124e0eaa186c64f0cba154cb5e85530ab224b432e86470b260c7c01c81310b9a175c2e285951b4618b46c78db5044e04fc08091350b3259c449989371906325c2a48261052e0c34215807d07fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0e00884d70e0635040a390f103364c0c0b8470389ae37ca37cc19703890cee20c81b085930a8c9fa429b829651fa008cdcb002233d42ea85c51b92133c2998dc70592371419d86f90536154c2aa89df13c21c7c4f286670bc648ba14dcdc91b96004467a85d50b8a133c2998dc70592371419d801119ea37242678dc71b9614cc1648dc5081e17542e2846308821c0c14d85530aaa1c7c6ca947908364f046e18d1902ae2f1c66980d9296a1d6c2514bc7802233d401b807d0ec3040489a471f802233d46e484cf1b8e372c29982c91b8a103c2ea85c508c6110438185cd0aaa155c09e86271afe039411384a30ebe1d843b887190a360b3c27482610a6e5284ac547039b92004467a84cf1b9e1be46e5801119ea17342e28dc70d16365429982c9074a18b237ccadf1b96004467a85d50b8a372426785331b8e0b246e2833b8a7e0cec69c42c9806e129422b853d059204040d291e08b1f1c3c8c342c9835214f214dc01119ea372429984cf1b8e0b242c78d39053614fc6e28457195e05ec68c8dcb094a069429e429b8aa6155462c8c5b0536317a2c7c01119ea37242998dcb0baa171419dc14712fe52c2164c9db0aa627542aa89d70537491c3e3909b230e04c210cc4572a09081632d864709b907960eb8c2c83c315542ab8bc6829b2b2c0498be482230d049d940119b960794008814d27f604449848dc682230444b5b414d840a0534327865d03c249bc10c833083c336dc1648caf03c208146bf814d1b2a04d4327865d031a0cc4877829b033a1c7c68c8cd30dae035c1518e06859305340f28011040a05fc68c81851a72509414dc219032e49ba10cc5cd0bae1e8cb4f81412d5908160f28011040a32bc0c2818b1a720e746d24205875207940088d3927f6061cb258da483cb05346ca8111044e088c6bf93d71aa907860a68d950aa6156417f8307060a35546d2828b03f500461028dc5029a365409a8111005e19742aa86470536086439286e70b1e1c0c669803d0d7e1be41648d5506420c1ca3281131a3203f400881e103ca4efc65782671afe264c19d862727cd0b261028dc50b1e00bc14d814d1b2a04d43818cd3007a1afc8d282190dce04442e685530b8a15642ab803927ae0b2417f811301fa003407f80291a3201fc657809504c259fc31642c9829a04449eb8d7f007a365409a802f0aa6156419281fb1ad209841644703840a37142c782190dce0a6c0a68d95026a00bc2a985590e0635fc6148d550072510c68c80ff02260bfc182832527be07ec6d28d691b9e0984145941d195e469418f4c2984321b9c3818d7f040a37142c7829b029a365409a802f060e51940898d19000e0044a2186bf006a1be4657826703c11c0e0a68d9502224f5c6aa94651a32068cb5894f08b1f039407193ed1afd08661028dc50dfa086407280d921c635fc6698d69074708bc1ccc2b10f45086601782051b8a0a6c0a68d95026a45d401f8d69000e05346ca855304320c946aa83070fd90a6e1ff840f08064f646e3421985fe4ce2102c2051a3203fc0a68d9504320bfc14d93388433081468c80ff029a365409a821902261ba4393829b06710c7e03b80dd012908661028d19029a365414d8135022200bc2a98559060e0c146aa8da527ae4f7c0fd8325051635fc6e782611ad232bc06e803f28561b3c61486c2840b05346ca82051a72086418283a11b4908660a681110cba191c10c8caf063e355419083991b4a50f4138895687330534088865d0c8e0c7c1908219040a34e41ce8d55195e175c2e28d7f052a099c4ab431f840a34e410c8caf073205346ca829b026a00bc2a985550ab20c7c9ef81fb064a373c1308d690f6200fc35f89930b1e264218fc2051a72065c0a6865d0222191cb33831e873303741d48d7e8433044432d86470431081610280d50e050a6e11582271b9e18a46bf4205829a365409a8205241d0866a7584e4840b05346ca86f30dea1c5c1028d5505360bfc10c429b829a365408893d71afe089c09a802f0aa615542ac855727be07ec19281f91b9e09846b4806f263e0b1c6e182a107ee11f46694219829a365408882051aaa4f5c6bf82270de61c8c09a8338840b1bcc39181350535053610c814d040a35fc1d38d3902660e6497f86f3074618946e752ff81c2483e0db8db703261c0e6e5918b19a50e8e1028d7f04520e9c69c80e102664fcc01787030d85081610294290733053410c8185195e53ac6e44205829a081437185530ab20e64657803500fe4b94b258d551b4a0c241d18d390266044c07e9134873308148d2920f0732334c03a809504c210ac97f8d548733483c1cc8205269a35541d18d3902661ec497fc271279d483e06d942887330bfc9f88d5506124f3a0a6d3351a7208148d28d19029a32bc0bf8399074635fa1ccc0dd241e50aa0a6cd1928720e8c6bf814d25fe03fc10286e30302044c17f830927e235520a6c14d043203cc01a82050df204dc6e3842321e646846b482371aaa0e646d2826525cd50e669c93359a32081411ac6e3265d086610286f9005e08d41948d6921c608646bf83a71a7204cc6db821b007e0a7c90252ff87323692907c5530ab2098413392ff1aa90866a14933519a650e46578075040a1be41948d6921c600fc11a8dc5234a00bc099920f030a3554a5c82190d861bcc36d94490326) (ReplayFast.packedGroup 6 0x341a4ddc9bb29050e666a083990e0630b469bc4d727ad30b62e685c50c590e666a587031a7a154c2ac823727e250340fb82ff0626339c6168d3f026e36941cc8cef88b6520a1ccc02f1a66098420885d70b8a327c14b80df03161ec4a0e83991a5930b601d85d50aa617142ab841f099605441eb96b508c91c1618c93de8df3154c2ac82612cfe24322bec3812415080e23e910c833705040e240b58022066c05a857d0aaa0044235910d0baa154c2e28557040635fc37c814709ae1c141eb846501de52c2382c4211b8d1be62aa846b221a35fc32d86470df2175c32e85530aae1c1489e83d7274a14e41d08c2d06ba05c2616c0ad007604ac8f047058aaa11ac886819f1afd1be62aa846b221a1c146bf42038022080c32d8c890c8e1be4270497580ea4fd237cc41d01ee053c16f8c890df202b401d91e1264204a46b34705833e33ba101c01105be02b401d81470202080c8f0457d8aaa11ac88685530aae34ec2368d3d1a8e107464482df07ae327c22094b90d9e15f42688d3f0e0a327c069802d007a02b46168d4b0c52471c6978d2d0542086c1008d55038e34c4a068d2a8afb196c32384e1028a13ec29240b58336004405a857d1a7625d42aa9095221a02b42e685d51b8926ee22d8d4092eb34ec2aa910d08f6351a2bec0110aa6155c2be841d191203dc16f83d7088225d46588d7d261d25d62a98557083a0f5c2aa895d894a44322bec0ad002217342ea85551b9217542e680ad091a154c008857d084215542d480ad0b9a175c11e82331b0235ac15e82a112e915f605685cd0baa372c2468ddb0aa615540eec9bd12ba26ea05ac19b0022077469b857d1b8e02d42a98557083a0f5c220930f031a36da05ac2df01ee33041d48ca5016a1c1e0a086f8840703dc37c40b5883a0b7c01d8c9d00f608a406b840701ee00f405691a10282478407e8101193650d409a8ca721e608dc6518ca10542071c05a82030e0e1b722bec3d91ac6034c06b857d05be18a46524d7d831a359a2bec5530aae10841eb80ad0af9358e2a9855708420f5c22083d9015a358c0c6930f0c4a15f6659845b1ad251ac11e82330afa360c1508d6c9ac70f640568d630c4e35f403a857d1b6f322407b8d669afb02b41ec86271ac6154c2ab842107ae110405a86d9234a025c312857c9acf35a40e2457d8aa6155c21083d70b9a17542eb848d1966116c6b489750afa51aa6b1c29d2d66358c6b682a10c4e360a6b1c6291afa0a74b598d630546359a6bec2a1054e18a46be4d55880a53ea69bc5530aae34f420e82df07ae327c220802d00ea034c04b86cf0d961b5c05a829d1a6e5acc69682a10c5234ba69bc03d1a96101c6168d3f09a2339c69b8d31026a08ac3614d37865234b41538d36985b1c1401e94fd1a620ca469b94ad1a5907761ec819b015a17342ea8493091a07742a989bb185a162c69c89c0985b15544de85531376352c4aec58d137d077600881dd12ba37cc0cf8d691851257626584d70eb6124c6e341dd8022066c1ec849303ba25742658c2d1aa925762a985d50b8a155c2328d6907ae01a4a8d8df283bb17540568493002200ec2e291e1020207742328d1283bb00441ec85d50b9a02b4249848d007647840808db712ba03f406c803d0996077465a8ded0282154c2ac819f296249bc07a81f71b0a099c6ad41dd83ba067c29e41dd92ba154c4dd85591a0251cc10b81dd03ee357a703c3710d3d36de2ea85cd091a154c4dd89c10cd6178c2eb85c51b6e0d9c34f87cf0f2a158c0eb91c29b6f27042a989bb0bae17140f282989a27196c2a985570c8e5a9c1eb4cef89f614e22bec2330579066e008819b19de341c2be8d4105be34f406c803d0aa6155c26584d708b634fc3ad8ce707ae3eec09b8d4b005e06040348d330156098414582871a5e43d488c457d993e15f467ac4d71a8133be0cd801119ea36dc26b8d13074233bc0c0817f195133be64d818319dd373e6448dcb8b9a17542aa8dc9a21a42546e2c507091d344e64e80111b6e135c672818b0742344a6dbc0ad007637146db96a89b8f17342e294ca9b8b35a42ea80ad0076154c2e2855707ae119407b8dc5038a478409495189b8b196c056803b0c8e13846dbc10123c135a601d865b0aa6155c036806b00ca053c6db83d699eb35a40088cf501de37140a794b09b8b067c6e24db7a71a36da6e2c0ef0cb6191c2708dc3828e07126dbc65b0c8e0f3c270814728fa04826b4cd6900213696323865b09c135a66f98cf588b614ca16fc5530aae107416f419b833635a467a4d95871604c26b4cdf3015a00442e685d51912123c6b44d7f9bc611b46eb4d698022132c2aa910d1aab196c327850d1a3134e633585e32c3d34660a0948c99eb066c6a3471f8aa6155c03f845b24da5262381cc891a81066e38180110cb6191c38f8c8909c235040cd8cd381ee32be0a781c48e3f1c7c616c19b02e2175c32e83a106b930a607781c48e3f004438f84cb1a811c7e05680110b9a17542aa871f091a2f1e28390948e3f1c7c496c109277d1d6e32d85530aae191c210892c8e3f1554008910d1a7634fc3818ce70aa6155c64f818b1a66350438f83d7088234f4236840f19ce04dc06c802f007a154c2aa875b232e085c2d4475b9a7a11b420780d9007a352c69e85cd0b8a18b48cb8283044a34aa38fc3cf0a65)) (q (ReplayFast.packedGroup 6 0x110431491bb0e0a361c6b885991aba0a841339371013101de0528cb8801f196c3238011037e107427080a5016a00ec3e180771972036c0078d87045e04fc038407781f2361a007c011007606fc20e85530aae0f5c37b87fb016a01dc09d80a50aaa32e401687f9040625740078d0d23611fe605a80a5037e154c2ab8011083a0f5c03b86f7007632e401687fb0276324c6aa87f90d861b3c007c6f7016a01dc09d85530aae00440df841d07ae1104052803b0aaa32e40078097212a01cc09591348ff7196c2a98559042e3534a0181f901f24e32007c02d012e52e40078ce31996516c66a47f98dee02d403b813b0aa6155c00881bf083a0f5c220865b0c8e1384052803b0ab203b465c80db0ff6085c6a6938d03f11f0e37b80b500ee04ec2a98557002206fc20e83d70882196c32384e1014a00ec2aa80e11ad21f0c1018c930ff2355465c87fb805a1b0c367809700e61d823fcc6f70aaa00440df87c30406324c32d8647083a13848da8d69016a038403b813b0aa6155c1eb8441014a32e468580410fee1fe43fd858d1bb5342e016855301361b0c13082670d9e43fca488d0a8f87196c3238011037e107427086f71ad202d407080770276154c2ab83d7088202943e1895d197234346bb495d8aa6155c20e83d70aaa010401e895d19a935de01685530d86026c367826104ce52e487f8cc89ad308a411082271ac250346d14d0d802215546498413221a11ec6fc47c3816a038416286f700ee04ec2a98557002206fc20e83d708820294a019409197200b43e18d771996104cabf47c3816a02940df85530aae004420e83d700ee1bdc65c9409058a500c070813b08821f0c66d4201801e08023e1c02d0aaa52e415086cf0d961b0c36b8c931b224c2a03bc0770def18940df40778cb6191c00881bf083a13842a9855707ae11040528cb5016a036c03b91a50dee00b46f887c319264bb46b78d0d283901de04b94b900ee33648da8d1e9a1b32d42eb85c50aaa4fdc6a38315281a0a646d58d5b04e2259a3e1c1bf014a32d437b8df11ba602d406d802d0aa6155c008841d07ae110432d864709c200ec6868cd901da46d468f8077012e1b3c9d987c32719343606d802d0aaa1564a5c86cf0d961b5c3e18215053a59344ddc1931b751f0e10b82311a8e4c7a37bc0110aaa443423d8dec837f37a405a8ddf01c600442a985570b8a02942ea846507ae10541ff8d1327c204ec37b851b0ee61dc437987c3037e32e46ea802d02f606240208d211b5a45d4282822b1b3906fe07181be8f8700442a985570b8a175423283d7084237da37bc0b51bbe00442a985570b8a02942ea846507ae105421083ff00de01b46898df70dee08ac6ce940d0f470ca46a647759942503465346f78f464f842a985590dee00b44dd940d03f2329c17f868b0ee91e8e0208dd48def04ec07193e122ea1dcc28f86f70f4650c41cd93ea8f474f849f746f789d2519c6f940a5816a004416f80a501c6377a052c65b0c8e029427041499a4205e467e40a5925a4ecc05280b5062a052411dcd2102fa36b20a4c5c5014a503400882df0dee359405a93e10b9a18b46868149027637a20a4c5cd0b8a004416f862d01e208eca0680b50f460ca46a687c329060f3c0a447c399921f0c6654d0d9a52347c685813b006208943e18d0d0746331401e91ae8f8700c401f91ae814b029437b801105be02d42e6865d0aa617142ac86470c5a4b9418e82872a9237dc22093eb1bbe1f0c6f440a58dee35a40088121003a0b7c01d85cd0bae154c2e285590c5a35f405292e527520f3c9ae4d7d803a17342e2862d275203c48ad4d69802200ec32d85530aae191c036806b00ca0f5c9c693b309c11bde2a98557002210841eb8441016a0b7c9f085551bd204ec37b910d212a11ac2748ddf0eb7103c24e91990a351bde6ea8de9002210843ad80b505be4f8437b89e3080a010409d8217047208f49e08d0f1a1600c49d68d7f0d891bde6f48405008202d409d801108421d6c16f93e10dee05f46d687051aba00c44f1821722ea1b1437a84e91afa06f237bc405008202d409d801108420b7c37b89e3042e08e46b48d588def101405a813b0aa6155c008842107ae1104251875f0eaa1dc437b851b037235fe2748d7d831a54c26b4c031235d359e0c794b49ac7038406d8ca49927324c6e984131bb53556020803f1ad5351e09d8d2d8272366a4ddc031005a32823d1c03d016a00442aa818f137606e414e86ef0dea1b5c97a846b221a1e8c8ba80311ab252d46ab47a3842e1e8c6a649bb831e55a4a74439981c650fa08bc02f006233a205ac011022e02d41cc89ba99eb089c99c49bb9ad203a40ce81c48e07347c694868b1a210e6608b83990e06004205ac399022e02d40088cdb0e0732246e3439980220e6431389270df3193c2e685d70cba0afcb5983308733045c1cc819d24dd0e66008842113c5045e05a8011198e0e6431389270e06004405a8cc719ea0e6421089e31a6234f467381350aae154c21083d7007617542e28559046608e46968d2b278a1be469f84cb08ca01f401480fd022e517437446f9807e34bc0728ce7005e143c207875b0df2467a1ccc70319ea352c69e841119ce26ec64f80df185a0e6409a81371a62592469f4399873234ac1d18d2d007e352c112803100761afc37194431f5e) (ReplayFast.packedGroup 6 0x2d42a98559281634143d193f103ee0bfc18982611b6a061c0528cc101f31ec4a4240a58132000c009c7a30aa615649728329280500366f882251ab5000e008800f09ae000c67d80b5286e026400982030022003c6448ddd01c635942438d1f001a1c7c65a400d800602d4008800f19123594a1b8cfb1bba038c04c80130406121c68f802f1be2374c98f86f3001a00ec0c281b9288626ec66c4013801a02d4008800f1912000c6ee80e301320ccc6b285530aaa155c886841508d60f5c26b844108b650dc67d849d196a0f8c0c2875f0fea1b0a006c011001e322405a855527fe2f1c04c8333014a0f8c0018cb5016a00440078c891bba038c6b282031ba6004c2208011001e322405a84d7286e4ff435f8185234a025c0069434802702d4008800f19124ffc6ee80e30aa6155c1eb84d700da50dc9fe86bf00b6061424391a50e8650d4a20800d0026519c04b84e9092a523a052c0b50022003c64480031bba038c04c8d650aa6155c26b845b286e4ff41eb8069082a080c24393172881000e008800f191202d411a80b5000614fc04c8011001e32246b280a5040604ec2a9855701f200bc35f805b234a1b8c3a184a307ae01a4282848728820f8498b8cb287c33744998801307c20ca479944a38022003c64480b50a7e110422d8cb3030a1286b52809681f302d40018011001e322426b93fc80070264008800f19123594052820301f202d409d83330aa6155c001844107ae135c03684a309420f8c36186c50de613a428e8c9b1a02519c49b8ce503720644679451d840604ec19983e3233a1b14036848709d214749f7818528ce32f228ecc9d126e4fba250c00f002232246b28099014a155c2a980030882135c251851d07ae01b40348203016a04ec38f9483014e007403984a1005e121c36186c51a36331436d84e928ea147e0c6812e894333dc6728cc308da359c36f87550941147610180b502760044644850519f200bc36244a38022322405a839929065052001c011001e322405a8235001e00446448d65013203e40528003040602d409d83330a3a147c1f1805b0eaa322426b84a319f1147e0088c8909ae116c67c8cf708da520c661451d801e00446448d650132029410180b5027600bc02d87550d8a128c282451b82f652421f1c02f006200b43ba8c9a84070ca46aa4003816a04ec0088c890076154c10183e30a0a12743af87550dca1dc428f800309ae33dc017932f00b6346c01e944319a9000e39f931f00060f7c2c689048a0b13a405a813b002232246e880411bc6050ca338d1d090e135c67c448782f21bda1f1c011191202d411ac0d10732505403e9498840704ec28d876d0e9a080c07180e1073237446c183e3074631f2101c51b0ee61d6c3a98dd0814b00440078c89016a154c2aa8557221a105484a846b07ae13a426b844108b60294a0a8202814b003c0088c89016a02949ff42038276146c3ad8763196633e401681850fea016a07cc0b5027600440078c890aa615542ab8de72816038c07c910d082a425423583d709d211043ad40f9816a04ec008800f1912502c07c8cc10406379c0718d651bb6010401686c30de606e40c686bf0dc6026426b86c51a0a13a4998814301fa04ba07ccddb008202d4008800f1912379c071813b1aca135c682802f090d0266008800f1912359405a85530aae351c07c8099046a379c66080e309ae116c68283d7005e10546ed8041090f1afc371892d265e34a211ac011001e03e404c80b51a8e32246b285530aae135c11a8d99194e33b4071845b005e0f5c20a8d9700821afc371932f125a344211ac011001e322426b853901f2026405a8d471aca08d401e851d0a0a14fc6598cef19ad08d6007801109ae322405a87051bba33ec65a80e30e3e121c35f823528811c16007801109ae322405a81ad0d162b7c29f93fd1966116c38f948327f251041cc86f781fe50d229cc5cd0b8a045c9eb862c8a3b004400780f9013200f40df8505996a33bc66c4487801e02d400886bf00b61b8c3b194f719f632d4997871f1a3d03e607c8229045608946bc8d371aa103e66d182270446363c69b8d608133026405a80db0022003c6448d6501f2080c26b94771a09080e05a8011030a135c68240f9801e02d400880f90406061426b8cec84070264a0940f98132004400780f9037e135c67d41bf8d162b7a07cc099016a0614a094099816a351c008800f191235942aa93ff281601dc9fe80991b3603e45e38dd281f308ac05a818501b600b42a9855900824c7c35f86cf0dc64cc408c94ef001a0bfc6ad94bb0129026605a8011001e3224a05807727fa4ffc06d802d1a8e359401d853f1b321a2c1158099014a3744020805b0ec617342ea851d09d20694a21848d0a7102960088555178d026605a81850022003c64493ff01b61554a2080991ba244342438dce813303fca5440778022135c007c0b50cb6191c05284e1001e32e40bd81891a4236b42828099001e02d403b81b3036a196c32384e1005a05ec6f48df71b3a3484209868b045646d466d803d22ea1c9419f82ff276501de007865b0c8e138405a8077005a036c0bd81891bd234846d6813b236a141466d8d9d007a02646fb84130d1608ac8ce4099816a003c32d8647002206fc20e84e102f634848da8cdb00ea06246d685051b3a036c2a9855707ae))) (q (q (ReplayFast.packedGroup 6 0x268207ec27b247d03e64d489ad0c0619e435387d90ce21f244d280b5a48e26aa052c68b2775026622b85328027000c1de86470025014e23d801080a300d42ac8557251d013e00183bd0409003ea1d8002801b036c007800d282a18a466080d519320e8c6518099196215dc0289443009d014600185530aaa00e40288914809f003c06d800d01aa32641d18ca3282a18a46608099196215dc2eb865d0aaa32740278ca906c6228c1a58cac80a31574650404f809e00dc3b0800f01b6003406a8c990746328ca0a862919820264658857700060a0c650855d193a175c32e85530aaa32b48a78191114629fc05f8d951689013e06d800f193a003406a8c99282a013c141800f01b6003406a8c990746328c6508003282a18a4660855d013232c42bb85530aaa32b40c88a7f035232f2027cc9d193605e41d18ca30c5233042eb865d19520d8c0278cad0aaa0d2c0c888a3127e15dc06080111961013e1d18ca30c5233042aa8cad069606443f788a3127e44d42bb812903c232c2007c00d01c6013c00183bd0bae19742a985550ab2191c01a92e5001e0e649778d5900fa0e8c6d491351ada03f4028855d1bce029405a8d1d06c61d84029832319f236e437483090696064439381bb144e518c0d48d99265a4ffa05ac5590aa64b946ac93c119f24b9c13094f2814b038c0078559001a154c9728d59073200d403e913501fa4bbc02786fd0dce014e6d4803500a501460718559001a154c972800f1ab20e641d18d6d006a01f489a80fd25de36a402780510dfa1b9c029c92d0ec2505c67c8309022501460e3805103c609849d4400f8ab200342a992e501aa000c314800f19c633242ae80a519aa02d40298cd9022e33444968329198a333c07c81910d16309c54083db025a312208bc0d5001e014c0528cd5000600343148ce30ab2154c9728cc90aba332c2bb83a501f3336467185530aaa333c3458c8480a7108c00180d5001e029466a83af001a18a467185590aa64b94664855d006a014c068814500e208bc665857701f21d241e240f9838e0144a2c40b58006035400780a519aa0ebc006862919c615642a992e51992157401a805301a211ac05a8423028a01c41e2822f0e82332c3a69470816b00d40078559001a154c97280d5199202942358cd5000618a4671805301a20ef432d8647095202d4665822f00e204fc9958cc2816b000c1d7855d28e21d3c39b83c4814b0354007801108f6337a04cc47d0021003e007864729d6000c1de93c10027196c272400f806a01f489a800d001e049c8c140118aaa155c993400f806a01f489a80fd001a18a42ac855325ca11ac23f847d0cba00341d18045000600cc2eb85530aaa35cc6af8d251bae37e40e383af0aba15dca388c630e9e1acc8a781631799003607080e3199a358c6c1807d2836361a001c011016a003c0018d6305be0292001c0b50022000c26884cb001a4f442e28d130baa11940098133001e154c2ac811701f2085c0a480990d9e1b9408c82ff03f218946a6832927a9052610b82290456089411a8d78822f003400980110006132c2688d13088202d408b8077197a4f6c65841178022000c20f81170362375a08bd3db2612346a07cc0b50022000c26884cb001a4f4407c85c51a2617542328013026600bc22080410d7e101c08b80770c4a34a49848df8813302d40088003099613446898441002617142ea8465022e01dc9e894b90c4a026208bc625198100360088003002602d416f892d02924cbc373800d01f21b64265841f036237540208145026600bc01d8ddf0806359c8ba8cdb042e5ad207cc0110006004c05a86e3265e132c2688d13088203e408b892d0293004400184cb1a41045e0018c9d261232f207cd1a50dc61282052c00f016a038c0708d82813334a4671918b1bf101de06d932f2596146a007c5c50022000c26584d11a261754007862b08c9003e00880030996134467e80992c96004400184cb016a003c03b8cdb1a4237cc99793db0dc2375436b8d6680ef02d400882df001e0e6409980992c9615642a992e50006132c6ac8cd71a3a00f46f193db0c4e37546f38225080e121a007c0b5026603c400882df001e000c265841f007601f41d1913501fa05140d880711aaa375410b823d00ee50d420184071bcd01de05a8133001e0044001803b00fa44d407e81150dd21c9cb2485590aa64b9416f80e300ee35641838d98813303c40088003083e00ec0b980b5002604cc008800309a215642a992e5022e003c265942302321b9c374872700ee02646ae8d9d1be6088c9ed8dd50082100c8ba4099816a004c09985590aa64b94008800309a2508c00781190dd21c9c16f8d9928ae356203bc01105be02d402880e306723662009c011000613442658cfc801f004400184cb09a202d49e8800d2c9633f40088003099602d40c38dac801b004400184cb09a2052405a40038022000c49394250022000c210823313c5000e2a985550ab2000c10b800f1be20034114821f1b0a35bc97281b90429003e00180990026000c052821f00ee0264008800f191202d41f08d6d0a7e03e21f0c329013108d62eb85530b8a15646a7879b27e106e62a9855903ee0a0c95240f980aa014410b85530ab20ca46758ca31a9a4fc40fb82ff04c2061407c40a580ee000c02a8051042e0264008800f1912) (ReplayFast.packedGroup 6 0x19e428c45e5a29620d22c8c24b24a9145e11a85168aef21348a588588adf0dc43544539912e452c44d4519806a00ec45f95a10aed145e28b83770bd6005428c88bf2ba6212a28cd0bd0f8e426c01a803b2b4215dc38e83770bd60054ae9884c8a2f17ac00a805f00ba01840318843110a1814b4594c68a0b1994336888489cb147c44044478bde111a25cc015006a00ec967911f1096180cad0884c89470e2c955446f84960e2c1b68b84888f00e401d856e877f437c84d838d23dd0e767798f2b0a7e3cb21ccc8ed025a207a123d0bd237a42a203cc3790fc500ae216921c802b0e6401b803b00c2018c28285390ab61b543338015116e01e42c585a9239220bc46195f90e3a22cc123928d2c761f340ef878510e6440433a802a848f017c031871e80f3141400a85390732116445e91872bf2230a015d1d11169005636a8539002a00ac2c5858d08b223da026c71d224e49da015c02b002a0e6436a86790a7247240268591005600541cc86d50cf214e48e4804d230e1aac1cc88f70dc2084c44d838d09ca204a026c6670fb657e43c29101106a238c25d8704805723c400ac5390daa005433383990056233448791f92d121f1c472909b2172461c484402ba29a243a00ac42d0a72179436a854d07321a5414e802b09460e7437e85170a32236430184950e3a1f743ec87df0eae1d643c991450d764364223846f08e601e48cd852d21ae05ec06d83bf008253a425c86db0db2005436191a5048e013237ec39d07321b5425188d90d8b429c862871c873b0e7425185390daa199c1cc86790ab600dc01d806100c61b142c585a90dfa1a34347850f06661cfc5e884e28e7f0e6433c865f2a651bf61cc86d50cf214e402f80370076018c3e087b90f2a48c495a84b30dfa138c38fd0b90a491b161ce839909461c7c8cd86a50fbe461c362471f87321b5433c85390966116438f8705230e248a382c7dd0fb61e543c287048e3f1b5429c858d12451c16333803700764ad4346850f09c61bf633a888a8def0b5c3d246e184ae45fc17a90b904261a1c17990d2873b0e6436a86790032005c8e4839d0d4a1f7c8c386ab10721b84415825722fe57f40b746e1a3920e641c688050ae3084c272c0c52bb10e768e487e3085a466c29684b302a6055c0ae8805073a20aa251c3990a721b54333914d23e244848c384a309ca472441c90b9106513968e4883089470e64b4287bb0daa19e48909187229a128c46884592cb2162c2b844a38a720e6493281532d0a1eec36a86672242461c92491f10dc2128c27286f706e214c485c88168def0e648c386e5a172228a272c50504ae453c325853309c9128e251880e8dc314e425983992242461c36a866723e219e402f80370076018c096852511d25964271439d818a017c01b803b00c6095c96483610f4a192c271839d0a4a14d40d546d58a7214141cc8adf117e24ac33592470f8e426c36a849511aa23e48f8918711d642e449046d58732141429c8adf125622fc92387d10d761f1c84d915d0cd6179447c914d23e244dcb11919b156a4a5c8c3854511aa23ac28784b312420644901881a8a7314e428f89168a7314e428f89068a73147c29c45718cf200dc01d866524ee1f343e3878522ba1a34880850f09c612cc25d919b11c514e62b8850500c2018c45d85390b5224641cc866524ee1f343e387852136440438e88e72172233a2b8c58b0a7300ec01c8571122e141445d891924ee1f1c84d8399230e116448a4505873200d401c803b217e4724ad085770a721b5448c850511e91b562c58035007656848e48039217e0e642c686c505be55d4468914b11ed1b1622c89228c53180c9d045058732233c282914a8aef24ac01c90bf122e178c46a914b11f114e601a803b2b4200e485f853905be15dc466914b11e115de01c90bf006a00ecad0853905be199433c86290d1a143c2bb88f52296233a314c66527121eea2c8c71d119515de01c90bf05be199401b803b0d3a58ec3e687c70f0a426c880871d119220c425d81df09c619d443b45398cf200dc01d890f123220f446c86670e3a1f743ed87950f0a4ad434691011116143c476867523a1139602f80370076018c2724399873219d4448853912690e66497851f123a199c48f803500760e6446395a111be240421789350a72200c448928d0f8e4574296963702a655e445744e589be4d642724399926a147c48e8901085a24bc3338037007614e44488399040a0ccc1b3968124021f343e388ef0f0a457425d852909c618e4ab545398a3e247448f90bd0f9e1e5495a858b08b2164228fc039007619c42f785728a3b09ac7e74505a3920b7a262ceef1c7a05fc79e44a38032017c28f44a18d6e16fc94f449d8bd2482223fcf7b06123e5a1fbcef12af63cfa1f1ce111dd205ec76a43e182723c4a1ccc89105da46da16fc5e30bd620da141c665272908f6333878e846b0bb41a09676840b19d417695b880871054b0c40098086002c0048007000a0114184818b2c524dd20f1c0cb0042007c0438089220655c41fb41e182d20bf496441bb856251a4a2585830da906e69a5931328c906c615082c682c710449024117898a134c33040f99356058c4d689a90cf2045c4cf80f9133a1a9c0b9d1870c0a228c85c897082c71f643e486710253491c4d24117935626b43318113a746)) (q (ReplayFast.packedGroup 6 0x48401181f4901f009c402c4bd07750c3e336830e8fff19b43ff47fb806200cc2f187fa82db01fc0b647bf85fa10ea387c7bf0e1e47a2401c66d24011ffe018802f06da57921c1c63f06a907ce2fb82510706553c0f990c12a951fee33585628ec3054c2964015802a1d823fcc01523211fd600a8c008fdf0054ac647eb802a52da3f3c015243d1f8e00a8bd48fa70054b1f47c3802a4e323d8c0152531162600a85888ce7005433947ab802a4c323d3c01523c50fc600a83f08f4700548d042f1802a0bc23d0c01526ad1e7e00a92408f37005496b44c3802a130a3cbc015231d1e3e00a8f7e8877005421d4775802a450225ec01509791dce00a90f68ee300548764029802a00a2038c01500e11db634d81708ed318143a7476384d6446221fc08d087d1d6e1b2870f2c650e8e8fa852a80bb036c02e41bb874606ea0d8c0d7036109a634982688ea70bbc94e474f8d021e5a3a6c6970ed10c2e336830a8dab182c36a46a98bb61aa23a4c69b24a50e5e1cb89288e8717ac7034741828252c2399c6050e65146607f85188a0b03b4282400984e2002239fc5572c19130626090508e6319d492e471f8cea493a311c67526ed0c7633a831c864719d419141998332188a382c2d504120ae237ec5f127051b6e33a92128db31a5c94846d5886a56a2354c5cb242d139e34384e68cdf182ca6b464b8d2a554a321c66d0f55179634b95768b8300cca3d4593888a111a2c8c37b06ee26622bbc37323d912fe3e490b305ce4d4c2d8834e88cf00541ea84bf097a450405084668a73057c95886b68a5f11147d8451f827604e4348451b88420f542d441b9838e06e228cc18128310c8633a83208a03050c28093108a2f0bb428b431f84d6060c18f45178d124ae2282c47d019112e634d82ef26dd111e06d851a88870a8c150900284a73aac752829f1d6d08d60ae835480f3005432c8b8b22c9018e010802502e90186076931a80bf17e412980a1052901760bd94ed285900ee398879d0d4a1f4c29785af0d4500e6306803784ae0aea01ace911f0e0a847c6401ba0d239a42229060802b08d400a40198e161f3c35140178bba118a00ac01700320e04221836700f2017c02e806100c6005449a883f1006091428f919303be006c46395130e1a42ba00dc079107e091449a85eb0036240200cc0790032147c48e4019802a110c00b8079003222ba00dc079126a00d401d95a111be42f4ae587ce8033092c1738079126a178c337836710061a7c3e390df06aa0574480401580f20054436401780f224bc03c88910cd2006401c80790076005c85d85cb0ae6247401a80390f4201e441f81df100601e441f893506ee00e401a801510da09142f5803b2a3e231c34f95a10f9e2404ae588de8033110c00d801780f200d401c87a1107e24d41bb80370032005c401851f123a077c0ba8f448037110c03c805f00ba0184031801b088e147c8c94447806a00e43d08079107e24d41bb81df007200d472280371df201e41d38f7d030a200a00dc03500721e842218079107e42ec2e59129002a21b4122893506ee17ac331864b0c86005c00d806106620854223891d03be3f4c7ee869f0f9e1e5438592b523ae162c34582c5054618b42c28fe128a23a6a221c07911210e660c281791c41081634b85c080f301e425c82351116141403c8205088624ac3ff805f006e00d401c80630742243c723838f103e0e6409685130a4a3bfc72581851f01081603c8235111612e4102850583be1412102c07908860814495805f0072018c4878fdd071e207c1cc812d0a2614947f0420580f212e41b3820500f2145a102c2051115145e17f968c8a0b147c48c44e585ce4c1225cc079097200d401c87a1107912e603c883d125601e401a803909721e7c45544b98cf20d9c2218079260a0b9c1c2888a8887005403c886885bf0e2c2c8426986ee17a42a681df0b2642a485e87cf0e16145c3c940798a3e08d428284b905be005403c8843104a217c1bb90bd0f9e1e5495a858b10b24534900884d10a64adc43195c510c101e625c82350a0a0b7c1348837105201e485687c72136110c41992011069110e096883b25662012134c2350a0a0b7c2f4826909ca0ddc2218679122d110e30293a084d3017c02e806100c65a2c122860505be1a5402f805d00c2018c85682690f9e1e5428c8093088642a43f54519a15a1f3c38582df048a181434a8269085a17a413b81df10f9145e2218276897308d401a803909720d9c3d044b98a0a145c30284b905be17a4941869e8a2f12e416f8015108619b42f985e9006a00e43cf82dd10e2211c14a82e7048657da25cc5f305be17a400a8035007212e41c5884306da4d4c16e87c7052a457486f82430fce1e9c42c44b9802a00d401c84b90f3e211a25cc51f0a3217cc34a80350072181435482dd10e20a541218269085a226a16fc015006a00e428b823505be212c439882f0a720e2c25c45398a3e22ec2f18015109600d401c951709731e7c44a42df806a00ecad084b91062147c16f85e4897300d401d95a10972147c28c85e30aee0e2c35485388aef00542bb46a9806a00e43cf4519802a00d401c885f0716146225cc4b90b56178c2728035002a00e428f885f22aa1f6485984a30a331e7c45044b9806a00ecad084b910ee452c43e44b98cda14649c584b88a33) (q (ReplayFast.packedGroup 6 0x8ac7e843c78062157420683c695d708bc038447f88fe0c141838f7c95af14fc81849bb805e503a1f0c22b1375038e09b83e081bf037c06d80e31ca5037e71980df1f1d034e56b8e8f01a638ca574cae915d6037c06c8dfe95d738ec0698e9295d3036c07180d51c052b9e073807095cb4bdc9798ea895af036c06a8e0087e30fc41dd4acd839612f2559c0d71d252a6e2019084882b10540384a81826606da53fd08d0a7e424245ac2671169282e06b80dd1bfd02ce05986d722251c96019833f0e421c9439b94f522e926ee20994208e7b469400280948dd70a7c1518e7c823304d499b8118875b17c4b22408f811e35241d685d90b8e1a6c6f2853f1bde37d429984cb088237342318409038237641d783c10e7a1bac9978d2712ff01fc407c10902e9121e099932f090e1b9c005874707810eb66f28d030a7e37bc2678df483831064a53409b828a1492047cde5011e26ec04d86570bb2173c32283a9074e070420d8421091646e426e85331bde36346d08dcd0882039411381c5827a17020e0c5cf0b8e18b204dc9bb1bca195c32283a9074e0e846f78d8d1b4236cc20780e5044e04f46fa8533013637640e281c1028e1db49d2880e8137110402085c11b9a135c22d8d03197e062c135809a838b37944dd8def1bea023c1d483a70a6611046d0813d1b1a089c072840f0bb2173c4bf81c5033a123c67083f5244a00f41d68dcd006648624bfc5d90b9e171c074897f091e48924ddc08f2642173c2e384272995023e04783a11b65023e04781970ed9023e32c808f0c9a05041d489bb074e173c2e3862d101e03bc4618330901f32fc6c68da11a4e340c6df826b060a04d41be408f87520d9c0a089bb141630a41d383670cb2193419885cf0b8e18b42ed85c7052e040432c85d90b9e230c11980e9057e023c9d9831d21fe07244098215005216044074a0b937605041d386590b9e171c0e193b300e20c7411c862c9377173c2e3862d0cae1934213841b0a1925962e285d508c5025e06f86b50d861b5c367948b092a025a4aece411e82060c7d14937926e404c1108fd8926f088c1138fcc843f24d410f822904363ffa10fc9351fea087c80b4935843a08ac1138ffa925f3e2410e8f9c92570c141848fd4924f06dc8d480b09247040caf44921828a1faa48fc22b2af91cd60d2850c8dd32d445bb838b15ed0df60c0956706961ba439a837c8f4f0bd43d347ad87c606243d6491da5364d7a3dfd20b0e924e9c3df49198302060c70443e39c6e0f8a3c9c3c9005118c62f582450d2610bc30386310f261dfc3e7916d0c664a32318c63d0c624e5a48bd127251924563ba8462921f0dc412485eb2c420d3a44bc8970e3914e6216853892131fd43a449078cea155434386fe8bef09342a985f70bbd01e632e80788adf09242b749058cca2b7a480c5eb250109fe13f88f9839607d209bc137027604f477348f78b9e176424648f58baa173424648f1803a049c06343df88da52cc9a383de91df021404582be91db00bca08484d909a54c2475c0f3083a5252474c13b234d01de1eb844100ed239e208849e91cb443c9cd46c78d261b1a471c5410a3e150a46fc6132c9d236676b8f39030a389a46ad12b148523467ad8edf060e3d1a467c8170fb920961258824919b05fc0bd8eea9197232c4a495fb1475232e46589a302ae2ee2465c15502be274a464ce1b1cbe0c1c72648c7886a183c24648c3846601c245fc3830fb2461a45ec18b03123bca28ed1430a3a09941388e588a3b147472648bb9cc63c840c28fa2916f09c445ac55d10f908161b78204916700cc018802d1c9122be1358a0085ab057486d41fda75607f416a82ba915705744214205849217b410248a195ea0e3c5134383a16645140ae95110a5616fc1c1489b8b5e18cc29448978fbe1aec86b488186d6139243ecae915d621f4559888112c9222e7ee9037060e3c62440c88b15ad21f643e8ae70cca2ba243ecae715d22bac440887c91070e340af8882912b0e2c3214891a1fe0c821a9c24b07160d4a445c373110f4b6435287d1107d22063ec914515ae221c4408a0a910f2b5c332812d27462b32442c66109ba0ef4001487d90fa282c0968acd27462b5a440d52d12c921f60c692a9230e2a6c1618ae486bf0bf40b4835e90ef3c841838fe48587184412b821322fe1b84a9f8085058521ce11c823f064121c60eb832090db17a49b491b290d348c43e348638b3a15aa430c6890d0e425242fc2672859216607f96be90a7160411980eb05621dc40919452909b145c9d9484b8a8a05ecb1744bf86da12fa28fc0e30d221a3428f924c8b6716dc2d995e2908f17242e884510102525a41bc6810cf219fc41b4843a45a20e21d1c62f0c720e8a41fc6a30d4216ac317916e907b20e435591550d4a4afa41dc2ed0639058e114816286a318fc1a848398fbe4b143ef92c70fa244e444386ab22aa18bc2d586050d3a32446298b47217230ba41bca87025a313a41ac13d28bd15de0ae8576906710b49cc91f8906312ec3f3482f845a55b2415d3110755168e10585a32b5520a609187968fcf4adc897823304220fcc343860f0fce1434095814508761fe424840198bd20dec00c90ae904b46cc0ae950e903f070c0e08070903717b438587570126438240bc6972c69204e1e6811d005110de21b83ba8047) (ReplayFast.packedGroup 6 0xd7c0144e9b83fe15fa749c4350c160eb4170841509193a461c590ea9d1f26ac4cb836912d53a264fd859112d93a1e1b58ba896bb430c5ae837317313a0607993169cff23e415e4e27a5d639fc1358e271c7d101e203907c8dff19d437f4e7f9ce609ac8158f9094ff29fc7e143e1827a0f8273ed643275139361a083aa83a759ac12f81d306390d1e1a384ae9c97107420b83ba9b3717ac6cd4e498bbe0204b354345868a0d0c0384a9f86f62a7a723c37106ee2612721d06d20d214fc7d5468f8d1e390c5204e458cca4aea721c38f16251a3e1c69660855319e4154868e9c7b2604b018b129c77511403f943c9c6f178c9d04e33a1661f244874e31a12a4792714d0591f4214fc82a4e239c463f02257c4af095a01c2713c53f1cdd388e845853f211d2f5606a8bd49c4304ec29f8f6d17aa3b1270fd14727451dee217877b2c0911be2f4846e9aaf3c9482083071fcd187e30b861e878f000c1e385c11aad38762eb865d0fde453a70acecb20e240cc4ba8e769c2351b405495050106123a707d16929923532705c4af01f538266a1817b1975381e29984cb2b41380e6f884cf1a8d38060508792890f418c7b38f25090e41aa653cca71d2d37fe5fd809315c537c66f38ef31c8205fc7a04de99bd20a7c1518e869bd33a241508f488dd71bac78282a11cfd379e6f38edf02f6386a6f3c18502f238ba6f1c38d26ca42d49634d6f9ade10342008ec28c3f187c2ef4b8b82122e2a0dccf3f1f3a3bc47c181b91f112c8e2fe86031646426460f4ddb884e108c3164dd181c2036c72c4dcf8452089c8274dcd9b9a3e4c06e8e3e9b9b038406d8e568f63108ca6d4359842200a217ec2fd06b21ec26e5c5fd18b5226e351889b0d41372630680b9254537162f482de9b7317c4ad64db7a15a178c3a687ce9b53451c8a486a09b4b17f4b3c4975854625d26cdc5e310f90abe8ed82ae9b3310e406542b38566431a6cbc5210a4651ba6cac5c70bb2118a463c3f3118d0896112822b043e0c947e44d559aaa35226c8c10925a9363e7b7819120d508f633d823c85f705a417d40e38266038a6c2c6972b31337e04681748363086c0d84177834605da614ccdf1ae52d161138b44908f051c61447158bb2211a37dc60b0e2900c601886fa8db719ec36d416381ca058a339c6750ce5162634285889b073c0c1338e1a9aab36fc0c88d2699ff33fc6aa8d429b033dec1338e349aff54347e04d01810234026bec041007a3afa0e7c1cf039609026bbc4fb03550b1e15180d7016e46b41634d738baa17342474d6f9d7a101c75d4d5b9d2e4c3c71f4d019a0243a2649cd5b192659b26b2c6132bc253fa6b1c671269d2f365e68f7904463e326adcc93052a174c2454d59920e4eca3d5c7ab2b2d35560bc8d229a9f41747ba817d1f8133ee6a78cfb1de205f476e4cfb9a9e061c67d4d4f9e3e3e840bc8f5c9a9b3dd479781791f81351e73b8f7502f63f0269bc6810d4e44ec2774d259b5e05f46914d1f820649c417781749a3b53cc6614d1b9e3e3c541818f008a5f14bc71f4d13a5ea522c70f4d0d9976350c0c28cfe99e703b49084a0b97920dac5c341e7a32a079a069ca0b01a532c6679817b02f2383a64ccc991db2343479d4c99993234340bd8e14993332c47764919923232621d9c0430766123217dc16b05f600a2680c5f90502177a675ca3313fe0dc4513439987323b92672c43529fd246648c8f0706063bda230c29b09a21182505c0e11415121e204848695cb05fc0c08e60956717e414b47ad95ca2aca221cceb19ca3e82143c2872a910fde3d683f684a7110c1298d01203925164a289390bd625424a2c94f1292251414189509a2310d48b040178b96005a675cceb1cc205ec7ae4ceb82fa33aa685cd0b1f25224644895da99ef0e849574cef99de3444770439999ee0e640bd8e0c9a2306147184d0d82f206147144ca7994e3a02685ce57030a3c2a681c5c50baa117a3c9c7750f262012680c2a71fed33f69d59227066133ee0c08f3e99f30bc487e491999320c241828fc88f5b472c76e817b1c310f8e3d683e3123256747674cf787323b42679ce23030a3b4a037c06f265133be0bc817b1c3933ae0c48e2c99cb38fc0c18f3e99c7263c4f2836d134533864fb89a906da2652221c44304a5337e9ed88f499a3028405194c4853317142eb8298999f09ec14485de999b17142eb8296999753140534cc98b9249d2662c5c32bad326e25e8c9a998733146618ef0998b55540c481871c31330eaa88e3e99673bd4721817f1e850a3620c83fa84fb09f41464cb182fe38ea082c14b020932b61269244821f01fc0874ca7830a3812652c2ed0641328e0e581fa993b4f4c0384c9b8ce248a40144c999f9640441838f0899271724ab94c9194020db45074805900a00a2644d49d293511fe23f8ee31dce0c0c7744c7d991231f478d83071fbd322663e830506063bf2642c13922ad31f67eb8f11061240e25c2c041007e00f475041cda93607345c240df98fa038406f4c7d81be039406e8e3a98c700bc018802d1c1524365e7890d10f9309e0018291194a35ec6c788b71a9d300620c91be97ab01ec0594bd1a7564ed41924ae581c22b92559cab315c92f3611082271ef52ace0728ab2978f2f1c812840120512f1e206840720412e2ea6e8028970b15643304b458446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c10f8063021e1b1a38bc29b09a2052c153845e821f087c1be82c1262e043c16e806f043e49c46b1965103f2539c9c381e88d8f17cc6618cc5099b052c165cddb0a49018e02f821f06ce0e14938806312fe0b2a21fcc4719062f2c5c48c770cfa19942a685e30d8e12d463042cbaab614dc8b44063a4e20b74130805f02a60b0456f821f031a4c5c68591cf00c6320c5e58bfb171219946e685e905ce1cac125839505961c5c39d406385824c5c02f92710026054c56f821f00c6343467a90cf0512582c21f952680bf133c26582c1043e017c26694c90a66568429b85c2899b017c0a98adf099a320c5e5837319a1133626584cd05822b7c10f8cf506fa0c7c16e90cf051254acb07856b0ee60eaa438cddb03d1017e26784cb058201bc56f83670736017ca6483870a6617c4ad0965100c6521c1768b4316460c8433c86a723ca1f6431287c908c64b342148c45243a317a407c2490e560064172887080bf59441c284cb099a01bc02f949b028a527a02fc533073e017c4074cf5975e2f24b448bb899d7052c6004ce3a1aa4ec406c4b43968633466238c8318c24b3425a936699233edc7b6817b1cdd31f6a0b8d328e8f37fca9a8e608deb1d1c37a4c218b561a8a46cd0db18bd2336ae190b51d2121de43b903e917b23644668e3902f2384a45dcee71c6a05fc79a47ad9ce23cac0c28fb88b87170c45d4353a59e42d41a945c3917a39040c38e1a843f0e9c10f42a7a93e1e6a10fd519043d094e15182a71ff1087e10f825302d205ac1b0c14f07520e84a4f879b274e4c8420c841f1009094e0a783a90742527c1b0421f9a32053ca4f93211b8e107c20c8c21031a0ea41d08c7d0b8647fc09385cf033a087c196832f022e43f418f87ad1921087e3cd8c7d0b86087c648831f028648f49568805099e01cc819825327ea3b2a648cf5f2036414c2278eb498fb18b4a7c85f1028614cc82e4c21aa3206840a783a9293e30045a24bd5887620125a2c5370f36585a1b0c0db06c108965a282251fb6088480b4b4398c205745e54ae9a29e0e1a28cc02f24b61462114ca7114720db45154225845208924b2c003077a2592442c6470cba196c442447f88fe14fc63e45f78bee09349e54ab1844e4dca3b1c2270ec5282e2d385a500e1274e0e596ae82cf00140038166925f3efc0c8906e889f01ec0ca82c881ff03fc22747ad9b9e089481a479b8b921744316478f80fe33aa3aac07d286608340144719a75639fa373c041007a3b0236fc42111851b76202841320cd14be01094ae889f0c1467a436988ae023c99d41bd837a064461041bd9ece064c74540db8b96174c316408b831e2f5203fcc9106d20ddc5204055809e14bc851852f037a015482e86df089e040c03f86752176022c3cf931524c63a9203fc10301b209449d3877501b601fc3c78e0100520ec4668444fa0ba1b7422746df9f8241749bd95351cee062416c46dd86821cc2227d37b01b1036e2fc912d2601036606c844f01b51b4612888a48a5f06f482e8055063e0df40a142d98da22b7a0dec0551d6e0b6485186dd02863e8482c813b1eba3acc0c780d5037a1bbc36b852f25e90b6616c86dd835214ea16cc53b0a6e582c02a82d88da327944f389c72d12274a297c46b0a6d113e06c837906f62a9a0a1c143083b10741bd837315611076570836f17910df61a095cc863f338c5058ce306e60de45aa42db80562fe216cc2dd07562b7c194825316860a265958b412d122cda13dc38f1c8907a61a283aa83730d040f4883a82872794a688962821718841d540e18cfa311a06dc98f06ee258a06ccae113ca0dd45c340b7850a0eaa059d079212615747f7409781e6113ca82405985460a7c751405580aa388c31580db00aa016471181ab075603b408884df083a0d1202cc0db00aa353c82e8059028641c4097810b21463dd46fa9311069603e202ccd4f2a6241748198f751f8237d4797904d01c203fc28c83050dce442c368818f063e3b2c9a48e7680ab036c29d853703520634235805501660e9404b8059027e02da02cce971c5233ec02c8f3f1f6e3e74778807b01b24c7428c405981aa0164710807b1ee1025e29d81a90166036c02a8e97007a37841d28e430a6e11ac0c681b9027e441416e954908861b7479f8fb71ab63ef47ce8e3f00f614bc24c813d005a025c264832f125d06e674b83a51c5211ac67d81b92a922ba436e8f3f1f3a3bc468993190a3106e61d2846b04c20b6c16c82d103721b7479f8fbd1f3a3bc409b830506f906e61308e971bc211ac0538285051209ec00f801d00e61e6c10a805903711b765748e9700b2388403a8e72816f0b8c74940b38c56015202cc0d50166388409c904880ab14dc235853b031a06a406d83ab022233ec7548e291c864bac3d68e97054602dc36e86df0dae1c643aa86ef1c4e0b34220805500b2127c0db8fb69c4f3784975860b059a0b2c11482611c4e29fc30e95889d2f3a5c7634de19a863aac6f0444fa47e113a755c53f1bd5036e75b8e231d763aac0d1818d1d6e41c47118e7701b6330c088897c81b7388c7e0908f1d9604ec06d8075124e0a8c31590329d5704247554ebb821201fcaa2937b02e93ade0d2853a9d5705c498a90ba8f1f040c03f95451d0205d43c792509d530eac29b84a909560d1274bcec50a7e3a5a752d3a71d43) (ReplayFast.packedGroup 6 0xb6c34c814c8d5f0244ad0457787aa15da34cc6810be2036434c87910f8e432c5c38b4118be181425a921d226210a421787db18461d9c25286af28da4b7cb0b46afab3e0ef41ea90a918e91a66340909b0d4e181459b84b52461192e32587c721962d04af58c5e8c971a0484d8bc525fa1a9a16dcae115aa2b2c1be8aa6829b0bcc02f85330c96053412b860d0f6a0b5c3d282bb28da14dc9d590331cee099c7f8414d80be0bcc325853301b20b6c6228c3517ca2cac0a685eb2196181412287cf102e56dc65b42db8c96036416d8605166e2bec5a08c5d1635192e5708ad515962a9c62e8abc85b71a0435382db0fb2317c3e490ca8b7b14ccaf380548b1f531c56f45778ce254e221fc1d72cf510f6671815311b210761bd90db15a90df633693a285b745bc16d42f3a6f6017a156c2e70cd20a9e34c85bc846b12d4b0442058be2468cb1586fa81c3193c442405f81c2017c5e48baf040a107418f960b2a6e2b7c5d38bc30cca178c9ce8bb8840b038402f8bc9046a0bb45e58baf0d022b7c1798204846b038402f8bc917962ebc3408adf087a0812070c23500be2f245e582ed01c20d9c20e92af06fa0b74311937915be047c0e181ef178601c414488a30db6461a070cbc9120a038211ac05f17920c7c5aa866d01c32f2c586860517920384102c8a3230e1af45dc41b98d0238da070cbcb175e1a045e493a10bd2178c5ce962d1785017e0708c450372017c20e831f2b7e081456f405f81c231140dc805f15be087c102cc7b190617f42a78c4505ae08d463a937915c2092415380c52b6607fc2bf8c5f07b208146b284a517f10a9e2a78c83188a308c8c3870f0fba162c32591f717f108d616b858d0e1e308cad981ff0b1e572210fc6870426576a02fc0e1188a06e46418adf00be31ec5c382e70c1a0b5c10f858b0b1a31d42f7867123ee52f43168bf909264db461180c52c161c1438c421f8bfa1a0411a405f99063114340805f0ae242646119525244a1c741dc92e9055906e6641868116820e2c96787dd0f1a087c1b3841d063e4abc0dc82dd0c464de408f811d15be0df40f78c75038601c41448c7b2cea1634611819d0c1610ec25486ae8513182434385a129f2105ca6140e181c20dcc5a18ade81c30a24153837315be038417682f3087e0dcc56f80e105da0bcc332869f0f8e426c8c38c412746316a179c6652b2a084ca99960f0f761f2417942a786e60a2456f80e1087a0a9c21fc5ab087e17a42f585ab06e615dc3638acb2c16302c6d48c348d8f0b5436391f715aa162cb05870f182d1b1e55e960f2c1607fc5ef857b87b615fa2bbc5e30b5630fc16a8c58887f310416a8c5a854f0dcc1448adf01c210f415386650d3e1f1c21f82e7069a2dc45e28b78887f0a241b98adf01c210f4332869f0f8e426c21f837315be199434f87c7213647a48c382d715be19941b98c1f018a4374121872b02ba316a21fd18718810a9e56f866506e6542c15382e70b6215dc5bc443d8cca017caca84592132084c2d0960f0ae248941fa83b905e61f343c282ac85e742b434f85eb10f90ab6b2c93b309c50a9ea85951d05ce17f45c1428995be0384153838b05110a9e56f866506e6542c17382a705120b7c480824b0bd2178c2bb8ad517da430462c42a795f62dc430282d516f108d635387d921661f743c6870f0af6308c0ff82f318be090c11a421f96821a043f08c5e82eb0fa4ac14063996222ea02fc2d900c6017c10f817507c6133c2214175854e017c10f82dd02e90a9e10f805f02ea087c03185f300be0b04153860b10e10a9e29b81450a4a376c30694070355018e1cf805f043e018c153837f02ea10fc703873a854f018c02f821f070e05d421f82a71c0e556a153c21f00be10fc1b38adf01c20b04037853307ee0a6c268814b06320c4408e949f0fd60a9c06d843d17aa237cb0b81d5015a2d0c0ff8cf5055a0a220bac2c1015651b4874808300de06ac0a281c10a6e12bcb0b4169a7224b32070c67901c1017e0ba82c10d8e532410f805f02d205ac9d38029097a1fbc6619271029648e429285dd23991fbe29981c10f2505461d581510a4a527c211879b239905d602f837f24e20d6c3f7869b05821b1ca64821f073e1c5c68591cf02ea1e94a6c815315be23bc6238c8318c22fec33284b5106523be93882c129922b7c10f82890546329c0d38e0e8e2f0d6c3f7869b0582532426585330e2e203e226861e8e2f17c42318145054d1b1e9bd805e80c70e04031838505ba17cc02f821f0e761b1c38b805f043e17cc16e8063070a1cec36387732c0e048ca4f47738a6e353239dd3b307ed1b1ea4181ab059714dc0a2860b0595018e265838505ba017c56f821f0a1e14cc03195a1087f14dc701406386ce115c14590bf087e475433c8cf500c631145c38c5f0cd20b9c25a815d021f16cc86d40638cf2199496687cd0f8e1e1484d868d0b1636e4a7c860d2be1017e031841d00be043c984905c821f0b0403194c900be087c1cf810f0be21c5caad81758a6e383a087c063070e0e7c1cd82c12992017c037818d021e0a6c0a581030632527c3f58175126e02145a28e14821f018c1c3841d02a62b7c0878c8317962fec57186650bd2203a087c21f0582018ca64805f239e0e1c0378adf2ca233d41c582ed05120c8430681f711de042464d406385ba)) (q (ReplayFast.packedGroup 6 0x1f3c3ca92b5093a323211ac4b505ce0574153406f829a017c3fa85330706144c237806f046a0e1c82c82c10156398447791f30a562e8a237cb41173101be0a695b700be1fd41c185130a6611bc9d390591cc201bc47781f510063f8c04981df04ce2ff480c86710c4e52f2237c05f029a1fd437b8acb2b6e0e0c289853308de15dc36388ef1006024c60388330f8e1f448ae86bb0dd32c8c9ee46c79cd20e7c72b82a3035238122bbd5b70a660e84701927122d111be8368e7307420e7c7de902f02f60a8c8478f71034e3b1a1c1cc0518de21b464b42d586ea0924173815d0e5a0d520a6c3830c16017c16e960b05aa36e42c5846f029a1ba434c85770cf21c3c440815d25162cca2bbcbb318a62cc4173838b24e505362f986810aee05343638b7f16b61c1458046c78d025a2433286c70e56570c57c45778d021cfc33491010f761ee48a2909b0d4e16dc2c386b90aed1cfe34085510cda4e8c5de888116711cce5d984a3166111be70e912485ab582c16e860b00be1ccc16a86e90d3211bc33c870f06d622040ae8b3305b62c5a387cb09176a181463942d58be61a0416a814d0e561cfc5bf870f16011cfeb44837316c2371457c414d96b205340ae8b7c85ab1a0434a82d50cd2161c2bb88bb096a18142d982e716250b56340855105aa19b430293a316711cce86a83811c761cca237cbb318a62f9c2378b308e571a045ad8af50cca181435386c78a261f6c3ef87850d76210a2c3c6690a261a0493d92370f9a15043c284932b2644021c1c13100be0b74b05873316ba161c6dc858b02d2315c5bb8bb7166a30f4363927a82d32d740b48b99172e4b3433e85130cca4e420b4cb5d02d20b9c1d1867d0a2619a434687bb0f921a841c18c70874731bc64b873f096a057435083a30db105a65ec8bdb0cfa144c33481688b0f04c43998b5d2c16209462b8b7717d62edc59a85870bd20b9c125872b02ba30f2412c1310e662d74b0582dd046a20945c0886d16c9209602f82350c1649ec33687cd0fa21e1435d88250a26210e880858b2c2653e2412cc05104a2f62399c60b0d360944892843d0702229416095f28dd32dbc5a88af70dd2057439988428d332eb4594869918710b563408b4311020b5459c4b43977a00ac5cf414d96b22e5457f8373029915462a88bd6904b0b9c1b58c6f104a2d2211acbdb192e08d46384b41970247cc5b24b37a02a3f3c1838f0c965718147124b2382f6150a58fce3d06f20dcc57a4b1b956a45ba57dcc2122dd2b8e049802b153b181454e4ae197de024c56d4ac3967622045df48bb8d0215dc01582d517411d3e45d874e855b2ab41568b5a955b0dd41b58379156d15de2bb8bbe8fab2f6c57982e7049205741aa87d527b9200e4018aac91df23bc56e47f58fea16441bc8aac90072bcc4018ac2854f0a9c9ee4ad58bf20da414b4acb96962cf44368b1e95830ee41fe4abd803e1272553cf931ea605ec72b4a999f3a3d6478a497f9ca23d340bd8f8c92132b440158ac0920b182ca3691a31c2123be0498bf091b3153c30088168d2f009c1fc45878cca19b45b943598d0e560c2c383ef06b118de122842f0d2e18dc31c863d213e581231bc42f0d2e45b4a8a877f0c6e42c2442caad110a2e5a45dc37906f62a8a442c66518fd1d1e5908ac50e8e575460844758bd642c21b2c5ff07b61d643c684752bba0d92438c7eb24f6432c5524833a1964b349618abe8feb2e641ba8af28fdf2dac1ba8ac68fd70dec1bc8aa48e9f2dd41ba8ad08e8f304c1bd8ac48e7f2e5c3368c968e3306ac0939562855b0dac1b78aaa846b057462b8c07173219f425a823521860ab2387c15d0716181433c88810e9e2dd2382c38b02ba1da20bac5a102e91b6e332868c8d8f1f1c173815d21be5702295c6650cfa0b9c295927a8d3319e4440464b849a0b4cb07934103fe0d946344467a17e48ac0f584668b7b1c742ddd1272599163e33c92ce8aef2dfc4408b3a8a571f1c8ae87cd0d2614aa2a8cb9511022d1a233c5f908cd14ae25a85ba896f0de41b98b4e86a30d44ab2449d8bea15da20ed2390f3e1c7a1a9c69f0f8e45740ae852d0a5616fc31f872a85b3154425b87b280bf017c16c414d87160d4a02fc05f083a05349d842f380520f24ad0414d829a311c179815318c212d45718c830a562b7c35286650fa231fa20ec14d19060bcc57185eb083a311c02f8b8918c2486c3e787c70f2a4574b1e8c25093a1a6c09894d904b617c45c48ae32146581c2c592b50aee31da24ecc6119062b8c2f5921b0f8e457425a9384883b0534641841d15c60dec5fd8c4700be3184299849d17120dfc3a393b0893b0dec401441d80be490c0a68c4700be2fec63084b5190609445c4841d2a2510f62f9825121aa0b741c085bd052d10763e3915d22a2553216dc66d093905360a682db00be49f492193b102a6163c20e837b188a2d04302843c883b1074565458f8b1e1a643258c448d33432c32587c72cd230d22c7cae115aa2a64302916e883b2b8454c860508390b6e33c8ade841f1814015414d80be0bcc06c814d0be20b6c1078c45186a17ac6d48c0b086a242459586050b1d083e02f82f305b605342f880d90d321fd412b81e10c1a1ed416b873f17761e9403c82bb017e00a421493ab041e2b7c3638c5f2caa308a363c5eb2d12372ca63469985e6) (ReplayFast.packedGroup 6 0x144c34882e70a86150419a833705b206d4208891f029a1ce459e8163072a0b5c80f414d8ffe1ad417383790cda181c12586432b8205640ad81790d620c3c0ec84ef038e44641ed83df055504c65d58c310a563072087c01900be043c1a483790cda063493d87cd0f8e1f443c2915d0d7658f429b8c6f11fe240c33e851322021a4491185430a82162c19a833717e206d4249891f26f647dc39c8add18ce0e4c123907120de414c1de84cf073e1c5c243410f86f219b461888e111ba19f428992cd0f9a1f443c286bb0a86150428f9201183901be5d2927b0f8e457496c8c0880371a5430282450f010066037814d0e9e006c00c8aa316e62dbc5ba86790cca17ac71283530c0a2d4437b8af6803301bc0a6801b0e9e0bcc0988679003212940ba82d5021e1c3c06282d721ba33946dc95b304aa0fba087c05f00de05343a7801b05e604c433c801902ea17c421a860b0d361bdc70e85df0486096c1808b330c0a1a9c3ee87950e16127462585e703be043c85443018cd219e493d85eb21f6389491b87cf0f9a18fc30285fd0f2a1c2c3c2885110aa2cbcb2e962d165a4ad48eb8597147a0c2a0bac4a5187605d471280c505ae33942fe8db92b6630dc2ce91708033017c3a7801b05e604c4334867900320e1c1e5869905aa1c3a00cc5330d2a1bdcadb817500322fa45998093085a17b43028245196e1e0200cd27b0bd6389494592370f9e16e430285fd0eae1c2c58b8b2f10960064aab849303be0b14ad18b2c82eb30ec5958b288263314c61c813124f61bdc3e787c70d7a2cc43ca915d230e181489b8c4f1636054c0ba8be7214620a425296072b46162c95a8c4885e72b3c5648ad10cf24a2c8b7815d0c0a2abc37b8a948263314c61c8bb30cda17ac1a9401b8e9e315c5bb927b0f9e1f4400d8c3d16ee49ec3e7870b0cda2b4c2f5813106a62edc34d94d90486096c24e8c4d048e077c087c3bd0d5e09da00dcc3d0eae315c56985eb0a662fac049844b247658bc1de8bb709261bdcadb801b166a398465b839f048a205c1528e5680df017c0378681029a043c17983010a260df41568b7f096a48c43c3854302fa436c30286f716010df6b4487ea86032e541bd8aa885e7043c0a6806f00be1a04179837d070e0c045ad8b7f0fc222fc580857117210c06289868108d65a2433292cd06022a9443f887b246e1f341e585430a821e14220851e86fb017c037814d021e0bcc289868108d61bdc1808aab111222345bf8b01096a181412292310d4e25ec015921d21b61c243c387db036a06cc2d7817b0a821d9c13b827509d60884201919686031a04b448aa516562be2179c681172a2df4107cafb096a21a2087c14d00de017c3408695041e144c33482f306f20dd456d84b524621e1c3dc85430d2205f4180810e85e70534179838700de083c334805f0a261a04235860b06fa11042f8846f0aee12d411a9231115a22a42c3c7870f72238a2bbc4a51586031416b8ce50ae256cc1ec8e9b18d111be33485130d025a2493d92370b0e1f343e385430a820b5c3c2909b036a06cc34686910d4e239c302875f10ae216c48f437d8cd2144c340853320b20b040558e6106fa2b8411a8ba101262ada1bec60b0a261a04b44837d018a0b5c9db858685e71a6c0a6806f041e19a402f85130d0211ac30586f708de110421a85f11c3a177c12e825b0aee1b1c25a92310f721a342c58db92c0e39f41af82f28d8f23ec47e8b3b0c0a1a9c3ed87df0f0a1aec47145778d3610d43058e1d0be2177c12d825d0cd2144c340927b0b0e1f349d487852b421a342c583c92c0e3a82237c6690a261a04adb846f096a5a2491887090f0e1ee42a185410d1a1a440da81b308220cd42bb86c7118223148cb46c795c600ac2f685b90c0a09d44358867240915de54e890888df14cc334837d15c22cec73b8e611cd239cc302839f0d4e395c3ed82a30f0a381434687b1034e162c06d913286fb19a493d92370f9e1f343e385430a821c2c3c2909b036a06cc34686910d4e104419a85b90c0a2a5c58c885710b64814aab420f86fa0dd410783870e7e03141e5843505ae43742528db92b66095446f83ef893a45c21e5c613018a14cc6d78dad05ae40649db95b32b124eacac2420f86fa0dd434d860b0dee083c21a84a50be238742ef825b0486083c340837d07de12d491887910e121f1c93d849d19164ad48eb858b058a036a1becad906fa2bba107c68107960fbc25a92310f8e20cc5a3820f18050fbe6368b2b16710f2e56c8abf10da2bba1d1c373153d01be0a6805f00de2e644428b9717020e0e3e6867d0a2608f63b3917280df017c0a687f500de08f40b4858b1b720b1416b82a70a260e0c3ea852b24f62ae458a87cf0f8e1f442f582450e16457435d86e904e90e0e3fa8add18e22f0443882490f9e1c2c8fb91d718cd0a9e5ec82e7074508f602f814d00de1104098846b0d36536437b838304ba096c1af8029054e19f42898669047a49ec3e687d107961e1435d88ff1206238a11ec029169612743c98c8f07b20fbc64a860104790f2e25a87c70db24574172921527b90a9e09894d9048617c43fa8c9715e20a9c93d858b0f9e36e438582c51cfa475cad083cb19190e0e34d87f502625364b03825b0b160a9c33491010f821eec3ca87c90d422bcc95a849d191d0a9e64b8af1217a))) (q (q (ReplayFast.packedGroup 6 0xe7c140c44307c614cc26b8121ab4214f2082c0a3003205c439d80a3003205c41d5838704c214cc220853d08d6381cad084a509ae037c031813707323264113840f059e4a5424f40a3820a13ec00c853d070e0a04090828f00d2039c07980a32766141c93384df2d0e585a147c0190a7a182c9d9800f24ce1914a6c95f28243006429e860b070e0a3c25d853308a2028c9d9800f274a19146804105803205c41e585210a4613dc00c853d0c161e5c09080e701e630a424688f7086a14cc67d84d30209048600c807107b633ec2688121075a4fa21edc60b0a66114422b845d1b72123411c946d2c2250ca1e5c01902e214f425d80192766141c67d800f0a66114422b93a52c2e19149a443a39e4a06147d6439384a248fa1c8c3d50ce2138a09bc13709890df66778cb286d7061473a4361880a102c821435f8b021d2a082c4f902090cde1138974866b282c8fb430f8c2e025a0bac1751e2d0c2e6dc85f108a653048864019825a0062180c5f1094a567c36f8db885f70a7c74f42f38572583ca364135827a04d478e42e59ca63d3c0bd8f8e85b314fc7a8817b1ca901be037905a85ab00f415342ad8be21e6c23142a785464812000c02f005a00047098dfd059238320b4c4b71d0e05a2141c281051e177a0a6ce61029a3d7212dcf651f5605ec73442359ee239cc0bd8fbc826f04dc70b817b1db504de0c281791c55038e07181370469078609b81e0848f0ab455683a2847b567c6cc8462846b3e6c0f0c13502723bba0edc405081641d20ecc92b1df60c0c787416382c640ea0e3c01112c905d67cf81851cbd05ae9d3965082d312dc5b541639e3a0c1c7f041599ebe3c840bf8e6282a3135c23140fd81e203f499d414d82fe3c7a098c60d2a81024e0ef85e704ed01be82b853f1f45016e88082830f7616bcb1340198032016c0378b6716ea2ddc0988b5106e6024a098c05b003201bc5b38b7726f62dd43a780938b7a2dca037c05b00de00645b58b9923d21f648a2963d16fd01be02d801900be01bc04981311c3e47a43ed87d90f0a1f249238b7d16f619949b091008263006402f805b00de024c449888f172e19f43328513029a2d7409892cc829b2e5c332867d0d260534442869d24a216b45c082e5096a1904b1e414d8cca144c33e888f112604c63e687d10f0a1aec88086910a82150c208822b092e06cca2f409388822db443a88790d022da43328513246e15042a1851f0f7648d43dc406f8032017c02d8093029a47a43ee87d90fbe1d5c3e486bb00de2d8c33285bd18fe0dcc5508131169905365b28b970cca5902049cb6d10ea21e45af8b690d0249dc33285130f9a48dc2a085430f0a126c24c81b322021a44115945e80df17a486c92c30312435a02dc01900b601bc6098c5718a61c743ec914501262ed4b1b8c3a8127017c609809318ae314c38e87dd0d2a180c0a68ad1187610bc48e81532cfa12743e98c4b2ac22cca0a6c60321aa30ec0a9810f885e2472049cc5718a61c743ee87590eae19e43018be90d8a454c8e9850f15a202b421e8bb511024394599406f8032016c93d87cf0f8e1e5484d90df0126043c037871d230e313c39995bf08b22b3c2c592b52b2a3122087d27b0f8e45745db8c152c6e30f2049c05f24f61f1c84d8379021e024c0a691871822303c70e86790d4e18142f88b212b4a095c0f082d726861dd2049c05f021e49ec3e3909b06f2024c0a6cda90e3a30e2049c05f021e49ec3e3909b230e1f3c385875706f230445ee8c0f0cf217a409886a7158a1d1c2dc85b701260b5c857844903be124cad18c0c821f49ec3e3915d182a043c5f5814d166a1f4c61e8153277905369bd8ad30c6230f2087d27b0fa21aec3e7875706f217a43e582db1879016e00c805f021e1a0402d814d02a247a43ee87db0fb21f7c3c68785228a1aecb1e815918da19a428991010d22162c19985f102c60b5c5d884930a8e06b41d5864b070d058e34091e90fb24514b1e8ac282b347a43ed87850fba1d643ab86030d020564334851322021b142c58ba111022c7422c8bff07b634da0acc6030d021544601915323a62bbc05690e482a31a045d48c2f06d619a411a8c1a829b006402f810f00b605348f487dd0fb61f643ca8785228a58f40a88c6d0cd2144c880858b0a6e47dc9bd8c6515b616348548c69077a1a1cad58bd1298602ce0e080b282a347a43ec91452c7a31b428986c517dd053602f8681185e236c46b86690a2605342208c1b096a48c42c3414d97c204c456395b7012614dc2998e7682630e0486a9251087a0b741af816b05f6197c16084b106c20542087c05b192e006402f8c330a2619f4638963d047a1df202dc01900be1a4c3368379021e1a049d1923724f61f343e3871b0f0a426c86f91e9230e1a9c35585b90c0a05340b1851322021a442a185410b160cd419b81b5082205a417387ff06aa0b640ac815b02f20c3c098805b0d7e1ddc35981db0b3505a64518459160d058e6158b2505ae168c22c82132b7e168415c8387103e02e40f4414d8cda49ec3e687850f9e1e540c683491832144c88086910a8615042c58335066e0e440da84110e721d442cd87fb0d8604c6b32884e821f006402f810f02620de43368693031a49ec3e787cd0f8e1f4488b871b0ece1e148ae90df0d7658f429b82a7178223fc48181690cfa) (ReplayFast.packedGroup 6 0x17c97584d31c85034649b80a30cea096c0d48059039e2a9c0c6805f0a6e11ac23b8c911d2e08d429f9691058d01662fb8d7719d601642e885c90999020e0d2833881030b842574035873e00d202cd6170a6d00d6040805902a200d4a3680a30cea020c299845b01a235dc8e840d1806a0004040853308ba028c33a82cb0a6e56449d2402f805e517a040c39f02a2000401a80590102020c0518675025a048c3b986d52b2230042704083834a0162040d46d2a6a02ac0549505003e0344032806700d2028c1cd90dd1532551c17f812d05da017c292832103c2390c0fb82cd2b460854262405982a200d4a3680a30cea016410c853308a214ec29e84bb0a8e4e9202cc00100b2020429e8cff29b10206051803506fe018e084816c80b3054401a946d014619d40549505010614ec29e961709ee499a01ac39f014601642998035000206a470580630c9a01d609681232bb60c0429b4063a9b20f6a02cc587006b028c01a815100b2196429d85330a7a0e6c1cf81211b720c841ea84db21fe44ba02cc035000213e4299403581460dfc0b883f68003028c0a886750b96176c2e980011f32025c91f958900d2019c01a831900b2116c26385731ab216a406d4059814600d418881510002174c2ed85cb2b12025ca3685dd08be1324284853710c2123201ac1510002028c2e985db0b963e641bf839b05da174c2ed85cb28da02042bb86510acd00061cf80fb0a36176c051837f02a219d4000831506220c6426384cf0cc216b4224850901460bfc02f81a9031a176c6ac84d7065e018c15c88b301a62e1402c84d512fe126426f803506c20a9a01ac1b30a2a00d46c08a9480b32e1445980d300b201d4086862505ca408ca2f82d91799043649a8bc728bd01d609c813d1f21018ea5183fb0836036a02cc227170a018c312807500b204f4a2f840f03b501d60cc813d09de3e94a2f4063970a089c0318059027a0b34a2f82a31add0166113807500b23a54166406383321b7441a40018a3604b41cd851b02a2028c1bf80fb021a0bb40d480a30642072c1cc8063044e017c45e818d0ba6172c17f80d30002126c09b824104b20ae419785768483089c12f8073059239ec29f8c990c4a0df41f0868b114e21941c58930821b174c2ed85cb014614cca6e81a7021a594412f82b904820f6e096853684830d04190822d21fe1294ad183da81f70e7c2de80a30b2e0c6418883150a36176c1bf81510cea0bfc279851701f5073e28492b881f72a9c72e818d0bba174c0d4813f0a6e096c0e780fb01b612343b8909d0b4652820e7c0d3027e089c2ed862508f612ac2548d7d193a01c40e7824104be0cbc03984c9059222cc6b78e9528bd13ce2ed84f30b3517de279829a8b7b028c2cb837f0b5b176c2e585d31245166e2e985cb0999165e28d8587834a0fda2bbc5db0cea0c8456686608acf17742e985db0b960bb437f832f06420ae47244339acce028a166c227059a442419c455189f6126a28dc5db05fb028c28b853a82a30e1405141358a6617e40a8410d8cb20434af440a385fa04d42eb865d014624b48a742fd85fa154227fc3751465115e30a861d01010bf6051813500320bf427f845708a2146c34d93490f6a59f41cf839b226609741c980db00d201942b396170a79159e28394bf06be00943d583f885fb0bf42a8c51b2146028a27fc0a3026a0e0428d855085fb028c1c0851b026a1a6c00c9349061e59f42a885f10a7a1ab430596070daa10d417e8d010842019c29d88c709fe15942d44551ab6a02a22a3c4f72c2d146e09a80a326f654d434d8019087a0d6c27cd4d90a7913be29f8e6502f63d820cccfa91ec605ec7334135814604d40cc90a285f717bca9c42a7854e0bec9024199a766066226fc0751d5d135672d8f56833300641d0813507ee028c899853b0a660664090449b9bb6026a24cc21b0935125ea028c9f1a66062c6734135826a028c34d84970a66006400183bd0241125e24b96470025125e9e680e0887b42ec1d9c1092629066626a87a6826b028c09a80192a4244fc34d843d0a6617c45c5413589de0ea42778497014613e485580a3074e591c36881992612006493780a3274e07d489e81ad22be137c1ae83bd0ba61e7c99980db09c249ac2c5867107620ecc3a080d1026a1fd406c80191e4612641c7851b0a570de41bd89fe8a37006452487ef112e2a3224cc49906f234e457e4499963a2c9c44b8b46826b318c81e81351e3e406424c8d7d2d364ee227cc01909de49bc89e87a289df125c9d98cc2892f4ecc24b44d385923a5a24bc0a306b61a6c00c913f087a0e7c29d853d0976536429984772612138426f84970ce2010c084879b2bea123223bc4770c3d13166f486eb053e0a8c0bc8e8c897b10042058dd2896f0c1c01844b186f20dcc513449b84423f1a03ac2c9089e01d47154499a0aa103c82c4497a4d6108426f44878822103c54d406b80ce01ac9f1446f9c0214ca225caed001d11261e58532887b182c29e4391897a0e42201c2910ace0a5a1f7c4d72b3d0f7e007933a81470064051853a851f17dc9d540a3803214f405183a9227a49bc1d08171051e4ecc3a085070f4603a4b0b8435199214cc123814c87b736e428d95a08797568426b955a851f028c082c0ef0e81028e00c8171014604141cd8280820b028c00c8171020a)) (q (ReplayFast.packedGroup 6 0x8d412f887d001210340a4855d194233a416781330e261cf49f2400984be35846828cc125c60884004813300ae23b2072c55310fa15544ab896912ce163497140d380a617342e282c68157014c327865d015608dc0e640ab8b8a173402980150c5a02640f08003077a175c2a98295121a0e6c07081990a6611046dc85c1038e375a029c6250596154c2aa8053047216a4213800e80a7014c18680150bae171414987c5120a020c04ec5d70cba0c343e283630b8a0a4c055946d0646000c1de85cd0a9619542a985550c8e0f7c213932d13c6508c1198957132e26444c6898513120af41b88db712dd014e1cd865d0c9e003c2138548806b36d46a58da31ac23414694800d0332088c28c4015802a00d407a8740806b0054315803500a600542ea85530ab2027415392e5026a10aa04ec3a5002901661388cc0806b00d43158014806b0054029803500b20e949eb405980060ef48e280590cba154c2aa8323074a508c3f689951322264c5e7858d001a06646828d6104c6368a02cc65d0aa61564051849725ca0c8a029c39f002900d63138015802a01641658105002b00d426781210756005409080350bae154c2e28555066650341498c2d00a608641018c271ad208d412f887d013a25ac4b489671236491a04ec5d70b8a0a4c2a98c27046a022c00680d3031214cc09d8cc108820f1a045c5d70b8a0a4c00183bd0aa6090200ac121006a19742a985590c4a05b4072811101e204dc00a967f027d005607880e50aa6162c6668b8d2782075c11c809d0116154c2aa85a908360984072816d000600cc00a941f1a5d04de2aa8553000600cc32e855901460c74b3f823904c216a4a13841b026e072c0209119044e50bc69841cb9b4e34ea088c11100690546451896706e227ca090c035099e00d40008003077a193c2e6865b0b8a0b34316805307360b2410c81510a660f2c09087350a6d05460f080f10396000c01983bd0bae19742a98ae905fe0c6412d80e102a224343819177032237046dd868b1b250b3601a862507360b2437c946d0597259429942c9870a4eca0e7c65d0aa615640e781fa858f02643164035806a003a0e7c1cf21f907360e6822d06610a161428db0854f197409f42858006154c6fc8cbd116e357a140c5d70aa6171414a872910f909ae6c38d710542336a132c0031aa615746da4263844626ea12fc26504d6328212dc003077a154c02096a30fed076e18c81fa833304cc0cc41cd80060ef4327865b0caa154c2ac86472d7607320ccc13919d904fe18e93b2813b277cb1d89e4811702740458d31044e34ba045d3df2882047402881db0116063c03d892708d606dc14e966f0dde5acc36b8d6b1ace35b204ec21d043635e200ac16d000600cca208015027e01f404e877103b60664aef42419a562f3c131887c846f000c1de864f0cb619542a98647046e0c4c0e642358006154c6548d53116a36d20f0c00d1a5e037464f41db998e335c29f8cd8839f000c1de85c50ab208dc8f240e5801a34f40728d2e839712f400140e181c216641108d5081e303c46968d3e8333010401e8cd482db000c204840b1bb9054600180330d821c9c19f8d790abe446209bcd7b1a1e05f4697410d84720c7207dc64f0cb60054a98807d0a1a35ccb3740d381a634fa078c13d027634c2070c5991af1034e65a81891b55020e63e94171a0e0604673406380c6069400080a301a6038432c80a90a66020c1a080f081c3034c0318083025a028c0008063034a038433a80fb05da131c98880f110760a14aa440e181c233ea069c063034a000405183e3088604fc26b80d30a663654040834681a7018c0d2800108860f8c26384d7014619d4069810d0be20f2c29b85070a1210dc33082f1087218ac231410d8002018c0d285330885034e03181a50002028c22183e3098e19d441540638002028c33a80630d362134280873080c70004051810d00c60bf42e3853b015214f429984fb0a0e129422d88f701a64beca36923d08dd04360b8828081e303c418e90fd050a047c9d48335003e4b92070c61901c103f618b83aa81f7000467d805509a20b0429b860b075a57ca070c0f101fa57ca069c65701e219d416e82e128da4ea447b8d9707ce4e9408f8b0281a30084a5040a99a4a350a041c0011c9a028a018c267006101d61b7837b148101ce1a0883a806b17342e28550800300d4096853d006a028c1c280010caa13ec283800f01c21124a36821911e900d629b80a30002193c2e685d50caa01cc0d48035072e576c07091c72c0e14ca039c0010736028ca9883850c9e19742a9889080b303dc3a040018742000201ac145038251fc246400182a2028c01a831506220c6404180590002171c2e7807309ae42fc1cf80a9035201d410c862d0c9a04b4198853722e223da03ac1a900e902a629d853d02421294a36850711ed01ce32b864d0b9e171c05183190cea0e7c03981a9217e01d4054862d025a028c29b86d522e2576a054c455094a13746bb853680eb19340518e0b00e901ce29d853d0a0e1b52000c0590002536405185170a6d016604180a3006a0c6418a8151073e01642998d431a46362449b8dbd089e05ec66e92d119750166299839f0106028c01a831906220c5400081510cea24dc426818d01a251b418780ab01520164034802100e6115ca5e83d72442) (q (ReplayFast.packedGroup 6 0x28ec2f782170c1a095c3da82d723ba0aec5d895a303fe162c3d78a7686d3116453b4361848a17ac4a4837b04d2291c1b08a6886c729ec56f8665069219e4465928914d10bee3388029079a0bea1b0c54d048a1e5438585e52152024c52883bd0d5d0d7602f894886af1b8c3788a8086a7106c1af85810d2d0d1e0ce8240867f0424969433d88f6489219dc53f20950ce60ae88ab107218e431f86a52a2216fc2db8356866b423c0009058862f228c0ae815f1299080601093a881631b5c36482010161091e3098611221903be12380ee86271a4c23a42738bd60ba4386827285e316748e093ab2979004e25a8012834b26bc189801917d22f8c2998317034a2e6c1b9832315760e14178905c86470dcc87382492d060d543529672834b14cc4d7831300322fa49d8837f24862aec1bd81a520b90c5e4d783130032054c0ae93b117350c560008f74862729145f189af17d22fac0708be686230e341b683bf097e1f1c3ec90b6861f1dac8b9430d93020c064bc898312e24d8c44193a3127604b44bb42fda5e216a2178c19f00c50ba62f5869e85cb1a0489884b521990b6604189d10cfa27e2077c0ef1d1d0b3e3329392813b44ac4d6809d17810b36305848e8597180c31b42c9871639120c4c5f303110b1e21d83ed00510af6b57831c855f11644eb42a7844e498419e429b81da462214cc15702ba2902001c0032b350a56001880e80c7000c031428380060a0a149c003061d0a1e0018ad4850b000c20e428180060da213ec0031cf909e60018cce812f000c04b42718006187a135c0030dfd0996001948884c7000c13e425f80061efa12dc00311c90906001884c8477000caf4423980061c5211bc0030a2d08d600187488467000c5dd422380064c4208bc003022d08660019124842f000cad24203800653720fec00329a907e600192a083df000ca9341e7800613220f0c00329b10776001866e83b7000c38f41cf800612020e6c0030c35072e001850a838f000c9a441c580060ba20dec00323cd0666001910e8313000c87c416d8006177a0a7c0030cc1006e2f5801a829325b485e8998827f0d9c851413786e60d4a09ad17f12a904ce306961c8243048427f8a0e824300642954119879a07da088c37f0e6104160c6930281f7055caae8bbe81ab0dec06a40f58bd617a44ad40f18dc22552077ce4712b20db44ab40e5933e0db44c540e18cf21994852952c81ab0dcc50040d3871a0e3c58840ab94da0b0c50d409d82ae235204cd0c7000603ac157408b96920e245ec40838cf24af2035c6790d02298a02cc059037a3d040ca8e9880b306f47d64057874639aa029c2d31b91014613c89d28027004cad7404f844e046201ac0d5124d005665181fc802716d42d940118d0613c2007cd1d19f500362f5856e8013088c42c40038006003c0a785cd0b8a00241d48ddb0c5a4c8409691de8013003c001814f061a527c0968cae8007003c0048003077a004c0068d030536002427d8df2801b00240078013029600546fb8d410022108c315804f001232e4001800f0026052c00a8df7081a350400680330aa615646c38149006a50346ce813900a208b46b8803f22321d8c13081db1b59014600480130aa617142ac855703f207dc08e83190f41013e006800900060ef40798e812792520ca8280711a4211ac66d8261042e01ac0f7818f25ea0bfcb5581e71ab900d60048003077a5aac14040118012003c00980091bbe052c00a8df71a82000c2a98555006a37cc9ed8dd5009e12542228cb92782520c00888f503b9013e00183af0012377c6fb840d001a17342e283c10c5a1cdc3a2875d0d9e127c235846d19b64634a418d210b2632e201ac0091bbe37dc00185cd0b8a504c3168035088a32e49e08287047500d656f85530aaa2fcc2c68bf4802b00246a0800d000600cc1de85530aaa2bb4186842707ba361ca3c88c3042e08e46ce8d71027200fc01a9119240a0054394829d04d60eb4a0340358012000c200833b1ba900560048d71007e361c001803322324814130872925a209aa008c009000208ea007c04f001300241d289288013002400a8003001e00d40a38051099e14cc22083a7089212bc00882171b16367c65e8ded1bae03740e24051801e0b2a01ac009006a0144a0683aa80a300d4028800f0bae171414b8015050900d600485530ab200d418c82c903f500d600485c50b9a014400a862d099e0e6c078800f03c2000c070803480a3003c02940358a66112422080110b82375a007c5cd0b8a02643168009001e03bc0a383a10aa615641d382a72cfe4f7ca40811d08dd003e00484cf013217342e2862d002a5004004864f0cb603ec02f93b30a1a0474b3780511ae5002600483a9006a175c2a985c5001e0a5c02b81cf184e08d412f865d039e0c8c2eb80e506ba091a02bc00f00a71894165400f8b9a171404c862d001203bc01a80150bae19742e283a721fa4f7c1498905001e027400c8cae806b0e84004c03500a6125c004844b0cba154c2aa805727ae43f4a1182991322264c4ca8957132e09942c680592c75015e1d28008806b00242a9855925ca014c225865d0646000c1de855500ae53cc10c808312660e94a118991132626543f6858d0069015e16e800880a70e7c004c0030066175c2a985c500a602ac0698297092e07840e7808b184e) (ReplayFast.packedGroup 6 0x80632c81ed90e616a207ec6450cae034427183cf094a03f42e785c70c5a04943cb40fd894a191432b80d109c6081484a853b035223da068c4a50b9e171c06880fd0832027c84a83f90c5a0804ad040fd89fa034625288f70daa51b4703409fa12a528497095a0804710d433883d523ee008c04f865709c65684252890528da03f4b0b90e909ee034204fc3d5013e0194ad0923f03c104662fa867107aa4e7c85f88f903c1027e2fa867107aa4e7c8fb90bf0232567c04f827f03c105260a489fa813f0f542fa91f70ce24e7c04f8119884a129c038409fa3ee16941ea85f52b3e42fc0f680230ce24e7c038809f072203f62fa959f28da10d416085471209008e2fa867107aa4e7c85f83d12b420464011946b16060c6407e411980ca047c55e90e880bb099c02e4027804e0462164c32d020b0cbc08b40d993ce0b240c689e5063e268c56f8105071e0c349bd93030586258c06c83cd13c1041656f831f134604144c792c713ca1f643e490bd29a5041618f89a3020a0b221aec6750ad607b4409431f85920e3456f92c705920e344f28adf0cca19e418f87d921661f24487896326f2569a18fc34913ca263c18f952885930d7409681b88367270495b89f2835b241c22c9099025a15c41dc9522831319940d691010b16062433e851313ba1a7418787d0835b19943dd91450f92277492b86b8831317a42f189b523ee27ba078c01b13a10396302830c803727344e28679139e199487d92890c7a149c0a980e50126057c4cf80f1034a006c4db813f1b51006e2f884350c1606cc0c4830d0036257a078c6790cca271494480e50126057c078899e81cb271407281a5035a44844db918726be272c30282358ae20c32078c1ad01e226da072c6790cca4a240a990fb0c7e0df44cf82c9061a0b5c072895f0bd60dc48a594c7046a26da072d60b136e452c6d485e306ce03949ad89c88593267c33c930512020b24072895f0bc643044e4437d8fa64ec486a830d1316257c30283771c4903c64e289cf2242461c9af89cb0c0a03c211ac5fd0ae2272a0d6c9c5138e10b42358603021e225c1be84950a6e054c0d6875908e602b40c781ab012500361c6800c845736e40f082c5048609ca0dac43108661ac20d9c435046903861868b13083a2c34588866508460bfc0708b090a2619f442488450a8615040d981b5081e1f343c28691220208ac5ab440f962219942119277248e31fc582840f161d10765868b110cca108c0708b090f161e243c287c92202491c63f858b083a2c3a211c30d01c22c2458584b516222c3428980190ef22852070c0e1162510769438a9281c32c545888b0b061a03840968a14881f430454940a181421e82206c53f11d1102e31c85288813130c725433b86763e7a201c68904d51006ad8863f071a49fa134d10125d2461a0f5c12d012503766e88f9501ba39020eec40f0826420208dc5d30b9603b40de409392a2046c3e3895301264df44a6409383d60c344a881dd127217ac08d87c721361f3c3ca89530126162c2ce894f129619942c792b50ac2511c21f893c812756ac343895303d60c340ee893912a2240449f8093050a17bc9d5856c8127254c0ee893903d60c344a88901127e56ac122860502361f1c84d87cf0e161e544a590ff2cf624f41bb8269012642a44a08091077a56844a1871d129d07ae4a381eb129a25440ee89390bd6254c8a5894308b242e420041eb92a625449bf811a83bb254408d87c72136254c8c3894d26f624fc0ee95bf06190776302925e8237046c4a09277129d046e0dc811b0be2491c4a581eb2346129404781dd03c2071c6dc93332b42253c33292cd251a0d9c49c9259080507ae4a1894f12a6491c4a586650cf21c743ed8785259a4a3449c84670ce624f41b6937b127d046e4a7840912a6199433c91f9128219c48fb83d5217e58b41e8858b0b4e25342fe91870fba1f6c3c687850af21a341ec850f0a7a14ec21a95a1094a4744946961712722b9c0f5811b1c011026923894a8803162c4a2405b8cca016a1f6cad720590cee19d904687c341bc29f906a87bf135c08e891487270e4c99943dd8d3608da191c15d06450f5e08b90fc86d73efc1b58f2c879b17f4ae743c780be06e21d7c6792a150e8e12288d8821f180c08743998c124bc2180c5eb05be0c0212fc5150a221ad20e8c1d115520ebc1d141d196fa07441b38b97132a00641cc86bd172907461d78b5916fa07445ca8b970bd6452c5b4825f15fe18148b5826c87831cbc3ee91ee875f2e548c08b7d075e28c42988b96875f00644ca43a3a6f62d621ccca310a622d6451892a9230e2bfc1618b8e872f03a46e1437d8efe1f748644369897658520c3cf411ebe061c1208ede86c7232c68a4361aa761272174c19909ea550a0dcca7d03724dec51d894914f60dcc1748adf259a29ea174c94926f628ec53d837315be1f3c3ca82e9145a4de43118a7503ae178ca9782df0b1616341b48a1c85d31f1c86f909b14f64dec51d84a3143a56fc8c38a76837328241b18a3b15be29ec1be8a7506c228744a4837b0cca0ba43e787950d360b0c53b85fd2b8a06e4516823714bd0d8653a8a0912920dec33282e90f9e1a6c3028361145a0dfc12092ae86fb28244a48a7b06f62b7c2f5837d2ba628721beca09129229ec1bd8adf0cca0ba43e7878d06c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd74028413b8406074c66f816c80f7063403d82dd29e60ea40318533027604fe1cf85c2827717c4a90876d0206135c98a8775039a118a03dc3a900c601640c683a900c60b5c17180c7218e021c2998d5503c101de1f08fac801b00344ee800d00ee04fc03d80d913f21a6c11b818913a101ee09f80e500ee003406c896d0b2205244fc87cf0f2a19b434d838313a25a4c4f781df2b8a16544fa858b045611644e18631061900d603d813b006904fe00689fa80ef00344fd800d01b201dc09f8b9313f2270c00d8151012604b44e841518cca016c9ce858b23ee366a03bc077027f00344d64077801a25b406c83710232024c4fc92cd03121f3c4e88795097614d43f3807700465a544f792b5046e039208cc24906e2057c87384a106aa1a9431a87d10e85006e0af92cd21ce1f1c8ae84a0801b006c00681510bd604fc1868119229605844d489bf0d36095c0f041618bd6452c33c86652d12058494485fd02a645fc4ce86e501e1046609f830d1342276417a86790cca4a343e687c70f0a426ca998118827f181409f816113b104fe30285eb04da054c0b089a9036618bc09f8e24836718140b093a3251a27343e3812d21364aa404941618cca245c9af415192c225a44ac86790cca5a24852913712be054c096969322fe024c6cd827b0619006e00689ab13b6006c0a889f70cf208cc214956f24950546006896b00360c344fb89ab13b6036441e87dd0f2a1a6c0a889cf09765a4c20189ed01ca179cae292b50596162c0d941518cf220e403cc76b096a144c276401b81b2276c4fb867900f20c3400d8605139e4d7c289810f861e1f7a03cc9f7001a26ac34d89db04ae17c430681e100f227048a78153021d006e186838f03d5003606c800d13b625ac12487fd100211040a885310126073c41e883907821f6435286bb0e1642cc1a8834f02c218fc31d82eb0a5206d42d786cb2cba524413a8277044204b400d825f061d073e00689db02a214c404981cf1382595c10c41cf87160c3400689db02a214c40498695025a15c400d8023190e31444f984b513da17f48c390db0fb60d343d9866713ed054600689db0692073c1c5838d06960c34049812d0036595c86d89c10bfa15c40a841cf801a03644ed8839039e024c096801b0d020c3c28989f6839f20f43ec90b310721a94200400d801a073c4418093041e0dc4096801b2d1225a2107c20f043304b4078420f8d02083a0e7c96113720dc418090cb0f8e426c1df80930ae204668c389d6801b180c08c896106e2003471280930d0204b44e24119acae220c0f580f081cb04644c28999131a03944c48603132e220c8a6914b1b52024c4c391470bc60d9c077899105ba47dc2d385a503a2162c40f90d1055104664c680e5131226644cb842f0c0648748a5898b0bc65a4c4c840e593322634072898b132e5a240e840e5931a26640e78535012603944c28883132d03960e7853501262664072869b132e14cc21a860b0466086418681192551073e4cc80d909761f9c4c9846b0fd21fb40e881cf0a1e265c8c387df0d76150c2a0867f04fd073e4cc84bb0fce264c8c387dd0f1a0394344850d07b21ea4b31858b132247dc29940e581ca1a6c4cb8985039e261c4c689991106269c89080930716461c11a41cf81ca265c34d8985131a266425280d9011e220c049853503a25a244c540e5932e26644c680e50be609e44c39121156a461c35389930c0a0c340f7824d21ca0b4c89181cf090a120ca418c932b460c9213cc0e50c16129421a955b075a09e41de94f90b1634e4688899081cb26344cc8299132e07449af9689131603944cc91872172264a14cc99702331f643e4898d248e44844c88119130d09fe33287db0fb21e143e492770a3d08d611a899284fb033430581bc840b401480f82a11d7102de1c280b684031fd474441d98c4209f20c7c67103b10606116818e8243006409040ff830203fa0eec40503b9046e2ed811a83db035c16a41d987a6282c2b541a794860db4548419b833622841c58a1283370e341c78422831f20bc19281c907a6167c64440d383b2222a045c0d3011501d603a8a0e830712c404941438cf20e2c2dd92ce815304546918143015233740a18d43031e176c2e7869b073e36f415f8d89054628540ae8a1a82871a6c66e85db0b9e0ea41d08dbd1b120afc6d7819505460d2c50a4115822a060c0e3946d02860e141d093b319fd060e08a946d028605361c28018828704540738143038e066c0544143a8da00640ce80b780e60d0405b40fb81f6050a08ac14d022a0c542214115822a06840c14115822a0e5c0d341a98562431a0d3c1830002110a0c1cf75029b060c1d081151c120534120418b800239da0c1c11508860d1c65d81831b5d05360d48d4682870a64538411587ee04541d0814d15ca060c70c41159dba38b40c5814d07420fda07ec357022903460c88092813f52949d5407780ee008c0338069094a173c2e385a905c618b203bc4a50b9e171c011843500ee0f2ca36890521d2585c00f85072766027c31692e52c0e01ca03bc0d1094a196432b8645004610d49d284e3079e0f2407e8143040a027c29d88f70342069c0f680768287195c32284e3028614d43b68741040201de34d838701de34d468a8cab00ee33c20a1c69b011e0b3406c814302ee08041c3801906c5) (ReplayFast.packedGroup 6 0x7ce92392dd189207cc56742278d3631548c38c4f044e06b459842278c0a1a9c33b828483d30b0c59841e5939a0696629837325ba491c9618acf189243040d241dd8ce20bc209bd1450f92226a097c137012502ce1b98092813b121c09781dd2111026e8fc90bd03cd02460f2837f178231c41c28add0bd62774048812d00be4d543e68785187a026c33a8c6f0002199428991010b1615ac633858d18d6168c34394c32b5608440fb80b2812307941bf8bc113ba31c41c28add049217ac5398b3f0e1602740b883670742024468481af18c10246176834104820c840eb8277012208dc29d8df083cb0d04638883b03ae0794981937b24722b741218c6f13ba00cc332837b07560b1413941e593ba07a40f2422180660eaa0f4c3410066003c1d541e597820d049568c7114e627741b9815502e23454120409b877a0bb41a08c71013614cc26b83d506420794633409b98de277463081e90136144c61e41e9825a02a411b409b93ba31c404d823703d208841bd837315ba490c5e04221866a27720f4cc6f13ba31c4007866505da0d0420f82c109a24c840f4832106ce0e140eb822115b9026e0548deb025a107c04d422198e217ac1de8c7f0f9e1e5440d856317e20f54633418993f606244fc41fd8066370a0c3cd27030d03560c6824100ad01d606a8074834f069c51a412f8822104c20340e787c6024a03ed4330412039c038820d260e540c03e812f0eaa10ec20482c6837b06346aa824104424abc85180ef1aaa01640c681c7044e08c42e585d3049a093c0de81fd00ca0eac1488327278e19c4115423181de355402c818d038e2292115c5cb0ba61774126811b03fa122c1d581cb06560992113c059031a4c1c851822707560d0411080ef195a2292110c22120a5089e16b90c684433d7c0c88fa2843b0c5c536421b828e211c95395c682a30e140a8406f80de346a10cca3506ee2842054c76d0151080e30c86210405083e21790bd0f9e1f1c6408312840b3dcc796817f1ce907c63b28767228a1f6c35c85b7226107ae2f683a283cf00344ad41d38a6a0b1a0b0d67d02c2453a0d8c57107b5067e1bc8092832f42e451041938052130c1f8403b8d421a8c31986350b6200ec1aa418185ce19a43d9415b9d5a064c7ca4151aa624aba09dc4170da5041627a840281ff379412081d31f723dbc79581790125035e006853281630fb47ca403d9c063dca019c19d075200cc15c819f007a05ac186801901620e8403940b1833a0ea401982b9007a065c0cf818d02d60c3400c93b101c2035c18c80b11d6a0d2c74540b18162056c07f40b19e963d547af821b016103fe1a590012036086c9fa40d7806606741d482b9033e00f40b5830d19ee006202ac05505462cda02aceb11d060c1c74e4033874200f40ce8197033e0ea4197832d21460ca402a8209103e0ffc06b80ff05fe43f4373810507ae079c13584c71d9640cc83d904d0066423a082c5cf2bfd03fe9db813b276603fc87287d681ff58c4077887681af084c096805f06520cb419790950836105c8b1808f07fa0ee40a7826b003204ec9d980f917a221dc1a588d080ab0ea40cf8197025a0ca41978127007a067402a820b0422207c06b8675107603fc2d094c3244a0a242b581f681ff183c21d83e90921035e00c813b27660c340c0891910ee0a8c75883031d390156194882f1076006409d93b3061a2464151887711a23ac407f8e82807b041400c8341032e041400c93b1074206740cf83a9031a00f410282b901c23ae480f904120a6401402a80b181ae02c41b78711036100f6082801905fe0e840ce819f07520bb40a890fd103e0ffc197803c8067035c1138032820b04b407881eb074e0e840cf904120a607c4197810483e30bfc18293b31e4904160cf8dbf03d60e9c06c83a1033a0ea409d82ed07ae43f48378511007b36fc75c901f208204140f3803d01ae089c8379063006700cc41a41eb833a067c1d482b9040a0c320e9cd8f1f71073e30a861d02d907362f690a0836b07c40c7807083671a6c8ee80ed042e09f207bc1b301ee1c1c94241b3868225f2013c027005105ae1298ea7053e3ab2013c02723c9058612e8028821b08fc0864151846208b418e414b8146024a09fc7cd0fb648ca09dc01901c9020617b95d080df5a6c7ec830920790156113821d1ff101462f88462801f014416e83a9073e003c9d983a905c60b74028839f00c601bc02a84bb001e0e941708675023e1f0c91087972a9210541e984430a1a05acb57865280df01bc1d482dd00a20e7c007807b00be54c2037c3a900c60b74028839f001e18ac3108619074a0b8c0478e2303b2052c22187970406063c0a590f102d6347c15e40518752018c028806f027d01ee29185210f2d01be03782dd28da53cc1d48063035501be17182dd247e552403d83a900c6186414081b880a301ec02880190752133c0dc806305ba0484315839f00dd014602895310752018c03d80510372047c26385330102023c2014051827618ac02883a900c60b5c17181510356135c29985f10479054616e81d8827701441d4806305ba14cc26b811f010255646ca405185ba53cc028876d0a66006426b811f01023652028c07b00a206e409683c680a30ea4267810300f6018c16b82dd073e0e9430c86270c4218ac0378203024204ec1779107063a)) (q (ReplayFast.packedGroup 6 0x20ba01ec1b100ba0ca47ad80731eaa022c27e8f730256049403e8e2f07ce01140238f4704ce00f407488c301023dda01ec1b100e601747aa83290256049403e8e2f1e8e099c7b38d27011611f47b7832d0086001402483ab018e3d0414e820d007a4dca02ec08b09fa11f424483290256049403e807310620cb402181b100ba0b1c061882f0e9605e408b834b03360e8406380fe83370114023903f0a3a416c80d808120bd045e0228047203e41048378e6b1fce41cc13380818d160a9a02ec08b09fa11f4194832f0256049403e8073065a010c0d88047267e072404080ff018e407c03b8fad1fce017473540c78a0613f4050808f1c460cec0e5840309b2066c1ce8e85060e14fc7f7408b86520cbc095812500fa01cc0d880411ed641948138e6d0116007c99f81c90102031c7da8feb01da06441338c93100d022e02083290256049403e8e6d208a41940d88f6b00e620c4021843b022e130c27a80c321061d2c843868b0116207208bc041065241146ec8831065e0cb42868403022e3ca40bf80091fd620bc309828e82f300fc02088a30afe22c2021c1b122fe079434d8349036200fc020967d02f2010c80290091e963e2c01e816482f303a40ce95b5018d010e0d881e502f20e7c241848900863e540e9c69b06fe0e040f893ab276639047c28df104ce1f92021c1b103ca59f40bc869b007a06c40f2967d02f20e7c1af848308fa122434d87f303e2074c0f48e6b0c5a36e42f787f10086418c222906a83d30d240b241d390020d9c1bf8db901ca0b6c3f8403d890611f424481f11be207a4080824102f603040e9805f007a14fc7b741f1850651b20f4c47d091237c47018e751ce20404120853f0182074c02f417983620d240208f6b20ca07c40f98fb502ca05e40f48f2924864eca0f9c0e9033a1aa48994165808a011c0c8816483e301040d88f6b0692011402382f5229e094408d818d033a3ed40f4816582ca45e40db41e982f651b473641e5a14606c60d1833e8343021408481a3274e0b1c96080652156081a0cdc19b1125062648589131b4a2442018c045008e012c7208f951d0a00c47c24173888a22e20a8c2c313e105360968012827f0d24009413187020534009412981f6024a015c02b14e1043eb2b8a7081e329640878a5b01e2024a087ca4d025229640878a5a825329643328a5682270574049410fa746293a078ca570cf2199409f8785001e043c3e3909b230e1a9c52a85fb0c0a03c450b410fa51a491c93d8a0314a64de451440f1a68a54cc9a0821305f209642c440b794320b0c53040b5a28a1f24b29916c8077446c01d4013802603c2050c91310ba0e2c44f4073835203ac158822f1062514a029c01f0112098c0fa40138026062406c40158bf248f4050802880271a040268053061a0e2c302911f0fb242cc00a807305ba02d407284e52556004c67040b5870a0d0411040738d020134029830d0716181488f87d9002a13a405a84bf00e502d60498681009a014c186838b0c0a447c3ec90b3002a13a4aae824b23f601ce0a880e480a7005402682d100a601ccadf89f32c1e07fc3ad8bf71382162cb058db90126276c29c89b280e7014c00a804d01b2093416884e903ca03941c2834102a20eac30690e502620684143907080a70054026838d0126014c05a80e5070a04c403981fd255d02d605a8015009a0e34049960b2b7e19b49d189b90cda4e8c1b6860d049a1a048f486290fba16bc1b289d6816b0054b0781ff009a0e34049960b138256fc2bd89f280e709341688385016e2aca00ac0b513b6013406c84e905b202d44fd89f70a2612d400a830d071620e43b584ec802b013403980b513f614c404980d909d20b644fb896b0c1a0b5c08789f32b2a087c10981b1002a0e1c179851c821f144c4fd810f230d03d68d989da816b01cc27482d9009a02d44fc8969060203d433680e5043e27c407cc5fd1c4903d69d189d8816b01cc27482d901b201340c485130cca4e8c00680f505be4e8434f830d0bfa1f343c286db0b160aba039c04d172601cc1b889692d122582039c0d913ee144c0778367255e047c5c9807309d20b6407c81b505c60b0405a89f3230e1f7c18789da816b19d4274962d0c121a1c431859d2b4602d419e858481f327b487f80f913e60e644ed83d903e213aa07cc6670b1a09a205ac533211d026e336809a809b26b44d589a90cf202d44ce8113009a266a05ac9a9135602d44cd92770f8e426c0b989a8816b26844d580f9134a19ac92393a30f8e03c484d918711460fcc4d480b501ae1b5207cd62d01f2008a089c9ab133a180c35387d90f9226848a3928d12b203e64d480b5935619e40f4811302521f643e487db0f0a03e405a89a523ee0f542c586db0a1e4ecc8e841298fb21f244d590c1025107a638e899d02e726ac33289a127464d7c0b980f0822703c44d586650225004e33c82e70cd2004c4ed41e5897e1f641b691ef230a42da0d2c9cd03ca298c62981a517661ef462a41a5834a2cc40f487d90456089a0d2ca63034a1f1c84d92a918a9069662981f317660e240d2864303a107ce62981f324f607420f9c1f318a508ae93e8c5303a20de44e642278f924514629889b187107a65318c55230e4aa40f48c4e83cb314c62a8019044e2ecc0f287c722ba4b6461c42278032314c11387d90f92) (ReplayFast.packedGroup 6 0x15a483f809520ee11141e1407182020b2499e8dd8808700fc9d980250652412c0088009260e39d40d49031007e001c0028045009202b4796804326720c1c7f793ab04c24dcc04a829d234a018496d8ec90de23dcc4978a808087004400493070085013e02280470096099c25b404386d65334102403f8cea0024012801100820cb41978043007e44541098ac1051a37bc13540438cea37648418199020a550a01fc4fd1bde072a004c00901720094158829d033a011402380410652048c104803f1f6a3e547cf89210ee23efc0278fc4807f00940048213025a02e405f82b7056a004401f8043244a425c09d805f19960a040534043807e0094004820d024e02fc3c99482807f009400482b106520a740d1818d008a011c0248041007e3dac7369045204e05ec0db920d0de609841338723013e3faa01fc18d0346002405c80250652048c10482b10086084c096832f053a00444908771158201c47ad803f1cbd01c60c68045009201c401f8d271eee3dcc135868b00323212038c045008e39d473c8e59009f1a2c8d5403f800a0114023803f008205ec08386ef0de21bb438091a502ce0e5422380950afe17b4469914b1249010e0228049008241947b38e6b208224843b8817b190a41bc34590728013010c0089407034606340128047008204b40049455105e512c7b58e6d1fd6409c0bd81070d9a217a004c12d0246009419480430022501c0d1818d008a011c0248041041600248328f671cd64104912835302f6041c642906320e61bc434591a520de164c3fc906a801304b40218011280e068c02080091ed639b40bd804e801304b40128011033a068c91283530b060204038806901da0fd41dc812d058204b419483ab02620cbc196818d0c5a036cad185c7226643fc0a7826b0142006471184d9001101c60ce80250022082c09180cb124201c48ac84170142388c04781e30be214ca040c123065206740d1944f01d62bac8998417073e0284047810b0375010e0089407033a068c012804500823ed47a08e41008608bc07588530652032c4908fc51f3e00847df8123025a4a4c20a94af0e423ecc7dc91a5088a0e7c4ae9490808706747ca8011004a01047da8fad280e39046a28045008e012c0248329025a0eac7cf922506a651541b381311f66160c10582110086020443580e110aa213c437882723d21a04301826f0fba4e84a6395ed0cda1c92040cf95010221041338f8521fe17bc8f240819f2a0a941c588ad105a09bca6388a6808706740d18025226617740e9402580220094021819d25b501860d19206808700fc7c58011004a501c72780412012010c90391eb222a49147a5900b09d213f40bd900d0a7e018489988f302be227a021c03f00220094a038e4f008a011c0c681a31e9605ec0db86f1234a04b40214061808a012c2064043807e004401294071c9e01048048005244a401ca49900b0a5e0182012c041007e40246ba8011004a06747c58043010206b41a0828d02764c947fe900d2016403c29f81be810300fc0218025200a06747c581a31e960064027c13f02c9010e096802580220094ade80870752448a012c025007e3e2c8028011260e393c0bb8f4b02f60342012c03f1f16401400893071c9e0104804834904ae009415d8247200e010c7a5810905364cf48058469201a14fc0b9404382f60592012c349007e40146ba8011013247f415985c91e96459c0408164802300fc0d8804300223d2c01280c5200a013c44e880d02ae0132027c04f02262052027c03f069640040c883a11f15009601f801103623d2c0219005009e3e2c0ce802501160e240af885a809f00fc008804f200240140209009090612240d88f4b008606440408165029a022e404838b104502066ba817b03e2393a027c03f002240140d88f4b00860d2c0128f8b02fa0592012c0e1033a20341c788b08023004406280bb0182013c4178123024e0092027c04300220ca40ce81b1009e0cbc096883b194a0e14009946d1a8e131c1358d491a4e05ec65f404f86524ecc008812d0022006406080bb018a06740c681b100160114023804b0082048c0938025007a11f41a9909500121064575804f1de63c0c7988f27036e157437a83c4809f001c022804701fa3e547cf8e85009d002600380450012234476f910b1e8100260048007008a3e7c78b833b2899002604080091fde3fa47f98f851fda14fc345876e810301140248ef31e5a3cc43458c84807b3dac8228f2900123faa012c20b04220d64038843b084a1f8a008c04303620ca401e9531004a3294008821301010046a9880bd0022240c449808b1161004601f80410186228c44c889d0bfa12d400840c3871a3d9c6ab815f10fd02f68ec803f008220344108811102a208c405881905ce19b425a86810bfa1e62045c15f11a101f601f8041104615fc40c4025807a54c4197804303620724116808b017a084c01293ab0cea01f4009946d1be101f6020814104b6171c6ec94811c61009604580c3017a06c4021803d00fa08b4a98832901d205049cd8071004a066c67c8325141612a4099419b8362010c194803d00fa0e84074d53107560a2c02e408b8362010c01e9531010350cc02e80e911e24e6a03ed53101d60ac44789433273601766f88012807b06c4418807301161224241850300ba349c201803d051e))) (q (q (ReplayFast.packedGroup 6 0x44dc8c3815322fe011c02280b7140a18140358e24808f461c50f883725f101160518830808300ac01fc19f1b5100f601e802b030600f4049937b024100f60e8802b012600f45138887145500f6015867926f627fc01e8b2b142500f60158679058603e4517403b8646024a01cca1b2b2a29aa015ca91151a19e401f86a70076290402080470072288c01e8a0f001600ec52082ff05ea1f7488b803f00561a24022858b01b642ec1d0839b0126018c19893b303fe4eac1228e851aae0154056946d055623240c28d82808b00f4507803b14821f743ca802b256a0112023c047012600e4511803d141e002c01d8a4105fe0bd434d87df0d76028c12081b90126124c34d8049229e174c04b8de70a89012617f8cf32a8a05ac9d5851d07360152023c09305fe00f450780a306ea00ec520869b20a60e8414993b300ad00e601d8a4105ea15f4507803b14820b0c54487dd0f1a1e545468a9126061ed40058a33007257140ff8a830f5e17bc2c581b317610116b498a82807b011c01dca7106922a4401d868f0672024a01dc04b001629c401e83490fb242cc8a287dd0f1a00ac3448a8d1522183402480451466087caed8a89024a07fc10495c90f5e2a0c2c585ef0c5a12bc01d404994e200f43ec91450fba1e3454880491519012e538803d0fb245143ee878d15222a3412582491446283c024d5bf2c1e2a240ff95c90f5e2a0c2c5911d23ee292201fc02b1522181430185fd144603c485c8a88805700fc0a98a9100561814511917f0251011e9bd8a4080572a44532802b021e03c2015c04714922a440158a64808f29945488a8d14e206e429d851305ca0f6437d403f94ca00fc3ec914527ba29c2022c2e700fe0d52021c00b1b7101069818a32807f2a445468679007e29048c386a7151218141618a22807f010c01f8a91151a19e4ae18a230692461c0208a892b7e1e3a021c2e7146601065488a8d0cf2570c5119187043e2a2201fca91151a19e401f87830f3a0d542dc86a6807f2a445328a8d0cf21a9c2db897314e100f61a4812880774474524402586fe0bbc91c800b004a036c08693a702220eac18e8147038606d40fb4031816a4442013c4cf08c100961bf80f6800b00143734021885a18148aa87d9228a14a431e86390399007e217837302ba00eca88401da4f204dc3e387d922ba102c3534011841e0c32007c7cd24f1002e1cf83a505ba0044010806d05c6063c8bd801f003a01ec00782d7075225f4072830d01b2024c9d9800b08fe0e3c100816280431e5c092801c803f04b400ec01d00220b740078013274e541c07283a501ae01ba00ed3b300230b7400782e1074a189c310801100261a6c9d393b10e620bbc1018103004e0c72008c0110c42189c1d282dd05c21a6c9d393b10ea61cc41018103004e194a008c00f01b201ec313862b074a0b740268011255a0b5c007830d00f60b8c1d4811f0f2e063c1f584d714fe390c1c59694802319d406b92208017034c18d80e4801304e409e8fbe800f50cc003869b0b8e176c65f8dbf1b6600240bb80e71a4e54c41a5800b1b1a0a5c457400b8cb2193403983a506610026003869b02ee3552003c007001206f49038c4301da44a40d04009988603aca1980ed00ce0eac199937b21764c0c89485cb11f214744fe8a0f142227fc50686050cda564c1544007a86605dc0de824101cd00160088025001206a4021800500c24b6c922832d229e002c00383aa801736fc6aa808b1019001e012800900220014196924500c2453c88a8041000e002c28180a120c9002e012800900220014067801f019a019c10a91eb25b6018407f832d248a453c1979115008600fc28781a9260e241c286835f0b06014c0638116800f00940048011000a033c00f80cd00ce08548f592db00c203fc1969245229e4454021803f0a1e010429f80771f6a140c2c180c7120e014a002c043007e143c0128011001206a4983829d056a0adc1978213041a0014092812b000e0324ade84c3005203b428683b70016007434d90ab038a076c0b6836721e2198c14785e10062062419d850f016214fc1ce8e71009e3fb200ec1770017001401f850f004a0cbc10680070986143409580290762002400880c901da56f4274804504264c1c005804722fe03fc00e807d02f20e340af8902803b38bc7b48f41088a14fc9d74007808600941978005025613a40228213065a00fc28780110012012c0248021010a0584934950100fa05e41c6890302be3d6c0528f76800b00941098209065e0a740218011001206a49838007000a0124020953100ba008400e808507fa4e6c6f890271e5239b48228ab1267200f413082ff19f90176004953100224c1c06495bd00ca4b048bf805c808b0094109800900220104832804507f60ff4034953c808b00941098011008241948868dbf056e010c01f850f001206a498384e90a06100c0228021011254041478116808b418c0088009260e39ac0209065007e143c00580472b7a14148358077088a4eba021c329004900fe00480250022010401f832d06520cbc0218071008a13f414684e72229011600480411bb23ca48228081008a0ba40a740818082004400493071cda05fc0c28f6b299a3ed2022c041002200249838e6d028a00940058007000a0114025804926720c1c7f5822d27560c943fc82610ab6) (ReplayFast.packedGroup 6 0x35c0848d19005202146bf403183b21bf2008c02300264dec0088083006206944af8665006a0ddc07293b1138a054c94440358046004c9bd803112be17ac0d28665001600440418629136e1e94ae9830c8063008c009800b002200c4898918723d217ec302830d0f4a00dc10989bc8063008c009937b0fb21f2401880e5004b0d0401240318046004c9bd809a804700440118031008a0132018d37b004604b400783dd01ca00d401c8031061900e6008867f0cf204b40a840358022003c9458153026a00c6008838f26a20102011c12d00465a4c01183dd01ca4dec008800f1b3600c44f5887d26a20ddc18694c7058617f44f4403180464dec1ee80e5001e00444ec896101ae54ec9a8859503be07ec186858d1fe254244eb40238022003c0058003009a0e340b889d900364b1c29e87dd0fb21e543e48e3324ee25844d8862326f236e40eb961b13a9004600589dd13f2199401189f500624dec4b6928d0fa200d434284b901ca07744f785950b164adc5e98011138500d606c89f913ba274416c80788063277402680130062010c4b640318006008c4fa803913de178c92380030a9a00c42c5804680631f4435d87c722ba1f3c3ac802313ea004c342804d01b218244ee800b29f24adca61849313860f6421780310e9a14b42a084710d6e00d2011c9f90cf615d44ee804912da17ac01189ef2d2a1654072867501b2035c02d8d39059e0da44e840238092008c0a487c722ba1f3c10080030bde2774025830d042e095c21482f50ec2453a025c0d70f1a25b42f589f90cf627740058601048a07acae589b5138636e48be86d4804701244b685eb13f2153c2ba866513ba012c93e830d0d3a180412287cf102e36144da80231385012e024896d13ba013400980438232010a024d37b00064de49bd80030aea27bcb4a8047ace2188a022c883008704b40074041934e079a01ec1710035007e00f94df010e09c201dc30b0559006e01e800f00b200ac01e803b0482006a015c02b0076004c11b8002805700f400780592146007401e803b0482071c6f880d901ae44cc8bf802b02360704711403d807a0e84851403d800600ec1208cf680771a6c32b8003007a00ec6aa800e807b1a6c01e403f8a6602a201ec08f1196349a01dc67523be334c08f84e309c2114c299402b8ba61774922811b0915007e044847929bd00761c283810005006e0e38df0800700740b8801d001e000c00d801f1aaa071c02c401b8006006c00f93b31be1007e00d80010006006c00e800f014606f2001c01f00060e847af8db3003600740079053032a4ecc75a81c702b1007e051801a8007006c051800301de0d9c00e95bb003a003c00d800302d200ec58f92db015e007c7454003807603bc2f9801b00160d9c00e860b003e3dd4693802b0a6607bc00191a28077006c0518367003600740c3801f801e05540ab80fb06f22d4a00dc01d001e013407282e7007619b41b6801f0622006c4fc401f93b2007c4ee403b803a05c402680e5001e55744fb89fb071a3d9c68b89fb0cf2003caae82e713b6233418685391bc614f44d981f912d500ae11c8cc8803f0e341d7401d80320532007c01d001e4c0c521802b003e2a142f1866b025e024200fc01d14e6003c981801d26f22844521803b0055003e00e8a73005628d433681b9151e007c0078a6700b647c42c580431495003e00f801d001e2a2c0a58830803f00ac00e8a73146a19b4078842f003e1dfc3e7852d0d42054c1b390a3034d007e0788093003a29cc217802b001e2a2c51a927b003e1f1c521915d26f60b0c8b68a11144a18f4189400f803a28d40158a73151e003c25a8a67007a4decb498a112d1e2a1201ec03f005600745398a35034e49e400784b514ce12cc547866d008200f42c5858d23ee2a12020c02b003a29cc51a81a724f21f1c86f87cd0f0a1f3c3c68a43001e12d4533868909662a3c005866d1b72024c2c580a314f216e49c7403f805600745398a35034e49e43e3915d1486292cb1c8092807b1f343c287cf0f1a1a24078853d0bfe4e3a007c01d151e19ec015854f146a1a4c01e8a43034e0604007403d803a29cc5478575146a00ac9bd8a11043217ac85e936b0f9e1f1c078879522ba571454296930046299c8d98a4a80731674943401d803a06e40159303007228e401e8367255e28fc9249689001612cc51b84030b9e176c04980750152086c2998063050d00f60159303026e1f648c388a3043e0384302935f147d00e60158039007a024c4438a1b028629ba01ec0b3005500e601580b300724dfc015883f259a29ba01cc01d043e00ac0238a6c803b00ac01e866d007e0074020822914721a8444a87cf14361e54adf8459140e162c95a80388083010400e803f005600f4336822927010106536801d807a00fc02080f1005619b49d1801d0d3a1f1c84d9187008a28fc0d28a87112a065a022c02b249212cc01e803f008a00ac336801d0d3a1f1c84d918722ba44dc02080f12746024c10e888701461f9c51b4047910e024a022c19f0055007601585ab0b5e067c00e403f807a00ac9bd804501e200fc301802b140e17ac1bb94c714dd0116015803d012649ec3e3909b008e0124022918714d90126015803d012649ec3e3909b14ba461c89886050155011e015803d012649ec3e3909b22ba0de49bd866d2746)) (q (ReplayFast.packedGroup 5 0x862f891691a8e009c081823b0c2e388a00ad46d0e31004600980110a6605dc08a40118742000400e8011073606341cf853320e2062c819904d066e3b2a008d4832a6a06aa005c0030032003c003c18d2606001c00a801a800f001c1d0800a800f063498180070d3600340518d9101a9002e0c6843c800f002c003800e80174dec00680250031001e0c68021217609742ee90a3274e0bd401880230212002c3448007032600441d2802a800f00849d390bb04ba428c08480290762001a008c03126f6063401090a300164e9c08490bb04ba44a41d583290b120d0c01a84c300524c0c2ee869b07760f941a2803701e6004201bc0db05f616a2005c6490071001e01090bb000e00d47d393a704ba428c0848029225200c41da80370076002c06d83ab047e1594210832905f900ee01080310d36088c01cc00b075500de01080310d3623ac0084035831a4c0c00a40078042008c0c68031260600540c6800680431a6c0098241006a0424006800106b6003c1cf837f26f600c41cd953b036205bc6c8815b22d202342998271039e17c401d846306c21eb426581fb044a121c0ba836b01c6318c01081ed0d163b3201ac013001a0dfc051801a806300cc1d090bb0766428a009c37f002500ae9e183aa804745fc0d887b480432b7c0e881af1d090056051800c802700640064011831a003412085c2801b00444fb800d002227ec4ed80131382180c29e935f00361f640a98c78802700444ed80130d3627ec006800f002a0e3c186825703c226cc216800b17a627cc2fe917f02a6247200ac00d002227ec4ed80130d3600544b5802302a6006c29d80d7258e1f7401581e113660084186917f002500ae3ca860b00261a6c00889fb002a25ac12185dd04ae0c34302802b13da15342f38667102e26ccaad84a5006100aeb4980128047004c34d802304860784015402380261a6c00a80230016035c01586d5075a12940f083931b720f9c1f983d52b0d00ae00889db136610b44fd86792495008e00889fb13b6004c34d801512d6002c011830d04ae2f4c0f089f31366153c2fe91390bda233a011c011139e27ec3b489da80270034007801113f600544b58003009a004c0b889f7049255744ed86790046270406b85390a6226cc1b3955b0daa08dc957946d108e3cda011c38d2c0a1dec3ec863f0f6d00360a68011025a27dc4e7800d001600444fd871d2262270430287a50619003600880150fb24514011800d1365008e008812d01ea273a00ad37b0006004c008812d02e2006c007801d255e27ec4ed800b009a14f429c89b3023a130400a40118022008c29d802b2a4244fc007801326f6) (q (ReplayFast.packedGroup 3 0x14f429d84bb0806171c2ec803f07de1192001c0010012003c0038005000500260008019000b0d0401c40018742018c000800f000e00f2000c39f07360e8400e8019002604b417f805f00220004004808f0246129400a947f095e12b43128da11b1a32fc6f780dd1b9e168c1fd8dfb005a104c0028834801300741d0839b0032004c096805f0022000400a802105da0bfc1cf85f10012008c18c811d098e112426b823b120e09ac0d5832f002e0a54226813b003e09540438804802f135c00b81d507bd008e2f880151be2042411d40098ba2185c304861501be4c8c028833b0162425404e8dcf09ae0024002802f0739) (ReplayFast.packedGroup 0 0x1a000c019800b0006000495781472606211c8ef81710036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31754 : (runProg 6 (evenMask 217) (s31754,get4 s31754 0) p31754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h64 h75 h78 h91 h95 h96 h106 h109 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s31754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4043 u78 78) u126 126),(R Z7594 u47 47),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z4907,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),(R Z5701 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),Z6719,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4290,Z7821,(R u65 Z207 65)⟩,⟨Z1110,(R Z5044 u124 124),Z1110,Z1110⟩,⟨Z2013,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2013,Z2013⟩,⟨(R u57 Z3011 57),(R Z6897 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4646 u109 109) u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1289,(R Z5206 u126 126),Z1289,Z1289⟩,⟨(R u75 Z2228 75),(R Z6158 u47 47),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3498,(R Z7091 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z658,(R (R Z4782 u78 78) u126 126),Z658,Z658⟩,⟨(R u96 Z1528 96),(R (R Z5396 u109 109) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2649,Z6466,Z2649,Z2649⟩,⟨Z3739,Z7406,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4115 u126 126),Z7660,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4934 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6767,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z264,Z4398,Z264,Z264⟩,⟨Z1135,Z5076,Z1135,Z1135⟩,⟨(R Z2055 u56 56),Z5974,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6964,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4698 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,Z5259,Z1338,Z1338⟩,⟨(R u106 Z2270 106),(R Z6278 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3582,(R Z7134 u47 47),Z3582,Z3582⟩⟩,⟨⟨Z740,(R (R Z4818 u78 78) u109 109),Z740,Z740⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5530 u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u120 Z2698 120),(R Z6524 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3800,(R Z7449 u46 46),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4187 u127 127),(R (R Z7702 u47 47) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z4977 u126 126),Z1018,Z1018⟩,⟨Z1924,(R Z5797 u112 112),Z1924,Z1924⟩,⟨(R u57 Z2929 57),(R Z6790 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z322,(R Z4505 u126 126),Z322,Z322⟩,⟨(R Z1180 u95 95),(R Z5136 u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,(R Z7019 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R Z4739 u78 78),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5296 u112 112) u126 126),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6334 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3632,(R Z7304 u47 47),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4857 u78 78) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1734 u42 42),(R (R Z5565 u109 109) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2736 53),(R Z6594 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3862,(R (R Z7483 u46 46) u47 47),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4234,(R (R Z7772 u46 46) u95 95),(R u68 Z166 68)⟩,⟨Z1076,Z5024,Z1076,Z1076⟩,⟨Z1972,(R (R (R Z5822 u109 109) u112 112) u127 127),Z1972,Z1972⟩,⟨(R u121 Z2945 121),(R Z6844 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4551 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5176 u112 112) u126 126),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2185 106),(R Z6092 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3412,Z7066,Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R Z4760 u78 78) u109 109),Z618,Z618⟩,⟨(R Z1497 u95 95),(R Z5355 u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3694,(R Z7364 u95 95),Z3694,Z3694⟩⟩,⟨⟨Z885,(R (R Z4884 u78 78) u112 112),Z885,Z885⟩,⟨Z1789,(R Z5661 u126 126),Z1789,Z1789⟩,⟨Z2753,(R Z6660 u46 46),Z2753,Z2753⟩,⟨Z3886,Z7526,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4055,(R Z7615 u47 47),(R u1 Z10 1)⟩,⟨(R u91 Z948 91),(R Z4914 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),(R Z5717 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6733,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4305 u126 126),Z7835,(R u65 Z214 65)⟩,⟨Z1118,(R Z5049 u126 126),Z1118,Z1118⟩,⟨Z2022,(R Z5856 u127 127),Z2022,Z2022⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6923 u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4654 u112 112),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1305,Z5226,Z1305,Z1305⟩,⟨(R u75 Z2234 75),Z6236,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3527,Z7108,Z3527,Z3527⟩⟩,⟨⟨Z666,(R Z4788 u78 78),Z666,Z666⟩,⟨Z1567,(R (R Z5402 u112 112) u127 127),Z1567,Z1567⟩,⟨Z2665,(R Z6480 u46 46),Z2665,Z2665⟩,⟨Z3759,(R Z7419 u46 46),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4126,Z7671,(R (R u65 Z34 65) u67 67)⟩,⟨(R u4 Z989 4),Z4941,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z5742 u127 127),Z1871,Z1871⟩,⟨(R u120 Z2904 120),Z6773,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4413 u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R Z5085 u124 124),Z1151,Z1151⟩,⟨(R u120 Z2062 120),Z5990,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3233 u64 64),Z6976,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u75 Z532 75),(R Z4706 u127 127),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5277 u109 109),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6286,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3587,(R Z7155 u47 47),Z3587,Z3587⟩⟩,⟨⟨(R u75 Z749 75),(R (R Z4823 u78 78) u124 124),(R u75 Z749 75),(R u75 Z749 75)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5540 u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2716 u124 124),Z6546,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3809,(R Z7456 u95 95),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4199,(R Z7723 u46 46),(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),(R Z5000 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5804 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2933 121),Z6798,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u67 67),Z4518,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R Z1205 u56 56),(R Z5157 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2171 106),Z6046,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3359,(R Z7028 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4744 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5311 u124 124) u127 127),Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6340 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3639,(R Z7323 u95 95),Z3639,Z3639⟩⟩,⟨⟨(R u65 Z840 65),(R Z4870 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),(R (R Z5570 u112 112) u126 126),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),(R Z6614 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3874,Z7501,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4246 u126 126),(R (R Z7783 u46 46) u95 95),(R u68 Z170 68)⟩,⟨Z1089,(R (R Z5029 u109 109) u112 112),Z1089,Z1089⟩,⟨Z1976,(R (R Z5830 u109 109) u126 126),Z1976,Z1976⟩,⟨(R u57 Z2950 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4602,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1244 57),(R Z5181 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨Z3418,Z7072,Z3418,Z3418⟩⟩,⟨⟨Z637,(R (R Z4765 u78 78) u124 124),Z637,Z637⟩,⟨Z1505,(R Z5370 u124 124),Z1505,Z1505⟩,⟨Z2606,Z6418,Z2606,Z2606⟩,⟨Z3721,(R Z7374 u47 47),Z3721,Z3721⟩⟩,⟨⟨Z895,(R Z4889 u78 78),Z895,Z895⟩,⟨Z1797,(R Z5678 u126 126),Z1797,Z1797⟩,⟨(R u53 Z2761 53),(R Z6674 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3985 u78 78),(R Z7543 u47 47),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4087,Z7633,(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R Z4920 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),(R Z5722 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),Z6738,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R Z4310 u127 127),(R Z7844 u46 46),Z228⟩,⟨Z1123,(R (R Z5056 u126 126) u127 127),Z1123,Z1123⟩,⟨Z2029,(R (R Z5866 u124 124) u126 126),Z2029,Z2029⟩,⟨(R Z3075 u64 64),Z6935,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4667 u112 112) u126 126),Z440,Z440⟩,⟨Z1320,(R Z5232 u124 124),Z1320,Z1320⟩,⟨Z2247,Z6250,Z2247,Z2247⟩,⟨Z3545,Z7122,Z3545,Z3545⟩⟩,⟨⟨Z708,(R Z4793 u78 78),Z708,Z708⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5410 u126 126),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2670,Z6494,Z2670,Z2670⟩,⟨Z3775,Z7429,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4146,(R Z7679 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4949 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R (R Z5751 u124 124) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2916 57),Z6777,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z302,(R Z4419 u127 127),Z302,Z302⟩,⟨Z1161,(R Z5108 u112 112),Z1161,Z1161⟩,⟨(R Z2078 u112 112),Z6002,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3317,(R Z6989 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z546,(R (R Z4727 u124 124) u127 127),Z546,Z546⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5282 u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2321 u47 47),Z6306,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3595,(R Z7170 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z765,(R (R Z4841 u78 78) u109 109),Z765,Z765⟩,⟨(R u65 Z1689 65),Z5554,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R Z6558 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3835,(R Z7464 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4217,(R (R Z7737 u46 46) u95 95),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5005 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,(R Z5809 u126 126),Z1959,Z1959⟩,⟨(R u121 Z2937 121),Z6818,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨(R u96 Z1210 96),(R Z5163 u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2177 106),(R Z6066 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3376,Z7056,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4749 u78 78) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,Z5331,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6358,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3645,Z7338,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4875 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z5578 u124 124),Z1750,Z1750⟩,⟨(R u117 Z2744 117),Z6630,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3878,Z7510,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z4258,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 (R Z174 u67 67) 68)⟩,⟨Z1093,(R (R Z5034 u109 109) u126 126),Z1093,Z1093⟩,⟨(R Z1999 u47 47),(R (R (R Z5837 u109 109) u126 126) u127 127),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6871 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4622 u109 109) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5191 u124 124) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2215 u11 11) u47 47),Z6132,(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,⟨Z3470,(R Z7078 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4770 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1509,(R Z5383 u112 112),Z1509,Z1509⟩,⟨Z2610,(R Z6434 u46 46),Z2610,Z2610⟩,⟨Z3727,(R Z7388 u46 46),Z3727,Z3727⟩⟩,⟨⟨Z905,(R (R Z4895 u78 78) u124 124),Z905,Z905⟩,⟨Z1805,(R (R Z5686 u109 109) u127 127),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6682,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z4003 u78 78),(R (R Z7561 u46 46) u47 47),(R Z4003 u78 78),(R Z4003 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R Z7648 u46 46),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4928,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R (R Z5729 u109 109) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z6744 u46 46),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z251,Z4387,Z251,Z251⟩,⟨Z1127,(R Z5066 u112 112),Z1127,Z1127⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6943 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4686 u126 126),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1331,(R Z5250 u109 109),Z1331,Z1331⟩,⟨Z2261,Z6262,Z2261,Z2261⟩,⟨Z3550,(R Z7128 u95 95),Z3550,Z3550⟩⟩,⟨⟨Z733,(R (R Z4798 u78 78) u127 127),Z733,Z733⟩,⟨(R u96 Z1644 96),(R (R Z5417 u126 126) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2681,Z6510,Z2681,Z2681⟩,⟨Z3786,(R Z7435 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4170,Z7691,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4971 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),(R (R Z5793 u109 109) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R Z6784 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z315,(R Z4487 u112 112),Z315,Z315⟩,⟨(R Z1176 u95 95),(R Z5114 u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u57 Z2102 57),(R Z6014 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R (R Z7006 u47 47) u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z563 4),(R Z4733 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5289 u109 109) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6318,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3609,(R Z7298 u95 95),Z3609,Z3609⟩⟩,⟨⟨Z780,(R (R Z4851 u78 78) u109 109),Z780,Z780⟩,⟨(R u65 Z1700 65),(R (R Z5559 u109 109) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R Z6578 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3858,(R Z7476 u47 47),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4222 u109 109),(R Z7759 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R Z5010 u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R (R Z5817 u109 109) u112 112),Z1966,Z1966⟩,⟨(R u121 Z2941 121),(R Z6826 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4546 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1219 96),(R (R Z5169 u109 109) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2181 106),Z6082,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3384,Z7062,Z3384,Z3384⟩⟩,⟨⟨Z605,(R Z4754 u78 78),Z605,Z605⟩,⟨Z1478,(R Z5337 u124 124),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3684,(R Z7349 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z869,(R (R (R Z4880 u78 78) u109 109) u124 124),Z869,Z869⟩,⟨Z1765,(R (R Z5585 u124 124) u127 127),Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R Z6644 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3882,(R Z7518 u46 46),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4271,(R Z7809 u47 47),(R u1 Z181 1)⟩,⟨Z1103,(R (R Z5039 u112 112) u124 124),Z1103,Z1103⟩,⟨Z2007,(R (R Z5844 u112 112) u124 124),Z2007,Z2007⟩,⟨(R u57 Z3000 57),(R Z6881 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4638 u109 109) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5200 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2221,Z6146,Z2221,Z2221⟩,⟨Z3489,Z7085,Z3489,Z3489⟩⟩,⟨⟨Z653,(R (R Z4776 u78 78) u109 109),Z653,Z653⟩,⟨Z1519,(R (R Z5390 u109 109) u112 112),Z1519,Z1519⟩,⟨Z2634,Z6450,Z2634,Z2634⟩,⟨Z3733,Z7399,Z3733,Z3733⟩⟩,⟨⟨Z914,(R (R (R Z4902 u78 78) u124 124) u127 127),Z914,Z914⟩,⟨(R Z1815 u67 67),(R (R Z5691 u112 112) u126 126),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u117 Z2789 117),(R Z6702 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4031 u78 78),(R Z7575 u47 47),(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4046 u78 78) u127 127),(R (R Z7601 u46 46) u95 95),(R u1 Z7 1)⟩,⟨Z940,Z4910,Z940,Z940⟩,⟨(R u4 Z1825 4),(R (R Z5705 u124 124) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),Z6725,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4301 u124 124),(R Z7824 u47 47),(R u65 Z208 65)⟩,⟨Z1113,(R Z5045 u126 126),Z1113,Z1113⟩,⟨Z2016,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2016,Z2016⟩,⟨(R u57 Z3013 57),(R Z6898 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4647 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,(R Z5207 u127 127),Z1299,Z1299⟩,⟨(R u75 Z2230 75),(R Z6160 u47 47),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3500,(R Z7092 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z660,(R (R Z4783 u78 78) u127 127),Z660,Z660⟩,⟨Z1531,(R Z5398 u112 112),Z1531,Z1531⟩,⟨Z2658,Z6470,Z2658,Z2658⟩,⟨Z3741,(R Z7407 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4119 u127 127),Z7662,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4935 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5736 u112 112) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2901 120),Z6768,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z270,Z4401,Z270,Z270⟩,⟨Z1137,Z5079,Z1137,Z1137⟩,⟨(R Z2056 u56 56),Z5978,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6966,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),(R Z4702 u126 126),(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1339,(R Z5261 u112 112),Z1339,Z1339⟩,⟨(R u106 Z2272 106),(R Z6280 u46 46),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3583,(R (R Z7141 u46 46) u95 95),Z3583,Z3583⟩⟩,⟨⟨(R u75 Z742 75),(R (R Z4819 u78 78) u112 112),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨(R u96 Z1649 96),(R Z5531 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u120 Z2699 120),Z6526,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3801,(R Z7450 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4190,Z7705,(R u4 Z143 4)⟩,⟨Z1023,(R Z4978 u127 127),Z1023,Z1023⟩,⟨Z1931,(R (R Z5799 u112 112) u124 124),Z1931,Z1931⟩,⟨(R u121 Z2930 121),Z6791,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z323,(R Z4506 u126 126),Z323,Z323⟩,⟨(R Z1181 u95 95),(R Z5137 u127 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z7020,Z3353,Z3353⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R Z4740 u78 78),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5297 u112 112) u127 127),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6336 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3633,Z7305,Z3633,Z3633⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4858 u78 78) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1735,(R Z5566 u112 112),Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3866,(R Z7484 u46 46),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4242 u124 124),(R (R Z7773 u47 47) u95 95),(R u68 Z167 68)⟩,⟨Z1077,(R Z5026 u124 124),Z1077,Z1077⟩,⟨Z1973,(R Z5823 u109 109),Z1973,Z1973⟩,⟨Z2946,(R Z6845 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),(R Z4590 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5177 u112 112) u127 127),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2186 106),Z6094,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩,⟨⟨Z619,(R (R Z4761 u78 78) u112 112),Z619,Z619⟩,⟨Z1498,(R Z5360 u124 124),Z1498,Z1498⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3696,(R Z7365 u95 95),Z3696,Z3696⟩⟩,⟨⟨Z887,(R (R (R Z4886 u78 78) u112 112) u124 124),Z887,Z887⟩,⟨Z1790,(R Z5672 u109 109),Z1790,Z1790⟩,⟨(R u53 Z2758 53),(R Z6662 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z3978 u78 78),(R Z7527 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4059,(R Z7620 u47 47),(R u1 Z11 1)⟩,⟨(R u91 Z952 91),Z4915,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),(R Z5718 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6734,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4306 u126 126),(R (R Z7837 u46 46) u47 47),(R u65 Z218 65)⟩,⟨Z1119,(R Z5050 u127 127),Z1119,Z1119⟩,⟨Z2024,(R (R Z5860 u124 124) u126 126),Z2024,Z2024⟩,⟨Z3072,(R Z6929 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4655 u112 112),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1310,(R Z5227 u109 109),Z1310,Z1310⟩,⟨(R u75 Z2235 75),Z6238,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3531,(R Z7114 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z669,(R Z4790 u78 78),Z669,Z669⟩,⟨Z1568,(R Z5405 u124 124),Z1568,Z1568⟩,⟨Z2666,(R Z6482 u47 47),Z2666,Z2666⟩,⟨Z3760,(R Z7420 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,Z4134,(R Z7674 u46 46),Z35⟩,⟨(R u4 Z990 4),(R Z4944 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z5744 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6774,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4414 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1152,(R Z5086 u126 126),Z1152,Z1152⟩,⟨(R u120 Z2066 120),Z5992,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6978 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),(R (R Z4722 u124 124) u126 126),(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R Z5278 u112 112),(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6294,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3589,(R Z7160 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4824 u78 78) u126 126),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5541 u127 127),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u53 Z2721 53),Z6550,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3823,(R (R Z7457 u46 46) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4206,(R Z7724 u47 47),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z5001 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5805 u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2934 121),Z6801,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z330 u67 67),(R Z4522 u109 109),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5158 u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u106 Z2173 106),Z6050,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3372,(R (R Z7031 u46 46) u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z587 68),(R Z4745 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z5312 u126 126) u127 127),Z1450,Z1450⟩,⟨Z2507,Z6342,Z2507,Z2507⟩,⟨Z3641,(R Z7329 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R Z4871 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R (R Z5571 u112 112) u127 127),Z1744,Z1744⟩,⟨(R u117 Z2741 117),(R Z6618 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3875,Z7502,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4247 u126 126),(R (R Z7784 u47 47) u95 95),(R u68 Z171 68)⟩,⟨Z1090,(R Z5030 u109 109),Z1090,Z1090⟩,⟨Z1977,(R (R Z5831 u109 109) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2951 57),(R (R Z6853 u47 47) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4610 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z5182 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2210 u47 47),Z6118,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3420,(R Z7073 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z639,(R (R Z4766 u78 78) u126 126),Z639,Z639⟩,⟨Z1506,(R Z5371 u126 126),Z1506,Z1506⟩,⟨Z2607,Z6422,Z2607,Z2607⟩,⟨Z3722,(R Z7380 u47 47),Z3722,Z3722⟩⟩,⟨⟨Z897,(R (R Z4891 u78 78) u124 124),Z897,Z897⟩,⟨Z1799,(R Z5679 u127 127),Z1799,Z1799⟩,⟨(R u53 Z2762 53),(R Z6676 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z3986 u78 78),(R Z7549 u47 47),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4090 u109 109),(R Z7639 u46 46),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),Z4921,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),(R Z5723 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2848 117),(R Z6739 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z248,(R Z4311 u127 127),(R Z7846 u47 47),Z248⟩,⟨Z1124,Z5059,Z1124,Z1124⟩,⟨Z2030,(R (R Z5867 u124 124) u127 127),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6940,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z461,(R (R Z4671 u112 112) u127 127),Z461,Z461⟩,⟨Z1325,(R Z5233 u126 126),Z1325,Z1325⟩,⟨Z2248,Z6254,Z2248,Z2248⟩,⟨Z3546,Z7123,Z3546,Z3546⟩⟩,⟨⟨Z713,(R Z4794 u78 78),Z713,Z713⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5411 u127 127),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2674,(R Z6498 u95 95),Z2674,Z2674⟩,⟨Z3778,(R Z7430 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4154,(R (R Z7682 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4950 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),(R (R Z5752 u126 126) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z303,Z4470,Z303,Z303⟩,⟨Z1165,Z5109,Z1165,Z1165⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z3319,(R Z6997 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4729 u126 126) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z5283 u126 126),Z1394,Z1394⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),Z6310,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3596,Z7295,Z3596,Z3596⟩⟩,⟨⟨Z771,(R (R Z4847 u78 78) u126 126),Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5556 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),(R Z6560 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3837,(R Z7465 u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4218,(R (R Z7738 u47 47) u95 95),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5006,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,(R (R Z5814 u124 124) u126 126),Z1961,Z1961⟩,⟨(R u121 Z2938 121),Z6823,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4535,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1212 120),(R Z5164 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2178 106),Z6070,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3378,Z7057,Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z4750 u78 78) u127 127),Z599,Z599⟩,⟨Z1471,(R Z5332 u109 109),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6362,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3647,(R Z7339 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),(R Z5579 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2745 117),Z6634,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3879,Z7512,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z175,Z4266,(R (R Z7794 u47 47) u95 95),Z175⟩,⟨Z1098,(R (R Z5035 u109 109) u127 127),Z1098,Z1098⟩,⟨(R Z2001 u47 47),(R (R Z5840 u112 112) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2981 121),(R Z6874 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4623 u109 109) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5192 u126 126) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6134 u95 95),Z2216,Z2216⟩,⟨Z3471,(R Z7079 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4772 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1510,(R Z5387 u124 124),Z1510,Z1510⟩,⟨Z2611,(R Z6438 u47 47),Z2611,Z2611⟩,⟨Z3729,(R Z7389 u47 47),Z3729,Z3729⟩⟩,⟨⟨Z908,(R (R Z4896 u78 78) u126 126),Z908,Z908⟩,⟨Z1808,(R Z5687 u112 112),Z1808,Z1808⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6690 u46 46) u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨(R (R Z4019 u78 78) u109 109),(R Z7564 u47 47),(R (R Z4019 u78 78) u109 109),(R (R Z4019 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4110 u124 124),(R Z7649 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4929 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R (R Z5730 u109 109) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2895 120),(R Z6745 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z254,(R Z4390 u109 109),Z254,Z254⟩,⟨Z1128,Z5067,Z1128,Z1128⟩,⟨Z2045,Z5958,Z2045,Z2045⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6949,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4689 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1335,(R Z5251 u112 112),Z1335,Z1335⟩,⟨(R Z2264 u42 42),Z6266,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3566,Z7131,Z3566,Z3566⟩⟩,⟨⟨Z735,(R Z4814 u78 78),Z735,Z735⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5523,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2689 u56 56),Z6514,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3787,Z7439,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4178 u124 124),Z7692,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4972 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),(R (R Z5794 u109 109) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z316,Z4490,Z316,Z316⟩,⟨(R Z1177 u95 95),Z5129,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6016 u46 46),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z564 4),(R Z4734 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R (R Z5290 u109 109) u126 126),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6322,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3610,Z7301,Z3610,Z3610⟩⟩,⟨⟨(R Z781 u32 32),(R Z4853 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1706,(R Z5561 u109 109),Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R Z6582 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3859,Z7477,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4223 u109 109),(R Z7760 u47 47),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z5011 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R (R Z5818 u109 109) u112 112),Z1968,Z1968⟩,⟨(R u121 Z2942 121),(R Z6830 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4547 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1222 96),(R (R Z5170 u109 109) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2182 106),(R Z6086 u46 46),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨Z607,(R Z4756 u78 78),Z607,Z607⟩,⟨Z1481,(R Z5338 u126 126),Z1481,Z1481⟩,⟨Z2560,Z6382,Z2560,Z2560⟩,⟨Z3689,(R Z7350 u47 47),Z3689,Z3689⟩⟩,⟨⟨Z873,(R (R (R Z4881 u78 78) u109 109) u126 126),Z873,Z873⟩,⟨Z1782,(R (R Z5586 u126 126) u127 127),Z1782,Z1782⟩,⟨(R u117 Z2750 117),Z6646,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3883,Z7520,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4281 u109 109),(R (R Z7812 u46 46) u47 47),(R u1 Z186 1)⟩,⟨Z1105,(R (R Z5040 u112 112) u126 126),Z1105,Z1105⟩,⟨Z2008,(R (R Z5845 u112 112) u126 126),Z2008,Z2008⟩,⟨(R u57 Z3001 57),Z6886,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z384,(R (R Z4641 u109 109) u126 126),Z384,Z384⟩,⟨(R u121 Z1279 121),(R Z5201 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u75 Z2222 75),Z6150,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3491,(R Z7086 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z654,(R Z4778 u78 78),Z654,Z654⟩,⟨Z1520,(R Z5391 u109 109),Z1520,Z1520⟩,⟨Z2635,Z6454,Z2635,Z2635⟩,⟨Z3735,Z7400,Z3735,Z3735⟩⟩,⟨⟨Z915,(R (R (R Z4903 u78 78) u126 126) u127 127),Z915,Z915⟩,⟨(R Z1816 u67 67),(R (R Z5692 u112 112) u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2806,(R Z6704 u47 47),Z2806,Z2806⟩,⟨(R (R Z4039 u78 78) u124 124),Z7576,(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4050,(R (R Z7602 u47 47) u95 95),(R u1 Z8 1)⟩,⟨(R Z941 u27 27),Z4912,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),(R (R Z5706 u124 124) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),(R Z6727 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4302 u124 124),Z7825,(R u65 Z212 65)⟩,⟨Z1114,(R Z5046 u127 127),Z1114,Z1114⟩,⟨Z2018,(R Z5854 u124 124),Z2018,Z2018⟩,⟨(R u121 Z3039 121),Z6917,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4649 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,Z5223,Z1300,Z1300⟩,⟨Z2232,Z6162,Z2232,Z2232⟩,⟨Z3501,(R Z7098 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z663,(R Z4785 u78 78),Z663,Z663⟩,⟨(R u96 Z1537 96),(R (R Z5400 u112 112) u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2660,Z6474,Z2660,Z2660⟩,⟨Z3756,(R Z7408 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4122,Z7665,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4936 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5737 u112 112) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6769,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R Z275 u78 78),Z4403,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1138,(R Z5080 u109 109),Z1138,Z1138⟩,⟨(R u120 Z2059 120),Z5982,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3183 u46 46),(R Z6967 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R Z4703 u126 126),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1340,(R Z5265 u124 124),Z1340,Z1340⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6282 u47 47),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3585,(R (R Z7142 u47 47) u95 95),Z3585,Z3585⟩⟩,⟨⟨(R u75 Z744 75),(R Z4820 u78 78),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5533,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u120 Z2704 120),Z6538,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3803,(R Z7453 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4197,(R Z7715 u47 47),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),Z4993,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R (R Z5800 u112 112) u126 126),Z1937,Z1937⟩,⟨(R u121 Z2931 121),Z6796,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z327,(R Z4507 u126 126),Z327,Z327⟩,⟨Z1182,Z5139,Z1182,Z1182⟩,⟨(R u106 Z2166 106),Z6038,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3355,(R Z7023 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R Z4742 u78 78),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5298,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6337 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3635,Z7310,Z3635,Z3635⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4868 u78 78) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1736 u42 42),(R Z5567 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3868,(R Z7486 u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4243 u124 124),(R (R Z7779 u47 47) u95 95),(R u68 Z168 68)⟩,⟨Z1087,(R Z5027 u126 126),Z1087,Z1087⟩,⟨Z1974,(R (R Z5826 u109 109) u126 126),Z1974,Z1974⟩,⟨(R u57 Z2947 57),(R Z6850 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4594 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨(R u106 Z2187 106),Z6106,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3415,Z7070,Z3415,Z3415⟩⟩,⟨⟨Z620,(R Z4762 u78 78),Z620,Z620⟩,⟨(R Z1499 u95 95),(R Z5362 u127 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2600,Z6410,Z2600,Z2600⟩,⟨Z3718,(R (R Z7366 u46 46) u95 95),Z3718,Z3718⟩⟩,⟨⟨Z888,(R (R (R Z4887 u78 78) u112 112) u126 126),Z888,Z888⟩,⟨Z1793,(R Z5673 u112 112),Z1793,Z1793⟩,⟨(R u53 Z2759 53),(R Z6664 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3979 u78 78),(R Z7528 u47 47),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R Z7624 u47 47),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R Z4918 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),Z5719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6736,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4307 u126 126),(R Z7838 u46 46),(R u65 Z219 65)⟩,⟨Z1120,(R (R Z5054 u124 124) u126 126),Z1120,Z1120⟩,⟨Z2026,(R (R Z5861 u124 124) u127 127),Z2026,Z2026⟩,⟨(R Z3073 u64 64),Z6933,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4662 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,(R Z5228 u112 112),Z1311,Z1311⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨Z3534,(R Z7115 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z705,(R (R Z4791 u78 78) u109 109),Z705,Z705⟩,⟨Z1569,(R Z5407 u127 127),Z1569,Z1569⟩,⟨Z2668,(R Z6484 u47 47),Z2668,Z2668⟩,⟨Z3762,Z7423,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4135,(R Z7675 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z4945 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R Z5746 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2908 120),(R Z6775 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z281,(R Z4415 u126 126),Z281,Z281⟩,⟨Z1155,(R Z5087 u127 127),Z1155,Z1155⟩,⟨(R u120 Z2068 120),(R Z5994 u95 95),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6979 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),(R (R Z4725 u124 124) u127 127),(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5279,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6298,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3591,(R Z7164 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z4825 u78 78) u127 127),Z758,Z758⟩,⟨Z1659,(R Z5551 u109 109),Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R Z6554 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3830,(R (R Z7458 u47 47) u95 95),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4210,(R (R Z7727 u46 46) u47 47),(R u4 Z150 4)⟩,⟨(R u117 Z1053 117),Z5003,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,(R Z5806 u127 127),Z1952,Z1952⟩,⟨(R u121 Z2935 121),(R Z6803 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z332 u67 67),(R Z4526 u112 112),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5159,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2174 106),Z6054,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3373,(R Z7034 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),(R Z4746 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1459,Z5328,Z1459,Z1459⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3642,Z7332,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4873 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),Z5572,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2742 117),(R Z6620 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3876,(R Z7508 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4250 u127 127),(R (R Z7787 u46 46) u95 95),(R u68 Z172 68)⟩,⟨Z1091,(R Z5031 u109 109),Z1091,Z1091⟩,⟨Z1984,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1984,Z1984⟩,⟨(R u57 Z2953 57),(R Z6866 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4614 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5186 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2212 u11 11) u47 47),Z6126,(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,⟨Z3441,Z7076,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4767 u78 78) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1507,(R Z5372 u127 127),Z1507,Z1507⟩,⟨Z2608,Z6426,Z2608,Z2608⟩,⟨Z3725,(R Z7384 u46 46),Z3725,Z3725⟩⟩,⟨⟨Z899,(R (R Z4892 u78 78) u126 126),Z899,Z899⟩,⟨Z1802,(R (R Z5680 u109 109) u112 112),Z1802,Z1802⟩,⟨(R u53 Z2763 53),(R Z6678 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3987 u78 78),(R Z7554 u47 47),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4091 u109 109),(R Z7640 u47 47),(R u1 Z18 1)⟩,⟨(R Z966 u67 67),Z4923,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u68 Z1848 68),(R Z5724 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6742,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨Z249,Z4374,Z249,Z249⟩,⟨Z1125,Z5064,Z1125,Z1125⟩,⟨Z2032,(R (R Z5868 u126 126) u127 127),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6941,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4674,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1326,(R Z5234 u127 127),Z1326,Z1326⟩,⟨Z2249,Z6256,Z2249,Z2249⟩,⟨Z3547,(R Z7124 u46 46),Z3547,Z3547⟩⟩,⟨⟨Z719,(R (R Z4796 u78 78) u124 124),Z719,Z719⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5415 u124 124) u126 126),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2675,Z6502,Z2675,Z2675⟩,⟨Z3780,(R Z7431 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4158 u109 109),(R Z7685 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4951 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),(R (R Z5789 u109 109) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z304,Z4478,Z304,Z304⟩,⟨Z1167,Z5110,Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z6010,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,(R Z6998 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4730 u126 126) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,(R Z5284 u127 127),Z1409,Z1409⟩,⟨Z2445,Z6312,Z2445,Z2445⟩,⟨Z3603,Z7296,Z3603,Z3603⟩⟩,⟨⟨Z773,(R (R Z4848 u78 78) u127 127),Z773,Z773⟩,⟨(R u65 Z1694 65),(R Z5557 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2727 53),Z6562,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3840,(R Z7471 u47 47),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4219,(R Z7755 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5007,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R (R Z5815 u124 124) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2939 121),Z6824,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4542 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R (R Z5165 u109 109) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2179 106),Z6074,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩,⟨⟨Z602,(R Z4751 u78 78),Z602,Z602⟩,⟨Z1472,(R Z5333 u112 112),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6370,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,(R Z7340 u47 47),Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R Z4877 u78 78) u109 109),Z859,Z859⟩,⟨(R u106 Z1755 106),(R Z5580 u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2747 117),(R Z6638 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3880,(R Z7513 u95 95),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4269,Z7797,(R u1 Z176 1)⟩,⟨Z1100,(R Z5036 u112 112),Z1100,Z1100⟩,⟨(R Z2003 u47 47),(R (R Z5841 u112 112) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6875 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4626 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5194,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u75 Z2219 75),Z6138,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3472,Z7080,Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4773 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1517,(R Z5388 u126 126),Z1517,Z1517⟩,⟨Z2613,(R Z6440 u47 47),Z2613,Z2613⟩,⟨Z3730,(R (R Z7392 u46 46) u47 47),Z3730,Z3730⟩⟩,⟨⟨Z911,(R (R Z4897 u78 78) u127 127),Z911,Z911⟩,⟨(R Z1813 u67 67),(R Z5688 u112 112),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u117 Z2785 117),(R (R Z6692 u46 46) u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7567,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4111 u124 124),(R (R Z7656 u46 46) u95 95),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4930 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R (R Z5731 u109 109) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6746,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z257,(R Z4391 u109 109),Z257,Z257⟩,⟨Z1129,(R Z5071 u126 126),Z1129,Z1129⟩,⟨Z2052,Z5966,Z2052,Z2052⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6956 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4690 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1336,(R Z5256 u126 126),Z1336,Z1336⟩,⟨(R Z2266 u42 42),Z6270,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3570,Z7132,Z3570,Z3570⟩⟩,⟨⟨(R u75 Z736 75),(R Z4815 u78 78),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨(R u96 Z1646 96),(R Z5525 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u120 Z2693 120),(R Z6518 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3789,(R Z7440 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4182 u126 126),(R Z7693 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z4974,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R (R Z5795 u109 109) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2926 57),Z6788,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z317,Z4494,Z317,Z317⟩,⟨Z1178,(R Z5131 u112 112),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6018 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3341,Z7014,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z566 4),(R Z4735 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5291 u109 109) u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6326,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3613,Z7302,Z3613,Z3613⟩⟩,⟨⟨(R Z783 u32 32),(R Z4854 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R (R Z5563 u109 109) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R (R Z6588 u46 46) u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3860,(R Z7479 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4227 u112 112),(R (R Z7763 u46 46) u47 47),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5021 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R (R (R Z5820 u109 109) u112 112) u124 124),Z1970,Z1970⟩,⟨(R u121 Z2943 121),(R Z6835 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4549 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5171 u109 109) u127 127),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u106 Z2183 106),(R Z6088 u46 46),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3388,(R Z7064 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z609,(R Z4757 u78 78),Z609,Z609⟩,⟨(R Z1495 u95 95),(R Z5339 u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2576,(R Z6386 u46 46),Z2576,Z2576⟩,⟨Z3690,(R Z7358 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z877,(R (R (R Z4882 u78 78) u109 109) u127 127),Z877,Z877⟩,⟨Z1787,Z5654,Z1787,Z1787⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3884,(R Z7522 u95 95),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4282 u109 109),Z7818,(R u65 Z202 65)⟩,⟨Z1107,(R (R Z5041 u112 112) u127 127),Z1107,Z1107⟩,⟨Z2010,(R (R Z5846 u112 112) u127 127),Z2010,Z2010⟩,⟨(R u57 Z3002 57),Z6888,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,(R (R Z4643 u109 109) u126 126),Z387,Z387⟩,⟨(R u121 Z1280 121),Z5202,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2224 75),(R Z6154 u46 46),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3493,Z7089,Z3493,Z3493⟩⟩,⟨⟨Z655,(R Z4779 u78 78),Z655,Z655⟩,⟨(R Z1521 u32 32),(R (R Z5394 u109 109) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2637,(R Z6458 u95 95),Z2637,Z2637⟩,⟨Z3737,Z7401,Z3737,Z3737⟩⟩,⟨⟨Z916,Z4904,Z916,Z916⟩,⟨(R Z1817 u67 67),(R Z5697 u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4041 u78 78) u126 126),(R Z7585 u47 47),(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R Z7609 u47 47),(R u1 Z9 1)⟩,⟨(R Z942 u27 27),(R Z4913 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1828 4),(R (R Z5707 u126 126) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),Z6732,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4303 u124 124),(R Z7830 u47 47),(R u65 Z213 65)⟩,⟨Z1116,(R Z5048 u124 124),Z1116,Z1116⟩,⟨Z2021,(R Z5855 u126 126),Z2021,Z2021⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6919,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4650 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z5224,Z1302,Z1302⟩,⟨(R u75 Z2233 75),Z6234,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩,⟨⟨Z664,(R Z4787 u78 78),Z664,Z664⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5401 u112 112) u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2661,(R Z6478 u46 46),Z2661,Z2661⟩,⟨Z3758,Z7412,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4123,(R Z7670 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4938,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R Z5740 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z6770 u95 95),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4411 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R Z5081 u112 112),Z1146,Z1146⟩,⟨Z2060,Z5986,Z2060,Z2060⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6968 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),(R Z4705 u127 127),(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5266 u126 126),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2313,(R Z6284 u47 47),Z2313,Z2313⟩,⟨Z3586,(R Z7149 u47 47),Z3586,Z3586⟩⟩,⟨⟨Z746,(R Z4821 u78 78),Z746,Z746⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5535 u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u120 Z2705 120),Z6542,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3806,(R Z7455 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4198,(R Z7720 u47 47),(R u4 Z145 4)⟩,⟨(R u53 Z1030 53),(R Z4995 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1945 u46 46),(R (R Z5801 u112 112) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6797 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z328 u67 67),(R Z4510 u127 127),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R Z1203 u32 32),(R Z5146 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2169 106),Z6042,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3357,(R Z7027 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4743 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),(R (R Z5310 u124 124) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6338 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3637,(R Z7317 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4869 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),(R (R Z5569 u112 112) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2739 117),Z6610,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3873,Z7490,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4245 u126 126),(R Z7780 u95 95),(R u68 Z169 68)⟩,⟨Z1088,(R Z5028 u127 127),Z1088,Z1088⟩,⟨Z1975,(R (R Z5827 u109 109) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2948 57),(R Z6851 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4598,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z5180 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2188 106),Z6110,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3417,Z7071,Z3417,Z3417⟩⟩,⟨⟨Z621,(R Z4763 u78 78),Z621,Z621⟩,⟨Z1500,Z5364,Z1500,Z1500⟩,⟨Z2602,(R Z6414 u95 95),Z2602,Z2602⟩,⟨Z3719,(R (R Z7367 u47 47) u95 95),Z3719,Z3719⟩⟩,⟨⟨Z890,(R (R (R Z4888 u78 78) u112 112) u127 127),Z890,Z890⟩,⟨Z1796,(R Z5677 u124 124),Z1796,Z1796⟩,⟨(R u53 Z2760 53),Z6666,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z3982 u78 78),(R (R Z7536 u47 47) u95 95),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4086,(R Z7630 u47 47),(R u1 Z13 1)⟩,⟨Z956,(R Z4919 u126 126),Z956,Z956⟩,⟨(R u4 Z1836 4),Z5720,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2844 117),Z6737,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z225,(R Z4309 u127 127),(R (R Z7843 u46 46) u47 47),Z225⟩,⟨Z1122,(R (R Z5055 u124 124) u127 127),Z1122,Z1122⟩,⟨Z2027,(R (R Z5862 u126 126) u127 127),Z2027,Z2027⟩,⟨(R Z3074 u64 64),Z6934,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4666 u112 112) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,Z5229,Z1313,Z1313⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨Z3540,(R Z7119 u95 95),Z3540,Z3540⟩⟩,⟨⟨Z707,(R (R Z4792 u78 78) u112 112),Z707,Z707⟩,⟨Z1573,(R Z5409 u124 124),Z1573,Z1573⟩,⟨Z2669,Z6486,Z2669,Z2669⟩,⟨Z3763,Z7428,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4142,(R Z7678 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4947,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R (R Z5750 u124 124) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2914 57),(R Z6776 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z301,(R Z4418 u127 127),Z301,Z301⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨(R u120 Z2072 120),Z5998,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3237 u47 47),Z6987,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4726 u124 124) u127 127),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u91 (R u75 Z1387 75) 91),Z5280,(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨(R Z2320 u46 46),Z6302,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3594,(R (R Z7167 u46 46) u47 47),Z3594,Z3594⟩⟩,⟨⟨Z762,(R Z4840 u78 78),Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z5552 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z6556 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3833,(R Z7459 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4211,(R Z7730 u47 47),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z5004 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z5808 u124 124),Z1954,Z1954⟩,⟨(R u121 Z2936 121),(R Z6815 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z333 u67 67),Z4530,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5162 u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2175 106),Z6058,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3375,Z7053,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4748 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5329,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4874 u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z5576 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2743 117),Z6622,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3877,(R Z7509 u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4251 u127 127),(R (R Z7788 u47 47) u95 95),(R u68 Z173 68)⟩,⟨Z1092,(R (R Z5033 u109 109) u124 124),Z1092,Z1092⟩,⟨(R Z1998 u47 47),(R (R (R Z5836 u109 109) u124 124) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2955 57),(R Z6870 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4618 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5190 u124 124) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2214 u11 11) u47 47),Z6130,(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,⟨Z3469,Z7077,Z3469,Z3469⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4768 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1508,(R Z5382 u109 109),Z1508,Z1508⟩,⟨Z2609,Z6430,Z2609,Z2609⟩,⟨Z3726,(R Z7385 u47 47),Z3726,Z3726⟩⟩,⟨⟨Z901,(R (R Z4893 u78 78) u127 127),Z901,Z901⟩,⟨Z1803,(R (R Z5685 u109 109) u126 126),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6680 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3994 u78 78),(R Z7558 u47 47),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,Z7641,(R u65 Z20 65)⟩,⟨Z970,Z4926,Z970,Z970⟩,⟨(R u68 Z1851 68),(R (R Z5725 u109 109) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6743,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z250,Z4378,Z250,Z250⟩,⟨Z1126,(R Z5065 u109 109),Z1126,Z1126⟩,⟨Z2039,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2039,Z2039⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4682 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,Z5249,Z1328,Z1328⟩,⟨Z2259,(R Z6260 u95 95),Z2259,Z2259⟩,⟨Z3548,(R Z7125 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u75 Z732 75),(R (R Z4797 u78 78) u126 126),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨(R u96 Z1643 96),(R (R Z5416 u124 124) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2680,Z6506,Z2680,Z2680⟩,⟨Z3784,Z7434,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4166,(R Z7688 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4970,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),(R Z5791 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),Z6783,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z306,(R Z4486 u112 112),Z306,Z306⟩,⟨Z1174,(R Z5113 u126 126),Z1174,Z1174⟩,⟨(R u57 Z2097 57),(R Z6013 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3331,(R (R Z7005 u46 46) u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4731 u126 126) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1410,(R (R Z5285 u109 109) u112 112),Z1410,Z1410⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z6314 u95 95),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3606,Z7297,Z3606,Z3606⟩⟩,⟨⟨(R Z779 u32 32),(R Z4850 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5558 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R Z6570 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3854,(R Z7475 u46 46),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4221 u109 109),(R Z7756 u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z5009 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R Z5816 u126 126) u127 127),Z1965,Z1965⟩,⟨(R u121 Z2940 121),(R Z6825 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4545 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5166 u109 109),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2180 106),Z6078,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3382,(R Z7059 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z603,(R Z4752 u78 78),Z603,Z603⟩,⟨Z1473,Z5335,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3675,(R Z7344 u95 95),Z3675,Z3675⟩⟩,⟨⟨Z864,(R (R Z4878 u78 78) u109 109),Z864,Z864⟩,⟨Z1761,(R (R Z5584 u124 124) u126 126),Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R Z6642 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3881,Z7516,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4270,(R Z7800 u47 47),(R u1 Z180 1)⟩,⟨Z1101,(R Z5037 u112 112),Z1101,Z1101⟩,⟨Z2005,(R (R Z5842 u112 112) u127 127),Z2005,Z2005⟩,⟨Z2999,(R (R Z6878 u46 46) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),(R Z4630 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5199,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨Z3475,Z7083,Z3475,Z3475⟩⟩,⟨⟨(R Z651 u109 109),(R Z4775 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1518,(R Z5389 u127 127),Z1518,Z1518⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3732,(R Z7395 u47 47),Z3732,Z3732⟩⟩,⟨⟨Z913,(R (R (R Z4901 u78 78) u124 124) u126 126),Z913,Z913⟩,⟨(R Z1814 u67 67),(R (R Z5690 u112 112) u124 124),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u117 Z2786 117),(R Z6694 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4027 u78 78),(R Z7574 u46 46),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u126 126),(R (R Z7657 u47 47) u95 95),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4932,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z5733 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6764,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z258,(R Z4395 u112 112),Z258,Z258⟩,⟨Z1134,Z5074,Z1134,Z1134⟩,⟨(R Z2053 u56 56),Z5970,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3180 u64 64),Z6960,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4691 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,(R Z5257 u127 127),Z1337,Z1337⟩,⟨(R Z2268 u42 42),Z6274,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3581,(R Z7133 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u75 Z738 75),(R Z4817 u78 78),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5529 u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2695,(R Z6522 u47 47),Z2695,Z2695⟩,⟨Z3795,(R Z7441 u47 47),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4186 u127 127),(R Z7694 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4976 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1919 u109 109),(R Z5796 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2928 57),(R Z6789 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z321,(R Z4502 u124 124),Z321,Z321⟩,⟨(R Z1179 u95 95),(R Z5135 u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6020 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3351,(R Z7018 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R Z4737 u78 78),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨(R Z1420 u32 32),(R (R Z5295 u112 112) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,Z6330,Z2472,Z2472⟩,⟨Z3620,(R Z7303 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4856 u78 78) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1718,(R (R Z5564 u109 109) u126 126),Z1718,Z1718⟩,⟨(R u53 Z2735 53),(R (R Z6592 u47 47) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3861,(R Z7480 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4230,(R Z7766 u47 47),(R u68 Z165 68)⟩,⟨Z1070,(R Z5022 u112 112),Z1070,Z1070⟩,⟨Z1971,(R (R (R Z5821 u109 109) u112 112) u126 126),Z1971,Z1971⟩,⟨(R u121 Z2944 121),(R Z6836 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4550 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1224 120),(R (R Z5175 u112 112) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2184 106),(R Z6090 u47 47),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3390,(R Z7065 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z615,(R Z4759 u78 78),Z615,Z615⟩,⟨(R Z1496 u95 95),Z5352,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2581,(R Z6390 u47 47),Z2581,Z2581⟩,⟨Z3691,(R Z7359 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z882,(R (R Z4883 u78 78) u112 112),Z882,Z882⟩,⟨Z1788,(R Z5656 u112 112),Z1788,Z1788⟩,⟨(R u117 Z2752 117),(R Z6658 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3885,Z7525,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4283 u109 109),(R Z7820 u47 47),(R u65 Z206 65)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z2012,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2012,Z2012⟩,⟨(R u57 Z3010 57),(R Z6892 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4645 u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5205 u124 124),Z1288,Z1288⟩,⟨Z2226,(R Z6156 u46 46),Z2226,Z2226⟩,⟨Z3495,Z7090,Z3495,Z3495⟩⟩,⟨⟨Z657,(R (R Z4781 u78 78) u124 124),Z657,Z657⟩,⟨(R u96 Z1527 96),(R (R Z5395 u109 109) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2639,Z6462,Z2639,Z2639⟩,⟨Z3738,(R Z7402 u95 95),Z3738,Z3738⟩⟩,⟨⟨Z917,Z4905,Z917,Z917⟩,⟨Z1818,(R Z5700 u126 126),Z1818,Z1818⟩,⟨(R u53 Z2818 53),Z6716,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4042 u78 78) u126 126),Z7586,(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31754 ok31754)
