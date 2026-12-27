import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32690 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522871) (lf 104464342564896) (lf 155653)) (node (lf 99517413499043) (lf 102262098051100) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150149804) (lf 116561923440716) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 738667310071709708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3424613) (lf 104466221613116) (lf 10403029131)) (node (lf 26941055131661) (lf 12482723870) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 954875278705459276) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 91268994875406) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 810742499852582956) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 11543642156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 1022407285433204758) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868939) (lf 963882479369502796) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015642841255) (lf 9371864822732938641460) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187843240136) (lf 972878682836893752) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293449) (lf 7010483408616565243930) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8560081973902582349860) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1008918473160097820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015844192430) (lf 117661971955796) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454227497) (lf 7969840193544191967244) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1044942872669454404) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 17046683678) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 1008922872280514644) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 9530114062) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 918833288956182580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 8486511174787770613804) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1022420479841370138) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712007864) (lf 84672461881366) (lf 16712007864) (lf 16712007864))) (node (node (lf 33537050976269) (lf 1144030862041055239) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297257) (lf 123157516910646) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101288663) (lf 1044959921408114758) (lf 15101288663) (lf 15101288663)) (node (lf 3162391) (lf 8560081968405024210970) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3539279) (lf 101166210285606) (lf 122887)) (node (lf 3288670245) (lf 123152819290140) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 893003) (lf 5682272792713718054926) (lf 893003) (lf 893003))) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 1008926169741606942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 1022398488668962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 7305604288900155785236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819738705199775878) (lf 13825515598) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93091568025198314593337364) (lf 119858445107246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713690646) (lf 124805307826208) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980590828) (lf 747680006884605974) (lf 16980590828) (lf 16980590828))) (node (node (lf 10551816850933027127310) (lf 113254932398108) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 105016045559979) (lf 136351925076026) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288977) (lf 6051198665889813790732) (lf 6510288977) (lf 6510288977)) (node (lf 3277089) (lf 1044919782925271066) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3211609) (lf 107763951239216) (lf 1253509)) (node (lf 1400875) (lf 94565516541982) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 138553766936676) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958091) (lf 7231817309306648477710) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 102263507337244) (lf 5436088337) (lf 5436088337)) (node (lf 105015105904807) (lf 100067101294636) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412365) (lf 1022420479036063758) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 738671708118220820) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 15436144742) (lf 10268893333) (lf 10268893333)) (node (lf 846776247694688404) (lf 1144009971320356910) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103971162662587912732344344) (lf 1022413883576811558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389599345) (lf 855766397941694486) (lf 8389599345) (lf 8389599345))) (node (node (lf 1335331) (lf 819750793317302300) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 963872582355566650) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 6493947545257412608012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440943) (lf 7010555469509138186272) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 107762877497376) (lf 286731)) (node (lf 125905692598437) (lf 14227767324) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 125358016593996) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 91268860657676) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3408231) (lf 108864268189756) (lf 11476787339)) (node (lf 26941055082509) (lf 1144016568389681182) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 981896876469731404) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 96766553096206) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 954857687928700972) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409704) (lf 7600977387255553949740) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916691) (lf 1022425977131155478) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 1044916484390387732) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946186) (lf 1035940073407561804) (lf 119859250946186) (lf 119859250946186)) (node (lf 855785096552530070) (lf 1135006070466281524) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9150593986187843141784) (lf 124807186874428) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260685) (lf 7969714100451206758426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7010609514903689986084) (lf 1597587)) (node (lf 127005875298467) (lf 1008919572671741980) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 14227996756) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915945) (lf 108861046964236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774698310208405636) (lf 3473779) (lf 1044943972181082182) (lf 774698310208405636)) (node (lf 130304007577765) (lf 112157702848542) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1008923971792142422) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388643) (lf 1144008871808729132) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 124804905173018) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 7010483406417541988374) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 1026943869269082208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 833265998702641304) (lf 139650191573046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17114603735) (lf 127558583386192) (lf 17114603735) (lf 17114603735)) (node (lf 3326231) (lf 846761397710192666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3342673) (lf 104464745218086) (lf 1171591)) (node (lf 7046832169) (lf 1117018059967332380) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 136354072559706) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 6493929531958414721038) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 1144034160575987742) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022407284762116108) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 6051252713483388846100) (lf 958547) (lf 958547))) (node (node (lf 963870385950048390) (lf 14228185172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973740197) (lf 11677859886) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384967) (lf 16845635616) (lf 14564384967) (lf 14564384967)) (node (lf 2089087) (lf 7010555464011580047382) (lf 2089087) (lf 2089087))) (node (node (lf 18144022470681) (lf 123151745007644) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911276699) (lf 8265060181606887161914) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 7010429357724455305228) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 6493992592248802672672) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384593) (lf 3342681) (lf 127555160834096) (lf 1384593)) (node (lf 3959775267) (lf 837768490630152222) (lf 3959775267) (lf 3959775267)) (node (lf 8486466154191170060422) (lf 138553901154406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 84671925010446) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 112159112134684) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 7527109346167288709164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1022401787740766228) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 6936768486617095995412) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 1106032) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930775) (lf 9371783757939645825076) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764553) (lf 124805710479398) (lf 119311441764553) (lf 119311441764553)) (node (lf 14167666970339759226976) (lf 882787995705966614) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 12013838499) (lf 12080021532) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810909) (lf 9150566947541339553850) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132933) (lf 7969687071156861091852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178801) (lf 6936804522011184791584) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 118757993938976) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 15301640220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638307647519) (lf 139651667968076) (lf 34638307647519) (lf 34638307647519)) (node (lf 1071983720075411622) (lf 7969786150348663422988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7453250302387237781643) (lf 3539303) (lf 118759872987196) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 14362001438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 9371972922318135263308) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 103363622961166) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318323159184) (lf 918828889500385324) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 15234940950) (lf 14698569923) (lf 14698569923)) (node (lf 66528440164409) (lf 6051225692985136201750) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18143888236557) (lf 954876379626373198) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515577) (lf 7600896327959819272246) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064346) (lf 124807321092158) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3211535) (lf 90170288537626) (lf 3211535) (lf 3211535)))) (node (node (node (lf 172037) (lf 3457357) (lf 103365099356196) (lf 172037)) (node (lf 8486322021408760414342) (lf 1144030862041055260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729795) (lf 119861129461846) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918828891648401540) (lf 3449251) (lf 127557845188696) (lf 918828891648401540)) (node (lf 103915460010125) (lf 1008919572671741982) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1144034160576168026) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 7305586274501646270484) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087250813060) (lf 1144013269854748679) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 8264961095818015064110) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 1044959918455324698) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072827) (lf 87970996813846) (lf 2072827) (lf 2072827))) (node (node (lf 18144022421519) (lf 1144050653720461432) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424494424216) (lf 113262180548666) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114554575) (lf 5682236762817187397644) (lf 17114554575) (lf 17114554575)) (node (lf 3408159) (lf 855768596964950042) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335889) (lf 3490133) (lf 101166881374256) (lf 335889)) (node (lf 12416524455) (lf 136347495825436) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 126458870415456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3277185) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 126451354222622) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920481182758551566) (lf 124803965648908) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 14630821978) (lf 3825410071) (lf 3825410071)) (node (lf 99517816152213) (lf 7600977388355065577518) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1022418281489170468) (lf 14430134423) (lf 14430134423)) (node (lf 17114718399) (lf 96767089967126) (lf 17114718399) (lf 17114718399))) (node (node (lf 87046200935750735069642768) (lf 138546786844700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9224227824150619963546) (lf 7822347331036307374138) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 81373255860236) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 90170691190816) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646761) (lf 3473755) (lf 855785089639366712) (lf 1646761)) (node (lf 12550774955) (lf 837769590141796382) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 17046683760) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7231844330904412749838) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 125353251864604) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1022418280415428628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566549) (lf 8560081965106489327636) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 16912523388) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 119858847760436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 1022424879364341808) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 837769590141796380) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9298167921729048674362) (lf 139100906021045) (lf 139100906021045)) (node (lf 1062977070778040516) (lf 7010483400919983849484) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375413) (lf 7010609512704666730528) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 7231916400593078714404) (lf 1597573)) (node (lf 56628540153895) (lf 16912449564) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015911309487) (lf 13825343566) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498697) (lf 101164465455116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42333143965709) (lf 3441003) (lf 12751339582) (lf 42333143965709)) (node (lf 97318390292645) (lf 15435874334) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 981897975981359182) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 8560145012202737745934) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004497941) (lf 95666438012974) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 954857686519414828) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1022407285701640218) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 7010456384819777716246) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537051025421) (lf 1035944471454072916) (lf 33537051025421) (lf 33537051025421)) (node (lf 94300641405253634983526424) (lf 113261912113206) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569931) (lf 1022435875822960708) (lf 14698569931) (lf 14698569931)) (node (lf 3178773) (lf 7010555466210603302938) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3408207) (lf 6789194543922755797030) (lf 1220741)) (node (lf 2751782949) (lf 1008926169741606940) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 14362214486) (lf 1613893) (lf 1613893)) (node (lf 1117020815994978472) (lf 6493920524759159963662) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 1144027563506122782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1144039658134306916) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 5903651739295679725588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 13690830853) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1022418281220735008) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 90170020102166) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 100059182252060) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550600218) (lf 123157785346106) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139653010899150) (lf 639588118269378572) (lf 139653010899150) (lf 139653010899150)) (node (lf 3522847) (lf 108861986488346) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3473751) (lf 7969840213335401267248) (lf 1253511)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 5903651735997144842254) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 95666437472284) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197967) (lf 1022399588314824718) (lf 13893197967) (lf 13893197967)) (node (lf 111830139851395718072385586) (lf 8560009907512451268628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 15301640197) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 981880383795314734) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 1022425978070679588) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523849825) (lf 7010609507207108591638) (lf 8523849825) (lf 8523849825))) (node (node (lf 15033704600) (lf 918828887084204060) (lf 15033704600) (lf 15033704600)) (node (lf 33539064504365) (lf 9298086856935755857978) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 7010438364923710062604) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 91270202834976) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1812045835) (lf 3490145) (lf 12348686392) (lf 1812045835)) (node (lf 11745452171) (lf 963870381587218462) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 7896134317226884448332) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 87970459942926) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422724115) (lf 245765) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 124804502519828) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 7231970434992514236436) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859676187) (lf 17046683655) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107957911) (lf 12080513076) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 1044959919931719728) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 1144014369366392860) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135011022429913260) (lf 1135009369001164858) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1062975421309026468) (lf 8560009903114404757516) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359031) (lf 7969840204539308245024) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 8560145022098342395936) (lf 548869)) (node (lf 125905692565667) (lf 1144016568389681180) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 7969732107153134878732) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3457381) (lf 8560145037491505184828) (lf 11476770955)) (node (lf 33538124898341) (lf 1008908577555300382) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047159881) (lf 9371900864724097204300) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 6936768483318561112078) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 11543085061) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526761) (lf 136350985551916) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 792716004433461270) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 107762072190996) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 981896877879017548) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015642841239) (lf 9371900851529957670964) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265118743802991411352) (lf 15235219512) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326217) (lf 7231844337501482516506) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3162439) (lf 828752496758816804) (lf 1335435)) (node (lf 127004935774371) (lf 1026932871938015260) (lf 127004935774371) (lf 127004935774371)) (node (lf 139650796044470) (lf 119860995244116) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738633) (lf 103363488743436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112709673787531) (lf 3359091) (lf 118760409858116) (lf 112709673787531)) (node (lf 103915460059277) (lf 927853678659469342) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 9371954912317672259668) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 118756785979406) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840616371656237060) (lf 927840488345157684) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 1008900882047959084) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 1130506870898262042) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16711876792) (lf 6493974572352735019030) (lf 16711876792) (lf 16711876792))) (node (node (lf 10477894764999764770828) (lf 1035947769988956250) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136901614297241) (lf 12214730806) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101288655) (lf 124809065988176) (lf 15101288655) (lf 15101288655)) (node (lf 3211543) (lf 7010591495007622332442) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3211601) (lf 8560118003799113007142) (lf 188423)) (node (lf 3825541157) (lf 1135030259721961500) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 125358956118106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 5903633721598635327502) (lf 892971) (lf 892971))) (node (node (lf 113811198697611) (lf 3539325) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488437388) (lf 119854284357662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049612) (lf 1022399588180606988) (lf 129756131049612) (lf 129756131049612)) (node (lf 7583965233) (lf 693635711844433940) (lf 7583965233) (lf 7583965233))) (node (node (lf 963853893275631750) (lf 13825531982) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 123156980039726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 972865487086747680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105000063164) (lf 91269531746326) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10551816850933027094542) (lf 116553869934620) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 6493920523659648335884) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 118757591285786) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3227993) (lf 108863462883376) (lf 1384581)) (node (lf 3154485291) (lf 819750793317302302) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 139653278580836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 7305604285601620901902) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 229381) (lf 5436219409) (lf 5436219409)) (node (lf 105015105872015) (lf 7527091331768779194412) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 1022425976594284558) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 917509) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163456660) (lf 100067638165556) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103972048137830297584074776) (lf 1022421580158320678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599329) (lf 104463671476246) (lf 8389599329) (lf 8389599329))) (node (node (lf 2617548835) (lf 11677319196) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 9298122885732774887482) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 7231916398394055458848) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 891800692518862880) (lf 548875)) (node (lf 125906229502117) (lf 14362001436) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576082975) (lf 13691125836) (lf 34638576082975) (lf 34638576082975)) (node (lf 1071984270166999238) (lf 7010555458514021908492) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13624270987) (lf 3424615) (lf 972880879511273532) (lf 13624270987)) (node (lf 33538393350157) (lf 13690830878) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 1008918474234003532) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 101164599672846) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 1008900883457245228) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 7822338316140471222316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 124804636737558) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 118757188632596) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 112159112429644) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 828762948696850582) (lf 1144013269855240244) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9150593986187708924056) (lf 1022435875286089788) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293453) (lf 87971265249306) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7231970443788607258660) (lf 1597603)) (node (lf 127005875364007) (lf 113257214492700) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277955) (lf 136353669906516) (lf 13356277955) (lf 13356277955)) (node (lf 136904835899593) (lf 9395896332) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3506547) (lf 118760544075846) (lf 918813498284261508)) (node (lf 103915728511117) (lf 1117004865827602462) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1135024762163953750) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 6493929535256949604372) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 1035926879402246196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388627) (lf 98967723868206) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 972862188551864346) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 7231844335302459260950) (lf 1040507) (lf 1040507))) (node (node (lf 18144022454295) (lf 123154228707424) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424628740264) (lf 7600977392753112088630) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 17114603727) (lf 15235481688) (lf 17114603727) (lf 17114603727)) (node (lf 3375389) (lf 7969840201240773361690) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3375445) (lf 11140726822) (lf 1237127)) (node (lf 7046897705) (lf 126451354222620) (lf 7046897705) (lf 7046897705)) (node (lf 117111747322053) (lf 138553095848026) (lf 117111747322053) (lf 117111747322053)) (node (lf 909355) (lf 6936651389728249266190) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34637904994319) (lf 123152819290142) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 6493974571253223391252) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 136351119769646) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384919) (lf 1044959918857977888) (lf 14564384919) (lf 14564384919)) (node (lf 8523800687) (lf 7231916392896497319958) (lf 8523800687) (lf 8523800687))) (node (node (lf 18144022470673) (lf 125351036698652) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015911211163) (lf 918836586081779770) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 7231790286609372577804) (lf 15101272225) (lf 15101272225)) (node (lf 3309861) (lf 6789140497428692369440) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646737) (lf 3359067) (lf 846777890384609336) (lf 1646737)) (node (lf 3959775243) (lf 12080021534) (lf 3959775243) (lf 3959775243)) (node (lf 8486466157489772093574) (lf 139653412798566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 6493974567954688507918) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 113258623778844) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 7822257251347178405932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1022405086275698708) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 7010555462912068419604) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393365) (lf 16643981317) (lf 12416393365) (lf 12416393365)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 15235072038) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 7969876227838769135638) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 918833285130780700) (lf 11476983971) (lf 11476983971)) (node (lf 68723570745373) (lf 9298140900131284402234) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 84671790792716) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211569) (lf 7010591498306157215776) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 127554087092256) (lf 1138821)) (node (lf 8412526040113556504708) (lf 15435874332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672815) (lf 117661569302606) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3342697) (lf 127555966140476) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 14630469662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 1144026463994773580) (lf 6107537483) (lf 6107537483)) (node (lf 1135037413527748780) (lf 855761999895183374) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 918829990421299246) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 16845553686) (lf 14698569875) (lf 14698569875)) (node (lf 8121131097) (lf 6493947550754970746902) (lf 8121131097) (lf 8121131097))) (node (node (lf 33537319477275) (lf 981897977390645326) (lf 33537319477275) (lf 33537319477275)) (node (lf 31339772813337) (lf 8264979114614571089974) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558312547386998810) (lf 972881979761164350) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244303) (lf 91269800181786) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3490125) (lf 104464611000356) (lf 303109)) (node (lf 8486322024707362447494) (lf 1008923970718318620) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161600707) (lf 123159664394326) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 5534689832924518449166) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 113257214492702) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249124497688531386380) (lf 8486529217773582450784) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 675621313334919188) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 12214902838) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 102266258800686) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 1022407286104293408) (lf 117112082825364) (lf 117112082825364)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121431) (lf 94560953024540) (lf 34636831121431) (lf 34636831121431)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 17114521807) (lf 5903597691702104670220) (lf 17114521807) (lf 17114521807)) (node (lf 3440927) (lf 7969849208440028119066) (lf 3440927) (lf 3440927)))) (node (node (node (lf 598033) (lf 3359063) (lf 8560118009296671146032) (lf 598033)) (node (lf 15637749927) (lf 138546787516444) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 15033303136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133264657432618) (lf 675618014800035854) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 8925724700) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 1117019159478976542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920481182758518798) (lf 15234859020) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 811091) (lf 720657309608706068) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 15033475168) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 8265060175009817395246) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 1022420480512458788) (lf 14430036119) (lf 14430036119)) (node (lf 140204511707326) (lf 8560081966206000955414) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10625756950164750401552) (lf 139646432690204) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224218816401005428890) (lf 8265069188806141919290) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 5682272791614206427148) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 8560027928508030550048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7379454317793767374980) (lf 3490139) (lf 104465953177656) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 12214255646) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 138555109113976) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 7305631307199385174030) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 136348368306204) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 1022420479438716948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566517) (lf 7010591491709087449108) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407757334) (lf 123157382692916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622493385) (lf 124806381568048) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 972859988790345750) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275619) (lf 12214255644) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 9371954898024021098554) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062977070778040484) (lf 720652911562194956) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424565) (lf 7231970441589584003104) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 792723699739787300) (lf 1138823)) (node (lf 56628540203047) (lf 17046683676) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866551) (lf 136353267253326) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642343) (lf 7010609501709550452748) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217805837) (lf 3457387) (lf 891820483728162884) (lf 42334217805837)) (node (lf 103915728511147) (lf 917534) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1008919573745631310) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 882783597659455502) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 1116988374025961518) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 8265105209906579554348) (lf 3691405347) (lf 3691405347)) (node (lf 64327135043605) (lf 1022408385213284378) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 7231817313704694988822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888187405) (lf 116557158940756) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289750265880) (lf 116560447045686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698569883) (lf 15235317828) (lf 14698569883) (lf 14698569883)) (node (lf 3195157) (lf 7231916395095520575514) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3440975) (lf 96768163708966) (lf 1351813)) (node (lf 3288670247) (lf 119854284357660) (lf 3288670247) (lf 3288670247)) (node (lf 55530505150531) (lf 136353804124246) (lf 55530505150531) (lf 55530505150531)) (node (lf 909421) (lf 7010429358823966933006) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 1008922871206674462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 9372081021903331885156) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194609) (lf 6493947549655459119124) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517546404981246148614) (lf 13691297868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 113261375242286) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1022420480244023328) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566525) (lf 8560027923010472411158) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636696870927) (lf 102258473943068) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 125356808634426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010866382) (lf 78074720927756) (lf 139653010866382) (lf 139653010866382)) (node (lf 3178785) (lf 8560181047596826542106) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3490135) (lf 103365904662576) (lf 1384583)) (node (lf 12416589993) (lf 837764092583575582) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 6493947546356924235790) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 95666571690012) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 7527055302971760164908) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1022401787338113038) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 6493992585651732906004) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 15301910628) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163571364) (lf 1008901981559586862) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526426882133) (lf 124805576261668) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817073) (lf 846759198686937110) (lf 8523817073) (lf 8523817073))) (node (node (lf 15033704592) (lf 1008900880973791260) (lf 15033704592) (lf 15033704592)) (node (lf 33539064504349) (lf 7896161328929044070458) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 7305586270103599759372) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 8560036935707285307424) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 118759604551736) (lf 2885787659)) (node (lf 12550758563) (lf 981884780365135902) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 8412643151291691417676) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 8560009904213916385294) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570207763) (lf 1089566) (lf 5570207763) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 123156845821996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 15234924564) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 846758099175309332) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 17046757502) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 136351522422836) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 1022420481854636088) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 12482723868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198964) (lf 1144016568390123578) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 103364830920736) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3211577) (lf 7305793446681575456800) (lf 155655)) (node (lf 125906229436579) (lf 13690830876) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 119860458373196) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777063) (lf 90169349013516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3506533) (lf 882808886426894396) (lf 13624254603)) (node (lf 24741897609229) (lf 102262098051102) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 963882477960216652) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 7010555459613533536270) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 11543814188) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526737) (lf 138550008840236) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698586323) (lf 792716006044074006) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 108861583835156) (lf 8523800663) (lf 8523800663))) (node (node (lf 119857170497674) (lf 1008918475643289676) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015642742935) (lf 9150566944242804670516) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150593986187843240088) (lf 1022424880169648188) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3227975) (lf 101166076067876) (lf 1597579)) (node (lf 100617059360931) (lf 112157702848540) (lf 100617059360931) (lf 100617059360931)) (node (lf 139650796044462) (lf 123159530176596) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751488355205487591464) (lf 104463000387596) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552835723) (lf 3391859) (lf 127556503011396) (lf 112711552835723)) (node (lf 103915728511141) (lf 954875276826345502) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1144030862041284692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735087) (lf 127552879132686) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 954862085975212084) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1022421579353014298) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904768684216) (lf 6789122477532624715798) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10478020867438799962132) (lf 119855693824090) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136901614280873) (lf 136351656640566) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114603739) (lf 811088) (lf 17114603739) (lf 17114603739)) (node (lf 3227927) (lf 828746999200677914) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3244369) (lf 103365233573926) (lf 319495)) (node (lf 7046766629) (lf 1035953265466703900) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 126458467762266) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 6051207674188580175886) (lf 909411) (lf 909411))) (node (node (lf 783705509597364358) (lf 3359103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1433647) (lf 1117012562409111582) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1022401787203895308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974965) (lf 7969687075554907602964) (lf 974965) (lf 974965))) (node (node (lf 7896026202252887867526) (lf 14227767301) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593222676) (lf 125356003328046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384979) (lf 1022435873407041568) (lf 14564384979) (lf 14564384979)) (node (lf 16980590780) (lf 6789194535126662774806) (lf 16980590780) (lf 16980590780))) (node (node (lf 10551816850382935736334) (lf 117653515780124) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916399648923) (lf 139650460008506) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288929) (lf 6789068428839538032652) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 127553684439066) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3277145) (lf 11811815472) (lf 1646725)) (node (lf 3959791659) (lf 11677319198) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 15435956326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 693632413309550606) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 1089564) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 8264961094718503436332) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 124804099866638) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 91269397528596) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 1089648) (lf 12416393367) (lf 12416393367)) (node (lf 1499191) (lf 102266661453876) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 1022424878693253158) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389533793) (lf 8560145016600784257046) (lf 8389533793) (lf 8389533793))) (node (node (lf 2885984291) (lf 1008901980485435420) (lf 2885984291) (lf 2885984291)) (node (lf 33538661785629) (lf 8265123232001670463546) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598382910851810972958756) (lf 7010456379322219577356) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506479) (lf 792721500716531744) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 108862389141536) (lf 286739)) (node (lf 6641602578041397330052) (lf 14630469660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 136353133035596) (lf 69823216705583) (lf 69823216705583)) (node (lf 1071984270166999206) (lf 7231916387398939181068) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11476885643) (lf 3457383) (lf 12617121852) (lf 11476885643)) (node (lf 33538124849165) (lf 13825064990) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 1026932872743518284) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 7010609502809062080526) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 1026915281966759980) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 7896125292435443646508) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 82471627128854) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 127553281785876) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983751221386) (lf 112159246647372) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855785096552431766) (lf 9372080995515052818484) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794139) (lf 15235252284) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 6493992588950267789338) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 846766895268331556) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1135020364117164060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624713411) (lf 138552693194836) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899561) (lf 1044912086343876620) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 14496235600) (lf 7527046280383705464964)) (node (lf 130304812916909) (lf 1144026463994478622) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386436) (lf 1144031961552912470) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 6789077440436839301140) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230218758660702340) (lf 1116991672560844852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 810743597954924590) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 15234973722) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007707) (lf 7305631311597431685142) (lf 1007707) (lf 1007707))) (node (node (lf 18144022454287) (lf 125353386180708) (lf 18144022454287) (lf 18144022454287)) (node (lf 1116994424628740248) (lf 9371954895824997842998) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14698602703) (lf 1044959922616074328) (lf 14698602703) (lf 14698602703)) (node (lf 3490077) (lf 103364428267546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3424597) (lf 6936804530807277813808) (lf 1368199)) (node (lf 11342766245) (lf 1117019159478976540) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 139652607492186) (lf 125908377247941) (lf 125908377247941)) (node (lf 811083) (lf 7010438366023221690382) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 3506559) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 34637770711055) (lf 1035953265466703902) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 1022420478901846028) (lf 61028331806735) (lf 61028331806735)) (node (lf 974947) (lf 6789122476433113088020) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 14362402902) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995749) (lf 138550143057966) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 1022408385884373028) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800639) (lf 792716003158392854) (lf 8523800639) (lf 8523800639))) (node (node (lf 53328528793629) (lf 126450682544156) (lf 53328528793629) (lf 53328528793629)) (node (lf 9224227824150620029098) (lf 9150503897146556252218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101264032) (lf 666609716033650700) (lf 15101264032) (lf 15101264032)) (node (lf 3162407) (lf 6936714450018637217824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384601) (lf 3391835) (lf 103366441533496) (lf 1384601)) (node (lf 11745468587) (lf 98963563118622) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489704943750) (lf 16643981424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 6936696425724523053070) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 116557158711324) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 8043618180232095678508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 1022407285298987028) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131061) (lf 792714903646765076) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 16644087928) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 1044959919260631078) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 1026919677798285340) (lf 12013854883) (lf 12013854883)) (node (lf 11658617006051033448476) (lf 9371927876426256826426) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 128108474179749) (lf 6493974566855176880140) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 828750297735561248) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 6789194542823244169252) (lf 1204357)) (node (lf 8412526040113757855876) (lf 917532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216672799) (lf 119860592590926) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243941) (lf 8560081960708442816524) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143932939) (lf 3359083) (lf 107764890763326) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 15033171998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107553867) (lf 9372081008709192351820) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7969849201842958352398) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 981880385204600878) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 7822347323339725979692) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 1044959918186889238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 6789095455934860443670) (lf 8121032793) (lf 8121032793))) (node (node (lf 15944730714125) (lf 963886877416013908) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136309) (lf 9297996782744185028662) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1044959920871243838) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 6789194537325686030362) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3539277) (lf 107763145932836) (lf 565253)) (node (lf 8486322024707295297670) (lf 117655261069340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 9150634525732254580904) (lf 5682263785514463297550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 1117005965339246622) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 1026943867859796064) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913489) (lf 7969669061156398088212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 12482723845) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286629) (lf 8264979110216524578862) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761551593620) (lf 1022408385615937568) (lf 118761551593620) (lf 118761551593620)) (node (lf 2056411) (lf 6789140491931134230550) (lf 2056411) (lf 2056411))) (node (node (lf 34636831121423) (lf 95660598870044) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159933796558) (lf 6493893502061884063756) (lf 123159933796558) (lf 123159933796558)) (node (lf 3473695) (lf 104463939911706) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 7010609521500759752752) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 139646433361948) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958125) (lf 82472901722126) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 9059942428) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155307) (lf 138546787516446) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920480632667160590) (lf 16845471756) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 15033171975) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 7896134300734210031662) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 1022421580024102948) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523849849) (lf 828744800177422358) (lf 8523849849) (lf 8523849849))) (node (node (lf 10805772432) (lf 837764092583575580) (lf 10805772432) (lf 10805772432)) (node (lf 9224227823600260169882) (lf 927843785336537146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 5903633720499123699724) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 6936723457217891975200) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138699) (lf 3539291) (lf 107764488110136) (lf 1138699)) (node (lf 11745452195) (lf 918834384642424862) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 139654620758136) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 720654011073822734) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 139646432673799) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 116559775957036) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 1022421578950361108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852564565) (lf 828743700665794580) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930389) (lf 1022435874480783408) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 10066984982) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 1008906378532012060) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 1026922977138868282) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 7969714092754625363980) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473717) (lf 7305757417884556427296) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7969786163542802956324) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 927853678659469340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866543) (lf 138552290541646) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 7231970430594467725324) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 108864805060676) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 16643981342) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1026933972255146062) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 107761669537806) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 9298122878036193493036) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486623812) (lf 1022413882771505178) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136904835801273) (lf 7305604289999667413014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477269) (lf 116557293158484) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308765289616048152) (lf 117659958689846) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698504347) (lf 124807857963078) (lf 14698504347) (lf 14698504347)) (node (lf 3277077) (lf 792718202181648410) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3457359) (lf 8560081975002093977638) (lf 1613957)) (node (lf 3825541159) (lf 1144034160575987740) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 138552827412566) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 666610815545278478) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 3441021) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 1144030862041055262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 1135033558256975974) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584161873) (lf 6936669407425293664276) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517546408279848181766) (lf 13690830855) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 1022424878290599968) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389500989) (lf 6494001593950499291158) (lf 8389500989) (lf 8389500989))) (node (node (lf 34636696838159) (lf 245788) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652608213198) (lf 5682263784414951669772) (lf 139652608213198) (lf 139652608213198)) (node (lf 3211553) (lf 972862187813601306) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3539287) (lf 8560136023695180660784) (lf 1646727)) (node (lf 15637815465) (lf 11543085086) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 15301738596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 6936669404126758780942) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 98964972404764) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 8264925065921484406828) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 1022405085873045518) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 6789140490831622602772) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 15435874309) (lf 5972959257) (lf 5972959257)) (node (lf 846777897163571348) (lf 9371954891426951331886) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526963769431) (lf 15235055652) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817057) (lf 103364159832086) (lf 8523817057) (lf 8523817057))) (node (node (lf 123156108083344) (lf 94565516541980) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860085) (lf 954865383100809274) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971941) (lf 82472767504396) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522861) (lf 6789194540624220913696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1812062219) (lf 3375461) (lf 127555697705016) (lf 1812062219)) (node (lf 12550758539) (lf 1008906378532012062) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 927853680941187148) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 738668409583337486) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 1105950) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933443) (lf 1022401787874983958) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 103364025614356) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 927853682350473292) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1022421581366280248) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 6493974574551758274586) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 954865381221548060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551150198956) (lf 9372080998813587701818) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 6936714439023520940044) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 855771895499833376) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3227961) (lf 882793493264105504) (lf 155659)) (node (lf 99517413531813) (lf 13825064988) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 123158993305676) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 8560027917512914272268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3539301) (lf 107764756545596) (lf 10403045515)) (node (lf 33538393350181) (lf 1135009369000722462) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 9150548943038434689100) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 792711605111881742) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 918828890909671468) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916739) (lf 1022420479572934678) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 9932767252) (lf 8523800631) (lf 8523800631))) (node (node (lf 119859250946194) (lf 1026932874152804428) (lf 119859250946194) (lf 119859250946194)) (node (lf 855785096552530086) (lf 9371954894725486215220) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9150562459341049888920) (lf 1022425979681292348) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244301) (lf 720660608143589402) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3260743) (lf 8560118002699601379364) (lf 1335443)) (node (lf 127005338427555) (lf 1144026463994478620) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650796011694) (lf 125358553464916) (lf 139650796011694) (lf 139650796011694)) (node (lf 136904835916005) (lf 107761535320076) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 3424627) (lf 13288210502) (lf 112711552868493)) (node (lf 97318390243469) (lf 1008918473160097822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 5682272796012252938260) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136316053) (lf 1008905281503756340) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 9298194935630231552044) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 1130507970409906202) (lf 119311307530389) (lf 119311307530389)) (node (lf 136904768684216) (lf 6936696430122569564182) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10478020867438799962124) (lf 1117012563281772634) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 136901614280857) (lf 138550679928886) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101255887) (lf 1859664) (lf 15101255887) (lf 15101255887)) (node (lf 3277079) (lf 101165404979226) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3260753) (lf 855775194034716710) (lf 581639)) (node (lf 3825606697) (lf 125351842578460) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 14630649946) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007727) (lf 6124994650483552600078) (lf 1007727) (lf 1007727))) (node (node (lf 927820697673220230) (lf 3383707) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34637904994343) (lf 1135026961187029022) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131000460) (lf 1022405085738827788) (lf 129756131000460) (lf 129756131000460)) (node (lf 958563) (lf 84672327663636) (lf 958563) (lf 958563))) (node (node (lf 963870386017198214) (lf 14228168788) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447603) (lf 126455514972206) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 15235022880) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063164) (lf 6936768487716607623190) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1318945) (lf 119852807471132) (lf 1318945) (lf 1318945)) (node (lf 103916399583387) (lf 7600977394952135344186) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510223393) (lf 6936642381429482881036) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 6125057710773940551712) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3293529) (lf 118759067680816) (lf 1253521)) (node (lf 3959808043) (lf 95665028186142) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 136354877866086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 7969687072256372719630) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 1105948) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 102266124582956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 15234875406) (lf 62127843434513) (lf 62127843434513)) (node (lf 137454121795762) (lf 6789194534027151147028) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14563877015) (lf 917511) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 837768494254080052) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509781) (lf 1022425978204897318) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121098337) (lf 7305793441184017317910) (lf 8121098337) (lf 8121098337))) (node (node (lf 11208532131) (lf 95665028186140) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 981886980865081402) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 693631313797922828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 96767761055776) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 10738073632) (lf 548883)) (node (lf 8412490009117514285188) (lf 15033171996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 138552156323916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1044962122311188646) (lf 792710505600253964) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13624369291) (lf 3506535) (lf 1044938474622943292) (lf 13624369291)) (node (lf 90671650296583557193433100) (lf 14227767326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 9298185946023162839116) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 846754800640425998) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 1116987274514333740) (lf 14161240211) (lf 14161240211)) (node (lf 97318457376912) (lf 8265060173910305767468) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 972859989528608790) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 5903651740395191353366) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1117004866700378188) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 102266795671606) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312547387064394) (lf 16845865020) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162383) (lf 738675006653104154) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3440973) (lf 7969840206738331500580) (lf 106501)) (node (lf 8486285992611741450374) (lf 116555749425180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 139652204838996) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129425608) (lf 118756651761676) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 3252619) (lf 15570108496) (lf 918828891447050372)) (node (lf 130304007577741) (lf 954876376337989662) (lf 130304007577741) (lf 130304007577741)) (node (lf 12248998395249496195084) (lf 1135026961187209306) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718415) (lf 7010438369321756573716) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 1144013269854748677) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 100067235512366) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 16845586458) (lf 118761551708308) (lf 118761551708308)) (node (lf 1007675) (lf 720658409120333846) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121435) (lf 1117018060839911524) (lf 34636831121435) (lf 34636831121435)) (node (lf 1116994424628641944) (lf 112162668904506) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17114554583) (lf 15571116136) (lf 17114554583) (lf 17114554583)) (node (lf 3522845) (lf 8560136011600552755226) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3473749) (lf 828759093828583472) (lf 1630343)) (node (lf 11879653543) (lf 1135033558256893980) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 125359358771296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811051) (lf 7231799294908138962958) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1117018059967332382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551622) (lf 1022424876948422668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974931) (lf 6936696429023057936404) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 14630469637) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995733) (lf 139649654702126) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 1022413883442593828) (lf 14430134471) (lf 14430134471)) (node (lf 14093884496544902529086) (lf 7969786155846221561878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625473221738958618640) (lf 136347495153692) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9224227824150620029082) (lf 9371864826031473524794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 7969660049559096819724) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 738678305187987488) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646745) (lf 3440987) (lf 8560136028093227171896) (lf 1646745)) (node (lf 11611234467) (lf 1144013269854748702) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 16912449648) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 7010483402019495477262) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879587985) (lf 117656670355484) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 8264979109117012951084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1022413882368851988) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 16912449541) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 1022418282294476848) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 891795194960723990) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 98963563118620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 1008908578629353530) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497435301) (lf 6936696424625011425292) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309873) (lf 101165807632416) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 6936768495413189017636) (lf 1335429)) (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 69823216607263) (lf 123159127523406) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500755045) (lf 7010591487311040937996) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 24740957921293) (lf 3391851) (lf 108864402407486) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 15301640222) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 954876378217087054) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 104463134605326) (lf 8523751535) (lf 8523751535))) (node (node (lf 46731190509587) (lf 1008901982968873006) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 9298086849239174463532) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1022405086678351898) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 6936669408524805292054) (lf 8121032761) (lf 8121032761))) (node (node (lf 33537051025429) (lf 1026937272199315540) (lf 33537051025429) (lf 33537051025429)) (node (lf 11511025036863824265240) (lf 112162400469046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 124807723745348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 6936768489915630878746) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155205) (lf 3359055) (lf 11006509092) (lf 1155205)) (node (lf 1384489) (lf 1135024762163740700) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129196200) (lf 5903624714399380570126) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 1135020364117164062) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531337228) (lf 1035951067114553440) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584210993) (lf 82473304375316) (lf 7584210993) (lf 7584210993))) (node (node (lf 84022336846697872777953286) (lf 12483338298) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 837765195719196718) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022413883174158368) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 738672807629848598) (lf 2056379) (lf 2056379))) (node (node (lf 17044242358287) (lf 98959536406556) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139653010899158) (lf 7010402336126691033100) (lf 139653010899158) (lf 139653010899158)) (node (lf 3490079) (lf 107762474844186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3424599) (lf 846773492338098224) (lf 1187975)) (node (lf 12416524453) (lf 1135043453861691420) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167501956) (lf 138553498501216) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941731) (lf 8559964868217642598414) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 94566925828124) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510351) (lf 139646433361950) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893198023) (lf 1044959917515800588) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 87970862596116) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 15033491552) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 8265069182209072152622) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 8523849841) (lf 101165136543766) (lf 8523849841) (lf 8523849841))) (node (node (lf 123156108083344) (lf 11543085084) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 9150512904345811009594) (lf 1548349) (lf 1548349)) (node (lf 1859779) (lf 6493929530858903093260) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 747685504442744864) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3318163) (lf 108863999754296) (lf 1006739467)) (node (lf 12550791339) (lf 927841584031383582) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 7969714093854136991758) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 102263507337246) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 117659287601196) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 101165002326036) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 17046741118) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091763) (lf 126455917625396) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493337) (lf 15235153968) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 1044917583902015510) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 1135007169977434140) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916332548268) (lf 9150611983537613340730) (lf 103916332548268) (lf 103916332548268)) (node (lf 1044961022799544484) (lf 87970325725196) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522869) (lf 846764696245076000) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 96768029491236) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 981896874993221660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 139651802185806) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129454227529) (lf 846753701128798220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 13153992772) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 16912449566) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1135020364117442638) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 108861181181966) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980732527781374738436) (lf 12080685108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 9150566939844758159404) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623764) (lf 1022418280818081818) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712007896) (lf 693636811356061718) (lf 16712007896) (lf 16712007896))) (node (node (lf 33537319477261) (lf 1144030862511161428) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614297269) (lf 119858981978166) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126020317460381850) (lf 15235334214) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 96767358402586) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3490127) (lf 828753596270444582) (lf 1105927)) (node (lf 7046766631) (lf 1026943867054456860) (lf 7046766631) (lf 7046766631)) (node (lf 55531042054213) (lf 139652339056726) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007725) (lf 81373390077966) (lf 1007725) (lf 1007725))) (node (node (lf 113809185431691) (lf 3473789) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486540) (lf 117655261069342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 1144052852273938544) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161841) (lf 7010456383720266088468) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782161559) (lf 13825064965) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593337380) (lf 117659421818926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 1022425977802244128) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347516) (lf 7305658333195195957270) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551816850933027127318) (lf 112155286552604) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105016045559987) (lf 12483166266) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 10335420442) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3178841) (lf 104465416306736) (lf 1187973)) (node (lf 15637881001) (lf 918828887084204062) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 7010456380421731205134) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 100064484048924) (lf 3288604689) (lf 3288604689)) (node (lf 131404458762415) (lf 98967589650476) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 1022407284896333838) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 15436128358) (lf 5973155865) (lf 5973155865)) (node (lf 828761849185206420) (lf 1135002771931398190) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769429) (lf 1044959919126413348) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523751521) (lf 8560136009401529499670) (lf 8523751521) (lf 8523751521))) (node (node (lf 123156108083344) (lf 1144008871808172060) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064438813) (lf 9150539925943575281722) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 6936768493214165762080) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3391845) (lf 7231979464182001549372) (lf 9597722763)) (node (lf 1417261) (lf 1035927976698888222) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 9150512914241415659596) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 8560027918612425900046) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 783720902088310828) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 126455380754476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933395) (lf 1022405086409916438) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 104463537258516) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 954875280114745420) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 124806918438968) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260681) (lf 6936696432321592819738) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 1008908577555300380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1135011022429913260) (lf 113263388508236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 7231862344203410636812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 7969849211738563002400) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p32690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483602f8063060d482e2b6871e9117222c458883aa4130c9c1c352079142220a902c5750a61480e399873705ba1092900c415171d1df6457877d00a947fe27991cba39601528feca65081a2a028e9c05523a607ea8fdc881116222f28fcc2d9045d47de8ec91d70e4547d642f87a191661e828f9c57f00e547c64468870a3af05bc8eb48a59176229436c51efa3de2b9c1ee8adea3df0f841f38b64a3bb47743d2479b916a1e6a892c441180d1e163c29125060147b68ed877aa3d71efc0e951e981ea04e28f3c1670281479640387eca29345243c251e391621ff28f0c73707f9477e37b88a79162229c36c4863915e218a3ddc7bb0f1f22cc3c751dd915e1efa8b5c7090a7a45ac2ff48439086476e45a8784a3b305c48ebc0ef00e5475602484dea3a71f143bd51d18aca1dfe02a877f10c9473e02a84f52397472c3be51cd90c6472e45788448f8f22bc3e3487382e601ca0c4c7050a021644439887b102a23341dc864b0e9d061e0c48021030d472615583fc8b2f0ee43d98596a38f142c2198464a38b0e3c1c3810702ca050a8e1c24103f5462e8d5859f0cde144c288827304de00b242bc32f065a45f23dac7330d62462a3d9c817103a21d22a0c7b509a617042e385410386215c45887b28f6b20ec41e88b11142215c3da85410b8a070a8e0c7330d521d4a8d4c70d23511d0639a8740a37f1cc43a051bd9162215a44bc69909c6194c44b84ce907f21ec41f50f38e5e05ec87951bb903a205a8dcc7ff111b228444651658e5e10248b251b78e5e0c6420383b4a36b438c45b51b38e5e05f42c951b180e20c428d7c7370e8520de4638836a2db17448b651ad81d2031a8d5c6650dc2167a8d4c13506e9469e22d85fea34b0cb429684470059468e04d84410969468677f819d2001467e24b84bca33b1234039517f893614142cf50b98e6e42d41e990b9065a0cbc8bf519b8f8246663bf8054a16b1cdc336827b04fa42d2403c8af100d225e44b88bb1071465e433880b90ee202a45cc5010a7d1dde3bb87d49137226c329476f8ede22e28cac2770cdd464e22684bca31f463c42b48798dca14ba435c8c710d5118e23181da8ee71dcc43c5191820e05222c2c5590a7d16062c0806f0b090c36283850900590c2618680690611463e45888ca8c071744301518d892e45ca8c5c41d0ea5462620f8752a30f094c12685f2a30b17542ec822e912b1ddc44a86528fbf194c167889711761f7a8c1c77310e5460645d886ca2ff128c250802ca2fb127424c802ca1c34384436517b805206128bcc08f086a043c01651778bae17640164831914220c28bac67909c6124404d84b2a2e71a447ed47e78ba61a2c7ed47758eea1f9a8b8c7e122df22c444543ad875a194a8b6c45b0c0545ae44688a110b145a6160916781da0c3a8b2c3190769458e13383190779458632f86550be5457e2c784b322bb21ac463882aa2b721ac46388b68fc722843f15159819a032c01080670285455e11686ad046145561cd805510121dfe44f877ea2a710ac2335151807609340f38210a29f03bc0ef514d809a093c16c822c815300dc15580a8a2971e6c8a4c8b50f79451e06c81cea28b041408186e6a2870c841e65141863e0e2289fc039063e0cac094513d8a8a1b9a89dc10f0a4a166c28a51398c0e122489146098baa1824337513783ce083a89ac04f0862125c23251338ba6175c228500b849e093415d5005a00a11cc2389006a00b402c23c900489af135c21884649fb71cdc138866e9fa71aac24b866e9f8f3f1c7ed82391fa53f1e11f82451f8d448e0269122a26301341288072a25f0404094512d848e0e5a895c183030a0f2c2ce866ea25304040b58128a24f09b4348849b0cdd449645a87eaa24708c40158468a243153c373511f82de075288ec04f091201ca88dc2ab0621446608780370256445e2828184a22b1754889c7330dcd44461589102a21f0d841d4510d86a60ea2885c10106ae04a2884d10301561a4415d51078786060a882c0eb03a9440e01b80a88f8b22d43e250ff849a43fa880c16f03b943fe02681e7046143f6026824f0465208e4598822a1f70ef40e2880f901e22ec3d850f98e5243dc2c983b710d61b2c3bb88b70e7d43de394880d102a1ddc3b988b710e616442c986c90c821cfa87ac40b016a070286fc72f092605ec86f8777101a21ac879c3bb0dae165286fc7ab1056437c0d350f183f20f943b850ef8e621a1c3a150ed8e561c1c20a874ea1d743a439f88b70eee203445183b50c9e1b62874c63d0c861b641da90e7914e22c4408482f8e56103c86b90cb0e9d1dc622086f50136173c2f388810ee21f5c41790c70ca212d2872c0670b05438e463880ca1c31dbc46450c78d0a431a861c5cf0dee19fc86150df8b8e12ca86ec32106c1436e2e985f0a1b31cd424d859e8e8f1cc43468746a1af1cac207817707be09941dc50d589161c7a869c17d0779434609a81bea19f082c866c5d3089a17e2865c8c9219322ec40750c781360a52862c3170769430e0fc85e6a183194c46483ad9176225a1d5c3ad00da0eaa85fc319077542f639684fb0b1d42ee396817d0771231646388c4a173167c37283d2a16f026c0d350b58b3e1444289802c83b71754356822b0c2107660ec806703b542ce248845b099d18c6033806d062118be31780710c61) (ReplayFast.packedGroup 6 0x21c293ac68d237d49ce2a48588a4d71404249858ea4d321c441e84d0a4830974319523f892a163a90fc51d23f3213443751e98926164a8ebc77b0fde0c028e2c4410bc1470e33d873ea34f099c1de51a584ba18da8c5c83b237a14f28c4c0e9019545ae1318880a2c710ac234515582b645528afc76b0ed9456624990bca2770cbc8d2511b808e49aa88cc7352315165e3978596912f124444b510d8e5a457a87dc72f21f543ae39490eaa21701249345109865648fa883c5d122d543ce24990f29f073e0c8e241898e5e0622874c037221118fe31f90e88be3174c2f850d38e12469a3b8c6850ee1431639790d2a1671a7c85950bf8e6a49026f1c7332311231e0ce8de291771cbc86248b5808647a2459c04d23f122c612d91d6915f1cac90f48ad8066470a455c04b22b122a620291629147151489d48a182d6442a44fc2572219226e04091069127020488c487f81da446a1dcc72f077117862e785e0823b00c408e45ff8ba217fa0fec03303f907fe01981fe83f700cc0fd4443806a110a050c02f01410276017809c813f00bc04f413b808604ea09cc043027104f6021813c826f010c09b41218062048205bc041016d02ee02080ba8173010405c421f808a087a110c04504410876022821c824700c40914445806a111208fc031023d21ee39790be88bf011c22f445d808e1172300c5d10c0120b645d882c90a722ec43f4783918e1e0a423c8c710a51fe646387f88fa3227c3e847c9913e1f223c4c89f0f111e5644f8794904f227c4234825913e209a3e7c8af0f9d1e9645787a4903b22bc4124801903a20023fbc81d0fed1f7640e87dc8f7320743dc47af903a1eba42dc87b10b5214643d8850906721ec41947b790f61eda3d6c87b0f592206450889a8fe722c43f9484d91622132410c8b11101206e40d882090ef206c4494869903621a2424c81b109120a640d8828903321dc40c47ef90ee1fba3e9c8770fa51f2e43b87ca802322d4008476b91661daa3e6c8b30f991b6645686d8913b22ac36c489991521b623c1c8a30db1194e44e86528f03226432940558f0601523bdc78100a91de63bd80548edb1de402a40118eda0042938c4410cfa1bd425a8093058207c42f34817902e2074467874e90db103c0be83b70dae1cac1dc86510da2192c3a788c9117621b42ca43b58e5e0ed21dec72f07790ede39783b687771cbc1dd473f8e521cfa3a7c72b0e9d164e39685928b1f1cb42c745918e5a16422cac72d0b29178e2e785e28bcb173c2f245e78b9e179a878c68521e14976024925ca493175c92451e78096479a8d6c0492359471e02791c6a2af01348ab40a981da02a28c3c5d3230d454e0279152a323012c8c851438e6e450a26bc04f09ad44de1269136a25300e4894513984a644e2897c039225d08b6026822c845f01341174231809a08c211ac04d046911a6027846888db013c2364467809e119a232c04f08c911ae027846a8ea71ccc3a94233809a08ca107c03b041d0f5639b83d48b3f1cd42cf47458e621d12057c037015d02ae01b80aa83df17640f744378bae10da097c039025d04ae01c812a825300e409440c980920322066c049019918462ea86108287012c0a14145809605120a4c04b0291051e02581468197012406540c580920312063c049018d02b601b80ac816300dc058412d807204b20a0c04b028104c601c81308be7174c2f945f78ba617da307c5d50c1d18362ea860c8c171754305420d8076083210ac03b0429084601d8210842700ec1094451807a1142227c03d089d115601e845488a700f42294457807a115a1e6c73707990f3e39b83ce87a31cdc1e843d38e6e0f4a2fac5d30be917e62e985f88e871cc43a152598e5249628bfc73522fd46ae39a91aaa30b01348c25133807a44ca937c17d21ee42ea936c80b07351dae3b58010a4d7038c23991fea4d30314044808b811619ba933c5a5030d49966378b4d05e62c12845c4690bae10cc3734dd59baa3aa40ca8f0e8a1f199c13e827b0dce1436286850f00593fe68458ff70b823fe2845c5c70b8a422a931c02900421292930c435094a497e0108514a4bb022c063525b8092013417452598e5a1cbc5f542918cfe07e414852578922138426852558af61c8a91ec3a3247917c686a85f0a4a715ac3915251a012177c7e8524fa3e61732926ce251dfe066c800524b82e2077a924c487091610da8f9c57d23e5491e0c7819b1bd549160b381650e45490e38f872102e60ea2920c5050dcd48fe7c18027020e08bc1c7523d874201ca7c1c04b009a0e3a795ce591b66065471b4e719ce23cac0db8f82a477110491a52399f163cc40db8e78a46f006c00e8184a46b3c0c7db81951c4d48ce54f8c57039a2862918c5790e3d48be2e886a10e16086c300522982ae4552406c039007a48a23bbc777101948b62a387228ffb1c3409a88b10ffa0dc2915c7b512ed1f6645087d8a45315d429a5227892a42f2912c1951a2d488e01c803b21b948867be8ecb032a37b2862c2672189487e2808590a0ff41fc841483d914220f283fc5df20fd48766f18def032a3dfa6f1c18f0336378a90dc3310dcd48663978267080a0ed2441c33f110622843fa47d7910222c43eb52178fc6204a90ac3fb0581439e87386d8a42700e401d9211863e0e7c1af520f847235b28f6d1ed00a9)) (q (ReplayFast.packedGroup 6 0x3d408f544d83d20842a25c351025151268a2812aa88f17b431c54458a5604aaa21c11d000e0272a20c5370b0550fe080812a86f30de437347cd810202aa3e1c08d0309088611087cd0f8550f63e5879ea87701dc05c809f0f23476c3c854398eaa1d7462b5437823a1e8c09c543580ee02eaa19c07f01ca031aa18c6e3071550be12a8210a85b095c107519d807a4672007d19900aa1e9c414813b001e1172a15cb7d160a0f645e15429863243aaa13c0d501a63f92a12c0e101ae39aa76fc031006a00cc76f520381d20b74901910aa8470df40a352e98de64ba28b1c48522c550860f181faa83f0a9c107541d87be27a2a0dd41b07b20f6c4eb541b95ce0f944fd541987d2275aa0bc40b04ce43d440783b8a82b1d64637541388b2150a9e1c73706420f4c33386e6994b1cdc9e14b8b82da04c20eec17103ba160a594cca519262e2c65c90f1165150461f48b78a81f132c2a1540da77631ba9f5c32727d5502e19783d2a81303ac058540782c6051aa02c0e701951e8e3cd87a2a8071aac3375401810206129ffc087030939be0db8e6ea7fb0fc419087430cba0f4a9fdc5a5188d4fe61938388a7ef09148cc53638de24d8a9fac3eb25254fce27c9360a5271bc494953cf864e106c9e793d0a7e30f443318752a7df0c9c20d83cea71f19f49c747898f121e729f6c067061d4fae20c93e984ee0f529f3c49309694f9608d8520a7c721ac3d553e18dce4f7e08793dd8a2a00940c253db8d1e0fcc3a153d9820e050a884d109045e008c0c253d784c64d429d6c39f27594f5609a8370a7a72f542708bcaa7a3106c3a953cf8cc60f529e6c4210ea54f2e1f88b78a7930fc43a153c7881e2efa9e2c68f0e854f0e19386e6a783170425653bf8aae4bd29dec11b16f14eee3ac8c52a773019c09553b78eba29029dac48f0c714ece0fc86f70bc54ec618a88a6a75f0f7445d53ad863e0d729d5d3370e85378e3588de28dfb1bf445353a9865208ba9d3c40b04ce43129d2c39f0e454e8e321873ea7430c7c1cf835aa73f09b4175539d84da19ba9cdc17d07754e660fc833ea72f140c373539582f24e4e27d8590a72315d438f538f8882179a9c6c20b06c14e2e190850f22854e263b7873ea70f125435384d4a70b1aa43085383878a1b9a9c0c0b518314dfe3b18c6ca6fb05e450a537b839a28529bcd0e10b254dde3ba8652a6eb1fb4403839ca6e70f8c0bd933ea6e31a2486d536f8c9a163a9abc6f30d064d5a9b6c07f00594dae34e9355119643b20c4c17b0311206e379881aa6d30f8c9b3d0f710d94d9635190eca6c71a0439f5361826a156c29f535f8d024a529aec13508b6150a9adc16102814d6610585f2a37346e41b7535787ce1cfa9aac5d10e16229a9a9c40717f545ae353916aa36f09941f091b6a6a302d435382d0a69f1e0c45b519ba336073a92bc0b50d4e495a9a6d2db0a7d4d2e10b86108b0b04d438684f90b094d263d98592a68f19b415f5345826a1c3445c5343892a02d435384d0a6830c641db533fa1ee0eda99ec167028d2cde2088407166d2d9e5b38b8907b62fe25b3c3e907c62d9a99dc4970b694ce61288232a66f19543a953358d621d4a0eec06b03b94cce281852ea66305bc1d7532f888e14b28f2d1e506014cb60bb83b6a6570c841ae53298786061a993c20b264b1a2c2fc532380ce162a990c68908a54c7e18b83baa63b09941dc531b8d6619ba98cc4f90a3944ee282917f030244ea98bc27107994c5619086e6a6270f4c13b8426a6230224066530f84e2450a986c27b261709f418653098106440a983c20105754c160b78072a6071eb40d353018c4e1c7a97fc42f089d4bf60ba83d4a5f71be4453518fa31e14fa40ec81d10894be6220867d10e24bde90385e0a50b124c0be9284a5eb184c38f484f82f242da29ec6f509f21474427884b240e211c2f0853d0c26116430552f38c4e183a978d1830b214bbe08d81a4a327126c8c9460f8c16183c32a86ad25c7461c971822ca5db141429652eb83d20832974c11b07d21484973c73f10a22302972c6930cdd4b8e0f385f2a5c310ac23252df8cfa156437a84f9088214742568831109d49e60bb9278a5bb1bbc33d88712306481c46085e30e7e07c41eb8362a5b7216c44e52d98d52121c247860aa5af1aa4308860b04a618e296ac5030a594b4e228852ca5a3094c11652cf87ae1d0a966c16b07514b2e0f6822ca59345141a5812890370fa439f44438886206c02a52c7890e122438f45f18c5617c2962d18311394b0e220921ea583021c06252bf8e424af62478722a5770fc421052b9a5661c7a95bc107256b05940a052b384be18ca958c25b0751223e24a85011112223c8c0883f10b6165426a81b70a854abe8c090bca55b14f4955d1bd10dd4aa63f7877aa54f05ac09452a584ee0f32951c40f102e21b2950c317076d4a7e04380cca53b4514094529b8ef61fbc17f52998c2e471633e91c4a43f487c8ac529784160d6a94ad15b0e7d4a4e341873ea5231414226852ca51f11042ac84f90dea1472008c0110f214a3609d87a10ed94a2e24b91938d12464a944c08723594a1e04380c6a50b09942cb50b7839a42da941c5e12503147493fc851110949f6344844d21b542ce27090b2a4f3099c93c527b8d0e46fa93cc3e30e7e46d41dc5269892a49a485e5277907a) (ReplayFast.packedGroup 6 0x56c6009801b00e556be1a486e6ab5b019c0348377068e0ea2ad5d48d2b0d56a62168450ab4f229444486028887011c2148442ab4b0d2410855a38d561832a39c15528e5568608785050315567e1aa9128ab3b020c042866eab2b152caca559b8062074c3de87bf0f361df4002811ea32f15948cb839ca8a71234a2954e3849a538aaccc4cb017155860189560ab2f0ab4184544582025112050c07709520282acac16727b1564e0729102ab2300dc0758072ab1f0fd49e2558d885e1152ac5c53b0271562607b833902390a5e14480a0851f0a3c3218296a88f1234a23558782ce152c0a15585808a560e3bd880b072d560601981530086120c9fb557f8aa2042c0a1525d89b24972abec24306d20e5aabdc4db08c9439603590e4aaf3008c062557784be095c2f945318a0615ac29847a38f46047a001c8252332000c22e42d781120b5c0644dbd83a2452c08f48c7918e36f40c98dc69a4334840cf8193198955d615d82c12ae703b405555678cce174c2ec9567015601a40768211057555c629d8d14aadf178c429c853111155b6627861518a153deaa494f6aacf199cab3556b873e53f2aaacbb908122e826bdc40f14d533c6aaa8d511af60cec678556981a63392ab3c2c1285e0afaaa9c0f5026d316e30d8c5aa41f554c9078d5eaacb00340fd556386765082ab0d1990f3a047aaafc0e500fe0312690cd2103223332aaec0d92ab701e404e542f8ba61764a17555982c203fc095555782f62f02aaad55519e60cd46765555866e0ce46a95553848a08fc6a651d383c6474aaa8d551033a064c674555199e6063c6905443aaa21de23c3c77d0ef21e1c3cd9442aaa31e6c091554f806200d467b554d85ba0c3a6b6cd6d199a066c6794d6d833a35b2aa5c0670f99552600d8057015535e61ab94fc9adb067c6604d619ac235e411d8d6c9ac3092411f8d60a9f3121ca7c4c9d9a82063c6944c97993a31f42208c96aa8f01a403383b0aa8b01bc03883b0aa87369caa0c6c11aed54fe0b181d4aa7b05a4098553b876e0694a9cc7ad102954de080812eaa6b18546334a458c361874522553381a24662a98d12f00b22932a95c1912a5554be5028a09088228425bacb6d16ea11045b5552982c254a2a96c78f016d54ae06c8079035602748a4d14903a154a607f81289a9f1b0c6a754fd8ba61764a7e5527aa4a32cc30e8cb6aa4b185c30d8cb4aa47347c68c833919d134f62ef8d3ca3af037c8eb4d09808e010c684537ba6f62a6a6a2c8db1a8954863288594aa3f174c2ec82590421547612c82bca50719f42209282aa3714042c855198b8e36a2a8bc5c71ab535166a085c11a8953e62ea85d70a9211a246dc5c50b8e368a46cc8d911b601ca528c36b19fd293601c94f8949329245288615149954560b58130aa270ce46ae5511919243241db550f8ba6175402e805b0c655436669819b19f5542ea7a8724aa13351c669819b032233eca6c8d2caa0f08c41735505a5520be2a81cda90d8635e2a80d15105cd53fe18282bca9fb095c10854fb84be0ea2a7cc10129ef02048bb54f58ba61754037806d0c6553ce34791bea9e321d48dd83b6a9df12542c9477f8efe158240ec81d09e153b632a865d05d553ae34590daa9d310ac22954e78f7a1e6c08e54e584a208c2a71c1e7041953860769102a9bf0cb413d83cca9bb1844968860aa9b717e412c90da96a313ac2728b50a27745fc00c83210dca44ec223853329b305b4897538b8dd24e2aa6bc0ed0981535607392c0a9a703bc92554d18a021652a67c25704294d7e2ea9396a6974d7c9354373a6960dca869c5d121a553360de8e6ca997058c0a154c98dca166c85a83d4a98f1af42675465a8ca01ac92554c582ca051aa61c201292953062cd90b8a3d71df48f554bf8d160afa7e9c5d51fa552f61178386a977036c17c809d23b61faaa5cc3270799225644a87d4a96f220444c54b5a40e21c2a59c5e1095a52c64198884a1ab115c24690d4a95f096410a54ad891a115aa55c3150f0552a629685350a124a9c39154a78a0e1c7ca52c48d08a1528e29a83550e451b2631387248d8b20f4267453f8d961b1436491e3237a0dc429f94a18722155c391549f8e66527618f86e6a93709941da549983ce08b2985c6e528f64c2c1e950cf8d22433a868c41521a152561909494a92f1edc0df5495a1ba0d6c0b5812aa927082c34582baa71718742f05359873e4502448c68b26b1200639b938a86eb48bc10d889110020dd2965c629259618428f3d48d02ce050c8f3854729230e0c373548fa28a207aa01c33903f544d62348465226a500aa46c10b02121b9aa45c07f01ca440c0559433018a522624b86b32739521e0b08141227e1b9aa42c6ad05cd520e07381d4a903146407a8120a8ff184431944c7898e196c25f547d86460ca41d4547b865a09ec1e9481f82d204aa3e5c7cb103d51e634585f2908b038442284f1099250caa3bc02f01ba1db2a3ac65d0cda130aa39c0f7031e047a17dc77b0fde0beaa38c63728df01b42c4546d80ce16229f6c06d27d951ae09b800d043951a6244846aa8cf195433084c2a73b1a449ce546582e21622a31c16f113d5186038830ea8bf0c7c1c3545d8d5a08ac306545b8cb619b415d54598a4a1b9aa2bc10d01020f140c55455911a2262a29c5ed08a5514608686e6a89f))) (q (q (ReplayFast.packedGroup 6 0x10b425256b7ac8e1f32b5ac16b287d5ace138832107de0f4a987c3ef261d5ac627d84950b295abe0348067075d5ab67778f9f032a384ab55c4b9097619bab54c41d27d15a6e37a84412d365a9e27d96a0ad4b3e9c7f781911c315a8e9f69674a4e3481c4189270ad43124c2ca569fab3a02aab4ed57501020b02b4dd4b50bcd5a66216866ead2f03b405856958caa198425e569384b60ebab48c48b08a55a3e37a86730c3a13ec22084930bc252d42ca568d8c4e1832b45ce911ff606c47ae55fd883257f2b32d4db2cca113a8bdc02522f55a26216844ea6274c4c1e7568783563f9ab42c62725e65a0e2f985f7090a10ac344844ead0301ac03781d4acff3f9c777818f1f3d59f677b8fa7032a3862b3dc251045d59e60b38142acef18c4b3ac0ef03a959ce12e8310ace3023c04084c2acdf51440c25075a0f63bdc28c9074acdb13ec2ca566ba9ba198421b5669886a1452b33c09b112955de37283c50b3d458617391ad05dd181601280c6870f0cb4b1c83d4827f1a1ca6d803d2cca174c373945122f210bc3378515027e0e1ca71860522c104fe34396652aee08341d89161027e18141c75665a9b601c42469664a30f461c1175665841a17cab31c6790525180e34f845b111e180ab30c0250a29597e1d7835eacbb03a418854db8bf2536c106565b911a180a112c32727d6142c0c085111f0608940165659a0ce3bbc28c90608ca7124c3298881237621c487956578fb2220435b8292a6931d4c20193490771595604080aea85b0c84b2a810121ba50b41ae565586425254107806d04ae04ac1ae565384360dbc16796518fc61ffa983c26f260d593e13b9142ac9b03fc0a1564b863205f428090e72681592633d86ef0bc5591e24d9172ac8b00b40279632840308040f75377892a4ddc9a8547bac7251eab21d3d10cc6583ab20c617245d58fe13894b8ac7b1224232563b864e0f4ab1cc023004e0612b1bc6d70b2922561798263112a0a4a8d7c68f235d55be33986152ade58da8dcc70b043646e4b1bc615245d526e18b83db26590f6618b83d9293544268848232ab4f1744ad3559b82aa566a8cbc15f232d58b62ea86e6a94f19a4b16400188ea00026dec1551b79110e23884428a4b1494a5353618e1a4d829b5c72b26d5143e39b850ea117013c84548978cee225a886c493221958d6033943eac3f120cb0f53198de24c62adbc7372b6d55f60a7957caacf195cab3548781fe521aa38c48f28e10dd63858374a7e71c349f9521f89f6487a961c6f5258558be18c962eac671aa4a6e561982ae5862ac4c1572b1101f606b807c852f036c14b559981ae5662b10c5d3293918161298604ab17054cac540a181ae0282af9c4a12be5558e11c9562aa57053ca9554f7806e53daa1dc0d1287552060a99480a807090ca0154158ebe5052a0ec3d9283950661f394188f9703b43e5560784b25882ad2c3f12c0d564e12b95a4a88f0964a235421847250829c5c673271555760c8955ca8bf0e7ca2f50d38d3e434aa1ac0d12869507e12a941ea84f035ca13542581c65092a11c165284522d60a688b49167093c45948a98e5e22a2451c42f1145228601c88a090ff096c43f552d81aa0bfca9687e8a93301fcac9424d849a5262b18c169287d0b5e07482d6a5c312149705153890a454a89bc03b226d58be1328409076958b6a28808f0319583e20d94b8864b0c94b07562b82f6164ab14c7b30775589e870874eac4b123c2c5487384b621ca3e5c255054e0c42294c25d0c7111f6a3d83d304ee08b2222c16b289107f623f80e30ed9003e23e85df0156440c253827f088a1f2c0fe40038a521b9a000c0470a76003c00180010f4e04ea0fec23f0bbe078c0fe56238d66137ab10c5ed0421587e125815f0ef9587607695eeac3703a496056198672048ab0bd2d70c5d51160b69444ac2b195433182baab7356e40915613811e0234337561182da5122b07c32300595836340849309594c5639b9314ac171944325883d111a133c35e85fea21703a48855609892212b29a7c81b062a4d3aa36c16903a90bb6035946c85cb0bb433182e485a31a6c168545d8c4e5172b03d1430cba1d0ab02c59f0a1616eab01d0d10f72233c87655ebabd612f2b00c0b51d0957fe1f089fea9d34c8426144bf897e130c34494e8abfb0c9c95255fb8bae174c22955f980de114aafbc0e7250d57d6abf93d90b3d57ce01280290a22060c2cf55f181d657be0409102abdb09cc04855eb8d22440c263510788b6185488347a381ea1e8aa27c14d289d57a68cc88650ac5568e23295a308d151460879450813f01dc04f55e78c5e433634490cc813f034404f55e5854219baaf1c06d00d20752af0c03508f246628a4d149013d577e243807280fb01f4acc5525aa4a3192aeec7150ac957262e581d8a3db065403c80dd23da5722adcc79f10160e72161c1732b710ae615c865d0585576e0b895908c0b181431b55d980ce02aaa73d4e703a1575e2468452abab0834a758210aba705cc38e848f0b0d574607580aaab9f03ac88155cd8856121422755cb8916160aae4c0dd0952027aae3c079013d554e282859e8f4705343d19552ab8b01dc06880b8ab8752340a155c1890e1192adfc07f01ca02aaadec3770dcd56ee12c911cab73097c1d855b7864244f2adac015003a01caad9c1e90661) (ReplayFast.packedGroup 6 0xeac28b92cf1de60fcca9e9537025e04c47f58fa30042019c0c891031c2d4b3e38793190df6283c09f8ba10a2e56945b983ab072a046c7799537025e0cbc1e751af8df64c6409f8ba10dd6310427d95a516e60e5418a8a0f02364b3c3f8834107ae0f948d78afaa59f1cb4435936f29554aae09a817911724aac2c852998e5e0994870c4912d79431637592989b274b3c9a046fbaed22ee409f8ba10e021bac54a8801188216bc397870f0a2e160437d8c329003101c18c872f09f61c460be82950b2a1936328864d21ce431237dc13f17422a5418c855b09f21c04375840726c2364c96d4295880e0c640be96d6827f0a54507871109f62ee409f840308325d9c5a18a9518b21a940bc86fb21c21d3a09fc295141e13ec375813f1866156c4008b730236147c425886b272605e454a48018e222ee4ad29318827f1c445dc93192e7a2bec4ab8953052a283c27d880116e6046c1f2813f189e19fc0fc96cb064e143c97e8590ad971bac438886f240e21343f985e30a3e1c6c1a2413fa632254c4ab871117722004b9e8327052a1634398870f0a2e143c1ea8387027d20061f888008e235b2c14a84fb0e5a283c5b9817b02360f6c3888590ad971c3c28b96cb0b020a54619855b141e05ec1d9858d030e3f0ab65d6cb2ef25da6bb48c58aef30a54507817b0b9e1cb42d98c53182e19ccb588699092a21c444082671bc62d0ab65c6eb26320a54bb4831f141e313cb658c58adc716cc60b56cb8d0e05ec27d872d0b66314c60b96b10d321254438886f10ea21348dd96c515f60fd4b7156c587be099433c96c4a71747043174295a6325b2c14a8c53186613e42ad92752716301ab65cc530eb65b2aba3d13707155b2e62085af18b11f5e33982f327661f5c14855d18102574214ac29529e64c6214ac2951882314c62791751772255c4a9976729925d1a14ac3b32632313c14a83f721dd0a56629829522eb1d6c62c429595f6283c1ef82650ba6310498c8c530cf21a1c28b949f0a225de460396cb013607c414a87db106645d42d88c16aef349d498c57778d4605dc20795110e9d5dd68c3838aaee7142c6525771ac26060a870d0e10b215dbe1328afaaedb229cbb5c86f0b1d47e628f91f90b1d5da63ad8c52aec7438c43e5319aec6315a93fc441238a49fc98c576788362ee2bb2d70f10e15d7e0be90bb102a46ec8c188c32ebd5c3e24a970eaec71d8462957618ea61abc2da575f8e7e1904b36575d89f6046c375831702f60f6c38885950ca2193487383baa3bb477409e575b8cc60afa659c61d19651c4618b86eb10de21d48c1884d0fe646ec28f834107761c44327889caeb31a2c108575790d64e4abaac67311015d4e8a882e8ae4302bcb2a80850b3d4fce18c93f309f25c8442a5751869a1b9aba7c7350a165272ba6c03b00720d82b26c1612c995d2e7f08f4903623a123efc5d10d42086c3ef5749a3024dbab90c72f21925c82b7ed1ab2dfa167aba3c5d319495d16870923e860f093c18351958e661ac48ca546180d65182893c7330d62449a6c0cd8129555d0e0bb9416ae4f5c9c1ea5721ae422292b7ec5110a265bf43375741818a137ab9fce971ec606c4800573d87e658fab63d6132d8d377e0d08ddeae771f7443a56e184e2583ab12d625091e5b82a55c70129555ce6354860aae6f122c22b5735807a00ec2fc538b8dd61104940938aae6709b4b4c52c389f64b0a9d8d3b110dd5b6627c96d8ae6337bc7fb84a91fe5539e0c794e6ae5f126c261572d906212b2b95c5d10d3e125444046fd8ba21bf2b71c20b0bf25b8c9c650eb86321bc48755729890657a2b93c27108015b16b6283baae4b05ec2ca5723864a1b9ab90c64f0daa0ed2875c4f921d528f60be817714795c7e0998217071d5c76aac93588e4b0e7c392571b87aa0f441908400a81f04d4386940f038945260d59148ae3312043be5713ae264002b8bc1951bed5c560bf859b22ee3292b89c3c31ff55c462209094a7ab1c349ea570f8d4e2202875c70d21d55c36026804f0c215c2e10e87d10f4d50a638094289087210c278570982ea5acab83c035005e12da3ddc0b90f7607428a4c07901b206448a454e781ee0554a73514ba2960742b82c031006a1482b81c6890be95c060be96b0a2e317448b856ffa28a04ba90dc0290056486ab7ec27904ea00b2b7dc4e32c111ad622086f50b9e124c33b9207106222048e286b509595be644690d2adef146480854b1a9624f9ab7ac51d10a22272b79c50b0dcd5bc643596a6addf1654b76c65107714e2e220938aadd705ecb5356e984560e2a77ccff303363be2b73c7af03495b961bd82eaadc710e40898520adc301b431c5629ac525a9ab6fc18f1f4d5b7640885950c9a229a564c17b159145c638488a68c030b3c8b8860084030c8c10056db8d521832b6cc55b0a3d5b5e397886f10ea229c8dd864f07795b36245844e911f116c44790d2840309bc10056998ba61a2c99396992d99165e0be84950b2d5b5613a822703dd5b4e2638485097d5986b30818cada300ec01b82b8ad9717e4b6585f2ad9f00940148182ad9b4c9c44896cb891a113a647c6770ce6323ab64c02903195b1ea28818cad8b1b5444053b18e024ec2b61d547223d0a4e04d868505255b060368067060d5afe77e8e2303363feab5ec68511015aee0d08ffaad73)) (q (ReplayFast.packedGroup 6 0x1a0439f88b721c62dde9968aa090bb1d8463846fb8cfa54e21a0c6fb16ee0d043b386fd142a16bc54d937b1872101c0bb885c96ef1bec2d286fc91530f6c1ef8b7f18ee563c58346fb8dfa157c779870106321cbc63b8c11217a04fc93d8c630df613e42d08c3e907f0f5c3a246fd915220fc3b1813f0abe1bac77983190e5e31345068c0507c616a4340873f186222f427c90eb0dfa100c8e08c4491531c0437596d9107f22a45bb883f027d2dde3b38c46907f2ddc454883f152616a49f98c3096ef2ddc45483db07be312c5b8958f15f12dde50688a98dd61c0418c872f09f622a45bb817b2dde4e4a5bbc7010dd613ec38889bc95ff4d543c048a987ae13ec41f86eb0e020c6439788a90df643d4bae8e172dd60f7c201886f23821bf45bb8c692b1e2bfa87aca1121de2862454c55f0e021cbc454975d07be2bc42af8c0f2b1e2daa454c55f140920fe87a855f1de61c0418c8c4d18ee30444548b7f2b1e286c0bd883f160d43d62af8ef30e020c6439783d7189a31dc60884fb21de1bec6314899872a2dfa37dc6eb0b9e1bec220867d113142f63b38c709a8713ec97e873f0c7a1904453886f217922a6397975d14351dce7798a1a8b9307340bb88a9101e43d22afd42906825d14b6b96dd0ec6157c37585170e021c3c18c872f03b217242c09275153e48cc61e8d4309f24b6c9b045c9876616cc2d78c151896061c549868d0e86101c0e6817707ae3e249968549102a3e143b987b70b92132c0e05745a8520d043b1927514315b5eb6e86eb0e020c6427d8711137a385c20191c109f61c4418c872f15324d5443796d6adbb50a41a087632db9217627c9361026a21743dc81bea8535d14bab97670dd616a42d28a0d18622a4c1f184f9080e50a2bb3c7010dd65b6627d858d0ec25b62babd7451de65d5c50d8c4d15420f8c2d0840721d630fababc6eb1de61c0427d871115415d1693a96dd2e8a169462557458dd61c0427d8711153d5cf64378875114e46ec32783baadeb122c2c356ef90de21d445391bb0c9e21eab6ed2751de631da9f9c4070dd61c049f956d995361c4462351b78d0646dab41c24d2d05466e277919aadaf05ec9c956cb880a299ab5ec6872e695826031803b007201841d78362aa731104b0450b782ee4cb4a9c90b6a64701ac991560989c25822996c319080e4cb241fc2652c511f96269883f0fc959065bc8b2b05e62b7a388c4070e21486618c9218a97f318c30e8c70a86f03d4a1b43b584ce0ed2a2ac42b08a1360686491811b0150e635190e0824f14b4297844b024d4f5e0ce8eb6a79314bc299857308a1385e0bd8e16a76340040cf8e24a683138484c4c7b89ca13ac63d4ef39de61d543ad8c6e9c2f1cbc37584fb1c2d4c6609a8f62a5335d144294127824e01ca7f5c4390a653bce3a28ef328721d5477983d708123fac2d193191fd61d5477987010b46312c2048a1902f64a64467d1bb119e20548c185010e9e19242ca5319a682312c0bd8a189fd71d54779870106320f5c60e8feb14314c0e93d8c5c9de73bcc3ad94f307ae2c04623962f24ea20546058a15230605ec8f452f9adae165297bc17b2d413bce779868f0e813bce3ad875d07ae314c2d18ef2a533169c61e4febaeee2a7a44cc8990e2a4bda779c75b24ea49ec60c8c5d1602302c35185cf2c5e4a644094d938c961d3a429c6a30e9d2046981881485330a64154866e8ff31744a2a922e8feb223491746fb8b9e1104b7a453d85e64f5a1b7c68922fa0dbc0164449816a3a821b8c271297d05860b0814486df112425e413f827e2e841a0c6fb08061bac380881126325da420e8a95168614f41eb83f1141e2dcc1ca831502360d043fa87f1107a22343fc8feb06e20dbc6288135042e1aa461986110b6616bc22c8c17188202d49c3453daed22a5429e8c4110a6305c2d98d9290a714f4620931921de313c2e786eb1de6301c96191590e2a4be229ed31921de313c40886fb2ed210745a18701276230cc2ad8747180e214c33e844118a21aa429e53b18b5e5da2779c4fb0e5a204498c86eb0d1a4f245b993b1244d364e6198a0f1a5713ec380855b2555204638086fb08061bac5dc872f063234ac1eb8a0f1022310427d817b2dae5b74b774d2bac822ee418c872f0e021bec20186eb21de313c2e78a0f1022310427d8ef29023283cb20976917720c6437d8403152a16bc0bb8d2b1022364c1de868f2edd34ae54a83190e5e1c0409f86eb0e1e145c2c08c3309f2156c09a88a71a1e4644695565b84ce0f7c04d82f3076a1ddcb315641aed22ee437d84030dd6315c50783e3285243ac27d8c330b5e310270bd6d72dba385aae6c2672a41431687188ba958305ec5604853ac82214c862471186321cb43885521a36a0ed28dbc3e1236e46d68da873ea7eb4fd40bc9757116d52ae37596d8a92b0c841b081012929183e86d95cd0c1d4dbe0138182a5fb22f445b88a710d64dba967d48d029146beb2d88589fd71c047f54817902e0ef27f5c21b245e1c5c1b74fa387c643aa779c17b114e5b5c4088d809c2f05ec6c0d52107791bee09f8ba11c2e1bec62c841515291bee38793190df646bc50795a516e6046c09f8ba1062a0e541d586eb0a2e4eac8e085af07ae31442c08c330682174427c855b1b021fc270bc70f26321bec50795a516e6046c09f8ba1072a) (q (ReplayFast.packedGroup 6 0x47cc2b685752fd249fca6b950287475facbf78c711a9e53ccbef871d074655ac0ea85cc9a9f2dfca7e97e70ba6318c58381f91abe097cbf783111a9e356a677ccef0a3235c2aa0d5411b5d55aebf58c710ba6318c62c97e72fe25f0c3b2839f2ad631dc5bf8d5f29e65fd60fc8b06afe331642e985d50c5e1c74bf791011a895fae63897eb2fe2316432b91bf2fe71d9463b57f18cae46fc2ea85d70ba618bc391856d2efe575c30985570cca174c32b84bd24ff318c63b8c2f187e3044377927eafdf174c2ea97ed80d601a431957eb8cae46fcbf157e9891657eabf3c5d30baa318c30a8c6aafcb2d3c1798b06afc71c84be957c38ece5f0abf0c5d30bb20a9412a820eaa87550c6d757df98ea1d8463b57dd9aba177c6cd57db8e46123c92057d98ba61754317825325795f5e2478632a57b4af4319446d8baa175c26480b508b611b46715031866e0ce48184ca3994631523ebc2630fad404680885c70b8a42b2808d0110b82403abeac5030ace14babe9cc7718e21d8463a57d18c2a318abc5c7552f15328e09f8ca2af9f1d74be6c13f18495f2e249849517fd5f2609f8c54af8f2d041798af8af8b314c3ab8c56ae4f5c9c1e7570d8eae2592addc50319494ba634586270be5457e2b5871ea1670d541d44523a166222c86944ff8d525c3227ecbbf17861d845e041f3807656ea04cc2510459025608d929711821eb40d480950132069445e884d117e481c378868108825e2496d92e90a46091424181f309fa13fc0ae915ea5c75a34345862725c55a0e3139682a98745dc39a86e70a221414a61802c9293046c71d4947928e252403947bb833601dc3dd535b81fe4d6aaefc04f2bbd5f0e3af8c74af8355fc2cf481187be026c408931caca3091c8eb42d3a352594416950fb863243ea407c80f037d4c761ef931ca3e347c48b656ed82ca4f62848d0871dfa146484850f9adda43e2167c6a1059d233e38288ceaf7f21ac369923eaf7b1a0c1f5873e9b271254779927709a90ef628088cf1b020ef44648d92ad4322dc43596a0af770c5c3799520af2b1c143a7516d8e1245b2b91c7350cca128cb9157558e061d3a114c6a90452184297dc4fb25f54c7e1ed817b263d485e2e79754a177099c9a89217217512de1339794895f12dc32084aeaf7317542e98634af6f19f4377873e9fe3184430684312c790b3e20292190436485c1674f5984b2083a13dc32d04f60f52746ce8d1fe206c47ac57b590d623142c985910c921b3c3a757b3ac72084a8b6c69f22d95bce129838ca8171be408d8342a71b04bca9b940aa52f1a0440d50cf87de5acc190938d252e433cb5a54c7810200b23c0c7352de50eb634f845b0ba21e041d6916f1072531c86957b1807600e41af485d90ba2ea2b2fc063007600e4030965ead071aa4b9c96830c195ebe2d28a92af5b187430b8c64af572e8c1a08bbea8430734506422183c60884a105637808a474a311c72f2c6d10fe21f86230bc14e6e0be939b0dae1642b87c50102fa16520e2c1c50b2958de0be84952e1e204c43893a7ac6e4e9a0e2c8750f7207123fac7f510e15d963949764af0702d4bc19226af53122423357978b9e5e5abd3c49b09795e965e297a387c6286abd0d789182149e62059278af3f19b425e579d9cf2172c7514ef98b562ffa0e5c1cb0132069a70ecef91c395e6e2068413171d5e668ac92c310e21c5490391c4af2f19fc8b5579588160ee2822d05b1d220b2482242858ca20a12bc9c40f07715c7eb8f8542ae1f099cb87579188823db2bc7d295244d20063868800af1b13ec2208520a0ff41fc81451afa35e150a873c72b0632439c8b24ad38c2a2b4abc5c75718d94d3627c855926995d96bb29226a69b1cbc18c81350e1a4d3287dc13521f5223e384888ea14318548505627ac4e4562bc4d1c523f61cfabc3c76518a95be6b7c8870af0b43243b793a307711f9634d80b50a7a13943f2578390e220f49c3578189ca489cb13d277268522beb1388aeaeff15d439144b580de01b43198726850b0a1425a52df89c2124496f53c1a2b221c44188493088219f49e092c2aefb4564a5a92daaef7121c2345779810e060abbbc56b0b695dbe043818caecf1134263575d8d0a026c8865757907a13528e9c23923a551ae3d287cf28d55d1603b80b6addf0a94a7156dda91a0502b6cc48b007a01240748872adaf15ac29656bb85565872b2bc3f12d9d564e0b4912eab0b0cbc1ea54b1815e02c4b2a96972812008403381292cfd22668e284412961217642e8c77113249ec6315539804250a60338128a7e7086c63548999436217463b883f178a4fcc44c8b7f062a1ba42ed94bf0abe4f6c583455f87ca157a9f9c85d18ee20fc5e283f10e894c6e13b931a9de7140491f483f9de620fc42e8c7696ef1fbc17c483f9de620fc85e8c58907f3bcc50d872f18e220fc93a91bf24f63044338868f18c62c1c2e7826516ee026c40996570926124462685a3183d2dde1ef8b76a76714d42838450a71f03d4ab05361892622029aac19b2d750e1e13d8386a277007c89d534f8e0a214a97ec5d326294b6e37a938ea38b1bd48e24c8f8cea323a87ac67f2765385e0f4959291071bcc9a747738066561237ec0690c71157e33f93b303f2220a1a0c55f0dfa0d043b185a5027d157e1a0877307c63bcc2af86eb1822) (ReplayFast.packedGroup 6 0x11c0228d66999300cc0178cc89b5b0384ab44ced806200cc6764da19b5a55c46d043a3809200f433285d30cae175c245817308a20e8c26150b386b2547a6ccc71718d933d638f8da71b5e33d46d547018e0231526cbc23b05160b24a5d4d9580ee54b26c2c14d271d32ee1bf8cba9acb36ac29d8d109abf0f8439f4d518dc2174c2eb84551a3f347c2284d4d81d6172c9254d3982d2441269ac5d30baa18ba692c16327b103e6025810701f1341e6838d9b1a8e3494b4095fa9a4b1b842e985d71a4a114429786650cae172c0b881ff098534ce02c96749a4b1b8468fc48b0a5d347637085d30bae14bcaeb4d079b36351c33285d30cae175c0b48d0708a244142614d0782d2341a68dc4cb0a7631e23c8c7910139341e03581d499eb1c5435e8c6c959301249b647d1857a10023c1c6650cae12f2380c5d30baa549a375d4152f8919fe0a8836b15920e6c3e88808887f012467a439d82d207fe07581de81f70d9c59740f98bb2175c01b94c680f3093c16d9184801b01e406d809c800b1efc40387bd0f8a1e6c0ab803104860ce4b0c811d073a0e5c002800d01f603e438086eb0efa07ec0ff87830cfe21f421f4cff85ba4b0267bc0eb223d3366073911e9987197c3a942ff81c61b0c17f4c9581ba1de2649c16f2ce931ae0b49674959308f41b5821c875f5f6439043a198d606ac0d68cd88727012402682ee84335d8c1c9821908222a8210ccb4f04320e4c20183a10cbe199c6498ac905cd0866bb18393080608641d0865f0cce53cc64a8bc5080a0ebc5a787211aca36141734c958bb253cc2e9839308065694109976304320e841d78d350e42184c6a88d5f06ce35946a6439387422ea41c98c93affa0864be98a518ba61754bed87208c33294469c439399ee0e4c1d08c93084636521c9c3a119ee324c6ca821907265ff464a83c316fe2a841f78a1b160e186432f86670dc6174c2ec8d651eb25fbca7a82e906be0754a4c935b244a34cc0d581911985336e073946c98d733fc0db8cdc9593359430cc2192fc50e4e1d086670cbe33dc1c982e91aca346a1c9c3332ffa32541c9840102ea086437086670cae5f8ca8f82bd2b7e2a8450d817921b231321c9c3330cce197c67b925b2ffa325410c83a10ba617542ec8ac92a52341c17482311aca01a40368237225e347c66d8d1d1a620e4c020840103aa5f9c6358c6304fe345c30c897523ad341e67a8d2505c6341a67ac0390bb2175c043810100592b261998cf72ffa32541d0865f0cce175456490ff2a3e0b9c1fd83c3192634c2564c3332ffa325410c8cf52a460f0c1fd4a3d947a2b244e94d958cbe199c1738d651b29362e0be933e99ef33dc5a74d85afde59ca6bad4f307ed35962ea85d91ac7094c1184c95992a363269acb7f2fea318a64acc951a692ff66b183e907b62ff26b1ca5907ba280a69acd3529e62dfc58383e5143534d65bf8c7707d2286a64ac2190742199c37185d30cae17542ec835b06ba0ebc64a8f5929e631dcbd297db057d346e1d782190e41341e68d8cfd06d6347a528ca511a6933de2ea85d907420b1411a93f3084e358a679ca4d00ae57ba677d7e518e117f62fe8d9c999f333c69f45fd9b5217f46b44ccf9a6a17f46a54cbf82d642ca65dc5d50bb2539265cc53b2bd1086610c8c959b5e324e2ea8c6b18e2174cbe8497998e25fcc62c485d86aa54523c3cd3d1a950ebe42e8c748433199c371865704be0ebc38e950f29ea5fbc8ce8c930e8608643c3851712f25ad41e98bc52f4631da4bcc25f075e1c74a8797ef29ea46742e985d525664b1c64982190f0e362c6c385170dc255642aa8d070a7630fa3c3c6e10a5a30ba10cc3af1926097c1d094f507520ccc2e985d5256611bca8797ef233a5fc438e85d904621b84371910f240a083c617827f0ba6176465c8c9519de507c33286570982553c1d085d30baa2ea46318c6b12f231c460884411b2e36646b28cf7199e13b410c8786992b32546384cb99b16361428c8cf2992b1b0c6ba478782b206843c34c9384be0e84a7a83a90666174c2ea92b308de543cbf7919d2fe20ebc38e85d90462184c33286e10cae0f5c1aa8353240a6004188887f04fe53cc2608c2f1926323c65d97a11aae3252649ccb9197e324c37a97889977174c64797a1197632542208d993006365abd0c6f12f42318ac01d54f0ba632ec64a84ed0882359467b81592c6d6006a8797ef04be53d48ce83af0dc25fc41d083a906aa481438e8c711aea1b0c6778c2e9aeb368c6cb980119f133be6778d74a7e74fcc5d458018a3230babffc5d30baa4acabb1c3a117510ebe2ea85d304be0e8431a806f075d0f6687a976307b135566aa8ce9833606446744d579ab633242548d56affb195c8df57fb838e1732bd2c97b0cce1b8c52683d32f495fde2e985d504be5fdabfccccd1b0a12a46c457f7891a18d2bc4c67b2f1134ce6638d37051234cabf5c2c91a695f7e67e8cdb0362345aab5c253045d489668c8d1d051233126bec18f19f535569128cea99eb35546be833919e9544e2ea85d70a9a11a2a81c52b2fd153f60e68a1a9a7b34f469954d799f6544c6c1527f8066090c8f54d7184b207cc6a7c48f28fd0e8e072807287435fac638865707420e7c8df97de87435fac6388d4f29e65f7c1d097e712f625dcab586650ba6195c1d1871f0aae))))) (q (q (q (ReplayFast.packedGroup 6 0x46ec9968cec91bf00e401e88df12a625c48df85330e8a20346f187b50d1e1b94b2f83f691bf23940e688e500c2017c2df81d700720054009803d0a6614140c288de91ef46cc328939a9087210cb0448ef9f960cec7f448eb8dca14ca1a0cf811cde3ca20a2c341028a25da470c4fb063205f4469d4f10b210516032806100c6017c4a3806100be005400981451a32234c0ef88e5030a254c46f81cd11f5237e01c80371a1d234e35887530b5216ac201841d083e23dc46988ef11d6238446f9701100204d429f886e91ef23dc9c9886f11f6252c49b8933100204d429f48f782f605e447b4d19828a2542687ced72e2e3e2a28dd0092dee3b5a0a2c0610b4a01946f187b50b5e160c0308015028a24dc499894b11f6146c4a94d098d220af2683c44101363832680d251202533fe1f8922286830d044bb4cfd9b8e3b3c0c88ebc8a3704d401c803d0ab2343c75a8f6b0a364d321a0d22b068233ee030805f00c601944a34cf58dea2002676cde312650d064b689371bc60d044994cd1863e5ec23c8c07701a21e44ba24ac98dea4a0a495c6892e69236e27190a090870c7cba6466d809a0124336866105dd027e04f84cb1085110e2148055088620a428b944108b9181e12984890c0e18ca242c48528a9202e01780412a651fe6a01943d2b111efe16482f88f3f1b04240929a8f33455c9cf822c8f132d3c380c40f16650ef6398873707f50e8e29386e686ff1c2c3fc411f806e17642eb8ac881f31c1c18c83bc81e710a422e407dae1604da01fc03f1a0e171c6d3403f823e36bc1d1803f00fa03cc12582491add01f6240847700fa3672079c0f901e6366c1bf8cfd2fd2145cacd8d0681f3047c07986571b360dfca818d510cca130c6838cfd02aa00c401f84a719a2369c07c84811aee5504688824909ea010c8e543a3807e047c0798d9b06fe540c6a88d0719fa055401884a72fd217543c48da7074636bc24087010ace458caa087bf239d0e8e01f837f1b36197c33385d50bb208dc6b083a304625b9411747899b4e17546cd837f2fd215ac8b18575007e047caa08ca9196e341c67e8155006200fc6d78d771b3e092422d911a823f0dfc6cd811f0e3a5fda08fc0f30cae366c1bf95031aa219942618d0719fa055401897e90916174c2ea862f2fde18cc2b583af046e09648b18d671b4e047c66895ef1b0635746b58d9f04fe0ce423991d2823f341c67e8d9b06fe5fa428b959b08e6367a079c03f1a0e038406f8d72807f366c1bf95031aa2199432b803f098501f6a7c837e80a30364a39878911b500fe6cd837f2a0633ec01f96bb1b360dfcbf485171a0e01446d38ce71a5a51cca7c87991b3e1e3c03e40519a0e055401f96bb01da366c67a837f2fd2145c2459503007a1b84371804900fe01e48bb80f30222059ca8980731ace367c11b825d00a2558423984771b510146683815519ea366c1bf97e90a2e012401e807f22ee03cc08f879f10165b642ec85d3283e03840288d5b067235fa491c0f7035a36f201fc0ed0bb2174ca0f8d9b19ea0dfc245803d19fa33b4b6c88730cca197c02784df009a00fc0258d071b5a05546cd837f2a061b8c1b085d51b3e33fc6ad8d8919ca342c19d81b1286e24ac22d892299ff366c1bf97e90a2e11cc6ae8d111ad608e46c24ced9a0e33f40aa8d9b06fe540c2ec85d3283e33b467a97e90a2e33c4091879d0f3e202c0288da71aba360c12194f91b3e011c1cbc473233101460768d0700a203846d68d7f00fe01e41cb8d6906ce031416e8d9099fb366c1bf950319f533d66cd837f2a06341ca868cd12d7633ec683819d1b1933466cd837f2a0629346834ccb81d233fa664c77923b6236e0c895c68f7f359c65d8d088ac3063c07b956089e3097c8ce437f9b56341c66880e11b36174c2eb865709e219942618451090a11bc22a85171aa2236c0ae837f0ac2219443187bf1992332c6698d9f005e06440cf80471a5a36348cc959f0496360a665c0e103a533266cd85d30bae195c33284c308a212346d7437f9a0e33446cd85d30bae195c278866509861144242848d08de01c422a85171aa214dc1bf964d1b410dfe664824b048a360c2ea85d91af2483c6ac82310a760dfc6804cc999fa236c2e985d919ea00bc6648d790422332c199871b232d33f60238d9e99eb057407088db23322194aee4cd19b36174c2eb865709e219942618451090a123423784550a2e354468388db1b4633446d48d9d02ba00bc06c804719fa33d43bf4cfd849609146bf8d791ab533d629b853b2c9a342a278cd0709e2337e0708da6949b35f469648459a5a064c6c644f199ea174c2eb8d9b091a114425395d70a2e341c46d85d51b560574422915322c6132429b8da708fe13c48e68560908b367c6d585d30bae366c24695d70a2e347468388db108a337c23a804702ba016c11b8259149a3464019877f0a6e14ecb268cfc908b36ac23a80471a0e05742e985d71b361234aeb85171a3a236c42281931b1a42cc6ae803319be08dc3bf85372c9a359266fc5d30baa18ca422c475008e341c0ae85d31b3612342ea88450c6608dc12c91851ab5211668385d30bae366c2468451094e575c28b8475008e05742e985d50c6618bc11b82590e1e159442f886510c61e3c8cc884500fa00cc66f5185806647aa03ec1ad00f943fe29d877e9acf) (ReplayFast.packedGroup 6 0xbcc4b24013802a051401c803b21ba0fbc906806100be004c06281d50a2a16ac48888e511f6250405a8e6b007200dc6da819b1c71145600a805f00c200e401d90dd03aa05141f7920d1222239449988fb12a610440e68fe10786236219ecdd3036236c2031c26307be0a4c3bb9218802f04d40bb8f12802b00544b8833d1276242c48281451222247c1f3890b11e6184c6b5814500be018c1878515002a005c01d896505e6256c30a81f912be405c35496db0ea60fe420d822c91e70cf448f801512e224ec485890507ce24ac479490b828a017c031830f002a35a41fd96d09213259400a876112e1241e37983dd2b990cf64838941067a3472255c0b5026a394a19ec6a70922017c4838013028a032448f8015007200dc01d803d1212242c74d8db91cfa38f4255833b067a134441c876f0e7e25c2485c0b511f524262718964920f235c4bb896500ca16ac3b2895292031d949bf48dd836a06f479146fb8ec6254a30bc5ab0b5211922afc41b241101964b88015802a247cac789051a3a157cba685150e8619543a984030d1a0c4c01c803b21ba259449d89372cb6239200ac0650666005402f855f0e861a340a280630d1e0c2cb5e803b1222256c4b28905127607e41798d6e802b017c2af814500c61d0c347830b0e1e005448b89ab11ba242a032c3330abe5af43a1868f00c6019431c81451222256c48f890512da259430e86fa8abf185c2af83f1126d185e2af83f107ae14540a286170c26240448889332432204c446922f11e323c44af49018abe5af40318065242618e2478c4212381185e4b2855f0c2e484c28a83f511e20fc41eb86ed828a244448282f30dd923fe0cd818f1bc123c60a2801700c64704b6d822d06f6334230bc61712c9157e2af8d748ddb0514488895f126e24cc167c267059d185e00a896d0ece254a2afc06300c223c41d88515028a005c2af93d1064e106c35494bc8abf0fcc47896bd11fe25b44ad895f11ca247c49989050dda185c18a83950abd23fe0318145002e08b447885152d7a019435486390c1923c61eb85152d7a018c6ba93db11e21aa49e892430c2623ce0a2891112b6247c48287d712c923c66ba85152d7a018c03288f1083618cc92148f1802e018c0a2822f0a2a5af439880650ea618cc32f871f248656ac46dc327071d236601c80372441203637b93988df7051402f803b00c609fc17981f90616408228ac8d712ed006637d915d244d005648688d924ea2034b5e88d70032018c0328515133e25fc4cd85a50b5600544c8899908ce18cc2718615241642a422d89948a2b235c4bb890d11b249d440696bd028a018c03285a50b560054319871f0aae236c28a89132586245246dc97d2586264a28ac0632d7a019446c880d0b4a00543199275121a00f435388f1130626944d1844111b500562d58145002a005c00c80650d5247042d4851508ca4454a6e83810c2123c627d88d9121a49d4b5e806300ca18cc38f920b0aae4b0c4c58981220e2622476d5bd0dce23a61a3924291b32434b5e814500c2017c031806511d2246c46c863911da49d448948ed828a246430e8037237e1a3c718809b11fd23a647485cf18da19cc34d88d7136216944d3872d11e649d48df8745131e1a3c1eb84932cce243a474c06300ca5af431c814500be2594187861d237e41a434782f31209194e396865291af25940a289112e1a25c43ad88e911ae563c4b6890524ea33fc909893b126e24ccbcd88e50632596a474c14500be018c18748d78ebe1d6c46e94f32d7a1d7c3ad890f1202242c40692751212235c48348ddad7a00dc01d803d05e623744d4892703f237ec80c9275130a12a480d48ddad7a23744d7892d03f223a493a898e91d300ec01b8dfb013623ca46ed6bd006e00f4406927511d223b40fc892511ba341c49048ed807200dc49488f1132e261c08d809b1b8523a601c8037007600f46fd90191db623a404d88ed11e123a6474897e91db110404d88ec9adf13ac80d4d6b807600f4b814d69828a017c01b803b00c61a44138830f05793566378978e9a3b05144884cfb862a237a4a5c6f10d024a548ac48e991d2046c49041df8d1217e20a2cd69028a53cc48241459ad235644a5814503be24ca4a5cd692d7a256c67d83d711ca43c41ef891f244624da0efccfb1ad25af44ad8d1d242635aa0a2cd6f126e099467d8d692d7a256c220803f0dea173c68e81450e56018402f8039006e00f4383962f21ce204c27c84fb240e50e44a58951238a430c4a08613123e168c3c0872103be23941a38e1c9adf33ec6b496bd12b633fc6b5c91f21e223926b4c1452e1a25c26b2c685234533ee67d8d1d028a20344b2875f12a535860218d849ab71c1c8734d59a4ea24ea486d6bd12b5235e01c803b007a243422090351e0607e408d88d6921b00e401b890d11e2354604d811b1ba10b96175915705c934764b689650eb605124a3c0432519118e9f5832708c608ac7c148df8b9e477a0a2c14512ee23ec01c8015002600f446f81850a0a14ca46fc06100be251c2df81d711be00e401b8015266a100c20e841f11ca24dc0a08933039a0f8c18c8dd51b1604d44a885af1295346676a8df5032a3e224a3c8df007200f44a98947240a33b64b6876112c9251e47288df002a004c27b86e50a0a25440c281792d52164449b887507c6)) (q (ReplayFast.packedGroup 6 0x68c4ac87ad0bca24e46b988350f5e06a40bc88f88bcb238c0d189590f5a240c2f289450de24b9c6be49038cea258a3d6c8e307ae0fa41f183eb123a24d4481879d8416433c138868b2d3a5aca0d1c02f006219ec377879d110a20843d68851117a35f44c097bd103625141f18903123a15d449a96b302ea5fec0d1479d806600d433d879c927f253c25889630b4a24fa4bacd390b9925760408182927f1d5c4ba483384ae0ea23e4c67b0f9226022f2c0350d1211346bf9086896325744b784b129e6240a258d275005e00d44b189390cf249ec4ac85e5110a20cc258893f0b464f9c4a745e58ce61792258c02f006a124433b84e30961366e09a918f21d9364639484fb258a489a30ac3910e4d12de1f184b68bcb00cc01a86150bc9361601980350dee179a6bfc02f006a00c422690cd1c4e3c0c158835929b6008c0139429222135f627d97048f9347ec3e44d73805e00d434093e68f9300cc01a879d8dde179a0b2c101030504e60b28138823b558c19d87c90f3a04726b7c70908b61a7c24a85012316133a6b5d0a7095238a26b4c15302b23ada009c0132985357e00997229a87004caef41278026049a1b7c01306dd34f600996fc9a3b004cb8a422580260892683c0132c890c96009832490e7004c4394cff80265322676c01326193346009930a9993004ca60450d802614325e9c01322f126c6009924e935f004c91e49ab802647ca4d4c01323ed22c600988b090af004c42b49a7802642d24d2c0132231268e00990b8933f004c8be430d80260c324cdc01322ed26660099130932f004c88e402d802600b2039c01300e5265639b8735030d264e0a990fe915f1a9445749919c2641942549060931f1144976498ba23e07640ea857f0e45262611d8247207d261e14582871c01261615f827304e2060a4c1c6e11fd600fa4c0c6ef238508ce119933904a61c9a4bfc6e10dba4b3a4becd252c62140ca434977880e43ea4b8c7291a85225634d8894872f011c1cb496d8e5a4bea3dfc0d50f7d241e18b890688db14dc236467f847a19fa4b2c3dd2f75257e20590ba92b700ccb1b495382b6074a142c643050922be38288ae91530f8c45449518de249e2490c70d1241030e02380c288bb063c22e48438dba210a4a0c73726351c0620b870092771a0c6af49378cc23fc2110c239044124ce37a978c911f1a7c44748998cfa2262496c75d2179149633e969a8a2b1494ac6411d829a0472079c47101e5127e190851480c3127c03044638832118a495c0d12e8924a6397964a924f1cb49bb49258e5e5b1244ac6791129220e39488828ee709043b94923ac2644aa490c5012555247e378975e923700acb35491987be42da35ac72d0d6900060a9800091031994a53474b8cee5bea395c013091e09748ec470386b25bba08ec0f502390e5e0708396817302e41f583e915bd143e1f1932c834f004c3818c650baa1c1c5d183270e0a30e436686cf034e1cdc3958969282a1d2c2878881092a124c60c8c0b0d1a3f4a440ca9b0b1e21c443a88810f5e19c43a183d726fa24820d3c5bf12362efc0d38ba30ca2192c48c8593230623348768a9a8c9f1944327872d09f64becbb541a798a61bac48f887110ea481c3d793db1602098c5a495fd27d60f5c1f8817516f2069c2ec85d3007e3174109843903b24dec69e90f4834f285419387370dce13dc93a8c0b01365d742e381a692432854add937b25de30a248fc651123e2d2413194f31601247e9f581750b25246e1328b01277653cc6374919942a05e454d44b782ee12da48bd13f074524560d68e549227140c2b5852e9223195432d84de921f25ec4ab875f12d12436220909e921706d40de8f2e921308ec95487be920b12a480447f99d4206c47ba42b3a2b252d48e2429f853e0acc26c44dd83c61fe226cc4dd09b219ba1bcc1652afe0de4b6e4825a312137488544d5863e4e5a23bc0b50d36135426986510d864d42006c28b03320032061c47701850e8e0b683a328911e560178cc888bb034c491400582ae03640cd8005228d02e6a0c89e880171e5441280b90016117247dc0f52b1523ce01780dd0ef523c623c803501c2056c3bc488b805e03443b645ff8dfe1a6422d861b0bfe222c26748e580261c7c391825f260923661c693a90711235e84b8e9709964262421c16d0a4e5122406c39f064e4eb41af83ef226d1dde16582c920910b1e7448e81058e3a5a17bc509222d025e04b82f7051d1bee18a839510191bb601296c88a2b0fbc1ad414582ca5b7209cc37d2db9030e01993f680cb054c09c406184f2030c048405f89d6138c5e9403d802601cc439825d0e4100ee356945d2d1a538cb4240398de24a54b364037a68649dcb5840158caa198c160401391ae25dc01c801510860f5c0098937028a24441338065006e1bbc33d873f116e21ac871803b0b4a25449cd88fa807700e44b686fb00c900e601b8013002a235c0a29213007a25944bb891112660c642028039072246e44784039807a05144888015242624cc202831904ce019401b86ef0cf600e401d836307ae548201ec013126d00de0098937002a00f401b932712b500de4828037121225b201bc06507c200549098013007600f44ad85f70c4e1bb44b2401391ae25dc03280150026484c67640138026005401c803b21ba05141f78911120a) (q (ReplayFast.packedGroup 6 0x1acbff825f02de1c3c39891bf24f61d1432a875306f256b41bd86e729f632fc28a833307e207642df85a5030e3c1c84f90ad08f603da7f5d11f0e452f1e649872290c346fc34783108f471c8c38f825f237e49ec32a947f0acb01ac88f4121836e1e8a07bc1590a321594430879b2902048407b8f1e8dbf0ea420d83f6869b1b7c37186e52b5e0d348778bc69fa7111c0164fcb858a1082169c21b08b60b4a4fcc32113f527c650a89e1941e1d9450c49d3942e1d9c50749bb8e4218ac3168072936b0c7c4dd89b513a6103c20389f893a7274c20489b8936b0c7c4dd89b508064cd24dac9b50816101c4f049b5936a10144dc49bb88060c7c19089bb13e2104420a89e3266a280a7e0c501255a3bca7dec6f927c93e862ea949c9ed7267c8b9483587e61d1a07cc17d01f11d36136869d8ba61a2c337445f8de2117c3a691831182233439f89810d3a18ecbca88350eae1ce4bc586eb187231742b693008e9b117c3ab84fb0de2489c9c9858f02f21904324873f116e2314bca8c190e72282c2d386ea88bf5e2c3a685d30eae1d6420b840f082a252c2c68fa11746314c6058b4912d22efc61c8ca50d121cdc9f58277241615b42f881750e463dac4d78b01014e0c14b1c82bd17a6117c260474d8de21d344b883130eae103c20a84031f7a22dc435939302ea05e47e58fc127d22e3a7e5c41713c53f069f589fa9f7b260462e4fa18a6e1bc43a6897106261d5c20b840f082a100c4a585170b1a174c5d18c0b16922efc652868927d608ac39b8f8328a259a441a82171282180c60c4f6ba726456c94947ff87de57f2169c0b50d4e46a416987ff0ca25d5a414c6e50a591fa6332865f09bd1e36043808d05d51816073957b09b61812374d64d0dd24d6a22fc5ed1c2e1b9c28187e8885311c421484cb0142117c414878c9e5357c40808169225e4c3c4ae4f03a91a532a76ac1710b053afe356968c9d7b396c7be81b11e253ad6271975c9d372314bca4e7da936432cbca482f8e0a20ba737c4f90e1a4d724f6c6f50df227b26f2cebf1f02066c6f24e3dac160eb2257c44110fa1f5441591c5095e0a1436096629c4f400477f818f1f6937fe0118dfe9c4307b41184b1b95ca04d458d4e1fa01e06ac7df4db5826648e40d581b11cd111a68458db508d13876361929a8ac33d347b78f691d66037c02384710ac129ee0bd8a7a951328f454447418e82196caa94e0d9f7a171c7c44e018aea52a25f2c19503223b42560c47f0ac92a0e0748072947327fc4e48ac1150527fe51c89ff02f22f9251cc17702fa28e2408c177039a2042355c4970d56137a6ffc0210661249604d867904ca124cb75817b0d7321c443a88310fb246ec25982930d7224926fdc04d04a601ca6fac1cd272a05e4b73887486ff0c541bf41e99b6a599422781e8975b4de48764987930e2eb2031c2f300c5374e5ad84e316ad36ae27584e114552f265208a2109c628a25e3c3231eb21c82576c28d0bbe2bf252dc05f27a62fba02fc05f179213945e349d594b62bb40bc89d49b27364c36186bf1f81364e7ce86bd1f412eb681682891c3d2d761448e20966b0f7c6d54b3188b6364a1c9c65d0caa0e4a209c035006600bc6ff440d881a2fcc5d6840516b910362068b3508262e4a206c40d08122cc26e3d579045907a60f485f8901f04d440746158c2618526dec24324511e7e0bd879e9b6b00a401583309b5b01c403685829b57099434286528e9f23143a7467f83c619fa6d4c43909ee14b26d1d45f226e48426d0c4a1094600b26bfc323041d35f606680cb004601a41164d73873e1c82584c4e32c4d2b6e09a81c493cf1b9c2968439007d1b16362887092d7019c1d44963845a0944129872092b3110494092da88c713e42ad8ac884571ab413b841904564fac2319161010e0bba4a7d1c1257a1c824a2c25904be0d7a49fc56b0ace315249ac35304192476144955c8fd312343e3c42f08a5002606a87ed0fd21f1c3c788ad001202da481c25b04ae0ae244bc52f089d1ba6aac84d52a5113d636180e309e901960a9856323ea01922edc5d108b6225a140c9030dd216945a085db0502226693a8b3885030a043b08b4c85030a04374c76716850a065a28899167a187433986e9237e1a3c56c8309050224742718b3b0b56240a48ec493296610e429684f72eba278a140c4930ce61cb42e785670eb62cfc5a785010b56163c59d88710d32138c87090650502443244cc61d2d1e471444c888510a224cc0ca89e292071d6c5a746458c921914bb648f995b62c2405a8a5e91c7302c1798b38906b1d5c63247db8ba61b9a3cfd2f1034d1d7615993bf25850ed643888752376249203ec2490f3d001e11d946b0f2602dc003800900f9076e0b6852b2b95069ea0a88cd034e1d3c325875f0fb620548df87450d1e1a349818b011816076c4818a1483b70f5c47181f9218e28520d3c75f102a1b440ed94150e8a0ed447181a7177d0ede3138720876b0f5c1da83b683b71c1c3af8ba30ebe1c1461c9415119a1d743af8c6d0d3a3194a2e81db237e1a34242883511f2140cb6b490382f64c7247cc75f1851238e9e58bbe876b0f5c0bd83b513cd1a7634e9754906b31749e08c0a8f3b0fbc3ce47ada2c6137a2f2c72d26c112c68068193211106a605780b100424ee20d1c4b112d624fc017803111c6) (ReplayFast.packedGroup 6 0x1f043cd83971b7e010ca2795e11e0136fe72b81d10f7a1e6c6df8eb09ac311e46b04e619fce1b048094e078086381a723ce6103623c6a070c03501c23cfa413c0431c8d0d061a088271cb206f47874cb39e0632ca6dfd4731b7e3c5419c8f109caf055472b50c3829e47740e74f0381c63c0a85ec25d1d5d04767978ed31fee3f3c08e8fd6a177176437350218486092c8104f3f88f247aa79dc24306723a9a218c43108c9222e445878f286939fe242842b2269391e02380451e7d381e02280411c8d0136026824f00e523be477833706723f323ddce071cfe3cec0d887ba9de3034c79890131de23fba85cc0411ca91c4628087109d573b2c75d81ab1d553e667f28f9d03563d326ebcded0356375a7a4cf491f3206f47894f49837606dc7a44f4b9e9612a47a6445d9d7a06ac22e4e35891a1214a3f4e339c6638d285bc031288542d63918f1895d32ba463dcc7b18a93c960ab8155029a3c92859cfcb286942a6334803c950701245414e41819e034c02480729bf337cc35e8df89c6739040d681ab1c65390675481b71c6d234641388d1036a06cc7204ec19d860e5c76050a181a203747434f538d7a3d4a778c48104963582771c1b71e99385612a825b06c536ce70a86bd1c1d13b627680d901c2383a276cded01ba3f92069c0d31b6613b2551c4eb09ca2a8a6dccee31ce936ce06e80d71b6513b66f980d11ce9034e06c80e101a636e2273c4ed09ce2a8a775c9110b693b8e4858ffc9d5b06d40d88f629caf056c0a78eac9c8b1d9460784eb20c9039602480e500e532cea1394251d0d31ee30d8cb295d32ba430e8c7a9c733bc435e8eec9ad72a042048aa099eb35ac67a8e3292f7095412d835e8187391472b80c31ca103ee7718ee71dd638e407d445d9d563c8c22e8e4892e725cc3ab897aa13b2ef45d890d3176924a63b28c4f177231047c08c331742173c377870d1251425e60e8c0f187a148c63445db8e521d946038c511866176c60b5087891e162278ccf1920cf1d84bc34e4d983a31a44478c4a9c733b8c1668e3892af123421584850c4e119a334ce4d12ad10b62ba90190b6a10b46af46598cb219a426150638d5e4f32821c8e315e140f658182f3169540e606080f0a06b5f4cbc5875b18e53e0654a8765153d3d9637589789e33315c3b38c729e1349943b28cfc9d4f055cadc4e359c6a3ae40d88ea6811709e404582e89ba7138c60b4b53a6ea0be25a8cb511ba62d4a781c0d51ce93b6676c8af109c62bca76cc2f311c6138c59d4eaf8c6e13fc0394e9d9cca3a660d88f1e9583170c5604e5f84824742726c76512e5390e1448afc9c7701047284e2d81ea04ea6dfc1552296048a219d2e108ca10cc29949938086264a6cdcafd05e62d126b5c1b1036a3aba68dcd1b1d3206cc72b4d1b836206d47b24cfd95f60bcc5a14cf5836638ea646c6c31c5932263618f08990b3b646b08f32990311e48f64c7f869e0e8a5e5c3510dcd2c8e591905104824092591c243048e407a09cc1390e6e1ccc211423f964608fc124823b208508fe5919039047e414a591c23d0496091c81e4b199fb208f47f74b158cde1674b634b118aa225fa587c15b24fd2016125971890070b6c127822c826f090c1b4957d100620143d087c52aca04da586c7051b352c2ebe48ca0918f26e40cf88c695d331b427584e518fd26de07b89b715c739b47bf81b71e4d29eea0d89e894e3065c0cc8dbe9373487467e48d19e323e040d88e5e8ed31da4413c827037606bc0dc8e42904f0d040d681ab1c991da65388a7b1371001e164800689e727ec4de817d141903de5358b73039a27a200bd2752b921c8c66c95c90e46447c8df86550ea6076407b95c90b521a3c32b874524f61694391871f04be05bc3d18bc7002e1cc4ad686df0dce0e7c1f883550a2a14d474486c317462c2c6dd84a91d39005eae487310e4646fc93d87450caa195c3a980170a2a1b9cad68fea802f46fc32a81d90b5216942df865d0e8a49ec391871f04be1e8c5e380f701ae02cc38787490e722b8c361876911a2209c00b87b51bc60ba465f8ba30c0e14d45858ae908e6132c2794b0b991a2aa46408c85191233d45e54ae99ad64272571cae3178e419a571c0f70f462f1c4c891bf0caa07642d485ab0e621c8c32b871f0ea604e432e927b0166005c17486071ea2346c8314017a37e19543a987450e461c7c12f816f002e09fc36f89dd873e4aea00bc1d90b961c8c38f825f02de1e8c5e385a5161e04cc07b8731237e49ec3a2898b16165fbcbf6868f0a2e16a4a2491c115fa1b7c86a839f07e2061c4ee899113b2297c5748b0d002e2b8a587c98b01ee1cc403580eb01de2c5428b91bf24f6195c3478afd08ae3c0c5878b23162240d42e084412b56428a587c6c3163226445875035af222c42781d1bf0caa1d4c035851724f6115c3478afd0cae1d1407780eb00ce01a407b87310b4a16a42e5948f1e061c8c36f83f1030e3d444eec6c313ba48ec5884b1989d62bc258ac7452b922c2e07b806b0e461c7cbff806700d21cc48df927b0caa1a3c3a995ad0dce14540ec85ab0dbe528c5858b1909c62c5280cd5532eed3fc63618c0b1832138462940f7ab921cc4391871f02de097c07b8489132e5ffc93d874525664704ad686e7224210cc23285ab03b11e8e0758fea81ef1c7c3d18feb0e46)))) (q (q (ReplayFast.packedGroup 6 0x1240ec827f0af615e453f8a210f6a030417183fb00e60e9426ec6c309b928862ba89831ece1ccc1df94590d8639144c88a209b6b0ab49014d0b83b233967c089159d7236d448a923894ff1b0cb3f442d94fa1d442bc85750b6a1d042169587267a26e4a11810927a217542e987211a160fea216c5750b6a1d0453e87510e6633943da83fb14fe01242164d29aa86342e4a28632885b15d42da8505085a14ca53fc74107f615d40ec857b0af229fc85f83470e42342c136925b05d2452c15b959d0cde12841924d0b860a42a2672c741221629fc06591892fde550a53fc1d914fe33946948d0b036e3e0253fca4514fe2a9a885c505217e0efc2108e93a93e0fea53fccc107420aac3618ebc94fb15d453cc7532ec21984aa94a7783723a4a53aca7514ee29fc53e852314f11dde1a08f80858f1ddc163910b20bd467672b86bf2cfd3b06b8d83fc996740146598ec11da5466e7838e2b032a3efa8ccc20b2421465e0d981b51c9545f6926917d22f134fe4c18d3ea31f4c54667518b8b62061a8c2c0870fd2584a8bed24d036640fa8bccf31037a39e28bbcfbf03563dd28b9cffd1e5e06e47c34977941627cc279897713f5446682d91191fcd412e7ba907920963a84003c151000d02b604080aca2c71084908831f2e8d4586bf48782893b131c012849d29d1456e75489f0a2af12740485041a082388c0c88faca29737ec17180f0a083064c82051479e1a066c7184ae99e662ba488d512b8a56174c79f85f69d7744ac7f34dc3aaee0ffa47fcebb11fe06446e15135a5c2113496b4de79382138c4df4dcda01e379c6e681911d85379e0c7819b1bcd44c65a28e3ea257384c0cd8eee9aff35fc1ae511d839a55b2304ca13141a281c6b78a0a897718244c18533097629227e9c983086651444cfc99f1fa63b226bfcd7f06c5446e807908d033e38aa88cc19f1c25445e1e183fca21b275c17989e2a2170b3481d510785e6275a87fc7332cdd36aeb9c8dab25c2266a1b7d45106dd43ee8738a9c82231b8c370811082c3065c7c540ff81fe0582873c761153d438619c833b066e4052558c05d00b2160a553caa3154e138c558400786d6001a867c9f313c6284c5048a1914221bc4ab750cb85b20c3a863c16d287d2476021891c9e4b01c479250c580ba01642c350c380d6019c2c350bb8916113c2c380252bb1424e24786371e4b01b42c34eb99b6a3c82730d46127da161a6efc1b31d2d1376777901f1f3e414426e903a939327243b289d08f2338ac3c88ea09ba339848074a71a48e3b1c0c88dd09373059c79248c7918e26e45388ddf1d713aee47f8ebaa0e32a041f18a9ea0d727e46aaca81039a2ee2674c07128dd331632a86630cbe5d4415e4cc19aaa331c6748cc1031e3312826d04d0745413e39985d5222a41361a78ccea08f09745415041833e37aa0cccdf703323e2a81fcddd03363ada690cd211a8d1dde3bb82c68fd353e43f45023937e13ac4e4501799ea06d45a24ecf87b60fa45e14405880a3b3a803c19b1c51400e4ae95529f77029405395ea9f3b020417b42c18cae199c1604c7f98fe4a727b3c42124220fea7a0c5d30a5617e479fc16d228a512c1d144b189623eea79acc5b1e67404c718819f21253c9639995c29e3757ac0554efba026424c0ce8f0c9deb196c9a34eed8caa5d6a754ceed1d523b5a776d6bf033e06746e84ea9a6aa37da72bd0131f8a063c7864daba5b210c25e4ce571d51292639994512ee129165e48dab09ca2872243ca45149111ae243846a9a7f51642634ccf82da4a72214c03f199e33746a08d3f0852331a304c0812b4110c639996db2e7210c43044ee98d22130a5a2c19b1b7520fe41f8b0285030a045a24ee3881e480241fcae1107e2b9a770c6b105d10ce680b904d06723ba276fc41b27f13b767ce8ee31d0d3b3e5cb84eb17410ad615a95e49d9b2cec1798af29d971bdc2f090c510f93b26016830d086d3b069148fec91df23bc7648ecd066a3b3a6f9cec11be63bec19c902c9d8337cc19b83351dc13ac6776904f0672406a71dcc0f09d6315a6f9d0231dea0cec8354dcb806200d40178dca9bb75754a2690ba81bf037c6f94dbfa18606cc0d88e92923b011c71d44ef89de37043de87c123b61e6c6df8ecb1d82373448e8ee0872f11cc23c8f6683a3395c6e081cf0f823b740e8824704823cd20e8ce571b8207441cb84eb1e3a3ac40288dda9dbb395c0e787bd0f36010ca278ecb23360742765c24704823b72754cf251d5205447664d619fba3f247918fe31d96090c6b04aa795462a9a62fc48f0c72585c0368f0298b73b7c62d8c5e9e1f18c47874f158a4e56f2788c439007e56a49724ef19de23b5a276cfcf1fee2bb480340df81be13b26f9c4ed01c6036c6f946ed8dda12926e0c031006600bc6e04f0f85da46c42c44ed187921b9a73dca6505e62972198c1ed07020cc2569c4e509d62ffa567ce7b1da23cca566cad3159e186c5664f03890e49ca768c1bd200538de7548ed1037a38da1b6c36d20e23d841b5904686db0db47aa83671e810db61b4836d207d23461b4836d20810d06468834095a71874569411d823a3f947e782871fed119e780846693371974bcf44ef829e056c7aa44e989de13a455341118222266a780c5d724353b7e30e95349b7f51cca278f1e83a33b7c72b81d10f7a) (ReplayFast.packedGroup 6 0x49ec8df89b90866585c32a868f25ae048c5528a7d090e04844e04123a3120b743a9412181a638cc1a095970f6a378c16c83f72d260ccc5e481230f361ef4090895320f90486778812085af271c2b985770b56260c2778a7f19d20b5c8c482dd15060c0c7604ce980a213bc4e88aa5122a317a644c9b91229317e53e89cc938f014427782ed19d2218402884ef13a22a9453e8a5689df01441eb89c70b0216942d585cb09de01444e38f2524f64ed40e849bf937e403a277d0c31e4a07442478eaf02ce181c27749c780a2271c93d8c5f0b5615cc219961703a1317e4e3805124f6317c0e849d18b9651924e7ce390d7e32224e6c9cf0ec227424e3cd610aee172c2d5898314fe26ca4e2c761143127064e08de7138e27146b789cc94af419c52b8767148535860288f189abf053c6884223951e2a7c4a58a9280a30144111816d0e66357c6b043d996d630245d783d915e135860b6873318fe29441aa825b07524f3c1fd4d5fa37e195c63f4d3d9b4e1b9a52fcda728910e5e1cb814f02b63d124e5c3550e410e166278b7315f60f645dc422380a21ccc1c241d1844607424dfc6c31fcd0e160b68c7f021735dc3618da680a3155c028810b0b4a16ac2e5838524f646fc32a86570d1e1d4c4dc89b306120b7448a89be938739c472381ad0356393a4dfca5f1442271c4e189bf2586272a557c0ed2a9200f252fcaa514fa379a4bbc8e314be25da4d9c6070dbd25de4bb89b31d390e16085857f0afa172c2d28051070a0f5c3998aa514fa137455789152b0e4cf4abf8109279e1f6c1fd8d731f424902685c0d30b7e37dcbce900d20124014254809e955f271c4e189bf1296274226ec04909b92a96155969693bb1ccc3a9865f291922ae3618d7723cd1aee55784e315490e1608585cb0b56169402883d7070a13bc303933d1bc622aa303c6070d8645dc80744ef89de288483289c7138627444e086bb1ab10e16085857f0b9616ac39989dd0ea21b7c48a9587267a0e14abf802902124f3cae087db07f635cc4a28d4e8dbf13bc36f49dd821615fc2e585ab0ea6197c4ee8a7fa67a55fc68549dd8682166436fca21137916661a084ef94fe379a085c0511b5a43942cc85b12ec2042caa6831124960c3c1568de3267a46fc67242238d8613ba085c05103ba43942cc85b12ec21abc6d6810b237e49ec4c4868f21aa0a7c510822309b607446a782e30dbe03141fb8023279e08b2111c0b10992088c4ee89bc853f29fc14f410b83ba36b4085900f144248cc3b28a0e821729fc660829f2b0e4cf40858d0ba79e3a4a67cc73306220c3c156829b1bc61ac4048933d022219ba3caccf91b250e5e41385c7072e3e547cd8f8d048603821cbc82701be06ac6eb83971e7a3d147a5823d0f2932065e48dcb0d863aac7e48ded1efa3f747f18243190123a637388e90e4133062ea85d32fae550a4c4d58702ce26e4ada848f2a85166602890e51b5a262443085b521ca36b4558873306220c3c15582a5055a0a6c3da86b11a7a4854af985991abd2c663a983410cc2059cbe0498980a216d40ee91ab131246fc4dc865b0b3e1b9428895c1237e19542b0927b0d1e36b40e8848f0e3a51fc89b835f07ee4f3c3da8d7d1632277473d4b199fca3ac407b498980a207744c44a5f8d86238a4c4c561144227c22b0ca7f148913be35e906883a3419435f90ae839f2f2406f81cf0d8626240e88ec31f4a3cec7c741d1835615820e7c1cf03a213ba4eec97713661b0c74e49b3835a06ac3618e5292ef1b0c69441219cea3cbc7c38ed31fda3f5c1b5812091c73af447181ad03563922471ce6b036e3c8a445c0e72495088e7078edd132250ec74340518af615e4111804900a21376074803c853f408c059c6c30c0d014614f8223293215e42ba81d900a217642e986e32266550c6608f590e3a0d7c5028a1113d2275c0fc8d5680a336d4111829f137215d40ec9499016601242d897610af615e428b870f00a21ed46f180c105c60fdc0398333046e0e94390894504b211744fc84dd1e0e3a9c83c44dda046137413289768c0f3d44b438f9e80a301441fe83f724f61b7a028c5752932076422e85170e660efca2c89e3220e01447f3445dacfe1b0c6e642238aea36d42d89761053e15ec3f489b90446453cb4b83091c3e0b1416c84c90af215d48df927b1222121429985072b461c7422e84e9922a26f222ecbc91c0e24546e68a7109d23cac6fb8b191115088e6da87e90aea36d42d889b91a16076435791bf24f6197411187b505d224443038d93233a13ca111c5750af236d42d889b91a1646fc32e865b24f65d8414f857b0e661b7c1fb845d279e0efc05886e71222024428385092116350c683862904465b6a36fc3f113ba458a22ec0cf00d215d4685927b03b215ec28b873307ee1b7c10a83bf28b2238c4f189b305e641944de8d610b8e1172471d67f19fa288448a84eb11c6297a4d9c915136536d614f8db50aea16d43a08e1f86121ed41fe4db58aea16d43a08505053e15e46874d299e5e39d40db8f869a1f10041fe92fd262a0c842ea8d2899f306ac7bb40519dde26447cf80511c25327653f8a2094fb29c46874a219f7e3c1c0c7900e885b327467c429f853e260c4dc429fa9e610b42ba81d914fa1d4439989831a160a7c5108f751c3e3e02510ca7d0aea260c6da87332916)) (q (ReplayFast.packedGroup 6 0x18603081d90af615e4028917f0b6a49d40448de32abe00f414f8f80811301842bd857900a245fc2da84970d5e1ccc99e807f09be013c4e3873300c24cf4044807f8092522c03f81108113014493a81d9267a0d22030c0e503b215ec2bc89e500a245fc2da84970d5e132493a85170e66231c69f86e30dca26e4774808906664eb49e1832320c6018405f8e1505ba453416a8e41062219bc02b8689064a083c6bf84470e3a3e042cc81f5138502fe4639039017e1c741d284ef11aa01ca05fc72106c609640f991d500e50226028917f0b6a125c774873313ca34fc37189b901ca07642bd857908d2378c18483770e42184c1c0832906564f3c6f186e3118e1c3c20184970d5e145c39988ef0092136c4cf8089017e19bc03989bb0ce21a4412c89bd14f6047421c89e313d227ec7658a1088d31ccc0288d3f0dc626e40ec80e5118e15ec234871d25621b7e27789bc88d31ccc4f280511a7e1b8c4dc81d901ca231c2bd8579080645fc2da92750e4211a482388c70c0e26f2234c4970d5e137c23486df11df25dc4de44698e4244e4399906308d2522475f94af14f626dc477892924651b7e35787b5231a0c22072c1d913ca01448bf85b50d5e49d43998a291a7e28cc07293cf073e1b7c1fe40e58e6634fc93a933d01ca1c7443f82a681cb1ccc69f857b0af249d4390835f128a1f2c07283489467125c35783fb08021ed43488fdb2abe1fa2514c4970d5e1ccc37186e5077e0fec1fe949f273a418a4facf070d863bba4f2c05122fe5d824eed6950ea523ae34882be91570144412d2751e311b7e15882a306be1b8cb5588ea8d772f0c3b28bb88cff278478491188c1324747a68f691ede3acc7aa8e531e6e11c406a8dbc8beb3d4482882c7207619fc80f45999a5216640d68e988b3339940d58e528ac3158478f8e65037a3ec22b0c56114ee394a2b0c1bb036e3d82273cdd3180d0a9e2778f80853f1fa44dc897683bb3a0c7cb81b71e8d073e07690bc81670d0487d403d81da459c02d803c80a301443a281cf104e0a7c2d281cf03ba26f40598fbf201e45dc99e93cf09e502ce0ee829f0b56073c4de80b30afe1ccc1538873122a561cabf94230212294437342a78e6622ac30340b3839e0a7c2d585a503ba155c3a991c10caa197c35889c1054e02cc30442a78e66209464440b3937202ca0e7c0510e8a0a7c2d581dd039e014439981992b7e139c79290c3217602ac058802500425704b3c89150ac2195432f86a90ea258448498a210b323bec15385f5159915860558085016209cc399869d276a0744b9c82af159a36bcb4f44e780a2077414f81cf0e6615fc36f857d033256fc2d584e70d762454ac3856111551b7e52f8a208d77066439986bb28922abc3618d768d770664aa489c70dbd139e0cc95bf0b5616fc399875327e2197cb088a2109ce24544ee95868ac30084ab944e7a0e21aec2738fad1ff63bf408d94e6853f0a7c028874513c10a7e0e78733053e46acb0885b121ca07740288ea9144256fc05580b10ac22a9c58c8273010a0abc3a8866e853f01440e7874521ca36b40ee9761053e27244e2830f2a9a378c99e8ce4938b1ccc66091e70c0d0a7e2da86af00a2073c87281dd0e660664adf80ab01621fa401096112b3a59e451082af053d07760e785cb03b912ae51489e513ea12ac51948d99eb63a3c0db8fa888633a247a881b71f3d073e0e780510e8a10c4413487385ba4622413c9c5142d10c641385730aee172c2d58051039e28fc0cc96972a9203b43e582af053a55d443990bd004259e421887698dc6260c1ad81288863073c41385a50b56172c2bb8573147e01443a2873311b25a5caa480ed28661f2c157829d009a51e4b4f84310ea24fc41a09071159a21cc8418f5f1f5e0e3483783690ed128fe02881d11a6a26e43a28199286625dc87d482780a21d140e78f18872f1d1478c41cf94f21c7451f8a51137215ec2bc90470aea0764028874519c904761cb8f99039e04721cbc82719021b0c1cb4a3f8aea01443a281d9156e593451f4ab78aea01443a281d9130626e451fc6071f01066682081991ff51eee825906483eb38cc70384790d7a2adc0aa85c70f7642dc51f81f513b52ade7e38c8494ff26e4a118cc2824304843ed4a7983a21c842ba805114f2508c53f4ab58fd24062541d29d06960e8a53fc57b2cea1d142bc872104b62a0c2ba8ce4938f03b401e4795804a5dea277cdd11b2606ac27786c31ea513be6e88f990d7e1e52243d433069325dc7c04121a9d617dc1a4825725d501462ab8051024205b427784870b02161c2d285ab0b964b64247848b2c9a2a94098812b06b200842fb91ad122a271a4a9cab70ec22ad2243c1210e66121c8df87bd8cae4132243c4ef00a21ef42b981210a4e413c8d28aa50b9616fcb26873312a623642438e1f209a09fc66b8d311a2a54ac6a548d990c21af446c49c793822b3446c49538e6644aa46cd0131f8a064471847bd89de01443de4861a01e3efc0c88e2a8f7b3c3c156879ba37e3c62277c12100a2074469a873320990b5e6d986bf1919048e6f188d88243014427781211e4a430c4308051024216042e585ab09de2a9462f812323120b7499a41238b02172c2d585a521863c9486289152b0e498c67c412189de01442ab8517130627444e385bf0b4a16ac2bb857305ae) (q (ReplayFast.packedGroup 6 0x1b9caca871d1b5a439476a81230ea2184c93d862703be18c468741dfa4f616742d887330d3a09842ed909718ad048e2d892870b361ccca28870f23821d4c0308123129e388432a86b124f60c3c0ef915b09de07a478497510be913be3318655057a3314ad944e9aec202cc0288733091e0b4c2c194f528a212c40c344bb95fa2bd448683d889630f249ee86e6870b0f64275838485a7076416980510962039493a8ee9222e456a258c2d30ea202cc02887330962166c299898328a2516449183c90bd25b3ca5244b183b20b4c028818707861d140c383c322b50b4e059871d00a21cccbb0875300c2166c32a865f0d621b9c8df945100a25654091859b0a6616c48e081d903be0b4a091d1c12de6048a169c2d3253e184cb678183294a008c8c3836d14ea36e491984ab8eca2e82169c2d3154d1016196802c81f7101476c8e0b1fc2066c07d440580be10145a842d3948a017c5a8840b2499077e189929f0b3a55dc75489c9148a278c2558765145a28dc52789f7039f104416940b3897602cc0728051039e020439991610962166c6d68ab10e4251440ef8173005a49242c144b1897643946d680b301ca073c02885b52ec21abc3998721096205cc3da8d432abe137a25dc0b300a2073c040898309de1d4427484ba89df0144399898328a202cc93e923124ea073c04097610ea6277485f86550cc639fc334899f065a2572191c081078a060a059c051039e02cc02881cf01021ccc4c1945106462574274c73328a210a61e490bf03090c8e0288733130651440e797610b3642fc4ae8321194a1f340349242839f07640288733039e01841918dad08521d1c8ad4429898e458445184ee864701440e7806101ca076439992751a7e3ba439083c922b60d1c1fc41cf83b20ddc0e780510786076419184e90b3616c4872928721ca36b4399872102e6160c6a192d909de176432b9543116646fc1fe827f085254344f844ef91da1c82274c1cf26520142258c721110205cc6a184df19965dbcaa194508647076419183778e8a456a191c7212462073c3a8805107861ccc0c396cf0b3616744c185330dce292422883470d0e1a2c6e141cf83b21d4c32a86b1237e456c0e78dad21ca0c3c0e841df8e421b9c0b9947c839f1c8402897610ea6197c85f8655237e0f141a383fa816743943e64061a8ce1d4a028c05100c216ac2e580b302da077c2748323091e34d41a48587226a131c4cd9433039e1ccc0b6848f0b0e149c3738ccf1e7e44fc98a90cd2c2e108489c8ee086471ccc1bb92750a56149c93e84c70f0650cc39986e72c9a05b4667904d227e0c8c48a84b12db645340e844b188d62b3425889cc89d31ccc2ba8377a2c258420efc061016605b42e585ab00a2077c1bb943308d3131c29596f486ef59341a0837708d249d44e64469ac9a0d048e0834908d605b423485870256122c93a93710042131c56680a9096312c4857895309963a92234c52b13b90dde8e081d10693123c849863704b2579a0efc7330aea1d4c32f96108167077c1a480610b9616ac02880b30ea211a41bb9275104d0dde8618f250e66288464e86bd1cc2432c18882d5014a0aac1bb8efb1e3624dc849446983be0d2403085cb0b5601442bb8573130626e493a943321f6209c2cc89770d7a073c2308efa8167077c03085ab069250cc2e5805101663c9486184692b0e059cada848b13b911a61a0927521f502ce93a8983137202ca0efc0610afe15f402885750e66077cac3957f005204243ed84530f0652320efc05100c2172c1a481df0b5650cc27441df8afe15f493a85750e66288464e86bd01da1f2c026803d0d621d4c16a837708c23bec12e899703be353a230c2ab1c3d0ddebf496aa86eb131c346927b09861264229434980a2131c21c803f1372018402894670ea616ac2e58a7d137a0d244398606869301842e582a794fa13a2072c49b2675022647f922080c3014493a8051069201848728dad06ea05cc6a186b10ea60ddc04484610b6a126c6f1933d24961ccc153831101ca4e72153c06106ea574c1a48de3267a439492582a688c3125cb11437780c20dd40b985830916131c028437580c216041a486b10ea6378c99e90e5249636b4028837706ea02244bb8447a4ea3e021bac0611b5a01442c090e506920dd41bbc73314a20c44a4491270b690dd603087331b5a3304b0883490d621d4c872924b14fa27144de434980c243949258dad0e660c3c66083492ba629fc2779611233a26f21a4c05124ea0d24aaf837506ee1d44028849b00c236b4872830f19821cccb08924b156226244bb89c92cfe39ec34889a486ef0d24aaf80611b5a43941878cc124960ddc99e877686ef47044dc812286eb01848728dad061e492cbb089c51f010d260308dad21ca0c3c028834921b2131cb97851109164c821a4d0e50b6a07443578497091e12fc24e974085bb1bc44b8429f8bda253a0fac4c728ea1a4477482bd0932514c0e841f3a1c23b9c19a8eda823b14ac263411196362b9456e837516410226399948b2abe0b746604061915601448bf85b501120182072cf81017f0e84bef40a3afd63372044c5270a5615ec2bc84970d5e1ccc26387831f76266c9459499253a2a0c8a283a3293e137c3908323009e44e405189c705d20222051c0690c521e548814089932e18cc05184611a0d) (ReplayFast.packedGroup 6 0x1c7413f85790a4e15d40b695950e661b9c1e480e1209a1d1415c8c8f229e490412e85fb09fe01cc182842106ca4e841c08f8104061fe40f442038806080c2758e3b0d762d0c4838b72840738ec35d8b39120e2daa0f9c05f04ce2d420f4cfcf1fda3f5c7fb8335044103861a88259289902ce3a88051000a149c295857502021ccc2e9862724f61f6c34593250792584c101818d0b62167423581e8815b018438e85790e6647043a986550cc63d044a792412a390186293852b0e6653ac390959f00c21d4c0568d79058102b6481852702da1b9c78a834b07510186481865f002a1b9c1ab944c800b014400280b3091e018439982310b02431479290c32ba6424c2d297b9276a4704354932924f602b40708311053e0d8c15a8df30d8607cc19c42b596f61d845be429f8d12511c4cd84bd28a22c54b3488570dcd038684991c10b02169499486a91e4a4ed424797b9218a038415a8187053e516a056c0b3000a08c484986a923823c949da85810b561694861805100c2020439980ad05de0a7434e84a5126e1bb4015841b22990bbe059823100a201840029093238216042d29329091e431479297b9276a430c05682b50d161aa4399945b0fce5b1a15ac68b0d52020439994470542080c15a9451162a00b45e984d70836107448d423180a2001405980610e66260c118834923821aa4177836f0102061488185a505d90dbe348892285df1ccca284231800a260c028806101021f3417685a521fd034e1928360816702cc0288061010253840e840b381a602cc2d585a500a2018400286911b56061c11881d1053f1ed473042318b4a061c41a85cb24fa0744b5d882718b63bea069c05101a60182070c6911fb6061a059c005104a001402882ed0f9a018602880e10166001403082310b4a16ac0c387b5253d08c6399858105da34fc94383c92315018603080b2845f08c46f1822e81c302cc00280510e660ddc2d285ab22f6519c26395c10872122c01f80e12c2e17a41cb40e186ee01442d2917b0166131c0c3800513a2565439982ef2d2249d41c290fb01c20a7c41342ef86ee16ac02885a522f65704b9c80b328ce061c9e894752c7200144e8927d24f63c9411882ef083a39840e842ef85de3984413836f1ba10e5eb0990fe870b0f2469f4377800a209405942d3891e585a059c0b300a2499c169436f85ae066c4e7434d948a030a169c0050b02014405981872d9e166c78c927b1a3e14ca14fd017249902ce05985cb000a014414f83c31d521d14413429f816601442d296390b9616ac00295950aae470414f82d324f618bc1a680e118b6346a1a6c62f13822b34198d14720250b4e41390fb249a405c0708db9091e46941c2429fa3824a1c944929f00d2378c35882772a0d030e84c890b1d4102ce0028051016600148e094711e324f6c78781d081670f0c1cb400580a200142d2818700a202cc04080050aea169439980c322c259ba0e9c6bd0d864172061c0c30e3a074a061c051000a169405980c3010215d48b090fe818700142d280b300a2030c399932b010259540c2956728a1074e02880b301a71f3407681d08187020439983c328ae06143a9810f0cbe1b9a059c00500a216940c380050afa15d42d280510e6658e48bd92370166131c8b0849d06de5a42059c0b30e3a1ed400280510b4a172c16996392c86258cb6d85ab22f657047548745253e15fc2ba95950aae2704b6681d104b6030c1e492430612443c44881f1219d030e75480d30b7e1d4c14f86550cc633d486d83cd02aa385c0e987c11d5a377c06142d380a215d42d2873307860f143a9865f27c102ce00285a500a202cc0c340e1959e1af46dc40b3800a01442d580b30d621aa43a886630b96565476f80e11d520f344de89e3140e282c4f98a130626073a14fcd0b1b71038602883c5000a02cc32f85750b4a1ccc9f040b3800a1d4c2ba85cb0b4a0144399872101663aa40c3932b01c2547c67889e881c3514425840b3800a1d4c02885a5265100f601f91eb01c211c46ce400580a2001401e90e52bde001402880b30e66123c01e858329ea51448728dad053e1d44040895d2d6e061214fc0810e3a1cccbb08753129e166c2ce86550cc61ac43ed916706460aec2f68f1a807b1ccc0288005130651444ae80510e66260ca288005007a0204214403d807a014400280b3091e1cccbb087530b3616c432f86e728a225740409655065a440c02b8fd2807b02cc028873313065144002803d053e42fc1e4895c853f0144399898328a25004002403d8af61c7424787332ec21d4c2cd865f0d6200f4373853328a20c8cb0a8259053d07a63348ec883bf2c9c5898b170a462c72091c59b2cc1001605980510e66123c169858329ea514438e95951daa43946d684e90b361b9c09183c9000a12740c1400585a602cc2478ed506ee01440598733091e0b4c2c194f509d2166c37395950e3a36b48728ed502460f242d8928728a2184c0ef94ad03d218c428891bf0cba0d34002833087b329141c2c6c31d7500164df89f520d613bc39790791d4238ac7ba90371b4a06c4002433186623b84201838507b212ec4c88d9b05e6243459e434d869a0852288cf81137e1fe4277c5c709cd07a6a7983c90ea24a1c52482ad13e226fc4fa903f1f0206c45a241df80a202cc399848f05a6160ca7a84e90b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398c0d88f1c89d306b40d58e5081c3063c07044bd897a2a52088c17d0221139e122824b047e454480a44bd8ebe2a82028c10b0a96014225dc10728010b4ebe68c5480a3014478c82d30e624132169c0511e3212f40ec805124f612ec28183810a6616bc24280df05a6327436f44bd80a2209225dd62503a104fe62a813f1575027e239809e81f3102407c44b18e5a5caa09cc37d027105760ae8ac082cb021c0b2448b84761efa243c7090c050f660a68e2c86db091c81042c38e3a0b0a1a4c2571269080e3168202812b1f2404a4045808a2422112c41904490c8e3538926813f037404f407d81c601f2158c1811a3907d67428e490372396a0f6cf6d01e63dc207dd74b11ba39240d98e6a81bf0cf40c3405180a21c740e840518ad6037c39985b300a21b8c3709161053e34f2028c56b00a2037c399961081bf15ac0288f650e625ff4b0840ad8322334a028c0510a8a037c39a85af01f63d94bfe80ac81f7167c32d91bf1ec9037e2a280511a9a037c04094572c7226543ed82b106be26fc37394d701ed037e02885490a96037c6a680fb0b66121a07dcf6501bf353493a91bf2b7e24444d940ad8dce5144191405180a211a402885ad0a161cd405685710ad615bc29b848b0b5e5ff48df872104a649ec1a4890f28a20cf432a865b0a92152c21b80fb03b2037a07dd287010e01a401681ed28fd037e8df868f0cba1954487870f01e201cc6fd823704b20ba4212838d01f6037c6e583d9123a0db40fa8cb2893f3b8c5d4448b80a2142c2cf865b237d0146245854500a207640c389bf067a54344f0448b891646fcbfe87310a8a1524488849f28a20cf4bb7449fa37e122c2a48911111632742d98220891746fc32a97fd0e6202b42a585b9227a005c3a983bf030e26ca0facdbf0c1102b693a84c70cb215ac8b0856f03ea343c20086e5015a0d7a234c5af1ec9024608e818701220c92221c7890e02102c5e2442f8b660e02214c5b31ec90e5e02380411d3d0e161fa9498870315acbe19175127d0dde50b875b14350dd653e822086cf3c141b38fb886df33bc3af8cfc86cf065471443638ad63c621a8d7c318aa5f3c65143498e6246fc32b86e681f703ec104433d8e6e4e0a19cc36906ce3d0a129d27b09160dd4b9b40c98c7218bc0348253290a0322182d0071e090ac6158911100d2083a181d63b084d064e182830300e5058619c81611dae064c7634161867206740b043399dfa3fec0c78fac85df056c0a78f56856b363c0c98d2e853f2b4c273418d8d5606320aac1551ded08e66d09552846324146fb42098412403a110ca1b0ebe283a104cf07033638aa101c20928f107ce018922883d728142758a0e83d338fc6dd81951cd1076e01181eb21d1063624b94670f5a131a0c5c17702f22faa0a8d1ef285504b608094008243036c850411d9aea0fea056d751085e02b2088c4fb11a503860cd833c815b514c3904039892600e2030d0711379017e2718a0680a3076453e89e0800b0144002816d0202017c030943f025251142938783262a2572030c05f000a05b4234805f00a20014080816d00c204b405681db098d02b62d2857d098e12748b088a3262a0632030c005023a017e02880050202017c03080810f9a0bb42d2818480c30144002816d287e017c0288005020205b403085b10b563c0c9ff85b10d5e04043998911230a0612030c05f00c2169405680b38cae1e6a056c00500be01842d2946502da162496c90870a561ccc8268f3f0e8a02b2030c05f00a201842ea86570ba6197ca7c91bf05a61d4c2da85cb26523cd441340ad8bee2ba452b406180a2001429380e1262a061a02fc051000a04040b6873300be50fc04081292a9253dcb2a8579138e41345418f3f093e516c801818a80bf0014028816d287e014400281010e66149c02f843f0dce018435785b10ea60f24bb7406180a2001402f808702024a7c3da818280bf01843998051000a02cc02f869302421d4408080ad0baa248a059d1bf0f7a1d12056c00500a20484056805f0af218cc12c87510e3a0184080816d0e661a4c0598769124502ce028812100c2445a02fc0510242100c056871d0c2601842bc80050a4e14ac2ba810102da56540ba87330ba6189c316927b0fb6413418983c9016619742f580e12c42060c0c38e212b6216c4088914f1f02017c3fc900e80bf01440ba80050aea02b430981210806189c93d87330ba6413403085270fb60c4c1e480e1030e16c4aca852b0e3a02cc32e85eb2c4218b4710857902da04040c195b10222453c06796cf2ef6017c52281df09de05420efc3df07c62c120a8d0051c0e104cb988fd51f9a39b47fa8fe91e4e3fcc11c84cb02a2110a088c0cf1dc203c40e381df03d21b0c4c3811083d326440f48e872036383c82b828d11f107a602f8b5103e6469c40988150fc61edc9a881bf175604d463c41df954e1eea088c1110eca077a090c0ad00c215e400285270a5615d439991c10ea6195432f86b1237e1b9c82680b324825fb4925867e816718b42fc835125d502b603080050a4e14ac2ba80510e661c84acf81210e8a02cc070834b03b258b47c089e11e661af488e80ac81c30014a6c805081670d5ca6740ad89da37e2030c00502da0144030871d015a1d4405980e10cae199cbf78a51075e35c415e40e180a2001403080ad0166) (ReplayFast.packedGroup 6 0x2d941f18b7c9377063c71f4935926a31da4dcc75b181926de581875b1601246e48d8c189367140427d8c20934b2db461583951735266e56f811b15e9265e0579539016126267f38f9f0322384a4bccfef2dbe3bda4b8cef71fde066c70c496d94fa0f0c92648958136124c44a49538eae2d224a7cb71173e0e54624493fad424a5a49ac3e916fd24b66238761189124a622d8e3c90a7098c24a872d12521b3c36990c110a524a624a872d247e4a6443886cd22d52276341916a8c7b2304379881b0c7a2272477d71d242122f622d88bf11de22f23eac30d19491ae63ad8bcc8527099414987d510d6438c87946798cf209940bd88db0926026c35c492789262cd41ef88dc85030a045a442f385e62cfa140c28116952496a88934e92470f7c492491b8eb6306a46ec6c711b9194e13a865292230d4439142cd859a4e1a46ec6d30d9a1b5446e8594921b2f143aa8bc092174e9448b93ac92131d5c61c4907a06a31ba113c6ad044e1842482c20b25d1240e3ab8c4691ff173c37a8d5a91f31bc433d938891df22348de971f22d9220e386888291db141c99748cb91962324ba4896c871f59ec1c748e98c3a43d246ec72f2e79236e28092f691ab04743a24305860a4032459c101249922aebb48c54914705b478148918e6e463a445ca4d1a8d2206aa88d3a90af091c5a9473f87c619d4378873e906b33f462948259bca2f946f8818f1b9120466b98721074a23a23fccdfd095240aa3dfc6e50f7d1f2618c9372800f035400347c1853e314a3c2c45b1f810db63c2905484930db412490270482414a330cc5518f6549224dc7350cb6198424d969e886f3c6421b44e780ee365a270c29f1832138460542498492139a3dfcced07a91ef667f859e8f774ecc2974123821e048a3dbcc5b18ba5eb463647ad8dc61b844f3479b84ae08320d7c1af22e514462888e971ec606dc7da45118a2239a40dc8e5481232a8c04847958e9a09b4a804785a0fe40a47218e1a8ed31da47ff87691f1206ec73b400d85161e1400647918f2203540688de08f23396c06d8db0836b06d40dd8f8a84f309e48ab4533af8614ca3c4c40f175d1dde16a8424835f1ddc0d781ab1ec11dde7d881b31e3d06b60d681ab1c951da63b48fb3035a3a523b4c1af036a399a380ca6b153e0f74540467f8cfe1c041f583e315dd1c0659283df17e11bf623091792e7d19fe52195ff13b512fe25f818c871b1a5c417428d851a40bc5ae9058809b01341c64409881219fa102c5eb040a5dd2376cbfd16d20f8c5c646df96ce27bc52983dd14011aae282852e8d2701ac37e467f97464d4c56b44099746102420a8a84851b19fc708828d203919fe14582871c05194e11382e88c5b313c8928c248c53506ca0e8ade8c131d7c5bc460785123f32301c31f073e5d1c9d045f78e8a3d922facc57141e0fac57d45db87d22dca1d3d3a516e50d461d38350817302e450c8b0507ca2df20efc5db03be2b9c1f58bc28bb727ec4eb83e1143109be137802c8b170404bb84589a7da4ac22c3cd49032233522c0cbbf02f6311a2b7d24d0ae20b342b7457b98da2e8c1ca8b788ae344c473c456f9c123b940cd8fd88ad33bfc7da81951c4914ce4968c6c8a4f0c9c1c481730756551caa2899911b514460dd81bd1e41118623081b303623a5a230cf63036a395221bc90118dd10be01f85d3085330a462e844118150e0665a844119150dd66d385c71a8d0a6e0288c53053601440ec937b1a8d0ab627d91f885370a6c2d783750ad60144adb83d705590dd61ba856b00a230a21bac29b0b5e0a6c3998051227a0c4c5df8c4707ae2a6c088840308161d4c3588b488447088c5454351874a01ca14dc05106a20dd414d92750f020e04bb983bf0b5a2e8c6298a9b1816306420a934087030d4414d8781062649d41ba856b00a20f5c6148bbf142a314c54d8c0b081e4dec0bb88112a762c0408d83f516f10a6e1ba856b06a201441eb829b07e20ab66148c47142a314c54d82ad16f10a6e2b5805118522efc6238a1518a62a6c207829a86eb0144638435180a250344bc42ad823637d2153c2cb1b290a6e27d879e8167008c9b74091955213845594051812202cc04885d300a217542b79241007e10e4bf08253154a36bc6d38cd32fba12a46044253807e10e43c1409184a610bc0484253812216cc1a880910b5a0144a6982a70e6215c463f8461154a151406f837481230a9c39880510a8a152c1c085af012215a4826853301be534c93a8aa514fa291493d8451137a00948d6859881230e042d7854b054e1cc4028961129a61184552809126461444214827f055a0a6c1f982c50d6219bc0c3925d14fa29142cc8790812301442308aa5054e0e04a6987312c2216bc2a4854b0a8a15bc2b884dd227a037c8df825314fa195432d865d148a1d4c21b8599077e235404844698ece285a1c0c381054e1cc4b08805129a649d4234452384ce194a234caa504420a7c1044461a4ea0a9a214d3ed28c2162a1b1d55518b10d365378d7b14d10a9e214836308d20144a69854b0b7211843999611054e1d4c358946723120d32153c87326520a9a288c631264646c42c5434d8e665844288917d069914465538209139113be2058d8a85ab0b5416f866e83eb3d240fa44ed8ece2a72275c75f175113a62748e731e5a06dc7c244e989d2)) (q (ReplayFast.packedGroup 6 0x28e43f865f0cce17542ec85bb28661d4c117942305d202fc2368a6726f6028a055c0ab08521c74085842f015a494c14d8a5f1a4102b621480ab085e00fc21c86650cae1304085964d015a10fc3f485bb085200143f4871d0216199c52883af1dc250c45d1846d0b06073430c45838122369a236c5d519522d6c64d8acb08da32da217c42902da123c38e810b0dc6174c2ea842f023e160c14d835b0f5b0964beb411f885e10a4085803f087219940928783023e53dc55a442f8852042c01f84390cca54c45c590190f0656fc3f440ab958210a438e842f24a64584055442f930610ba055c429021656fc3f497ef0f9a02ac21680210122561c05f442f8852042c2e985d51b5a5f5a214c723085e1c8c214885d0db61eb4b5a485d8e4610a436d87ad10ba21164228d4688531c8c214842f885e01acbff871e885f042c88044299582222c01f84390102199478d97ef0e3d0e86361830083533304214410b94ea0e8401f8439021610bc2ba8b8b218e1e0c0d4410b807e10e437085d3240a10bca7c857f0afa1e0caa495bf138e1fa46d38d9f19ce042c2658c96885f28e42e641a9ad6606a20cbc8812aa2345c0cb8cea874310bc53a8a39007e10e42ea85cd29f215b42ba857f0afa1e0caa495bf138e1fa44458d2d0216367caac83a1157e2acc22d8ad0885f29d44ae801d0dc200fc21c8a6f240a020451c86650b9a15fc2be89c70f063c6c0348cc1085d29d651c80ad14721b6c5608a5f0aea1eb252fd0c72d6a1c8a51cc5cb0e3e1c8c451c16f2fde0752149c3df052515864fb8742820f041c4ae455d803a016409542b5856a3522276c1870f86450a09fc13f0ba6175431787b71b5d02b66a380ad1a5904fe0ec813e87eb52742a89140827f0fd409f873123c10e162cd93de85db05e40bb8bb6827f0e3c21b813f070a29d41768a7d209a2c52176c43714ea1d041c78437027e0e141f88a7514fa0d54b52904d154504fe21b9275071e10dc1f8853314ea0fd417685af0b6604fc0578aa50162008403384ed0aba1544a4f81408abb238c7f88598827f29d41c7843707e20fd453e8355209a04fcb5244ed95022a5452e8a8b13862a4a176c38f086e0fc453a83f514be0d5437484ed03522a94058874105da2a9c2ae44eda37e5a9432d813f1086228c2cf8eea827f1ba448a813f147213b42b0413fa37e196c3a08b0b027d297e21b8a7507ea49ec53e8aa5016201ac17686930f76297a53cc551262929d61c78a79069e14cc21b83f124ea061c2cd85b124f6445458b4091812229d258bc62f09c21edc8574b13960e31345e289c3182129e6589853323820e3c21b83f1237e49ec93a818713ee18bc2cd85b1249a0cc4a4f820914b61af453c4b15a0220b4a589c3f52652445c93a859b2e4214cc2d884e104112c2e2cf884320212ac6208840b172529fe53f8b37174529e65d1840714f12a0e349919c88f711fc23d466b800651222c5c6630cd619742c54a7f97465b2c54249cd861a14ba3e0ce2f139a3f0a1fac38f07ea10da1c7ca83086e0e3c53f8b0b27b62ac43a38996871f10dc5418a7f07e6290c299843714fe0fcc58593cf0f6a0c241d581d912f21f042bd838f2cfd2c2e541843713ee29fc3a183f324ea5952577c1cd037d2b4e2768a9a95072a0c53f84370a664f6c3da93cf06120eac0ec96a515a62622574ceed05723bd43f3821095cb29ac54e839514e52b7e0ec8a7c95bb35b46638d3b034233aa569c8350af60e3e3b3903c87130e3c1c44a83950629fc21b83c30a662b3e99b91be959b023c2ce8184958354346a34abb9e0e06847154ab782f62a4a558c1d902c12abe6ff8f010949157654a81d909da1572553c9770abb31b461c8c530b0215747064aa3a02228e253fca7f07ee2a0e3a2843694ff04749e2843694ef49d453b4a7b9e2e06c472e4a7981222b2a53bd27b25a529d65538aca94df04044ae4a6980a200122b0cacb150a2b0c53089c3155107d60fa86c30ac128e60c38c5514721c647e14a5fa02246745854a5783b608b20e9c1d3211e1afc82b4a4f87ee231a4eec72305361d12455c9dd16d514ce29988aa949b1c642b14a4984e24c22522cc7316fa0e545d34907afa65e2c48344379e3210dc629418f831e3462051c0a31a6d087e11d82c90916087c3e787ec8a9f40cc82f82891c49119e2a78466948749d44cb4a3f8aaa121429648d1a342420225cc4b92d710ce646883391ead0a9e12382a682ab28fc0ad8154947f3fbc0ab8ed6800f001c7d347c198aa1f045b94a37806200bc6e246078a06155224dc66509350ade3038b7285470a8c15b866e93b7388c4ed8fac946741b477b81971f4d28b68568f070a32427a514cf0d2162146485240079e4239a47cf80071f2527de347868d2ca927d623f8473215527c69eb8f5c83371c6cb94418f831e373c0c88ec4831f066c0c78de893df11fc4f7447b88ea11ec84d49ef88f642124f3c0430082392a303c3db1771079e6f786071fbd076e0f381da93cb54540988b8b2a165bfa3e0c3951741138627087c093bb30341ca8b968eff11fc3bf448988fe158a233c48908cd011606a804493b7065477e496b80d225aa4e8c169253927360ca8f0a9393429c29d8f74938b49d460849c387be099404d868521bd18a6a0d862916c92706be38c468a471a6c29149bf9d9e) (ReplayFast.packedGroup 6 0x1d6c554403f905e00fc58f958f1709267609a8ba68737091c8f2839a93331c8c1a38780932705e40bd8a86806b00d453c43f5806a0fd22c5c0350b1519ae01a866a854700d4151498d806a333a4c1c03513a11f5601a87d4922f00d448b4891806a2242408c0351021242e01a890a92fb00d4a484777806a1dda4acc0351795255e01a949c85ab00d416a4941806a413206fc03501bd0cf601a833c925300d4ae14927806a3daa09cc0350271022e01a808a8dd300d43744145806a051226ac03509a9232e01a96aa914700d44be44d9806a1362445c03512810a6601a8298910300d48894843806a210a1d1c035074521fe01a974e90e700d4b08485d806a56ea3c0c0350f01214e01a918c908b00d4b7f4837806a46523f4c03529111eb601a9646800700d40014787806a4c523c1c03525391d2e01a95aa8deb00d4a2846e7806a56ba371c0352b791b8601a94488db700d49cb46ad806a523233fc035291519e601a948e8cdf00d4a4f4667806a479a332c035217d197e01a91448caf00d48904653806a44f2323c0350cdd191601a86e68c5b2de41f4845e8c3305e4a7745fd88222ea22eccde327a24f3c20d83270d5258e47c1967b2ad61c9a2ebc8cb21d917562038fa28ba700d4652459989221d2c271882b106e13422c1d0fb153514a60bd892684b3096456b44dd9542131654d8757153d0de68768ba6839f00d42d3925322be0de44ab8554813f1a8422d81cf026a086c36b809e89835be477944b99c9a30f2238c0350e663b42236c2ed156e2a02222c6a3082e214a129c253151d10fe4188d64885f1c24494442d82f22a220c4c40f031110a601a816b25921b9a1efd0f70a1d0e06171838a86eb1ed44f1436186125acc2c441af8b3221cc0d742f39856046c5bd42e987c62efa173c2f315ed0b0601a844484b32ab42718ab884a72a742ad8a90846f26f420a89f2845f105459742258d862a6a10cc0a3143506a66178c2d032f1d5c6144173806a0de20adcc11181e1d5c605413787be19e205fc14f017d047e965860a8217021425c40f18d5a194a064c5290191038e0718e1c80270c8400940bf836604da056c6470c8902ae3788d90813f1c248d7407f88ea264a03cc513044900fe2078e7c807b1bd44ac400d81b6003201ac03d1b5e00d42e985d50f6d00f669a8035807a00d40cb81d8807b1c7c39188a3006b00f4528803f023e1c7432b80ab1af200d43a1807f13c202b201fc11f0e3a195c01f84390f0602ac6bc80350e8605cc01e807f0baa175c2df856d0aea15f4bbd84dd00f206a44e34079858201e404f40ab806a195c3a1803d00fe00fc21c86650dc6174c2ec80bf06c2507c4c184c50852278401a86570e86047c03f856d015502fe01f84390f0600f4a178035023e1c7403f80f12d2e01e405f40f1807a00d4a1782c1023e195c01e80ed006a1d0c12d81732562459c6f18f650cae00f412d8983006a1d0c4d88973085d00f6129803c815b174c523822f148101e601f85d31b5e35745768cd2807b056c3338657006a01e408587211af20aec08f816d0e861b8c2ea85d72a8600f42b585792ef602b41e983750cfe3632056d5430cce195c6bc82bb087e33cc078899906ea02b20adc11f021615d403f95430851042e173807f023e1c742e985d50bae042cbeb97d904b2056c2b5977b046e359c1c0415b807e174c1ba862c807b0dd401e407980fe01e4aa18983085101e632b80350e86047c01f84390dc21b8c2e9871d06ba0ba46788b7516f2481429880051ec900d601f84390f0600d40ad8aa500f21c844e5959f2a52351c1ba821880f317542eb811f05365dec11b803502b62a940b680792fc201fc38e848f04ba39041c0cd471aba360c1ba8b0e8433357c10c4237807e11c423c8d9c82b7047c4c1916102b6047a0d4c42f000a25ca0adc657237e0a6c03f80ab930610a400280aa806b00d421695431b5e00fc21c85d30e420dd40d497dd196900f61c08ca0806b042c2ea85d7023e0a6cbbd807f0ba61c74beb97d9046e359c1ba803f006a351c6c1815b007910be01f85d3133a263422089ac885b047c0cbc57500fe00fc21c8783032d10a601f85d3075f28bc523844114490a6e2b6829a870300fc2e9838085cf047c2ba82e685d3174c2ea87ac85cf01fc0cb425784422852117c03f08721e1ca8b85df2a3102b601f84390ba617546458cb7196a355c2fe85df0952335a03cc0ad00f2359a10cc03f1a8e369c6968cd31a2212a48a441a9807e10e437086db0ba6095c1a98dda823f17346a2811e832f00fc2e9952e823f01fc507410b99be35040718d36813f00fc21c97f91b123334670809f1b0d02fe160803f0872199432b84c10ba65fe46a98a2313d607e44ec40ad808e010467140ab8432028e50a8757143101fe03f810b03b101fe214810b00fe028c2b5829b218e2112051c42901561c8403f8657007e10e4085866501461304a8483551a4210fc3f484e12235028e03f842902da042c01f84390cca047c09590e500423c6a03fc0ab0852042c01f84390cca174c03f915f05362b740cb80811e361e0c03480ed035101fe56080ab0e4210a4085803f0872199403f80811e36260c872407f8cbe065c216887f2a8201fc3f485b50b76028c3a98dad284645fc05f809080ff197c33386db2abe01fc65d942305cd))) (q (q (ReplayFast.packedGroup 6 0x4cf44bf852e91a7234c5dc491182f2546a487c3db254123f601f8b8a91cf2a742078bc091cb1bd44ae48cfa726164c2498c008887110c8fe8aa091634eb43749358803745fc0c0913b0035043628192530852244a00dc01b021920de00d88ce89e3006c278479580361e52137c01b04dd143600d850c8fab006c48847bf803627323dec01b0fa91cae00d87be8cd3006c3de435180360d420c9c01b032508e600d823881a7006c06945d78036267a2aec01b124d13fe00d88e48727006caed437d80361caa009c01b0025049e00d81268563006c1584079803601e2192c01b06490c3600d95908617006c67f41d7803633b20c7c01b19a1038600d8cc880e7006c4d8405b803626ba02cc01b1355015e00d88b0809f006c4d3404b8036268a024c01b061900b600d802c803f006c039401d949251d200dc8fd009e016402b801f03ae007400d80490096063c881805b068248dc2cd84ff0f0e04a202dc8e700ae006c0c79103009e016400f81d7003a016c91b859b07861e1c0948ea880b7013c070839300b6015c0c7830b00b2007c0eb8049009625dc4b4418f809e007c9ed866881c3007c487405d80a216da027c05911ce015c00f81d7003a006c0c1804f14fa552400f92750cd1013e00e801b0306012402c801f009e04ac02e80510e823bac8df405d8cd2007e0c785d700ae007400d801f00ba25c40708acd24f6173401f855d08a63c6c4b040e192e2063c4a185d711ce016402b801d00360124025837d106e4ff49ed8129220603824b8c18f0bae007400d81830b9a20de473803f0aba29f493a954889ff239c00e801b14fa25840c1418f89fe20da070ce33031e038429d8dd4928701242eb804b128624524b0c8e70092012c4a6ca7d1d520f0c37e4943a46e16844a6435d87460d7248dc5750b9913fe2d285ab0b5213fc02b805903aa006c00e818506fa25844a6845b128520de4b989688cdb4604a684393883a0e4a334c66912d10e4e3368393106d13a6344972e86fb013c024804b09d105161be8144880b42b435592ed2c9a4b844e4410d821a10140c147638ec62f0a469c7631781233e1928644914b26fc44e8a188d4b1a94bca489d937e1cec1ee89fa91031a6424884e309a120763718722844f089c11484208e7726fc4f4446b88d651a438f40e384ce038a2a4c17d0a020c6420385490e76234a3c4d681089d1c1e3c48c10839f49d401f92d50a061cc40e74051a37e1a1c3468051103a1cc4383817324a614ca028c81d0e8a15ac028813f18da4edc52a481d8e8a0b34567927524f60e0c2b58a69027e28521c1d3330e0e0e0c9ad48179536101c5df47078a0628fa37cc29b1331092637c84fb0e0e0c5412447f982f231023cfc77b141d1e5603c85d28ef704fc3a246c98ad60012301c5af000915e6364860280731a0401c44f18af214d438f84f10e451c5e23f815f0ef51b5e991829b21c91b3e15c8eed1dea1e520d3c17b0f3e069c36786d7230658ac3288649102d1c460bd951a8d7324541e1968a8d5b1fe4816463f82de1c8a300c56d0b99159e38585668baf016402b81d48aef34cc4d445739ad610542038bc48acf1a8410d86008a931c34388452782fa12549d344338ada0012216d245125103ce23984a9103a03ca1e8c72911390c0e3568148859b140c44042598a8a0012071c70901c5092605685d68427189c97985490e3d050e18183d0821305240848a3881c7116c2e8872f0a02125445295a7296e20e4166863e81932f043ad8bc4807f28f43a2803f07e249ec2ba80c9237e1a3c3a2927513ee265c05894091506551c3498c6d12f21c5c72b40c9947a1d1439885cb0192250453e40c9947a1d1401f83f1237e1a3c32e927524f615cc2bb85750ace4f641e1912f0412050c28285a30b4a06049e4843300560c14109804708e6370412c929f235a031c06482c51d76551c1248bc901c5096637e857104b2132c48d41438aee1d1401f83f1225e0f0c2b393d9147a49d493d857522f64f24284852727fe0eac37e8ae512e100fe3a2927524f61cc401f85052be625049e4403f8ace46fc347874524ea49ec39885770aea061c01f867f154a02bc058940900421a4c0a181d1122a2a6a01fca3d0ace46fc3479275007e10b435c8c0b000a304235cc18701361ae4623800518991ae66f5817b02f22a02216cb01000a2c1a01fd1bf0d1e15d44db8749147a159c93a8575119e31b434b803f085a1ae2467ca3d0ace1d6c54d8bbf1872311c2c088ce8d7326b4605874915121ae201fcac517d200fc65346b98d722f3a216c187013637acaab875b08592a0e5528997016250245414a898d2e1d6c4178c8694a3084c01180ae919f435c20788ce947b159c528857513b1254e5a68953147929e636e852e947b2d843ab8b4e84df09cc137400b81ae132c005480d80d24b021dbca3d140610b45f642058e6e0e7c1938d73101a484449483b7040929d64848cac94bf13e49a28b0d10aa19249574a51800a2852523c73904312036193839f101a24a41c54a41a7be037a51cd35b298a0d72511c5d115fd183e313868b0c1d0b4605a87e3107a4d0c36182d093d7105c59c450d8a1a1e1a4ecca1b13a328543ad8a168d0b19dc3428b0093971d745dd46b787e251ec35b49c7969257f45d146b7a1de50b49fe42938a521adc14949ad9556) (ReplayFast.packedGroup 6 0x129c03881cf0aea011c2e681690b7a14143a09681049629da038ca11094e2824220807108ae427a038c06b00e25a04039401f888219dc00f90608497595c89741fb802e07ec21985cc83f7283c0fbc0170e8a29a480841e58a2600b208cc40b092a05f431186d30d8e1b3436a92f8822b51ec108407b985e304422084fb00f607942c6811514063ef41db96f1109504566088441092613ec15981e50dee09c408c887110de460c903884d11824b6c0fb852106765edc08a8a5882334564608411587e61a3c938407b850a079408a85df0232212c03d8c83144e07de27d8fbc80f70464425882b050a04542ef81e503ee17740198317056609fc37b8493185e13ec9f38fbd126607ec28e84ad01ba0cec24188f50ef2476caad809d00f658a208ccc2f03ca04640e5c86b22b10466871886b1906289c98f8651039504561c18651022a21ac08c8c83144e072e27d972482335df46174115870609a4135864303ca0c5c14286f710fa1eac3f883f90bce361496d843d087628c44d0817b07b62af41a1833f02320454125876b03961db21c1c1e5070613ec6008a3102f64c7c40a918323d10e0e1c181e510fa0fe496d8a3125ee1ecc98f43f98fe20c5c6418a2707b6502a1c1c1e521c64c7c51381e521c64c7cbbe8a308567286c0f28c11185e43c45834285982230bc22084fb03ca471444288511f7a286a122c21d0fa623ca0f2cb8103ca0e0a0fdc4fb088224cc0ac851c83cb16fc33e8b830882124c497893122b20acc961977d10e221bc12284831062213425693e7126603740ac877900aa1f1443b81e50d6a47fc25897990c4907960f2828503f50e0e5c38b8327822e021b9d27527fa1cc44c19681007e49ec3dd431d8ba649ec70092750a290c6e4dc8c1085db49d460542dfacfe2624a94949911c50a3e01f85cc851b106c39585d283471424197864482a71b243914151a4ea300201dc03b1851042eb60967480774f6c01d40bd85be109a01dc03b24f6309a01ec5a90866176439181f10e3d00ee3398c2324ea300424986b700762bd45048b6d01362a3c00c8871240e20c487a86c1096500ee6008af514122db404d83e503f22a3c147973b0031007e220849322b20acc43886c12e5900660bc91e8802300ec5d984a70032004400f8de30b561694bbf85752722189c31581f10faa0bb40a8865d007a008c05e8d631dc100f625380190022007c08586b11bc616a401e977f272215d42d285ab0c4e18ac0f887d505da05442f481df030e528c414852d0bd61974067846b0e1e068c01d8733060616fc3a98049015e07bc14682e3123a26447ae86ad08f6054c72f41518d621ccc04581510c8e09d43df804908510bb607785cc82a35ae425284350a59022e35887330046358c045410b9bc61ac42d585a90b4a1ccc136869d0d1617c40a8977f0aea4e440f8932704161f5408594fe83e353ec0b785cc82a31a74b4c81f08077006435880110b4a378c2d4803d003e2edc2d58733094e145c8ac886f237a00ec0a8894b2e66077a0a8cbe3150e2f645ca8bf91cde10cc9808bbc8077006435880110b4a378c2d4803d003e2edc28b85ab0e66129c0f8874d07f200ec0a88bbd08d6252c8448be308b62f620f8d261155e1f6a00fc019002207c42e587230aca07c400c80110b961c8c0b7871f04be378c2d284a70aee0c340c3801f197e011c86a82ec803f07c400c80110b961c8c0b7871f04be007c0738577256603c42d28187061a378ca7d8733094e0c6c15c8ef52bda1b9c1ab851500920bb64c882ed0d8628b48cd89fc863707c400c80110d62172c391816f0e3e097c00f80e70aee4acc07880cf0b4a061c1868de30e6616a4181803d0b7e1d4c38784a703be083c7ae89e7051a054c18d851721aa19e4848431b8d62129c18d8e3513221ab420989ef1cbd0c6e3588733094e0b8489c8f1108f6264435684131cbd0a3614689d51f5507c600c80110b52169448d81f1000a0bb65fa8be70eba2f720f8c5cd0021011e29785150a6900f62d585a5002e246c5db91bf0d1e49ec4e58bdb17a22f7457585011d6a27f2008cbb90426129c00c801124f61ac43a98de30e662ed45dd85af0b662edc9e08bb303e200f2008c01124f6084a008cbb91502378c17684c90b622e3c6f186b100321d4c5dd8bb70cfa173c09a870d08061cb4249850124d621c44378875106246f429f88a70f724d142a1831d063617042e280472e0e12cc25681c3087601dc00890b285db2a046f182ed17764a3c96f884b1722211c2c242ed8a6e16d42538bb30a0a19940ec8a5b042653cc3a288d52e420d3c10489f884271aec5df41f1842615ac1c186da807b140c929915f0ad61b6c0b9855508ce454c1a5853080330dcc5e18bc10032378c93d853715022e3c4fd8135007a249c5df87670f3e16940c382ed1e4100f64fd8bbb1502129c5d984f90ab634ac5648bb7007a184c2d295f303e207646aa84551a010dce39c83730b4a234a1b9cbb70032378c1b98a81026a2e3a1b9c01924d621bc8de8bc10ec6140437f85371172150c38a871908b221bc8f18871111a378c3588753171e427420183728ec72f043b189430b56234a4a1c5ab17e100666f1895d12862ed42d78bc30b660144169927b00322ecc3b397aa80332fa45eb8bdf00322fda4aec8d3128716a45da4927ac9a)) (q (ReplayFast.packedGroup 6 0x3e440f480d101ba22d43d395811f8a097c8cd933108fe1c3c2e080648057155c089809303d20374015853b2b8a0d9c26492e1246a14d4263919b0a3212a4600402b829a0654089809314fa001c0b781a113b60d9444f8f9103d2034402087930f1e00ac3e0919b08fe59d4a3b82412d5900ae089809314fa06844ed81950062466c88f80ef2d5e5ab438e82012e323f12003c1950126044cb3e8a7d0012001ca9f8f2106d63e4c0f480dd06ca5a04af181d503b205c43e080b70f2600aa05bc19506d63e4c068804101ba0d94049811300621e94b0f88b511f6066a003c093022659f40ab8a7d0342276c00481e900ee034402080dd06ca0654018806b00d203bc0ac96ad233616fc10080b71f26001c1649407125614dc3c981410efa1f04239854d06cd02de0898093032a06844ed800906ca08048cd815703d2034402080dd006200ac3c9878f0efa201412781fd08e63f1479087c106ce153489c402b8126466c0f4807701a202dcacc82c506ce08b4213802b0c2d093e0ab80d1008203741b281950126044c01887a50efa201445a8473033709547e241598126044c56f40098226024c0f481590126044c2b480dd06ca06844ed8a7d032a05bc0ea809314fa03bc4b596ad23360ccc1a982cb1f220904144800905fd056604981130ad203740f48a7d2cfa056407796ad23361b0c15341598226024c53e81952cfa0da4a9f8f2081bb024c089815903d2034406e41598226024c0ca813394fa039c1b295e303aa447c0b1967d1e420dac1b48f930ad20b8c6e340dd8226024c53e8adf01ba172c3e040dd8226024c0ca836515be16fc0f48077008229f4099824f02823c848cd80dd00aa5ab20a0c113012629f4b408159032a00c40b18139028259d4b3e802923365ab4123819b073a1dfc7e291db0a2e146491a844f28a6129c14b8f90849f29f40f483650ad2144420a94070b4e466c2a985a91f72132c60f41338a6e0d9409a94071e410376089809303d2010406e81a113b629f40ca803101de59d488f81d90296058c0b8967d0b7e3c8428887c108fe1c6412795e9026a04ca127c23d04863e4c7c882d9054a0c1a099c0410062202c8e8880902360e6202ac093022606540f481330a2211fc06e814d0062010c02a8f93049e096c1bd967d048e1c5c38c926c84b71b0c5d1425586ce14dc89c424f8126044c0ca8a7d0342276c0ec85bf2bc60534018804306ca04d410095e90e1e1c64998967c840329f412382412cfa518c7c840558126044c0688a7d029a0b2411d8031008607642df85cb23361f04361847f00aa0bec424809b09e9035e16282c929aa3952007c2551e7209fc1278f4304b63d5c1558f5d066a09747bd806d00d2003c75b81571eea12044ad80d72abe3952007c0811e863ce4080943f0252145c3e6835b0402003c19285d708563db2005c47300150e760ac803108fe3252188c52b2c610b7e4bd8310836307648008a9503224d6c16f8101073a06c42098ba1026a30cc23093ff010e166c2d687872852031a209c10114de060c0438db6873b2a544ca8dd90cfe118216fc19126b607640808995152a283c56682df02021bf49ff81650b3655dc32242df81264ec484041ab829a00c40218475197106467da8a95141e0b7c0ec882526b640040d581911bb10b7e0ec8a9505be19fc1ce8e27141d0e769ad839d06810b7e39b873505bd0fe60b9925287eb316420b840f082a2d0c5dc93eb17410b7e4ff8d2680a3283c3998a9500a20b7c16985030b5e0fd41fc838f09aa1e1c55889ff1f690fe628183f9030d0fd616f82d30a06283c1fa83f98f0e0e3a1fac2df05a6283c39983f509aa0e3a1facfcb00a10f7e2ed8c5685bf16bc02882c5141e0f7c1fa8c4105be061c1fc88352b1e23521fcc0170b660b1454a83f91efa462472c80b5182d0fe654a8d55182e04644af867107f10b7e02883df002e0b1454a8a0f27b620d4184841327fa0b7a209c0170b664a7c20993ab01f6154419e4413a6521d121faca950ff2283a1efca95141e1fe462b83df0e6604321efc5b318a62a5433a8051141e30944a88bb91882305c6ac803707ae0fa42fa84e128f62dcc348850d2ce25aca028cc5300a22d0c3da8bb880a301448338a0f00a219d454a8b430b5e104c1fa841f07bd0fd639983f507bf0f8c0bb8c4107be2e821fac39f07e9104e54a8a0f02ee31045b9881b116e21aca7796e280a32d0c54a8c57266a16bc6f1840300a230943a28ba118820f5c47043f987ae0f8c3a18c5687e74a9c92a43838642093411694950cca58e21bbc49302f623743428b010a462b621bad10d14290ace0ba8238850b58348ae926a8497092c02f821884d71e1c4ab842280bf09ac14282b30e66043415982850d921d941258a0700be26f41ba88811072460441689e109221694506960d1b52163a1bac0b513c60dd46f18a0b0022283c19fc5a513e6152450642b38496209a142ca09049627841358a07137a16942d48a0d14162c244f183751bc600442a489f284d7092c50c42698f72071c0e0424b8e8a01c60388a0700be092c50683d706ee285c24889d30b5246fc93d89bd14161a3c50885ff0a02275c30e8a132382100c13483f1250a27ea134c3d713d204743eb8374849701c41bb85a5141e29a40fdc1d9202101c68df81fb04421d140fd868700be) (q (ReplayFast.packedGroup 6 0xf5c23681fb15162ebc6028c03044230442d597cb17fe5c3c34c83b484431a5c38292a283f701c43a283f100c611b40919275007e061cac78191013637aa0c8c0b101d61732091c07100c61d141eb83f124ea563c5788ae715f20ddc52e812315ee236c43a91bb265a21b45708de3160d048eac787310b5213540e7883e81e71d141f880632be600fc2828a772d021732038ca1500c646fc338874507ae0fc493a958f24f61cc40798a0513ae28444fd807104ca16ac50d8697024627cc0d3823c8247173c8b288130bca168c50640f393a2018c3a29275140a286c2d5807080c7018c50780f300c6095c50781f7142a018e031874507e249ec0c8879f0246069e3988423084a0c7c1cf8d73274a062c95f8667128a5ba4319412383221e7c3a283f124ea49ec398801700a22a542168c53000a1c8c1a383550c8a011c0918a7d0cfe2a944bb41918e8a04fc03184030e8a0fc493a958f24f61cc40d3842303220c7c1cf93a5031648442169746834f076480891bf03b2018c32d874507e249d4ac7927b0e6229a414d89410e964dec0d393292caa02ccb6786f50b62166c01695c11022021c1828209294a15c411884cb18f9069e0ec8a7d0cfe02c448a86d715522a04530955313862b0a0c8c6f903221d7c5894191988e2efc0d38c7080c746fc32a958f24f61cc4031823d0ea614ca031d1bf0caa1d4c03140f388d22852031c2570e8a03cc1f88063081215cc27540638e8a018cac792752caa07640c88731249a0d3c1d140f38e8a0fc493a958f01e506463a283f124ea563c0fd80f3941e076403183632caa03ca031d1bf0caa1d4c031874507e208840c881d92022093c2db829b0a65093e8df865b2b1e1d142cf87410dca210c36b82de8443563c93d8731063e14cc1108da280c714ccac7927b0e6208f4031422187464e92031c1d90e8a0fc40c8806308124dec80040638e8a0fc48df868f0cba195493a8221049e018c0c8c3630321093e110874507e246fc3479275049e1d7c6088bc5160e2ea448c8aa0849f46fc34792752caa08843a283f10caa093c3c681d903060d8c459424f881a0dbc82f40638ebe30445e28b071752018c00082eb169d091639887331ec908f69d2818b1b45031e0b780c684030b9c61c41fd80d613c20f4c6990b31078e1b2857a82bf057c52641b192da3aa20d1c00103d1066e23684f280270fbc00941958e7222720c5c16d122d05664218890829f1cdc0d1414d8e1222f20a5c2b906d9050624b84be82671cb444a412b8e5218f204ac3e9012903f637e8053137a15bc53140f38362493206cc47b0ac5031e0b884b4817f1c8c1be872080a70ce407e402b876e014c0154009817e34ba000c001001219fc05fc7370e6a11b2029c7570b0100ae0c5802a80130004697867e8003002466d8053001234bc3748f211bd63e2c0cc80c706660d641aa8f911f4e03cc000812b13120a2405f8fb505c635f41b28fbf048603640a78043005e34bcac1847f026504ae16d91888003014c0048199018e0d547d383591f22090c69786e902560004099412b80a63efc07980090332031c1aa8fa706b23e4412183331bd63e2c06c8d2f0dd23c840a78043005e0d941b48fb505c6052c011802703c2031403380e90256262428b8289028222b47e187c50a5623c47db414b80a63efc7c58deb005e200c96889891f8a364c14484812ca103ce02980090332031c1aa8fa706b23e441998d2f0dd203cc099c9411f8503ce7908f9306d6090c6f58f8b01b2053c02180011f7e078c121847f048a1dcc16291891f3d00066f58f8b01b23c8426480010265031e0298deb1f1603640cc80091a5e1ba4790802f018e009401092a7025204bc7d3806f02da145c7e180f3029634bc3748f21029e010c7df85c30efe01fc29b84651f7103ce11e8243048e3e4c7c887031f3d031e0298deb1f1603640048d2f0dd23c8401780f3254e04a40978fa700ce05b428b80c7018a3f0c0a5823d048e3e4c16d8f9e82973efc0a0c5c300fe04ce26d8fb881e7014c0048d2f0052041408180f31f6e1e0c00187db2bf103ce0298fbf1f1604cc7e185c3001237ac06c8d2f0dd23c8407980c700ce1e0a079c4c909b63ee429d80f28267014c0cc8d2f0265014e00480530332161c0a0816b06aa1e0a0a0c14b00a6066409f81410e45052e02985cd0283014c2c381990267250400440fda0920ce47b1836b20e503d61ea865d237e5c9a05bc29b0e45019628186e080a7336c004402b93262b1a004c02b14fa002402080e703aa447c0ec968102e259f43e0871900ca014c2d084ff1875019605b8a7c80a7014c53e80e71315014e0158a7d03b216fc004804101fa039c0ea81710f82466c23f911f2cfa1c6403281791891010675b81951bb900ae53e80e703aa29f40ec814b14fa058c7908ec71bd6001c07a813302761ea443481710f8205bcb3e81a113b6014c0158040826729f40b887c102c63c8403780b78a6e14ec3028366805701b412382431f3e00ac7c840538b7e014c5264041829629f40b18f211d8e37ac00380f502e21f04017894708fe3efa015c2a52cb9001e0898093032a04cc003400981ce54fa003c113012629f400395c90f81001e0ca8007001204e479080410a6e00aa020c1950226024c53e8007001204e479080f502de06844ed8365113e) (ReplayFast.packedGroup 6 0x3d72052c27f1bba03447a882b9059622844958f570f2e091c5bb402f814200bc7948ddc805f05a4b3a8f5101b6564c1ac8f3905120d547ab824303aa3dd4073802f044a0be2050d593020205a4b3a8f5101423d741aa835911360f0c1108f5716463ce46ee8165058a0a247ba8121005e0bfa050c1692cea3d441eb80a51bba0a2c7ba86c303aa039c05088a105722c02052c1692cea564cb1881ff2be257442e580a48463091c72a80d505160be40178f74844b395416282cb1ec608840508f5c84430f0c99481d90b4a1092050cf571caa03447ba824705160e84017c7eb23b61fbc0178e550086028438b8f6d06223de210ac1d90b9614d2104c01116d501ee03d8c90840f229408e909083df15cc53941cfa1023d740de8e90835710c40d58f431d0206dc7c941ab84760b247518e9f1c7e06ac72a4043808642e2060c30b0f0d029e2ba852f0a1223b40168185122616f424b8535089629e443c927502e603040e786911dd209bc02d84d9014e447c1a8834107f605844de41cf8aea14d42269275039e077c1fe89db2b9e0582060c49724ea075ca3d838700b610041cf83a506a20d4c21381ef0d660304b6a912309bd016e24b87e91dd2109c053805a83f74ffc043963902021efa0e7c575039e14d44ba84c6839f054493a81cf0b1a0864225857511da5dfc9c885ab021a097c95992e10d524704a3f8187044e0dec4b182e105c6232c13c802d0cbe1efa0e7d2750e6608620a8d275141a08642d28a0f02a249d40938a5282a3169493a89e0824f1d9450a412584ca0f840be90f711ee0eec8c186cb118224ea052c8ed0d224c1c052827304de04943df40a58d224c1c15d82bf040e02940538049024d04de308963d0c1903260a8809ba9e6129c0088063038e1d1404d80c92caa290ca588225144103262538063038e1d1404d80c9026e073c01f8a950b8e08220e7d1bf0caa49ec3dd80470a6a123424283310c1640442e68660826f03243a2809b002229745358d51151d032603181c701921d1404d81a7038e2a542e388608193018c0e3874501360044a6c80c920222a52064c063038e069a04dc063039a071c253801124f6026cb2a8a43296228843618c5316022de462e85cd21e200fc614409b826e018c0e681c7094e004404d8a71036206cc81f95950b9a032457d8b731aa2309204dc13700c607340e3801124f6069c57d8b73189e026c87881f9184a073c62081791c0a5ecc6f541cf8e82141419e41a7802223f42e6413780220fda064d27b008e17343cf409395262e7c09a8c3080c7129c008927b00c6024c04d8afd019204dc0ec9681032254f422b923b03b22bd40c8c0110e8a0dcc08e41899f3e1b0c7df41378192018c25381370022564c04d809324f60764b4084570b9659dc4c88b0115ea1b0c51641378022564c93d813383b25a0401f87ba8193018c04d801100e2032452e81330e8a0f5c1e19713026e54a48948f310dfa3fbc043836905ee174c5704137826601c406487450786018c04d927b15fa2c0409b8b030c3a1d6c809938b160d04de25380470aea1b2457d875f160d04ce031809b01920044a9b899b1dad032600880630136024c0008a7d2a52245452e407180222352031c4a70022018c03880c88247004409481310052142453b40c99bee52c4361900e80e35024b3b8e130d8638aa031c4a7002249ec031801124f62de458081f918b9018e03194092bc6085470240639bee29447e84011802201c403191bf0caa1d141eb83f124ea563c93d8c0b18ba2c045df80c9188e16942d08c7118722a6c07990d7105e30a44098649087d03265df8b0104ca124c0bd8529269231c43518c190b4e2efc61c8189153500460388063237e19543a283d707e249d4ac7927b019206440e7812315ce2eec5db8bc50b9e00440998b328247563c93a874507e20f5c8df865500c601c409180c90322073c0d38c2315ea30bc09b85a91841069eac792750e8a0fc41eb91bf0caa018c03880c90322073c0fd8c4d0442378c18489c108da069a110d58f24ea1d141f883d7237e19540318071019206440e781fb15f2026c93d8c430ee212bc8718265173e11b443d41fb92465bac583837710ea378c8dd8ae1265a29720e7caf1175e3014608826502f616acbe59348834f061c7cf4191a4f6563c93a874507e20f5c038812301921a5c236811103222bf457a8af92d1e1d74581419188da026c0c88bb317762edc29296a710d612ba0c8c09b0526310c6118a930ee2435c87184ae82231d245d78c0518022a2c38392a30da20442064c07100c61d141f892752b1e16942d080c915e22ebc6018c11071a2a2a064c74507e2018c93a812324f657cc22a85a52b1e032457e8ae715ea2c1c52e8441081e1d6c84a81a7160503263a283f100c601c42d09275024649ecaf984550b4a0f5cac787310192069c11e8191185e318c5d484410ae642520c8c697032208840e78bbb03f62a02110ca91186a07ee7719710839f099427c882f152e23fc5394191839e2eca064c0c9032230bc6318c75187e52fc23141918d2e073c0c88a97105e30d20e7cc21105e2a3a0c8c69701361dc43ad84af11ce3a6c61d412381e61cc4ac7927500c600fc0c880710e8a49ec09181fb039e5f541a782cd26be18bc3db831b013638c20fdc12324ea1d141f8806300e2))))) (q (q (q (ReplayFast.packedGroup 6 0x5ab436180130ad204e454d8033834600cc0db8040806737ac76380551e41004e6058a9b1852311c6378b7903760112006d67503b2578c1d881d500ee0d9407380cf2d020c34019811d013a45ecb1c80d103b2131cac98215014a04741e183c5132a071c37a81731482061429b85a90cae01d40068401007646fc03194ed20865962006c70f0b7e09fc9ed80d71ad20364433885f0fde208c3c787a1002600347b183d91dfd003606d800d1ea1004e05d88d701b63d4400982fc81b70f6409e81bd1c7d02ee05d8e3f07b207b206bc4c7215a38bc85184a902b503464ca80d1089e49d4a3384010dea1572068c3c7063a053c9c88401159a581c77482bd0d16114205fc141089d029614d8575148102860118c18813b00cc03b82b1023901f620b8c70806701dcb3a95e307625a0418681d501ce01f40198187132a166c371403380ee59d4af183b12d020c340ea80e700fa0dec4ca95fd08361b8c019809d208a1d144a9409d8e8a02e2019c2b906e2166c019407dab260764b4080a1013a537cb1f95fd29721e6c32e866304fa17cc3a987bd28ea115c03e87430172052c26e8b29082e2d2204ec1d9030e1694b40959301422654af186f5013a18a40ec920b1a4a1d140e784dc8143265416186f501422b342639475098652e434481872d9e1aacaeb40a1932a1bd43a280a129720ac43e140a1830e5b3c2cd85a50d56225c10381a8813b0ae4b1f898501665d6203ec9cf05ae06840e94077abc60ea2035c1870b4657da034d031204a0cec836404589f624fa021c16f106500ceaf1811480631d5c5bf402f974e31dc54f8c3d0d2e580a011cc1d0eae307a00dd129254e040c1e7400d802600347a18251058a05bc66c8e5501aa0b2c7b1837b113e08b479c802304820c0413f82892b9e3772006c2c50476035c1648f211caa039c062955f0046377406d800d06023d7413f828906923ce2009c6c31ee9003e025800f0026332c07040139a26003c33f8ddd00963d74009961b2c9e01ac0d0819f1d6e260c7984013a9be3d8c689800f0cfe37740258f5d1ea201f414580131d6e0684034801b136a27a43cd833b1e71006e4de83cd254a4c444f185b1082e277a009c04b1a26003c33f8ddd1eba00bc798819f00d5003e025818102fe344c72a800f1ec6537c016801300ee00cc068930f1e621bf44f880a50f06056442288ed2a95004e025818102fe003ca6f802d1eba004c0178f310dfa26f40cf8ddd2c3a03b43e69317261e44ec0974013801e3adc025818102fe537c0168f5d00d627c40d08f311bba59d40778c932c3a1f340b88f5726564c5c89d8f79017e1c64179400f8026012c7ae8d13003602846ee961d01da0abc24d82d501da003c187401b8b1a054404e401381d2004c7a880430035004e7a88e5501e2004c074812100d1004e0788eb700263d4402583cb1caa3d740ab8f310062377415c83711dda0684ba9804482af3adc72a8f5d13e227a419d8f39008a107450d8745014503c6025801302fe04bc1e486648027012c0c0817f002503a67ae804b014237740748f31006627c472a80f10f9a019c4498787225d03c613f8f5100960f2c0c0817f0d220aec00989f10096228417780d502ae0572074c02f2be200c475b40e180963d74689867f1bba0384050c1a1033e3adc0508f3081c33d740258f511a2619fc6ee828b0796275c475809d942a281412585a303d63dd2035c04b1eba344c0358f5100ee19fc6ee828b13ae01f698794df0d9e203457440779eba3d444de804b03020ecc72a86fd01a2010c03b406b937a012c03586fd005e03bc88f806880d7012c7b180e925824a1cafe85b1046e286a034cf571eba3adc995833713d1010e7ae828b00863772022c9e3049a0112021c04b2be226f4a4c86fd009603842b08471043100ce0258f511eba006c1458ddd2caa3dd4af7806700d201acaf88f31050e3ce472a804313e20fac450943f05de1d1c8c9820f226e3d0c1648b4d12de03c403e86331ef5006e025818107663d4472a8f5d00ee3cc400d89d70392297200dcf5d1caa3d441d9804b030201dc7988043003600cc4eb407781aa00bcae78eb71bba068403b84e7013a3d0c3c5881907da0ccc19d94e31e71006e02581811eba3d5c00d802f2b9e3adc9958ddd066e06844f4401b9e62275c0258f5d1a2627c40cf8ddd2bde59540339635225e224c00d895906b500ce4f888a11e7200cc1208f750d86475c23f84791ef251147b6415d91423d5c89794d9271a01bc0368f79252208448a881e11e86087c16485fb10ae1c3c38d86351ef5055e4508f57048e0ccc89794d9271a01b47bc92910a2e08448a881e11e860b2424587ed0f9e218c10e839502ba3dd2090c41906f6278c022c2c91e8500c67a88e5501aa010c0188f5d04fe03ac67b8f5702ae0cdc12395e302425414ac18045058a0d9452b8f42824311bc1c98f7908fe3dd2068cf5d04fe3d4472a80d5005e3adc7b182cb01a203ac67b8f5702ae0cdc12382f90fda201c896836500a6076caf1879881a339547a88f6305963d746ee8eed03424e7c4f1402f82d20404ac980a1005e3ca4090930f030659d40438f51057203444508f56824305a4a4180a1005e3d746358f511e5237741458f632b2639541658ad929da593c3a181de81a302847b18e5505963ca46ee802f0462) (ReplayFast.packedGroup 6 0x38450b809b24ea3032070c907086e03843b080e90b56306a074c437120e16a402280e1120e10dc08a80e10ec230ec0798ba5026a1c3407489070a0212540818c672382100c20e8b4b016a0412081c4950a0219d4394845b085e21642a140f381d203843b08437120e16ac2d4841b279e0c9c87d8c1b187616948e08f8301e6319c10b848681d3038433a8761086e241c0818de30b562d2c87d85a501d1040e0708761178210dc4838ba5020630ec87d8549022b16944964103886e16a448340e1920e03842d4843681e3045440988710a4d038621b89070b5630f421b890701c2470420185a501e643ec639872d0dfe307424a810309fa5c3c438886f237a04545a68de300aa2e9c45c871301e1045613382d0820710dc48385a501e6470420d810281c310dc48385a521f603846394103886e241c08185ab1839040e87d8103169a2e9c2088c3d0a02015405a8495020b07140bc882682071ed448340f3925a312a078c319080e1404326970f0a020a52074cc491782046460d40e198d2186c25c40db892a116c36294d081b34f64036910881af0c84374835e81a3151c4ab40cfa4ce108a05dc3470c8902b620b85fc814f08bc5a740a5950a02d45ea4091943e092c51d406184c6159a02ac99d1879006600c93e3109d011654d8055008a018401f857521f5018654a84bd0d922b4a022c04509ba01dc54980a7152202742d58a8d092a011454f86750e5a3bcc0308871238210bc54c406180ee2a4c0538a9101222a7404e85ab151a1a6424a805527225dfc12f8613014a22dc43e8045153e19d43968ef310e210bc54c86a90c4e2a5c37789810bc2592490b83d708720a0c296853514ba141c09b837b259a01843da83832d65029e04e80450b521372052c86b013a011403b8a9309ba16ac5468ef30b522a4204ec0451f01024602290e680ff0dcc0ec407780aa01dc332807f0e8a03cc1e2811c80ff018c54d85a51f0101de0318a9b00aa16bc0028a910b4a16c48bf8091080901a602583bf0cc9018e26e8045808a49d45454055806616fc03a8062806701545458a8f00d22a5c2208a9500ea2a7c01984dc80d32a5403b97af00aa2a2c03a8a9f0d022a3c378872909f6124c03b807f013a02949b183d7014e16a454880bb14d61c043f3964314e60c5438685ab22b202b4327886f1446213454c860f126e2a741d5824d00d252aa05dc075153e01fc03b9327087200ca053c055151601d454f8a8f014a4d8c1eb809d14ca01fc345807709f6198c3548a99153643ec10184330e3e184c053820b22d2524a053c3d7151e01d454f86f10e5229ac380837f2c8629ca04ec07f00ee1ccc03a8a9f00aa2a2c54786b104da5a6404e93630f6a1c02052c05515162a3c04ec1cb116d01fe52e8075153e01fc1f589bc80ff163402a8075044501de03a84dc801b05bc006407580aa011454540639f022a6a02dc7370d1a1d1cbb083c10c8d015654d8447151e49d454f80551542016c54685a51526489c8c188c100c62a0454d873f1379018e54d805b151a49d454f8a8f00aa2a842d28a93244e21bc438849509f616a454887290cea356487d842f07ae1ed454c964314ca5a0c5398a970e1a33ecbcb8a6b14ba1e1c1c296b280b701542d58aa080ab49d42624045813626f2019ca8f0de216942d585a915262a3454889b3244e21c44379207111a213428e855704a600cc54b871f0c26189c8698a98806719ec97a85e0804759d40ea8023000649d493d809b0d26074460540038006008c483400380465a04af1830d03b200342e5800324ea048c93d809b0f76115c600907500661f0438c8c0c80675a040ec800324ea172c091927b0f76115c006809b180241d42d485a50046061c9ec8edf1155000e0ec85ab0b5216942e5802303aa039cb4095e3061a0034b3a81c7000604c40198175030e45ecb1c93d91dbe185c0228ae5148a253c4d2939310ea1ebc02a805b07ae2ba405c405b834a046c38c8b6312422dba02acb7b05e60fa40d240459eae41dc83c8e8b20f6132c29d8c12800707642d585a90b4a172c01181d501ce033cb4095e3061a16fc00696750a2e000c29a92e10066061cb1c93d91dbe1ed4b19822d0c6e08fc0e88ba303c628dc7ab907700fe41ea019c0452cfa4f3c572894f028e05e47df8f9f00661f02001c1d90b9604a408181050a5a1ccc00140418136302a015cc47153631c41248b7880470034015401389ba254c00980b5004500ae0ec85cb0e45004e26e938112a50036006967503b2578c1d881d500ee039c0679681061a172c00987350b46260c01588d5237e49ec38f85d30caa0c2c8e3837b28fd00ae02293eb064e5c9c09c837b03b2172c2d185a10b4a1c3c2df96810082167c26b802a8083471c015c4dd0356254a009c1d9001a59d4af183b12d020c3400981912722010402a89830e6e1ccc1de89bf0056348a02ac1d90322172c10a852f008e17b42f48045031e075c3e8404183b2578c1d8807700264e442e5800d03aa039cb40830d0cb251d4bb388ed1306455cbf687bf014e185c114401383b200340ea80e72d02578c1868077076259d4098801324ea0104022c3fb137e276a020c4c728ea196493a8327279e0f4c1ea840100b63ba468485bd0932514c90540138026235404d93eb27b6410cb56401383b2172c0d187c12336)) (q (ReplayFast.packedGroup 6 0x52c0ec873127d61e0c527403f812602140c3874507862b3a00cc0192c8100ee00b81d901ee53cc042803b0c520fdc0c3819b1efd00ee0428017007616dc2da86af2ec202b4a79841b12d602c4072805a80770244a798a430e8a00fc14d803b237d024e00c809280770214a79801707ee00ec0ec80f70d0e1a3486a851a815b024400b89dd0122005c04285b7015a1c8a0a8c29b2749052e00c801113d104ce1f98782815b001400c8b78812f0d1c3914085812e005c02292750266052c270808503b253f48074085829649d40228097015a005c0ec8151012e49d42708133010a1cc47fe85bb0a1609aa0a8c14b003218220a5c0170032052a099c017003204cc0a5c01116e504ce0998019002e00440fb8b78826749d404b8181002e1dea056c1cd02ca4dea042c133029602b4042414b88062b3a099c403159e1d14201830b067a46fc04b80170cb65812056c097002e16ec43f8114810b006404240a7815a029a042c0850699049615b8a0e8223205c5d140f7802e006407b4085810a044208ac573093e07ba088c01916fd03260b389288137109c44584228123006400b8090812f16c400c80110127005c5b9860916fd02461c789e8810b103c5b2407f8eca1d6403a8c7080f7205409a8177039a525a03ac76515361d941d98075058a418c60c8ba30b92049a03ac76500ea2de418b83dd00f6311c2778a9a80f71d9403a8b7907ba1ce42df8f6504ce16c40228c1908161a9c05a93af102620f44b2864109a2171cba1812680eb16fc12287391eca2404162866f1ae64e9424780750b6221fc0238505008a052c8728ed50196166c48a40758eca311c03a8b01024a2a6a03ac76512024e9439c85bf1eca19bc2a28c39188e0e7c18f824506ba24046b98613274a0e7c2df82450eca250409391990e224b7462e40478e6a21fc216935880830f8c205826724dd00f613a8646803300f40208017007a006493a80470136301a023d27501361d7c608403f8e62043201ec0170032095a01bc4e5006d0066038801924ea16c401f803d030100fe3328741078a1d1201ec3330e621ed49ed9275108a032404d811b0612410c7774019802e011401e8a1518a6311c9ed8b0107ca0064176403d802e011401e8731007e31545078051186631049ed87b502f2001421697610bb22bec41a830917420f9409a8f4726523c4a01fc05f007e011439893db0f6a0c2402381cd140e0dd42d985c5000a10b42ec8a0b1e9e04d44f940478f6a4f6c00b8045007a00fc023807506ea3b340bc85b32ec200142ec82e70806546c43a87b9037e04d493a8ae1172e0f9400c4075802e4f6c3da830903b23f9a023c01703b201143988c15189250842d993db0f6a001421685d906125f1c0498f22807f005c0ec804509ca00fca1093db0f6a0c24be38fe4807f132401f927502c900fe24a84e5008a05e42c987b527b621c441e934315b20f9400c8898807b1c3c02f8a15002e1c3c199838e802f49d402385cb008e00fcaf196810022005cb61803d00f654f493d85ab08ae054403a407b808e004493d807e808f0a3c0234075945e092c6004047a4ea004493d803d007e16942e685570b5216ac0028091145e28941d789ed243d00f6020805f007e1694008803d00e1010693a8040807f49d403d8097010a1634088803f007601d201fc085007e49ec02341118222021403d8011007e163493d804700762db41ed8bb2822300fc50b8a05010a01ec504927b2f32284203acbb3141205ec0ac8074812f00fc0ab407b802249ec099404780be31b4605979918b900fe008927b24ea01ec01f80470b9a564c0c8407ba4ea025c03d8a04812f01ec504927b00f628443ae808480f7004493d92750e1e021403d809b008a05e45b58c01127224f46048c0b0dee0f9408d81f9119e21c443788750fb21ebc04b8115034901ee0089275010a163493d809b00f62bc460593db278a1a5c1eb811082b321b43d988ce826700fc93a807f0b9902160429275141a026c602407f8e8a0474099807e810b02140ac40af82da1732042d27b24ea53cc0bf8171031e069c0ae80c9023600443a283f7008a06aca4c80b12caa02bc0428e3300ce1684afa41ab808a026c0d889eb082a1e545cb418fa4ea063a0b8d27b24ea057400896812bc654f422b8171031f168c0c0c165142905c600880c9001a008c0b8872302a318e40a8417fa4ea00444f4809b041105961258a0482bb004401f92750e821aac09981a682b3286c04d89c482af017c6384133ab2604ca0a8d0751452017c6cc414b828a10b4916897c828301140e68c40827304e409ecc4d0eae312a09cccb1120632ba09bcbc50eae2f0a098c05f142904a63848784824706e40de81b31f3e3a247f384d92bed048613283ac822b07e441087f321ea0d141a186210c3e0c548aa4103a53e0002079c179252a546a074c147029201b40148027045a04da070c40b01e1017e07080e90ece1e7c07080f300be040a082c26304ce2b9a02fc09b0b56017a081c0f301c2026c4ec40f381c2004407080f324ea2812079c0e101e649d418d40f381d203843b3879f01e649d477c40f381c249ec074804501c21d9c3cf80f3020605e424a927516d62bc460483e50c3a23a43eb887d110e0a0443587f71bc616a4a6886fb1739040e2d29275180903cea7980e081d3) (q (ReplayFast.packedGroup 6 0xd045428a6702722b0c5688ab3157e03845369359039103861ee86f3062e038a063c0430b4a014c0c340b796922a6c2058bbe8153169402981870b5259342d2805305e216ac9f6957f0cde069c08e8161137a28ac4f18a3b12be2802027c04300a647042d485ab06ca29fc2d280a923225934713804e81530bc41b280b7015246240c3834081531ca41b28a7f150a299c5618ad11566099c16784950e7a1f7a029d1c10b5216941c393ed06124c3c0548053174502a68e085a9064e4f3c9ec838880a74fb41b290fd028e1624029404f937a28ac5258a35013e278a021c5a9000a010cb5185cc808716a400285cd0b52001402f85a5015217643a986630caa031c027930f057a010c391404f80be16a4002804f0e464704b4092b8809f16a4002805f0b4a02a42ec9407008a1d4c06394670cc61954399871f0e4607c48a183530bf210e402786c302fe410c10082852f8d031e2d480050b4a1764a0387530caa16ac02d80c72be20382063c0eb2382031c2f882030e4605bc18640c7818e0752054c5a9000a17342d285ab0b52001402d96a30152017c3a985a9000a04149d2811d0f463bb2082c5a5030e16a4a0380e183ea011206cc5a92dda470406c855e815301142d48005238216ac02d80e1015204ec082815e824314042cb4105816a3a14205813c815319d40548b3f1862304c08c8bb48153017c0828bb116762bcc60a840b0a920f8482a8b99274a02a2082c17b020a2edc5a0840b2c01041633a8495020a2ccc56c8121168d041624a8675020a04641d68bbc81c31afc10097c71d9a223c5de80e1168d04b695b95852569048e0fb8c38810b02d42808495010a165205bc0b70259045e02f81f7039102de5d18139022e048c04f80b683e7052c0b181f3027507de5d18b4918ca027c60c41f3813e057a0f1c1e3253e0f520f7c3a718a907b61aa800c83d7017c61c41e58aea3e7429741e384ee4c420f0c6e91229077e39a81e5106d04de350870b2ca50046008813681430044050415b8022056a02ac01100a900be008802e83b700441ef41d78022084a0e9c0110e75074600888a4839700444a941c98022160a0e2c011239106a600881a88377004410c40a38022028a05cc011017106e600889be836f004421b41b180221bb20d5c01103bd069e00886de834b004478441a380221aea0cfc01113c1067600891168323004485a418f8022241a0c0c0110dd505fe008926482f7004492c4173802248ca0b8c01118c105b600883fc82cf004458241658022303a0b1c011174d057e0088b4c82bb004462b4159802228620abc0111711052e0088c68827b00445e1413b8022307209cc01115a904ce0088c3c825b004465541238022327a08bc01116bd03de0088c7681cb004463740df8022312a05bc011197902b60088400815300441ff409380222df2048c0111859013e82f81231ea100b6027827b0cd20f5425084a3065e00b2041c16111ca3aa203ec011026e2efa02ec01101520aac0418ec080130044263899102b5001e0048e79003e061c00386fd0d7206740cf8e3f025a36ea003c6e9000d007e73c8009122a39a437489ba802712549ab88bf116e5efc1e840038022007c00185a90b4e168426e8907014204e44a9801302f215b430c805b10e2021441e840300fa4d0c37e86c32d463a2202dd4050b99007e2d380910126004404885cb00ba000c2d485a70b4214dc2df801f00b6137448380a102721cdc0bc870f0c3204347e18e691e423efc8c181a90cf235a42668489119a4fd4763885f015a046c08b87a12d662dfc876813a803f02442e582c500ba16a42d385a1002258e40c3899502ea071c26e8907014204e40868619035221d49fa87af015a007c1eb83ef1ab2069433a93bc803f004426e81a927ea18648c180ad119a578cb40801f0eae1a8c87689c6803f00440d4890718e219d46ac89350faa14343c3879d0aee03ac24e87c718c6007c0ad40ad96021d5c5834093abee0002048c0110b521804483408980022452042c8750f725fec0e0407188b2181a02ec011000616a42d385a109ba241c05081390ada05e402d8737021a06a49c99183119a01749d2807080bb004426e817903524e4c8c188cd01420174038cc7700221a8c1bc405d802206a426e817900ba54dc038841927f200342e640718022004c0818e3f02362df202ec01100024fac0098e6880b7004426e813902f2241c0c3805b274a0fec4df8fac80b7004426e8179084604547da400380061ba4004c9950011002e008813c800f12ec2b84003800600442d485a10271000e001800702c64412003c54b0b99000e2a885a1000629f406f8ea88007000c003800902e5001e00181632cea154c2a5967d001605e4000919b072e1f04b568deb1d8e1e444fa8719048e001c0f9400b8006154c2a585370b7e466c0d183670f82002c4fa886502bd000e00881630b42061c01a8002807f28741258a2a807700445da83e3187900660088f64802f1d7c5e240118022005c0a5838f007e00ec00b814b03b253cc049805b118e0fdc3da801880b71cc4422865f00b9006602d803f0076005c0a581d929e60064044405d8e6204ca02dc03f0076005c0a581d929e6021439886310122016c95880710b6e01744f280b7118d01c6a7983090f6a01c202dd4f3002e18c4184803f0076) (ReplayFast.packedGroup 6 0xce00780e5005630e42df80191202006c2018bbf00ea2d2420f85af1746311c18c9373024d00ae072800f0b7e1bc448080190036100c0158bbf00ea2d2420f8ba3269a46dc87585cf0ba22c040e88c5d120a01da015c0e5001e16fc00c89010056311c2d88c190036156429b8517083a106c5a480a9174602d435480e9026a3de472a90e5019500ae00785bf00320394480801b0ab200ac0eb841b17462484093402b801e16fc00c80e50de2200403a8ba31bc62d22007c0e518a600cc0918c71001e04a40238ba31206117c07c8a5f07ae00ac5df855706424c4c0ba97fb01e1011e09180e5008e291c0918c7100660394316800f188d011e0948033024604140078c7101ca011c481870509f21bc422f83d7274a4eb42ab81132c9a0ab428f93590c92212c201874e808f048c07e8c70801f041461c812318e20394bc5812d0e6a13e4026800f2bfa0c9c9f5841900f208ac1eb81bb12ce05d402387db016e31945bc8c5d130202540a68c0b0fd23062007ca150066048c63884f901ca5e2c378800f174604d438280e516f20c549b5812b18ca216c2a1845925e604e462e400f81ca00cc5d18135024631c4082812d18a61bc409f97bd16020fbc084800e827f2e8c45b88c526ca168c60c404d824601340e541398b9e19ec441412d825a048c638810500660394378840f025200d41f181772f0a2324bca864b0c7646d4bc9404d824631c401980e5082e04e41d981290d4a232486484b7009904e60918c71020a03944848123025a06ec019812318e2105c35288c90ede314c2d180a1016a0b1439a810501ca1bc428b97bd02063a5c580978b084e04e400f96b30b9603da09cc0e5070a0f0c4ab94111d2104b603e812398a64fec629803f080600cc27d81290246031c02185ab183228545d18b49092a02d40bc8ada824700cc0948c53007e100c072804d1222460c4608bbf0de20f8c0914129820a30e2091d3a3123d04166298003142900ce28b803281fb5e2c07240f7801a1c8a078d0d12c061ec4324866c802f041400b40c1a9b2173203bc14b0eca319200dd335018203c400d876500ea2d2200dc01b007e03dc03b8c3281ef1d4c357803f182d01de078803f0e1e470499a801b0182314c39780050cea0484628826708b60eb424a8c4100ee102c04f811903de4ebc40987e3107a11da078c03f02ba006c3a986af027604cc07884e501c903c68e0814b08b6030499a815f04ce0ecc3a986950e660114205809f016a058c26980d1107620e442081d122de43243ba90d311764d4435f815681830304022801b0ea61abc99a91c101e20d940f9813281e303043a98663007e075c0b194b9279e0f5c0b981d901ee5c4a060c0c10eca006c3a986af266a470405480c10ea61abc99a803f0245030601f80f10182068c5f740c1818200fc54a801b0ea61abc331933523822dcc60b8b4318a230cc05a809f023252e419393cf0cca0f5ca9b81e3141e309407b894881e3006c01f97608037006c078803f03ad03c60789335007e2d24629807f01c903c607e85af0ea61abc99a803f013a045c20580f0822f1d940af40fd807e0142078c76502be04ec07880de8037006c2a885d30036152c3a98663025a1c8a00dc03f0036076414d901100a1006e2d783870ea61abc3319335238200fc399914329724fc41e68235253e1bd48bd86e5030a020408b801b131a076407e401b8036572475486fd1379045e38f97a90aa903de0c08045022e03dc3a993350d5e057c09d8411081602d40b1813d064e078c0ec81731cf1045e08b8045003209148e087530d5e0484208840b0232048c5dc8c51182e0c9c9e780512ec23e0c619859b0cca085c8b687db184a222447c8c4e82470484022876503ae306419380b503c607649bd8e7882432d243b28b42823312ac5d14117a66a0062068d359274a0344216401797e6005c5fd410597721d7c5df40ef8b9e0a443ee86d881c72ef45ea8be709822f82070c00500310326486813c818f106c01f40c595c606b453d40b782da1e1c0564035809a282a012c0b7018e076406c83210e6e00d401286532021009639b85b72d52191480886d7018a009492f403583b2036439b8915006a16dc18180c908361da450485591415031e0ec8737000202240f08007036a389c063813e81b31cdc1698a0f000202240f08007036a389c063c145006a032439140b7816e0c843c081d9027e1cdc2168088816f05640938a0e814b4e942bf890a809b06ec0268a1480a7046439e8120809b05644de89fb0cea0134507805313c616ac50381190b4a2832029c04d141e00fc0ac89bd13f6107c19f404d824e0562021c41d007f4cd401f8043018e16948e08387064e03641c44043a4ce00fe01f80c70b4a1d4c34a804d008647042d485ab279e014c05280e114ce05f405b8fb480a72f9c5618b5900a63262070c2c7042e038c5688abf01c22aca071c17d08163ed2070d1f11de502965998bbd014a2f545988be0807f031c2d28753008647042d485ab0e6650cc94f940500b6519c2ab818b14fa28ec5258a35025200fa063c5ab0b52470402180a982460112027c11703d501362d4804f009a470402285ab0086048a026c0ef0b521ccc9f694611252015c0264053881602d474b404f8086014c2d59189238216a40278ba30ea61a542d280a9018e)))) (q (q (ReplayFast.packedGroup 6 0x1d4420d8403001e16bc2d88603004201040138045058a003c184876502c600b409d8093026607cc0b3853d0fca0c5438680e90fc21dd46818d051e9e14fc29c86d880830b1400781a5001e009e3d68047001e009c3b2813a804f003c14f80450d360b1405a8765005a024c09981f302ca0c5438692e301d2495c2a081711ee6343441d853911bd004e01b802b00361d4420d8403058a003c54a801305ea20d40ae895517425acc33a8b730de60c5401385af0b621eb46198c17180e04d405a809f1102314435f883b10722104971882123c61dbc3dc8c4f0bc2178c9ea9297038610f458740278036106c5d096b316e60c540ae8675152a3104013832d065e157460380510085009e0ae96b316e61bcc13883d300a2283c1eb80f31865004e015801b152a00dc20d8403058a003c0ae8ba10cea004c5b987872d662c4412c871f06122bec309826300c231443138c4f0b9e00846208323182e16cc01680411e2500863c3804b0a0a0092009c0210056006c20d815d152a0b14199802706122bec1f380130b5e052401680ad1e8d004e0ae8afb07ce098c00d841b17420c5437983330e5231040098c330b6a1c34280934b05ba03bc6038c252516313a009c5b30025009e015801b0836008401b8751004d010e00d8403000a30cc391926b07221ff4437402782ba1bcc199800f0cea2a540ec8051141e052461981db01e631042d887ad053e06bc7cc4021801e00ac0ae867500362a5401b8751058a0084197802704e25acc1e98b7300a2283c1eb86f3186603cc62085b10f5a033460b829f0891009e0108027005200ac00d8a95006e1d4420d82c5001e0c2457d804316e6077c0a781d901b1010e13180271742057400d8403058a0c541f3905b14d2010c628804f0c26189c3eb8c4e809f1c9c04c860c8087159c30a8136808305e4507403780560104007878704b21c7c309859b0036106c27b817508060b1402280372c72013c5d08a0f1866310448881350e1a010c4379633237a504a027c045001e013c2c888750f72067c0168aee809f003c3b280de808f1d940b14043974230cc6208c510fea546a01bc02b003601043c3859b07921cdc36d85b3008a05d401b40418056006c1e481750e6e003c04e80410b661b6c2d78037806e0142020c00f0036106c1e1819f03b202741e483cb232200b402081cd1e6101060ae8b7303b630cc33a86f31e4e03cc6208665271a27c201bc00f0eca04ec06f80370121004e620815d16e6305c0098afa805b003c02a81190eca04d4619402b80be003e023800f0e66011402181b7003600ac20d8ba3021a10b40168c39026a4dec0ec8f30805b010c629402b805a010c0158bee805b003c02181b70036100c399802d01ca010436d831326e62852020c04501ca00b40208ba30a9230e2020c00f008a0ecc01680e51bc62d2402080348087003c399802d0b1a0394022803f0b52100c02785750b564e44bbf86130086031c1cf881d06f6141cb1e938501c601341ee81d2809b05f40264043801e16a461c80451746013c2ba80e5005a152400785ab007e100c016804518322efc0218b49142a014e0bc8084809f003c2d4804503d6014c5df8043018e16ac0278b491746306409886a9026a02d408180e91ca9014e016804501ca003c01f84030a922e8c6f185ab16923064133805280bb5aec02e40758e6e035a034c69f01b5019603781fc80c71b74032404da1ee0ee432190f8801f003c638403382f24da2007c00f008a00b4051817901ca1d2403e82e926cd003e019802d01ca0114051875518da1d242c6800f0e6e013403181a90032072c42e977f0aea10649f587ff085a00340fd86fc80c7011401680a302f2105c457803301ca1d2400781a910ba2422026c02d01ca011405181790e92013420b88af0eb22c046298683088a02842d38908809b03943ac803301ca1d54636800f009a0e7c614977f18a501360268033015a57f4596404d80660d9419980ad138d00ce3a481bb030200b40728045174610540bc97b5116e013440d875518da1f24019874900fa2de439b83210db6242407881c71235013631d8641175900b6026802d036d013602680e5005a24b2026c02d0b4a063a016c047188e013403180690059018e62380750aea1aac031912f2b2602ba03acc47009a00640a7866500ea0f2400d4075865a08e2031cc470a0a1e1c026cbbf00ea30e454d80e500c6311c026836500ea1694088807718a5018e02683650812311c39a807501ca108c0318303263229d203bc03500f6143a026c04d00eb311c2d780e518e21d642d08c52809b311c61c8047174601340318c710032168c60c8075064e199203ac5050e6a03945df93c70cca255c189832b065206541598924809b14142d28c531bc62d24072807f0ba62efa023c00f185100ce007819701c9003e0078a9a805716fc0eb400f8056003c2df8019187200cc2d78c468067003c2df801901ca240400d803308362e8c0238c650e1617440158c390b66306420e8b49016a1a9c2019227092a49a4055887110ea0f442e383150f722c040e0970916f1011e00785bf00320394480801b006610745a4841b005630e42d98c190a2e1ca435496830b5e317462385cf0cf64f0491384952f063564bb28c0b10e25e5c22c83d704c22c0430894dd023e1a44805963908f9) (ReplayFast.packedGroup 6 0x4ba00ec101030e1f0cb0785f6802f007c015801d132a01e4193801700b658c44519593031619949ac839f0e4a58e41e18419071615e4ab5405b803a007c015899500b602b4033c19d01a1016e00e801f002e00ac03c80c72bfa4eb408580b920b6019c0074017803a007c02d8017010e526494f85a3030a043c08080b71d51016e015801d00f2265400f84192bfa0344056401780da00ac00e80610056007403c8995003e0114001894d03ca0e144ab80b70172016c00b406d803a56542e6406782fe1d5cbf2401d803a000c015801f123617342bf8067002a05b415a890a80cf007c39b93eb0dc2058410280ac803b00ac00f85cb274a02b400a802301720c9c033816913b60f4c00e80b080430224022401f8056007c03f806c803f00840368079003e016cb1f406d80da007c2fb406d8042007cb7080788043020400f93ef002a008403e806c8103008400f808104e2050a040c015003e008403e842511620114040817701910206010842508863ed203ec7370e661cd422184250336349a010c01f27d60054007807d048a0ad42e5802080fb007c9f5801500db003c02f93ad014a01b203cc07d0029007e007805f00f2007c0408015274a0384007408180e2007e00f807f8b964e9407b401f80fe0c9c1f78079003e03d448d83850ba5007e03f83ef0e6e01e4387827f008a0d941e1808114fa0aac33f967f003e035464e808528460222042c97902aa0e6a040c0452a52022203fc079008a005418f839f274a01f4bbf80050afa15fc03f8193001e32741ac964d11de0e044bb407f884a110c9ac964d1c4d01f64ca818700f7166c4ab401f803e011203cc00302a201de00a8071800e0062037c941274901b69d282450315012e022802d12ee19fc22e4035812e1912016c00f005a012c01a4069892e5b4c0c640058b520014007405b8006265402d80618b9a246c863405b9d5207941c286450792020a02ad5e32d0215da017c757005d014e02880552ba2168469296310b4657dc00785cb008a1694029815b014206ec21c92e109c62aec0f48f75211a06f41e188d680ab0144b1885a3001e172c2d280532d9e1e22028d68100a2003c2e585a50b461cd433c805382b602840d484e31459014697f96890b3d013e27487c7098d0136280804502fa006c20183191b021fec42a93d529424d12025c0070375012667a8e36808f00fc0534043a33e5e9c2de404184e223ac1b88450806f001c2994031810209c41508a6f002a5b3c06940278062024a010d3a500bd005e74691970081005600a80372b920034391802a802b005408e80370372005c7fd4015804e061c00a811d006e168c0dc80c1008a3aa40838020808353347934015804e265400a867f006e06e4083811d2d16011200ac037023a3aa40138101006e06e408e81870306023ca9b912f00da53642c596cf016626547fc8015041a18c42e680370372047400b81e715f50056036806f1dd2010402180150d3a263a021c2a905321d443bb40419dda0ae434e8210804f047401381d1006e01140cc8161056a54a433f80c4804f04740ec8041006e00340118169004e28ca020c1d1006e0114007801102ee3eb201ec1dd0d862362019c5b9000616f200bc037008a07340b98bb9001e005c022803702ee00cc0288733000a017c00d840316e6243c8dd88c30e7e3094282872308521aaa00bc045006e05dc0928017030e00dc08e81d902823dfa019cc590eae003a00bc033024a005c01b8045177201341c78403003500ce01b8045039a06e42c68187008a00dc0bc811d03b23dfa00bc0170eb200dc022801700662ee200bc045001e16340c380170eca0fd402280370362013201bc00f006a00b60cf85a90375009e2d4802b0722003c00287228027141402484a50079001e0098007004e169420e802c804f004c20e8026800f001c20e8036804f001c01340378b56009a016c00713c61cdc00780370cea00b4020804502f2010c438886f10ea460c41e91bd0f72230440d8b4316762cac01f80c70d3212543c38403165e13dc2d48005167e0c0c02d8135281e06fc2678069038e11645a396332c722452021c00713c618644888b570b522d52020c007168100de003815e804f04840af4013807e001c00787530d62004a010d0811eba073c0d995f71ff5004e08b8b42800f00ac00985ab0036106c0038b990b4a16a42d58c13008a04d40078a070866006c2018c15122205e443a87b92ff606fa003c02b0036011400985ab058a003c219805b0b52106c20180b50b4a1d4401380e9000e008409a8e54800f01145058c3102f21864003826910e9009e05a800f086616a400d8403058a08cc0138b9d186e086c7404027801e10cc010809f1426014c6224021801e10cc4f98053173d004e009802b0036106c1628737001e008401380370eca0c24022805502fe10b47a84037808a006c201800f0b6600b409d816700821f9436483f900e100b63b2800e804f00840158045002600dc162800f2d66009c2d9802d0eca010606f813b2f020242016c5b30036106c39b800f24a60fe44b583612202032c4bb4027806e5acc010802b003601143a8841b08060b142da8853004e024c0b1813301be01540b283150e1a1404935872d10de14fc8b88cfb02964b8c0b84027801e1d9400940218056006c0228013006e)) (q (ReplayFast.packedGroup 5 0x2cc06781150b461674010801300d6014c0088663011a51d4ae782a30061004e00c8003002e46444ca8045249a19fc009402180be0064010924d038a2342010c5cb178d003600481a90032000c00b9191132a017c0228021001a19fc076961d055e0aac3e5829d0f9a437402180271196046c05e80550091008e229844f017e13a40194021801200640018385132a00841e486448043006400180172322265402f8045001a19fc009801b8b961e8a009c0fb0d86030a006c0190012000c1c28995001a172c32283c51d51003600c800900be173431f8003070a1e1c011400980be00640228003002e246c2ba81c7001214bc03286ab10f2085428385090e4613fc0b78057001a0e9466c80eb002605d40c396390f862b340038033005e006c276930f05ca0d4c58380470a9d006e1e1809b0082443c2f7820e8027006402f891b0aea0024297806509fe03ac3918cd900ae1c7c2838a79042a005c0019407008a07d401085ab000e006c30b8421004a145498085e90116004a012c0072ece09e4bf682270f7d008600c805f1236002403285750e46015c02286ab003f002c0bc81888013002400c805f123605a4b3a80170006501c0228cdb004607d400e842306424c4c1aa977e803b05a4011801919b634e4b3a80170006501c02f8045000e007c0f68357007a0ae40d540098032005c004803f000e033a004c01900be246c080817502d259d400481872ef202cc2c585a30023071c00c80450006005caf1802f0846004405088a905ca505c0e540098032017c48d9593132a05d40b49675038e15d40018017064200bc69c87230cd607b41ab800905721b0c4c38b068033006402f401b8ea2006a00cc0190042007400b8733000e29a400a802503b22c44391816d06aa29f4155804a804b001c01a80148043006400380210b5e061a010c019004205cc022800702ea00741eb8017027a058c0998407101e4cb2010c7650032265400e8017000e29a40c38ba1002a2a545dc8c330baa309428280bb03210076038801d004205ac00b81d9002a0d2c01580190e6619141d1802500c603fc7fc8a95030e0222015c021003a00541a5816b002e006412281a30c8a0f8c012806302c6037c026803a804b1cd433282c08043006400e801f8e661c8c0a98872803b0064003873303b2020a00bc017003a007c01593ad00ed007e00b801f02da00dc0b68737015a019c39b8021008a009433286db051a16da00ec01f003a02b40b6873700de007c00e80ad06aa05b41ac80751dbe005c299401d8042005c00e82450dd10086193831f0029007600e801703b2008200ec017132a040400e866500f6) (q (ReplayFast.packedGroup 3 0x5c02f800900024d6c00280890032017c0048001000a0114001881f02d200a4b3a8d3919b65a0400e8023098e014400f4005ac620182000c00900320034000800514fa5a04029804f21b10016006805f0032006c0b08c9d038a01741df80ed05560b7c0564001800a003402f8019008a002c0bc81891f7e1af47e2825d000203b403980591fd500060068019001200140d4800b000201140bc8ec70066000c00b80691bd6056c06e81a10072058a002c00d00be00640018017000a001c2e68015280e578cb4085770faa03ac073804508621b0c8cd400d803200342d28007030d003600c899502ea002400b800d030e) (ReplayFast.packedGroup 0 0xb40078019008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32690 : (runProg 6 (evenMask 217) (s32690,get4 s32690 0) p32690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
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
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h104 h110 h111 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32690 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z7457 u46 46) u110 110),(R u1 Z5 1)⟩,⟨Z895,(R (R Z4822 u78 78) u120 120),Z895,Z895⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5588 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2635,(R Z6800 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3778,(R (R Z7737 u46 46) u110 110),(R u65 Z206 65)⟩,⟨Z1079,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1079,Z1079⟩,⟨(R u4 Z1837 4),(R Z5668 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R (R Z6967 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4126,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5123 u32 32) u96 96) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z6178,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3003 57),Z7145,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z645,Z4478,Z645,Z645⟩,⟨Z1378,Z5362,Z1378,Z1378⟩,⟨Z2289,Z6515,Z2289,Z2289⟩,⟨Z3357,Z7298,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7510,(R u65 Z28 65)⟩,⟨Z941,(R Z4842 u78 78),Z941,Z941⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5608 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2679,Z6843,Z2679,Z2679⟩⟩,⟨⟨Z251,Z3830,(R Z7806 u104 104),Z251⟩,⟨Z1108,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R Z5770 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R (R (R Z7023 u46 46) u104 104) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,Z4266,Z464,Z464⟩,⟨(R u121 Z1268 121),Z5173,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z6254,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R Z7184 u46 46) u110 110),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z669,Z4587,Z669,Z669⟩,⟨Z1429,(R (R Z5436 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u111 Z2428 111),Z6646,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3422,Z7341,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3688,(R (R Z7584 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4885 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,(R (R Z5625 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2724 53),Z6901,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,⟨Z1127,(R Z5029 u79 79),Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,Z7061,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4426 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1311,(R (R Z5239 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2214 u47 47),(R Z6326 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z7221 u104 104),(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4740 u78 78) u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1475,(R (R Z5518 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u64 Z2471 64),Z6734,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3472,(R Z7386 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R (R Z7663 u46 46) u110 110),(R u68 Z165 68)⟩,⟨Z1023,(R (R Z4917 u79 79) u120 120),Z1023,Z1023⟩,⟨Z1803,(R (R Z5641 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2744 117),Z6924,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3994 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1166,(R (R Z5089 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2032,Z6062,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7089 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4452 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1339 u122 122),(R Z5309 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2264,Z6402,Z2264,Z2264⟩,⟨(R u64 Z3275 64),(R Z7259 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z811,(R Z4769 u78 78),Z811,Z811⟩,⟨Z1509,(R Z5555 u120 120),Z1509,Z1509⟩,⟨Z2581,Z6767,Z2581,Z2581⟩,⟨Z3539,Z7425,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R (R Z7464 u46 46) u110 110),(R u1 Z13 1)⟩,⟨Z903,(R (R (R Z4828 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨Z1566,(R (R Z5592 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2658,(R (R Z6814 u46 46) u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3786,(R (R Z7750 u46 46) u110 110),(R u65 Z213 65)⟩,⟨Z1088,(R Z4978 u79 79),Z1088,Z1088⟩,⟨(R u68 Z1854 68),(R Z5683 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),(R (R Z6978 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4150,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5127,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3013 57),(R Z7161 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4494,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1390 u123 123),(R Z5413 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2293,(R Z6546 u104 104),Z2293,Z2293⟩,⟨Z3376,Z7302,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7522,(R u65 Z32 65)⟩,⟨Z958,(R Z4852 u78 78),Z958,Z958⟩,⟨(R u1 Z1663 1),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2701,(R (R Z6865 u46 46) u110 110),Z2701,Z2701⟩⟩,⟨⟨(R Z275 u78 78),Z3839,(R Z7821 u104 104),(R Z275 u78 78)⟩,⟨Z1115,(R (R Z4998 u79 79) u120 120),Z1115,Z1115⟩,⟨Z1937,(R Z5798 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z7038,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4290,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5189 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z6270 u104 104),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7193,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4650,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1441 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 Z2433 111),(R Z6666 u104 104),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3430,(R Z7356 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,(R (R Z7601 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4891 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,(R (R Z5629 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z6905,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨Z1135,(R Z5035 u79 79),Z1135,Z1135⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z7068,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4432 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1316,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1316,Z1316⟩,⟨(R u111 Z2220 111),(R (R Z6336 u46 46) u110 110),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3211,Z7229,Z3211,Z3211⟩⟩,⟨⟨Z759,(R (R Z4744 u78 78) u79 79),Z759,Z759⟩,⟨Z1485,Z5525,Z1485,Z1485⟩,⟨(R (R Z2476 u46 46) u47 47),Z6739,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3493,Z7399,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,(R (R Z7683 u46 46) u110 110),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z4938 u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1815,(R (R Z5645 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R (R Z6928 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4002 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,Z5103,Z1178,Z1178⟩,⟨Z2042,Z6106,Z2042,Z2042⟩,⟨(R u57 Z2948 57),Z7108,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨Z2270,(R Z6426 u104 104),Z2270,Z2270⟩,⟨(R u64 Z3285 64),(R Z7266 u104 104),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1519,Z5563,Z1519,Z1519⟩,⟨Z2598,Z6774,Z2598,Z2598⟩,⟨Z3545,Z7434,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7479 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z914,(R (R (R Z4832 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨Z1570,(R (R Z5597 u32 32) u96 96),Z1570,Z1570⟩,⟨(R Z2665 u123 123),Z6824,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z225,Z3792,(R (R Z7759 u46 46) u110 110),Z225⟩,⟨Z1098,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5697,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R (R Z6997 u46 46) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R (R Z4202 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5134 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z6218 u46 46) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3062,Z7174,Z3062,Z3062⟩⟩,⟨⟨Z654,Z4514,Z654,Z654⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6578 u104 104),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3384,(R (R Z7316 u46 46) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R (R Z7527 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,(R Z4867 u78 78),Z967,Z967⟩,⟨(R u65 Z1698 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2714 u120 120),(R (R Z6879 u46 46) u110 110),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3861,(R (R Z7844 u46 46) u110 110),(R Z280 u78 78)⟩,⟨Z1119,(R Z5005 u79 79),Z1119,Z1119⟩,⟨Z1947,(R Z5834 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2847 117),Z7046,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z492 u78 78),Z4311,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1282,Z5215,Z1282,Z1282⟩,⟨(R Z2186 u122 122),Z6286,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7198 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z710,Z4726,Z710,Z710⟩,⟨(R Z1446 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2441 111),Z6715,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3462,(R Z7364 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R (R Z7639 u46 46) u110 110),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4898 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,(R (R Z5633 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3890,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,(R (R Z5047 u79 79) u120 120),Z1153,Z1153⟩,⟨(R Z2001 u47 47),(R Z6006 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2922 57),Z7073,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4438 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1322,Z5247,Z1322,Z1322⟩,⟨(R u111 Z2228 111),Z6358,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u111 Z3257 111),(R (R Z7234 u46 46) u110 110),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z780,(R (R Z4749 u78 78) u79 79),Z780,Z780⟩,⟨Z1497,Z5532,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6744 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R (R Z7407 u46 46) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3738,(R Z7699 u104 104),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z4952 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩,⟨⟨(R Z384 u104 104),(R Z4026 u78 78),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1182,(R (R Z5115 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2052,Z6126,Z2052,Z2052⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4462 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,(R (R Z5344 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2278,Z6462,Z2278,Z2278⟩,⟨Z3333,(R (R Z7274 u46 46) u110 110),Z3333,Z3333⟩⟩,⟨⟨Z864,(R Z4799 u78 78),Z864,Z864⟩,⟨Z1533,Z5570,Z1533,Z1533⟩,⟨(R Z2607 u122 122),Z6784,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3563,Z7444,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,Z7504,(R u65 Z23 65)⟩,⟨Z926,(R (R (R Z4836 u32 32) u78 78) u96 96),Z926,Z926⟩,⟨Z1590,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1590,Z1590⟩,⟨Z2669,(R (R Z6835 u46 46) u110 110),Z2669,Z2669⟩⟩,⟨⟨Z243,Z3805,(R (R (R Z7783 u46 46) u104 104) u110 110),Z243⟩,⟨Z1103,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1103,Z1103⟩,⟨(R u117 Z1903 117),(R Z5728 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z7007,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z452,(R Z4238 u120 120),Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5153 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6238,Z2151,Z2151⟩,⟨(R u64 Z3071 64),Z7179,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z660,Z4570,Z660,Z660⟩,⟨Z1418,(R (R Z5432 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u111 Z2332 111),Z6610,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,Z7567,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z4876 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1712,Z1712⟩,⟨(R Z2718 u120 120),Z6889,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z303,Z3874,Z303,Z303⟩,⟨Z1123,(R Z5011 u79 79),Z1123,Z1123⟩,⟨Z1957,(R Z5859 u120 120),Z1957,Z1957⟩,⟨Z2869,Z7053,Z2869,Z2869⟩⟩,⟨⟨Z515,(R (R Z4421 u32 32) u96 96),Z515,Z515⟩,⟨Z1302,(R (R Z5235 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2191,Z6306,Z2191,Z2191⟩,⟨Z3158,(R (R Z7211 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z717,(R (R Z4736 u78 78) u79 79),Z717,Z717⟩,⟨Z1471,(R (R Z5514 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z6725 u104 104),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3467,(R (R Z7379 u46 46) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,Z7647,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R (R Z5637 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z6917,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3982 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1160,(R (R Z5060 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2018 111),Z6034,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4445 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,(R Z5288 u120 120),Z1331,Z1331⟩,⟨Z2243,Z6374,Z2243,Z2243⟩,⟨(R u64 Z3267 64),Z7248,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4756 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1505,Z5540,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6755,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R (R Z7419 u46 46) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3762,(R (R (R Z7719 u46 46) u104 104) u110 110),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z4957 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5654,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u32 32),(R (R Z5119 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),(R Z6146 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z7129,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z603,(R (R Z4467 u32 32) u96 96),Z603,Z603⟩,⟨Z1370,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1370,Z1370⟩,⟨Z2282,Z6486,Z2282,Z2282⟩,⟨Z3351,(R (R Z7283 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z882,(R Z4812 u78 78),Z882,Z882⟩,⟨(R Z1548 u96 96),(R Z5582 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2611 u122 122),Z6791,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3572,Z7448,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z7459,(R u1 Z7 1)⟩,⟨Z897,(R Z4825 u78 78),Z897,Z897⟩,⟨Z1553,(R (R Z5589 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2639,Z6801,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3780,Z7739,(R u65 Z207 65)⟩,⟨Z1081,(R Z4972 u79 79),Z1081,Z1081⟩,⟨(R u4 Z1838 4),Z5671,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z6972,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4137 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1209,(R (R Z5124 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2112 121),Z6185,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3010 57),(R (R Z7148 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4482,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1379,Z5381,Z1379,Z1379⟩,⟨Z2290,(R (R Z6518 u46 46) u110 110),Z2290,Z2290⟩,⟨Z3359,Z7299,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7516 u104 104),(R u65 Z29 65)⟩,⟨Z947,(R Z4843 u78 78),Z947,Z947⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5609 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2680,(R (R Z6844 u46 46) u110 110),Z2680,Z2680⟩⟩,⟨⟨Z258,Z3833,(R (R Z7808 u46 46) u110 110),Z258⟩,⟨Z1110,(R Z4991 u79 79),Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z5773,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R (R Z7027 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z466,Z4272,Z466,Z466⟩,⟨(R u121 Z1270 121),(R Z5174 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z6256,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7190,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4630,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1430,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1430,Z1430⟩,⟨(R u111 Z2429 111),(R Z6654 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3424,Z7344,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3690,Z7586,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R Z4887 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1734,(R (R Z5626 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u53 Z2725 53),Z6902,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z323,Z3879,Z323,Z323⟩,⟨Z1128,(R (R Z5032 u79 79) u120 120),Z1128,Z1128⟩,⟨(R (R Z1974 u104 104) u110 110),Z5962,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u64 Z2879 64),(R Z7062 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4428 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1313,(R (R Z5240 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2215 u47 47),Z6329,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7223 u46 46) u110 110),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4741 u78 78) u79 79),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1476,(R (R Z5519 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2472,Z6736,Z2472,Z2472⟩,⟨Z3488,(R (R Z7388 u46 46) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R (R Z7669 u46 46) u110 110),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z4922 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R (R Z5642 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6925,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1172,Z5090,Z1172,Z1172⟩,⟨Z2033,Z6074,Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7095,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1340 u122 122),(R (R Z5314 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2267,Z6414,Z2267,Z2267⟩,⟨(R u64 Z3276 64),(R (R Z7261 u46 46) u110 110),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1510,Z5557,Z1510,Z1510⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,⟨Z3540,Z7426,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R Z7468 u104 104),(R u1 Z14 1)⟩,⟨Z908,(R (R (R Z4829 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨Z1567,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1567,Z1567⟩,⟨(R Z2660 u123 123),Z6820,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R Z7754 u104 104),(R u65 Z214 65)⟩,⟨Z1090,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R Z5689 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z6988 u46 46) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4162,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u120 120),Z5128,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2121 121),(R Z6210 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),(R (R Z7163 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4498 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1391 u123 123),(R Z5414 u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2294,Z6550,Z2294,Z2294⟩,⟨Z3378,(R (R Z7303 u46 46) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7523,(R u65 Z33 65)⟩,⟨Z961,(R (R Z4855 u78 78) u120 120),Z961,Z961⟩,⟨(R u65 Z1689 65),(R (R Z5614 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2706,(R (R (R Z6870 u46 46) u104 104) u110 110),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),Z3840,(R (R Z7823 u46 46) u110 110),(R Z276 u78 78)⟩,⟨Z1116,(R Z4999 u79 79),Z1116,Z1116⟩,⟨Z1943,(R Z5812 u120 120),Z1943,Z1943⟩,⟨(R u117 Z2844 117),Z7041,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4296,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6273,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7194,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z706,(R Z4658 u120 120),Z706,Z706⟩,⟨(R Z1442 u96 96),Z5443,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u111 Z2435 111),(R (R Z6674 u46 46) u110 110),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3451,Z7357,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,(R (R (R Z7619 u46 46) u104 104) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4894 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1749,(R (R Z5630 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u53 Z2729 53),Z6907,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3883,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1137,(R (R Z5038 u79 79) u120 120),Z1137,Z1137⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7070,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R (R Z4434 u32 32) u96 96),Z546,Z546⟩,⟨Z1317,(R (R Z5244 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u111 Z2222 111),Z6342,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3216 64),Z7230,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z760,(R (R Z4745 u78 78) u79 79),Z760,Z760⟩,⟨Z1487,(R Z5528 u120 120),Z1487,Z1487⟩,⟨(R u111 Z2487 111),Z6740,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3495,Z7400,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3733,(R Z7691 u104 104),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1816,(R (R Z5646 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2750 117),Z6934,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4006 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,Z5105,Z1179,Z1179⟩,⟨Z2044,Z6110,Z2044,Z2044⟩,⟨(R u57 Z2949 57),Z7109,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4457 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1349,(R (R Z5340 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2271,(R (R Z6434 u46 46) u110 110),Z2271,Z2271⟩,⟨Z3317,Z7267,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),(R Z4787 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1520,Z5564,Z1520,Z1520⟩,⟨Z2599,(R (R Z6775 u46 46) u110 110),Z2599,Z2599⟩,⟨Z3546,Z7435,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7484 u46 46) u110 110),(R u65 Z20 65)⟩,⟨Z915,(R (R (R Z4833 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨Z1571,(R (R Z5599 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2666,(R (R Z6825 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3800,(R (R Z7764 u46 46) u110 110),Z228⟩,⟨Z1100,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R Z5704 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2805 u120 120),(R Z7003 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z440,Z4206,Z440,Z440⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z6220 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3064 64),Z7176,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z655,Z4522,Z655,Z655⟩,⟨Z1397,Z5424,Z1397,Z1397⟩,⟨(R (R Z2319 u46 46) u47 47),Z6581,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3385,(R (R Z7328 u46 46) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R (R Z7535 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,(R Z4869 u78 78),Z968,Z968⟩,⟨(R u65 Z1700 65),(R (R Z5618 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),Z6884,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1120,(R (R Z5008 u79 79) u120 120),Z1120,Z1120⟩,⟨(R Z1948 u46 46),Z5838,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),(R Z7047 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,(R (R Z4318 u32 32) u96 96),Z493,Z493⟩,⟨Z1288,(R (R Z5222 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z6294,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z711,(R (R Z4733 u78 78) u79 79),Z711,Z711⟩,⟨Z1447,(R (R Z5511 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 Z2444 111),Z6716,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3463,Z7365,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3716,Z7641,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z4899 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1762,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1762,Z1762⟩,⟨(R u53 Z2736 53),(R Z6911 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3974 u78 78) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1155,(R Z5048 u79 79),Z1155,Z1155⟩,⟨(R Z2002 u47 47),(R (R Z6014 u46 46) u110 110),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7076 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4442 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1325,Z5251,Z1325,Z1325⟩,⟨(R u111 Z2233 111),Z6362,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7236,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4750 u78 78) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1498,Z5535,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6748,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3739,(R (R Z7701 u46 46) u110 110),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z6939,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z4038 u78 78),Z387,Z387⟩,⟨Z1186,(R (R Z5116 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2055,Z6130,Z2055,Z2055⟩,⟨(R u57 Z2953 57),Z7119,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4464 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1366,(R (R Z5345 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2279,(R Z6470 u104 104),Z2279,Z2279⟩,⟨Z3337,(R Z7278 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z873,(R (R (R Z4800 u32 32) u78 78) u96 96),Z873,Z873⟩,⟨Z1535,Z5571,Z1535,Z1535⟩,⟨(R Z2608 u122 122),(R Z6787 u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7506 u104 104),(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z4837 u32 32) u78 78) u96 96),Z935,Z935⟩,⟨Z1592,(R (R Z5605 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2671,Z6839,Z2671,Z2671⟩⟩,⟨⟨Z248,Z3806,(R Z7797 u104 104),Z248⟩,⟨Z1104,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),Z1104,Z1104⟩,⟨(R u117 Z1905 117),(R Z5734 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),(R Z7010 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨(R u57 Z1250 57),Z5158,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2156,Z6242,Z2156,Z2156⟩,⟨Z3072,Z7180,Z3072,Z3072⟩⟩,⟨⟨Z663,(R Z4574 u120 120),Z663,Z663⟩,⟨(R Z1419 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2334 111),(R (R Z6614 u46 46) u110 110),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3413,Z7335,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R (R Z7574 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4879 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1718,(R (R Z5622 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u53 Z2721 53),Z6892,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3875,Z304,Z304⟩,⟨Z1124,(R Z5014 u79 79),Z1124,Z1124⟩,⟨Z1969,Z5862,Z1969,Z1969⟩,⟨(R u64 Z2874 64),Z7056,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z517,(R (R Z4422 u32 32) u96 96),Z517,Z517⟩,⟨Z1305,(R (R Z5236 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2198,Z6310,Z2198,Z2198⟩,⟨(R u64 Z3171 64),Z7213,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z719,(R (R Z4737 u78 78) u79 79),Z719,Z719⟩,⟨Z1472,(R (R Z5515 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R Z6727 u46 46) u110 110),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3469,Z7381,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3722,(R (R Z7648 u46 46) u110 110),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4907 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R Z5638 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z6920,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3984 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,Z5061,Z1161,Z1161⟩,⟨(R u111 Z2021 111),Z6038,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2939 121),Z7083,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4446 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1336 u122 122),(R Z5294 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2245,(R Z6378 u104 104),Z2245,Z2245⟩,⟨(R u64 Z3269 64),(R Z7251 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4761 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1506,Z5542,Z1506,Z1506⟩,⟨Z2560,Z6757,Z2560,Z2560⟩,⟨Z3533,Z7421,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3763,(R (R Z7723 u46 46) u110 110),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),(R Z4958 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5657,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z6944,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1205,(R (R Z5120 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R (R Z6154 u46 46) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),(R Z7131 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z609,(R (R Z4468 u32 32) u96 96),Z609,Z609⟩,⟨Z1372,(R (R Z5349 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2284,Z6494,Z2284,Z2284⟩,⟨Z3352,(R (R Z7288 u46 46) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R (R Z4813 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5583 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3574,(R (R Z7449 u46 46) u110 110),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3582,Z7461,(R u1 Z9 1)⟩,⟨Z899,(R (R (R Z4826 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨Z1564,(R (R Z5590 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2646,(R (R Z6802 u46 46) u110 110),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3782,(R Z7742 u104 104),(R u65 Z208 65)⟩,⟨Z1082,(R (R Z4975 u79 79) u120 120),Z1082,Z1082⟩,⟨(R u68 Z1848 68),(R Z5676 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),Z6973,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4138 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1211,(R (R Z5125 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2115 121),Z6187,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3011 57),(R (R Z7154 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4486,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1384,Z5394,Z1384,Z1384⟩,⟨Z2291,Z6538,Z2291,Z2291⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R (R Z7518 u46 46) u110 110),(R u65 Z30 65)⟩,⟨Z954,(R (R Z4845 u78 78) u120 120),Z954,Z954⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5610 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2691,(R (R Z6852 u46 46) u110 110),Z2691,Z2691⟩⟩,⟨⟨Z264,Z3835,(R (R Z7813 u46 46) u110 110),Z264⟩,⟨Z1113,(R Z4992 u79 79),Z1113,Z1113⟩,⟨Z1919,(R Z5785 u120 120),Z1919,Z1919⟩,⟨(R u53 Z2821 53),(R (R Z7032 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5176,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z6258,Z2164,Z2164⟩,⟨(R (R Z3102 u122 122) u123 123),Z7191,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4634 u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1435,(R (R Z5440 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u111 Z2430 111),(R (R (R Z6657 u46 46) u104 104) u110 110),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3425,(R Z7347 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3691,(R (R Z7593 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R Z4889 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,(R (R Z5627 u32 32) u96 96),Z1738,Z1738⟩,⟨(R u53 Z2726 53),Z6903,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3880,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1129,(R Z5033 u79 79),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z5966,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2914 57),Z7063,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z543,(R (R Z4429 u32 32) u96 96),Z543,Z543⟩,⟨Z1314,(R (R Z5241 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u111 Z2216 111),Z6330,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),Z7227,(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4742 u78 78) u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1479,(R (R Z5520 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u64 Z2473 64),Z6737,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3489,(R (R Z7393 u46 46) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,(R (R (R Z7674 u46 46) u104 104) u110 110),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1813,Z1813⟩,⟨(R u117 Z2747 117),(R Z6926 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,Z5095,Z1176,Z1176⟩,⟨Z2038,(R Z6078 u104 104),Z2038,Z2038⟩,⟨(R u121 Z2944 121),(R (R Z7103 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1341,(R (R Z5327 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2268,Z6418,Z2268,Z2268⟩,⟨(R u64 Z3278 64),Z7263,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4777 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1517,Z5559,Z1517,Z1517⟩,⟨Z2583,Z6770,Z2583,Z2583⟩,⟨Z3542,(R Z7428 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R (R Z7470 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z911,(R (R (R Z4830 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨Z1568,(R (R Z5595 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2661 u123 123),Z6821,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R (R (R Z7755 u46 46) u104 104) u110 110),(R u65 Z218 65)⟩,⟨Z1093,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1860 68),(R Z5694 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6992,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4166,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5129,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z6211 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R (R Z7168 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4500 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1392 u123 123),Z5417,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2295,(R (R Z6554 u46 46) u110 110),Z2295,Z2295⟩,⟨Z3380,Z7308,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7525 u104 104),(R u65 Z34 65)⟩,⟨Z964,(R Z4857 u78 78),Z964,Z964⟩,⟨(R u65 Z1692 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2707,(R Z6872 u104 104),Z2707,Z2707⟩⟩,⟨⟨Z277,Z3841,(R (R (R Z7833 u46 46) u104 104) u110 110),Z277⟩,⟨Z1117,(R Z5001 u79 79),Z1117,Z1117⟩,⟨(R Z1945 u46 46),(R Z5813 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),Z7042,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z490,Z4302,Z490,Z490⟩,⟨(R u121 Z1279 121),(R Z5204 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6278 u46 46) u110 110),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7195,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z707,(R Z4680 u120 120),Z707,Z707⟩,⟨(R Z1443 u96 96),Z5493,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 Z2438 111),Z6682,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3456,(R (R Z7358 u46 46) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,Z7633,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4895 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1755,(R (R Z5631 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u53 Z2731 53),Z6908,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3885,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1146,(R Z5042 u79 79),Z1146,Z1146⟩,⟨Z1987,Z5990,Z1987,Z1987⟩,⟨(R u57 Z2920 57),Z7071,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4436 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1319,(R (R Z5245 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨(R u64 Z3218 64),(R Z7232 u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z762,(R (R Z4746 u78 78) u79 79),Z762,Z762⟩,⟨Z1495,Z5529,Z1495,Z1495⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6742 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3498,Z7401,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3735,(R (R Z7693 u46 46) u110 110),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R (R Z4948 u79 79) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1817,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1817,Z1817⟩,⟨(R u117 Z2751 117),Z6936,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4010 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,Z5107,Z1180,Z1180⟩,⟨Z2046,Z6114,Z2046,Z2046⟩,⟨(R u57 Z2950 57),(R Z7112 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4458 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,(R (R Z5342 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2274,Z6442,Z2274,Z2274⟩,⟨Z3319,(R (R Z7268 u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),(R Z4793 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1521 u32 32),Z5565,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2602,Z6781,Z2602,Z2602⟩,⟨Z3547,(R Z7438 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7501,(R u65 Z21 65)⟩,⟨Z916,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z916,Z916⟩,⟨Z1572,(R (R Z5600 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2667,Z6827,Z2667,Z2667⟩⟩,⟨⟨Z237,Z3801,(R (R Z7772 u46 46) u110 110),Z237⟩,⟨Z1101,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1101,Z1101⟩,⟨(R u53 Z1885 53),Z5707,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z7004,Z2806,Z2806⟩⟩,⟨⟨Z446,Z4222,Z446,Z446⟩,⟨(R u57 Z1239 57),Z5138,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z6226,Z2131,Z2131⟩,⟨(R u64 Z3069 64),Z7177,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z657,Z4554,Z657,Z657⟩,⟨Z1398,Z5429,Z1398,Z1398⟩,⟨(R Z2320 u46 46),Z6594,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,Z7332,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3679,(R (R Z7542 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,(R (R Z4872 u78 78) u120 120),Z969,Z969⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2716,Z6885,Z2716,Z2716⟩⟩,⟨⟨Z301,Z3868,Z301,Z301⟩,⟨Z1121,(R Z5009 u79 79),Z1121,Z1121⟩,⟨(R Z1949 u46 46),(R Z5839 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2865,Z7048,Z2865,Z2865⟩⟩,⟨⟨Z512,(R (R Z4369 u32 32) u96 96),Z512,Z512⟩,⟨Z1299,Z5228,Z1299,Z1299⟩,⟨(R (R Z2188 u110 110) u122 122),Z6298,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7204,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z713,(R (R Z4734 u78 78) u79 79),Z713,Z713⟩,⟨Z1469,(R (R Z5512 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6719,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3464,(R (R Z7366 u46 46) u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,Z7643,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1763,(R (R Z5635 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u117 Z2737 117),(R (R Z6913 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3976 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1157,(R (R Z5052 u79 79) u120 120),Z1157,Z1157⟩,⟨(R Z2003 u47 47),(R (R Z6016 u46 46) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),Z7077,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4443 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,Z5259,Z1326,Z1326⟩,⟨(R Z2239 u123 123),Z6366,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3265 64),(R Z7242 u104 104),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4754 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1499,(R Z5538 u120 120),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6749,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,Z7413,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z175,Z3741,(R (R Z7708 u46 46) u110 110),Z175⟩,⟨(R u117 Z1062 117),(R Z4954 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z6940 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4047 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,(R (R Z5117 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2056,Z6134,Z2056,Z2056⟩,⟨(R u57 Z2954 57),(R Z7122 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z599,(R (R Z4465 u32 32) u96 96),Z599,Z599⟩,⟨Z1367,(R (R Z5346 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2280,Z6474,Z2280,Z2280⟩,⟨Z3339,(R (R (R Z7279 u46 46) u104 104) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z877,(R Z4806 u78 78),Z877,Z877⟩,⟨Z1544,(R Z5573 u120 120),Z1544,Z1544⟩,⟨Z2609,Z6788,Z2609,Z2609⟩,⟨Z3568,Z7446,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7507,(R u65 Z25 65)⟩,⟨Z938,(R Z4838 u78 78),Z938,Z938⟩,⟨Z1594,(R (R Z5606 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2677,Z6840,Z2677,Z2677⟩⟩,⟨⟨Z249,Z3809,(R (R Z7799 u46 46) u110 110),Z249⟩,⟨Z1105,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5739 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R (R Z7012 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,(R (R Z4261 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1251 57),Z5163,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2157 u46 46),Z6246,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3098,Z7181,Z3098,Z3098⟩⟩,⟨⟨Z664,(R Z4576 u120 120),Z664,Z664⟩,⟨(R Z1420 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2336 111),(R Z6630 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3417,(R Z7337 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,Z7576,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4882 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,(R (R Z5623 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u53 Z2722 53),(R Z6895 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨Z1125,(R Z5020 u79 79),Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5864 u120 120),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u64 Z2876 64),Z7058,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z518,(R (R Z4423 u32 32) u96 96),Z518,Z518⟩,⟨Z1308,(R (R Z5237 u32 32) u96 96),Z1308,Z1308⟩,⟨(R Z2210 u47 47),Z6318,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3173 64),Z7215,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z722,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z722,Z722⟩,⟨Z1473,(R (R Z5516 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6732,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3470,(R Z7383 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3724,Z7650,(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z6922,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3986 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1163,Z5066,Z1163,Z1163⟩,⟨(R u111 Z2023 111),Z6042,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2940 121),Z7084,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4449 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1337 u122 122),Z5297,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2248,(R (R Z6386 u46 46) u110 110),Z2248,Z2248⟩,⟨(R u64 Z3270 64),(R (R Z7253 u46 46) u110 110),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4764 u78 78) u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1507,(R Z5547 u120 120),Z1507,Z1507⟩,⟨Z2573,(R (R Z6760 u46 46) u110 110),Z2573,Z2573⟩,⟨Z3534,Z7423,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3775,(R (R Z7728 u46 46) u110 110),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z4959 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5659 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z6953 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2091 57),Z6170,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3001 57),(R (R Z7133 u46 46) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z615,Z4470,Z615,Z615⟩,⟨Z1373,(R (R Z5350 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2285,Z6498,Z2285,Z2285⟩,⟨Z3353,Z7295,Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z4816 u78 78),Z887,Z887⟩,⟨(R (R Z1550 u78 78) u96 96),Z5586,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,Z6796,Z2623,Z2623⟩,⟨Z3575,(R Z7455 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R Z7462 u104 104),(R u1 Z12 1)⟩,⟨Z901,(R (R (R Z4827 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨Z1565,(R (R Z5591 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2649,Z6804,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3783,(R (R Z7744 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1087,(R Z4977 u79 79),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z5677,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2784 117),(R Z6976 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4142,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R (R Z5126 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2117 121),Z6194,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3012 57),(R (R (R Z7159 u46 46) u104 104) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4490,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1389 u123 123),Z5402,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2292,Z6542,Z2292,Z2292⟩,⟨Z3375,(R Z7301 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7520,(R u65 Z31 65)⟩,⟨Z956,(R Z4848 u78 78),Z956,Z956⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5611 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2694,(R (R Z6859 u46 46) u110 110),Z2694,Z2694⟩⟩,⟨⟨Z270,Z3837,(R (R (R Z7819 u46 46) u104 104) u110 110),Z270⟩,⟨Z1114,(R Z4995 u79 79),Z1114,Z1114⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7037,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z482,Z4286,Z482,Z482⟩,⟨(R u121 Z1274 121),Z5185,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z6260,Z2166,Z2166⟩,⟨(R (R Z3104 u122 122) u128 128),Z7192,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4638,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1436,(R (R Z5441 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u111 Z2432 111),(R (R (R Z6658 u46 46) u104 104) u110 110),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3427,(R (R Z7349 u46 46) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R Z7599 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4890 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1743,Z1743⟩,⟨(R u53 Z2727 53),Z6904,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3881,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1134,(R Z5034 u79 79),Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),Z5970,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z7064 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4430 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1315,(R (R Z5242 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2219,(R (R Z6334 u46 46) u110 110),Z2219,Z2219⟩,⟨(R (R Z3208 u110 110) u128 128),Z7228,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4743 u78 78) u79 79),Z758,Z758⟩,⟨Z1481,Z5521,Z1481,Z1481⟩,⟨(R u64 Z2474 64),Z6738,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3491,Z7398,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3730,(R (R Z7678 u46 46) u110 110),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R (R Z4933 u79 79) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,(R (R Z5644 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6927,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,(R (R Z5102 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2040,(R (R Z6086 u46 46) u110 110),Z2040,Z2040⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7107,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,(R Z5336 u120 120),Z1346,Z1346⟩,⟨Z2269,Z6422,Z2269,Z2269⟩,⟨(R u64 Z3281 64),Z7265,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4780 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,(R Z5562 u120 120),Z1518,Z1518⟩,⟨Z2585,(R Z6773 u104 104),Z2585,Z2585⟩,⟨Z3543,(R (R Z7430 u46 46) u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R (R (R Z7475 u46 46) u104 104) u110 110),(R u1 Z16 1)⟩,⟨Z913,(R (R (R Z4831 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨Z1569,(R (R Z5596 u32 32) u96 96),Z1569,Z1569⟩,⟨(R Z2663 u123 123),(R Z6823 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3791,(R Z7757 u104 104),(R u65 Z219 65)⟩,⟨Z1097,(R (R (R Z4981 u32 32) u79 79) u96 96),Z1097,Z1097⟩,⟨(R u68 Z1864 68),Z5696,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R Z6995 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4178,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5131,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z6213,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z7173,Z3052,Z3052⟩⟩,⟨⟨Z653,Z4502,Z653,Z653⟩,⟨(R Z1393 u123 123),(R (R Z5418 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6556 u46 46) u110 110),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3382,(R Z7314 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,Z7526,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R (R Z4864 u78 78) u120 120),Z966,Z966⟩,⟨(R u65 Z1694 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2713 u120 120),(R (R Z6874 u46 46) u110 110),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3854,(R (R (R Z7838 u46 46) u104 104) u110 110),(R Z279 u78 78)⟩,⟨Z1118,(R Z5002 u79 79),Z1118,Z1118⟩,⟨(R Z1946 u46 46),(R Z5833 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2846 117),Z7044,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z491 u78 78),Z4309,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6280 u46 46) u110 110),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7196 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z708,Z4682,Z708,Z708⟩,⟨(R Z1445 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2439 111),(R (R Z6694 u46 46) u110 110),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3458,Z7360,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3712,(R Z7637 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4896 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1760,(R (R Z5632 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u53 Z2732 53),Z6909,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1151,(R Z5044 u79 79),Z1151,Z1151⟩,⟨(R Z1998 u47 47),Z5998,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2921 57),Z7072,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4437 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1320,(R (R Z5246 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u111 Z2226 111),Z6354,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z3237 u47 47),Z7233,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4748 u78 78) u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1496,Z5531,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6743,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R Z7405 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3737,Z7695,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4951 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6937,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4014 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,Z5108,Z1181,Z1181⟩,⟨Z2047,Z6122,Z2047,Z2047⟩,⟨(R u57 Z2951 57),(R (R Z7114 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4461 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R Z5343 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2276,Z6450,Z2276,Z2276⟩,⟨Z3331,(R Z7272 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z859,(R (R Z4795 u78 78) u120 120),Z859,Z859⟩,⟨Z1531,(R Z5568 u120 120),Z1531,Z1531⟩,⟨Z2605,Z6783,Z2605,Z2605⟩,⟨Z3550,(R (R Z7440 u46 46) u110 110),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7502,(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z4835 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1573,(R (R Z5601 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2668,Z6830,Z2668,Z2668⟩⟩,⟨⟨Z242,Z3803,(R (R Z7778 u46 46) u110 110),Z242⟩,⟨Z1102,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1102,Z1102⟩,⟨(R u117 Z1900 117),(R Z5713 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),(R (R Z7005 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z447,Z4226,Z447,Z447⟩,⟨(R u57 Z1242 57),Z5146,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨(R u64 Z3070 64),Z7178,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z658,Z4566,Z658,Z658⟩,⟨(R Z1415 u32 32),(R (R Z5431 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2321 u47 47),(R Z6606 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3388,Z7333,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3680,(R (R (R Z7553 u46 46) u104 104) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z4874 u78 78),Z970,Z970⟩,⟨Z1706,(R (R Z5620 u32 32) u96 96),Z1706,Z1706⟩,⟨(R Z2717 u120 120),Z6886,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨Z1122,(R Z5010 u79 79),Z1122,Z1122⟩,⟨(R Z1950 u46 46),(R Z5843 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u64 Z2868 64),(R (R Z7049 u46 46) u110 110),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z514,(R (R Z4370 u32 32) u96 96),Z514,Z514⟩,⟨Z1300,(R Z5231 u120 120),Z1300,Z1300⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7209 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z716,(R (R Z4735 u78 78) u79 79),Z716,Z716⟩,⟨Z1470,(R (R Z5513 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6722,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3465,(R (R Z7373 u46 46) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R Z7646 u104 104),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4901 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1764,(R (R Z5636 u32 32) u96 96),Z1764,Z1764⟩,⟨(R u117 Z2738 117),Z6915,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1158,(R (R Z5053 u79 79) u120 120),Z1158,Z1158⟩,⟨(R u111 Z2014 111),Z6022,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2928 57),(R (R Z7078 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4444 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R u64 Z3266 64),(R (R Z7244 u46 46) u110 110),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1500,Z5539,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6752,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z7417 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3756,(R (R Z7714 u46 46) u110 110),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4955 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z6941,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4066 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,(R (R Z5118 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R (R Z7124 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z602,(R (R Z4466 u32 32) u96 96),Z602,Z602⟩,⟨Z1368,(R (R Z5347 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2281,(R (R Z6478 u46 46) u110 110),Z2281,Z2281⟩,⟨Z3341,(R Z7281 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z879,(R Z4811 u78 78),Z879,Z879⟩,⟨(R (R Z1547 u78 78) u96 96),Z5574,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2610 u122 122),(R (R Z6789 u46 46) u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3570,(R Z7447 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7508 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z940,(R Z4841 u78 78),Z940,Z940⟩,⟨Z1597,(R (R Z5607 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2678,(R Z6842 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z250,Z3823,(R (R (R Z7804 u46 46) u104 104) u110 110),Z250⟩,⟨Z1107,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R Z5748 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R (R Z7018 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z462,(R (R Z4262 u32 32) u96 96),Z462,Z462⟩,⟨(R u121 Z1265 121),Z5169,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2159 u46 46),Z6250,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7182 u104 104),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z666,Z4586,Z666,Z666⟩,⟨Z1424,(R (R Z5435 u32 32) u96 96),Z1424,Z1424⟩,⟨(R Z2346 u110 110),(R (R Z6638 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3418,(R (R Z7339 u46 46) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7582 u104 104),Z88⟩,⟨(R u4 Z980 4),(R Z4883 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1726,(R (R Z5624 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u53 Z2723 53),(R (R Z6897 u46 46) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z311,Z3877,Z311,Z311⟩,⟨Z1126,(R (R Z5025 u79 79) u120 120),Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5871 u120 120),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u64 Z2877 64),Z7059,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z529,(R (R Z4425 u32 32) u96 96),Z529,Z529⟩,⟨Z1310,(R (R Z5238 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2212 u47 47),Z6322,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3183 u46 46),Z7220,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4739 u78 78) u79 79),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1474,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1474,Z1474⟩,⟨Z2454,Z6733,Z2454,Z2454⟩,⟨Z3471,(R (R (R Z7384 u46 46) u104 104) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,(R (R Z7656 u46 46) u110 110),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4909 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R (R Z5640 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u117 Z2742 117),Z6923,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3990 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1164,(R (R Z5075 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z2026 u104 104),Z6046,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2941 121),Z7087,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4450 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1338 u122 122),(R Z5308 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2254,Z6394,Z2254,Z2254⟩,⟨(R u64 Z3272 64),Z7255,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4767 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1508,Z5548,Z1508,Z1508⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3538,Z7424,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3776,Z7733,(R u65 Z202 65)⟩,⟨Z1076,(R Z4961 u79 79),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z5660,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z6957,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R (R Z5122 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2093 57),Z6174,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3002 57),(R (R Z7141 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z644,Z4474,Z644,Z644⟩,⟨Z1375,(R (R Z5351 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2287,(R Z6510 u104 104),Z2287,Z2287⟩,⟨Z3355,Z7297,Z3355,Z3355⟩⟩,⟨⟨Z888,(R Z4819 u78 78),Z888,Z888⟩,⟨(R Z1551 u78 78),(R (R Z5587 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2634,Z6798,Z2634,Z2634⟩,⟨Z3577,Z7456,Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32690 ok32690)
