import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s15865 : Store4 := (node (node (node (node (node (node (lf 9518817189505810874372) (lf 7600977394952135344186) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 34638576148511) (lf 8121147497) (lf 9297978747454954586128)) (node (node (lf 100066162573463) (lf 792708304429432840) (lf 100066162573463) (lf 100066162573463)) (lf 100344827939109294114947084) (lf 3326245) (lf 9297996766251510611992)) (node (node (lf 57727112224777) (lf 792711602964348942) (lf 57727112224777) (lf 57727112224777)) (lf 1630359) (lf 3506553) (lf 9150539910550412492830)) (node (node (lf 12617973908) (lf 1062950674377408548) (lf 12617973908) (lf 12617973908)) (lf 123709823844512) (lf 112163071557696) (lf 8265069181109560524844))) (node (node (node (lf 109962438312073) (lf 9150503900445091135552) (lf 109962438312073) (lf 109962438312073)) (lf 11806208975238779568176) (lf 16980598971) (lf 8265042144118633463824)) (node (node (lf 12684894357) (lf 8707709954294892953608) (lf 12684894357) (lf 12684894357)) (lf 1071971074416656526) (lf 3375433) (lf 9298086838244058185752)) (node (node (lf 33538124898317) (lf 9002857862773317533710) (lf 33538124898317) (lf 33538124898317)) (lf 16711885013) (lf 113259361976336) (lf 7379562412976084877352)) (node (node (lf 66524279136297) (lf 846777889042399270) (lf 66524279136297) (lf 66524279136297)) (lf 13282128667113555558440) (lf 138555109113976) (lf 927843783054671918))) (node (node (node (lf 113260302041231) (lf 9298167929425630068808) (lf 113260302041231) (lf 113260302041231)) (lf 117111747322053) (lf 16846282943) (lf 7600770210677578252312)) (node (node (lf 855771900802187414) (lf 103364830920716) (lf 855771900802187414) (lf 855771900802187414)) (lf 14027448521) (lf 3375445) (lf 7600833264370896437278)) (node (node (lf 26941189349415) (lf 103364830920742) (lf 26941189349415) (lf 26941189349415)) (lf 2056413) (lf 138549069316126) (lf 819749693805674540)) (node (node (lf 16711622809) (lf 1062952873400696874) (lf 16711622809) (lf 16711622809)) (lf 15906480301) (lf 7084261372214724771856) (lf 1135020364117164078))) (node (node (node (lf 114910844559497) (lf 639585916427550728) (lf 114910844559497) (lf 114910844559497)) (lf 99135164195684672269221896) (lf 3457297) (lf 9297933715856727310360)) (node (node (lf 8265006124671624741008) (lf 1062946276330831884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 102762089264516544363790356) (lf 3490145) (lf 9297996769550045495326)) (node (node (lf 35737416622121) (lf 101158828163108) (lf 35737416622121) (lf 35737416622121)) (lf 16980386013) (lf 1008900880973979692) (lf 7527109346167288709164)) (node (lf 16980091067) (lf 7852679219) (lf 7379472327789397770256) (lf 9150512902146787754038)))) (node (node (node (node (lf 4764803079) (lf 9298086856935755857978) (lf 4764803079) (lf 4764803079)) (lf 12953575611) (lf 66528306077753) (lf 8264979093723850162192)) (node (node (lf 10330573028832560988180) (lf 792708304429465608) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 990906280989769924) (lf 3424567) (lf 7822284261949826400280)) (node (node (lf 127555698294953) (lf 6789194530728616263694) (lf 127555698294953) (lf 127555698294953)) (lf 6510288981) (lf 3416479) (lf 9298275992726942973982)) (node (node (lf 93696104730989123407757334) (lf 1071960072789655588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13060808272824844976194) (lf 136352327729216) (lf 9150539918246993887276))) (node (node (node (lf 5033517067) (lf 9150512907644345892928) (lf 5033517067) (lf 5033517067)) (lf 106115691323553) (lf 8389566525) (lf 9298077826646756917264)) (node (node (lf 120958896832666) (lf 9002947931467330224136) (lf 120958896832666) (lf 120958896832666)) (lf 53331750412365) (lf 3342667) (lf 9150593950447406153752)) (node (node (lf 26941055082509) (lf 10737762340) (lf 26941055082509) (lf 26941055082509)) (lf 15101272217) (lf 138548129792016) (lf 7822320299542938452008)) (node (node (lf 66524279021593) (lf 936852081955274790) (lf 66524279021593) (lf 66524279021593)) (lf 16712016041) (lf 684626311284719632) (lf 918839882200645678))) (node (node (node (lf 26939175854093) (lf 9150539935839179931724) (lf 26939175854093) (lf 26939175854093)) (lf 14228717765) (lf 16510730430) (lf 7822176175558769311768)) (node (node (lf 12953329823) (lf 101158828146700) (lf 12953329823) (lf 12953329823)) (lf 14027432137) (lf 3359063) (lf 9297933719155262193694)) (node (node (lf 34637770743847) (lf 103364830920746) (lf 34637770743847) (lf 34637770743847)) (lf 1663131) (lf 105564391079976) (lf 1008900880973807660)) (node (node (lf 33539064487979) (lf 8707718983484380266544) (lf 33539064487979) (lf 33539064487979)) (lf 1958095) (lf 756683905322778640) (lf 1135043453861691438))) (node (node (node (lf 46730922074117) (lf 8559928836122088685576) (lf 46730922074117) (lf 46730922074117)) (lf 8560262142083443769480) (lf 3408153) (lf 927825091356901400)) (node (node (lf 31338833174565) (lf 1044938474622779404) (lf 31338833174565) (lf 31338833174565)) (lf 729159) (lf 3178857) (lf 7822284265248361283614)) (node (node (lf 11879686313) (lf 101158828195876) (lf 11879686313) (lf 11879686313)) (lf 1810645) (lf 12885426222) (lf 9150422824656682041388)) (node (lf 16980123837) (lf 13724918087124272316500) (lf 8264916043329066860560) (lf 9298276005921082507318)))) (node (node (node (node (lf 22541666230281) (lf 9298276008120105762874) (lf 22541666230281) (lf 22541666230281)) (lf 12819292319) (lf 1121531563521933528) (lf 7527136352371890192400)) (node (node (lf 101715631349897) (lf 6789194527430081380360) (lf 101715631349897) (lf 101715631349897)) (lf 1695823) (lf 3375425) (lf 7527172385566955733016)) (node (node (lf 1417261) (lf 9002803819577788989454) (lf 1417261) (lf 1417261)) (lf 6510288969) (lf 3211649) (lf 927833887449923624)) (node (node (lf 135252682408119) (lf 96760244813862) (lf 135252682408119) (lf 135252682408119)) (lf 7852564517) (lf 123158724870216) (lf 9298276000423524368428))) (node (node (node (lf 25840603766799) (lf 9298113881832055013440) (lf 25840603766799) (lf 25840603766799)) (lf 869299194305118384) (lf 139105067180221) (lf 9150593946049359642640)) (node (node (lf 10551960965571011592206) (lf 78067741605900) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 53331750412305) (lf 3457357) (lf 7379454321087469649950)) (node (node (lf 59926672416781) (lf 103364830920740) (lf 59926672416781) (lf 59926672416781)) (lf 761931) (lf 123155503644696) (lf 9298077839840896450600)) (node (node (lf 16711622839) (lf 828759092217905194) (lf 16711622839) (lf 16711622839)) (lf 7315742763) (lf 7379382255796850196496) (lf 1116998268757737518))) (node (node (node (lf 44531361882121) (lf 9298276019115222040654) (lf 44531361882121) (lf 44531361882121)) (lf 13893181639) (lf 8120967233) (lf 6715389545532692463640)) (node (node (lf 12953329817) (lf 129749620129804) (lf 12953329817) (lf 12953329817)) (lf 15101206729) (lf 3359067) (lf 1116979577059917854)) (node (node (lf 61026049810447) (lf 129753110380586) (lf 61026049810447) (lf 61026049810447)) (lf 6510321749) (lf 11543101484) (lf 7379517379178834346028)) (node (node (lf 137451571470490) (lf 8560226102284798001212) (lf 137451571470490) (lf 137451571470490)) (lf 16040927409) (lf 7600815242275805528080) (lf 7600923349557583544374))) (node (node (node (lf 14295441557) (lf 828750301493657608) (lf 14295441557) (lf 14295441557)) (lf 99740291179273090748661770) (lf 3522841) (lf 7084369463003828371480)) (node (node (lf 57727649128487) (lf 792721504877281294) (lf 57727649128487) (lf 57727649128487)) (lf 581655) (lf 3285391) (lf 7527172388865490616350)) (node (node (lf 11879653521) (lf 129749620178980) (lf 11879653521) (lf 11879653521)) (lf 794719) (lf 138550679928886) (lf 8265042159511796252716)) (node (lf 1564735) (lf 138555110105300) (lf 864770297587679248) (lf 7822284280641524072506)))) (node (node (node (node (lf 79791760605864921497911300) (lf 8265042170506912530496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4362592313) (lf 1121530463204868280) (lf 9298023783451228373008)) (node (node (lf 3959676955) (lf 8560117987306438590472) (lf 3959676955) (lf 3959676955)) (lf 100948774286038799349235726) (lf 3506497) (lf 7600977376260437671960)) (node (node (lf 59926672416811) (lf 7674692289463813898254) (lf 59926672416811) (lf 59926672416811)) (lf 5973286937) (lf 102264245534736) (lf 9297978760649094119464)) (node (node (lf 1515577) (lf 129749620178982) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 138552156323916) (lf 1008906378532012078))) (node (node (node (lf 81605370723237347941498886) (lf 9298077857433082495048) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 614467) (lf 1139548161054703804) (lf 6346391613663047041048)) (node (node (lf 86441664369572064459407374) (lf 1062927584632881164) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 53331750363153) (lf 3408207) (lf 774706000413687838)) (node (node (lf 59927477723149) (lf 130852622024740) (lf 59927477723149) (lf 59927477723149)) (lf 614427) (lf 105563719991326) (lf 9298113868637915480104)) (node (node (lf 12953526425) (lf 846777889042399274) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 9150269686876188377104) (lf 1117002666804314158))) (node (node (node (lf 10035389090457605734408) (lf 87970057125896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 57729796874309) (lf 3293449) (lf 7600833261072361553944)) (node (node (lf 15101075617) (lf 107756703268876) (lf 15101075617) (lf 15101075617)) (lf 1745107) (lf 3375457) (lf 7084387480700872769566)) (node (node (lf 1450033) (lf 1044938478381236284) (lf 1450033) (lf 1450033)) (lf 8389369941) (lf 112161729380396) (lf 8264961094718503436332)) (node (node (lf 68723570860077) (lf 8560226106682844512324) (lf 68723570860077) (lf 68723570860077)) (lf 15906513073) (lf 9297915697060171284496) (lf 9150485880549023481910))) (node (node (node (lf 3691241495) (lf 828737101985251336) (lf 3691241495) (lf 3691241495)) (lf 59928551661581) (lf 3473695) (lf 7084387477402337886232)) (node (node (lf 26940786647049) (lf 846754799298052110) (lf 26940786647049) (lf 26940786647049)) (lf 2023641) (lf 3277173) (lf 9150503881753393463326)) (node (node (lf 12685090965) (lf 1044931877552914468) (lf 12685090965) (lf 12685090965)) (lf 6510321745) (lf 123157785346106) (lf 7822338316140471222316)) (node (lf 35738356211759) (lf 16712130743) (lf 1116971880478523408) (lf 7527172404258653405242))))) (node (node (node (node (node (lf 872488965) (lf 9150503897146556252218) (lf 872488965) (lf 872488965)) (lf 34638576082975) (lf 8121147449) (lf 7084387473004291375120)) (node (node (lf 1253401) (lf 828737101985267720) (lf 1253401) (lf 1253401)) (lf 100344827939109294114897932) (lf 3457327) (lf 7379562404179991855128)) (node (node (lf 57727649128457) (lf 828740400520183822) (lf 57727649128457) (lf 57727649128457)) (lf 2023575) (lf 3187075) (lf 9298113863140357341214)) (node (node (lf 16376103096) (lf 936852081955274788) (lf 16376103096) (lf 16376103096)) (lf 123709823778976) (lf 113262583201856) (lf 9150512896649229615148))) (node (node (node (lf 900812294652559497) (lf 9298077853035035983936) (lf 900812294652559497) (lf 900812294652559497)) (lf 106115691421881) (lf 2056379) (lf 9150485859658302554128)) (node (node (lf 103364831690900) (lf 9002857859474782650376) (lf 103364831690900) (lf 103364831690900)) (lf 1071971074416623758) (lf 3408201) (lf 8265096191712208519192)) (node (node (lf 59927477723179) (lf 9003074035555431710734) (lf 59927477723179) (lf 59927477723179)) (lf 14564368537) (lf 116557896908816) (lf 8265006128515753967656)) (node (node (lf 66524279136281) (lf 936849882931986470) (lf 66524279136281) (lf 66524279136281)) (lf 13282196222757367775272) (lf 5829855753602429288464) (lf 1116994970222805038))) (node (node (node (lf 13825720463) (lf 9298276015816687157320) (lf 13825720463) (lf 13825720463)) (lf 116561924391109) (lf 16779231470) (lf 9150296712871999160344)) (node (node (lf 855771900802187406) (lf 129753110380556) (lf 855771900802187406) (lf 855771900802187406)) (lf 15101206735) (lf 3391829) (lf 7822194193255813709854)) (node (node (lf 26941189349391) (lf 96767761055786) (lf 26941189349391) (lf 26941189349391)) (lf 1810587) (lf 94569274638376) (lf 837764092583591980)) (node (node (lf 136901614182553) (lf 1071960072789655594) (lf 136901614182553) (lf 136901614182553)) (lf 138554371571884) (lf 7600770206279531741200) (lf 1135023662652096558))) (node (node (node (lf 3422724115) (lf 6493893499862860808200) (lf 3422724115) (lf 3422724115)) (lf 99135754527527676485877768) (lf 3522833) (lf 819738698689396760)) (node (node (lf 1315106069458231300) (lf 846777889042399244) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 102762974726248130400632852) (lf 3514795) (lf 7379562407478526738462)) (node (node (lf 35737416622097) (lf 103358119854116) (lf 35737416622097) (lf 35737416622097)) (lf 1843421) (lf 136350985551916) (lf 7600896322462261133356)) (node (lf 1581245) (lf 2007157) (lf 7527046280379342618640) (lf 9298086854736732602422)))) (node (node (node (node (lf 2617368583) (lf 9298113878533520130106) (lf 2617368583) (lf 2617368583)) (lf 12953575607) (lf 8121032761) (lf 9150422809263519252496)) (node (node (lf 10330573028832560988168) (lf 828737101985300488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1062963875027697860) (lf 3506487) (lf 8265006119719660945432)) (node (node (lf 127555698237576) (lf 6936768483318561112078) (lf 127555698237576) (lf 127555698237576)) (lf 5973385289) (lf 3473789) (lf 864783491727212584)) (node (node (lf 105015777091735) (lf 1062953972912341028) (lf 105015777091735) (lf 105015777091735)) (lf 7852597349) (lf 138551351017536) (lf 9298113870836938735660))) (node (node (node (lf 42334217707533) (lf 9298086860234290741312) (lf 42334217707533) (lf 42334217707533)) (lf 106115557171377) (lf 8389500989) (lf 9150512881256066826256)) (node (node (lf 120958896783508) (lf 9003056017858387312648) (lf 120958896783508) (lf 120958896783508)) (lf 44535523155985) (lf 3375437) (lf 9298167903037351002136)) (node (node (lf 59926672416805) (lf 96767761055780) (lf 59926672416805) (lf 59926672416805)) (lf 16711885001) (lf 94568200896536) (lf 8265042157312772997160)) (node (node (lf 12953526455) (lf 1044938474622779430) (lf 12953526455) (lf 12953526455)) (lf 15638012073) (lf 6715299469142098378768) (lf 927847081589604398))) (node (node (node (lf 44531361898509) (lf 9298167931624653324364) (lf 44531361898509) (lf 44531361898509)) (lf 14228750533) (lf 8389599329) (lf 8264898033328603856920)) (node (node (lf 15100813471) (lf 103358119837708) (lf 15100813471) (lf 15100813471)) (lf 15101206733) (lf 3424599) (lf 819741997224280094)) (node (node (lf 25841409253391) (lf 107762877497386) (lf 25841409253391) (lf 25841409253391)) (lf 2056347) (lf 123156577386536) (lf 1116987273641312300)) (node (node (lf 94905178124558541550600218) (lf 8560136028093227171896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040960233) (lf 7084306408210998558736) (lf 7084387493895012302902))) (node (node (node (lf 1243006692703223812) (lf 87970057322504) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1663051) (lf 3424537) (lf 1008889885857529880)) (node (node (lf 22542605918217) (lf 1062952873400696844) (lf 22542605918217) (lf 22542605918217)) (lf 729111) (lf 3211625) (lf 8265006123018195828766)) (node (node (lf 12953460909) (lf 103358119886884) (lf 12953460909) (lf 12953460909)) (lf 16980353229) (lf 15033172014) (lf 9297996777246626889772)) (node (lf 1548461) (lf 16980582645) (lf 9150359758868735950864) (lf 7379562422871689527354)))) (node (node (node (node (lf 40133852274697) (lf 7527172407557188288576) (lf 40133852274697) (lf 40133852274697)) (lf 864796144299327646) (lf 1121531563521933496) (lf 7600923328666862616592)) (node (node (lf 7969822190145161576596) (lf 8560081958509419560968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 44535523139655) (lf 3408193) (lf 7822320290746845429784)) (node (node (lf 26941055131685) (lf 7231952417295469838350) (lf 26941055131685) (lf 26941055131685)) (lf 8120967257) (lf 83572547584016) (lf 1008898681950552104)) (node (node (lf 1107989974287310998) (lf 103358119886886) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 7449944167) (lf 138551887888456) (lf 837769590141796398))) (node (node (node (lf 43432789811215) (lf 9298167925027583557696) (lf 43432789811215) (lf 43432789811215)) (lf 869299194305052832) (lf 139104664527037) (lf 9298167898639304491024)) (node (node (lf 10551960982613777399830) (lf 828740400519954444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750395977) (lf 3490125) (lf 8264898036627138740254)) (node (node (lf 33538124849165) (lf 114359947362340) (lf 33538124849165) (lf 33538124849165)) (lf 761883) (lf 136349643374616) (lf 9150512894450206359592)) (node (node (lf 136902151184567) (lf 846773490995822634) (lf 136902151184567) (lf 136902151184567)) (lf 7449960491) (lf 7526956208386795044880) (lf 1135012667535654958))) (node (node (node (lf 10035389073414974177288) (lf 9150593983432754987092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 13826064583) (lf 211114286383168) (lf 6862963498122637312024)) (node (node (lf 15100813465) (lf 96760244813836) (lf 15100813465) (lf 15100813465)) (lf 14027399313) (lf 3391835) (lf 1134993975837835294)) (node (node (lf 61027123585063) (lf 130852622024746) (lf 61027123585063) (lf 61027123585063)) (lf 6510321741) (lf 100067101294636) (lf 7527091331768779194412)) (node (node (lf 1548349) (lf 8707908141265799938108) (lf 1548349) (lf 1548349)) (lf 16040730801) (lf 7822176171160722800656) (lf 8265006136212335362102))) (node (node (node (lf 1745045) (lf 882793497022201864) (lf 1745045) (lf 1745045)) (lf 13893214411) (lf 3359007) (lf 8264961083723387158552)) (node (node (lf 31338833174537) (lf 828750301896310798) (lf 31338833174537) (lf 31338833174537)) (lf 103367511432038938879508502) (lf 3342703) (lf 9150485867354883948574)) (node (node (lf 12953460881) (lf 828759092217905188) (lf 12953460881) (lf 12953460881)) (lf 778319) (lf 105565599039546) (lf 9150485875051465343020)) (node (lf 35738356244535) (lf 2023543) (lf 900799095143514128) (lf 8265006138411358617658)))) (node (node (node (node (lf 92369178460297) (lf 9150485886046581620800) (lf 92369178460297) (lf 92369178460297)) (lf 4362575929) (lf 2056315) (lf 7527172381168909221904)) (node (node (lf 1302683) (lf 8707691939896383438856) (lf 1302683) (lf 1302683)) (lf 100949364644900102929465358) (lf 3522881) (lf 9150503878454858579992)) (node (node (lf 33538124898341) (lf 8560136005003482988558) (lf 33538124898341) (lf 33538124898341)) (lf 8120901657) (lf 105562780467216) (lf 7379535391378320605224)) (node (node (lf 35737953558569) (lf 828759092217905190) (lf 35737953558569) (lf 35737953558569)) (lf 66527500509225) (lf 138552290541646) (lf 1116992771199516718))) (node (node (node (lf 113810124972175) (lf 9150512912042392404040) (lf 113810124972175) (lf 113810124972175)) (lf 1613893) (lf 1139548161054572732) (lf 711652307095502872)) (node (node (lf 105014166282383) (lf 10737713164) (lf 105014166282383) (lf 105014166282383)) (lf 114912858317001) (lf 3440975) (lf 6715389548831227346974)) (node (node (lf 12617908397) (lf 134151156957220) (lf 12617908397) (lf 12617908397)) (lf 1007643) (lf 109961766567966) (lf 9150593959243499175976)) (node (node (lf 16711688377) (lf 882806686598234154) (lf 16711688377) (lf 16711688377)) (lf 68726792233005) (lf 9297843639466133225488) (lf 1135017065582231598))) (node (node (node (lf 97316511015049) (lf 828737101985054728) (lf 97316511015049) (lf 97316511015049)) (lf 44535120437257) (lf 3195149) (lf 7822194189957278826520)) (node (node (lf 106113677861009) (lf 114354578341900) (lf 106113677861009) (lf 106113677861009)) (lf 1744981) (lf 3408225) (lf 7379535385880762466334)) (node (node (lf 26941189365801) (lf 1062952876890751036) (lf 26941189365801) (lf 26941189365801)) (lf 8389369933) (lf 113261241024556) (lf 9150404810258172526636)) (node (lf 68723839311917) (lf 15638077617) (lf 774698303832293392) (lf 9298059833138968330294))) (node (node (node (lf 10671562903) (lf 846751500763168776) (lf 10671562903) (lf 10671562903)) (lf 100344827939109294114947140) (lf 3490079) (lf 7379535382582227583000)) (node (node (lf 57727649128485) (lf 1062927584633061390) (lf 57727649128485) (lf 57727649128485)) (lf 1777815) (lf 3375481) (lf 9298077834343338311710)) (node (node (lf 16443220153) (lf 1062946276330831908) (lf 16443220153) (lf 16443220153)) (lf 12986944728738600517712) (lf 136351925076026) (lf 9150503889449974857772)) (node (lf 35738356211743) (lf 2023607) (lf 1134986279256440848) (lf 7600959380553625829434))))) (node (node (node (node (node (lf 2483134469) (lf 9298077849736501100602) (lf 2483134469) (lf 2483134469)) (lf 34638307647519) (lf 8121131113) (lf 7379535378184181071888)) (node (node (lf 10330428896601853558792) (lf 846751500763185160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 130305886871749) (lf 3162419) (lf 7527136356769936703512)) (node (node (lf 57728185999369) (lf 846754799298101262) (lf 57728185999369) (lf 57728185999369)) (lf 1108004269683425430) (lf 3219847) (lf 9150593953745941037086)) (node (node (lf 16376103060) (lf 1044938474622779428) (lf 16376103060) (lf 16376103060)) (lf 123709555343520) (lf 116561118134336) (lf 9298086849239174463532))) (node (node (node (lf 1006739467) (lf 7822347334334842257472) (lf 1006739467) (lf 1006739467)) (lf 106115691389105) (lf 2072701) (lf 9298059812248247402512)) (node (node (lf 120957017735316) (lf 8707745983091911983112) (lf 120957017735316) (lf 120957017735316)) (lf 1712209) (lf 3424585) (lf 9150539907251877609496)) (node (node (lf 59926403964941) (lf 87970862678036) (lf 59926403964941) (lf 59926403964941)) (lf 15101272265) (lf 1008885487811190800) (lf 9150449844055423057960)) (node (node (lf 35737953443865) (lf 1044936275599491110) (lf 35737953443865) (lf 35737953443865)) (lf 13282196222757233557544) (lf 6198790635077291409424) (lf 1135009369000722478))) (node (node (node (lf 1187857) (lf 9150512914241415659596) (lf 1187857) (lf 1187857)) (lf 116561924391109) (lf 16779231422) (lf 9297870665461944008728)) (node (node (lf 10805829785) (lf 2818867212) (lf 10805829785) (lf 10805829785)) (lf 14027448465) (lf 3424597) (lf 8264916051025648255006)) (node (node (lf 26941189316623) (lf 10737827882) (lf 26941189316623) (lf 26941189316623)) (lf 2056403) (lf 11274666024) (lf 927836086473179180)) (node (node (lf 9150449853405433495704) (lf 1062953972912341034) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1957999) (lf 9150296708473952649232) (lf 1117015860944044078))) (node (node (node (lf 1220629) (lf 6789041405042750504968) (lf 1220629) (lf 1220629)) (lf 99135754527527676485861384) (lf 3195157) (lf 864774695634190360)) (node (node (lf 30239724216359) (lf 1062950674377408524) (lf 30239724216359) (lf 30239724216359)) (lf 8117540287063797563540) (lf 3539297) (lf 7527136360068471586846)) (node (node (lf 35737416605737) (lf 127550328455204) (lf 35737416605737) (lf 35737416605737)) (lf 14832804045) (lf 138550008840236) (lf 7822257251347178405932)) (node (lf 16980123837) (lf 68727597867093) (lf 7600833256674315042832) (lf 9298113876334496874550)))) (node (node (node (node (lf 1122313) (lf 9150593969139103825978) (lf 1122313) (lf 1122313)) (lf 12953575583) (lf 8120901689) (lf 9297996761853464100880)) (node (node (lf 10330573028832560971784) (lf 936823494652805128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1062970472298815690) (lf 3391803) (lf 9150449835259330035736)) (node (node (lf 1044936280432255112) (lf 7010555459613533536270) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 8120901717) (lf 3506557) (lf 900812289283047464)) (node (node (lf 135802505339063) (lf 936856480001851428) (lf 135802505339063) (lf 135802505339063)) (lf 7047258181) (lf 112163608428616) (lf 9150593961442522431532))) (node (node (node (lf 9887797121270128132100) (lf 8265096213702441074752) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 106115557171361) (lf 8389369917) (lf 9298086833846011674640)) (node (node (lf 120958896832660) (lf 9003074032256896827400) (lf 120958896832660) (lf 120958896832660)) (lf 53331750412361) (lf 3391821) (lf 9298275989428408090648)) (node (node (lf 33538393350157) (lf 10737827876) (lf 33538393350157) (lf 33538393350157)) (lf 16711884953) (lf 105563317338136) (lf 9298059825442386935848)) (node (node (lf 12416639145) (lf 1071960072789655590) (lf 12416639145) (lf 12416639145)) (lf 136355079848104) (lf 6862873421732043227152) (lf 954868679756480558))) (node (node (node (lf 26939175854089) (lf 9298276018015710412876) (lf 26939175854089) (lf 26939175854089)) (lf 5302198343) (lf 8389599297) (lf 9150341748868272947224)) (node (node (lf 88521357598865) (lf 114354578292748) (lf 88521357598865) (lf 88521357598865)) (lf 123709085556881) (lf 3473751) (lf 837756396002197534)) (node (node (lf 61026049810471) (lf 114359947362346) (lf 61026049810471) (lf 61026049810471)) (lf 1126020867216195738) (lf 136350717116456) (lf 1135001672419229740)) (node (node (lf 1126004373065261210) (lf 8707709980683172020280) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040960209) (lf 7379454313390888255504) (lf 9297996782744185028662))) (node (node (node (lf 1253525) (lf 87970057371656) (lf 1253525) (lf 1253525)) (lf 5302231115) (lf 3473689) (lf 1134990677302951960)) (node (node (lf 57727112241189) (lf 936856480001851404) (lf 57727112241189) (lf 57727112241189)) (lf 680007) (lf 3309929) (lf 9150449838557864919070)) (node (node (lf 11879686289) (lf 104457765732388) (lf 11879686289) (lf 11879686289)) (lf 1810637) (lf 16643981358) (lf 7600959372857044434988)) (node (lf 2072765) (lf 16712114389) (lf 9297933711458680799248) (lf 7527136375461634375738)))) (node (node (node (node (lf 40134926016521) (lf 7600959383852160712768) (lf 40134926016521) (lf 40134926016521)) (lf 1581121) (lf 1121531563521802424) (lf 8265006115321614434320)) (node (node (lf 7969822186296669536392) (lf 936823494652870664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 61028331806735) (lf 3440961) (lf 9150485864056349065240)) (node (node (lf 33538393350187) (lf 7674674275065304383502) (lf 33538393350187) (lf 33538393350187)) (lf 6510288921) (lf 94567664025616) (lf 1116985074618056744)) (node (node (lf 135252279746710) (lf 104457765732390) (lf 135252279746710) (lf 135252279746710)) (lf 7047274567) (lf 116561923440716) (lf 864791188308672558))) (node (node (node (lf 43433863553039) (lf 9298276011418640646208) (lf 43433863553039) (lf 43433863553039)) (lf 869298094524989600) (lf 139104127525053) (lf 9298275985030361579536)) (node (node (lf 10551960982613777399822) (lf 846754799297871884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535388905489) (lf 3539277) (lf 9150341752166807830558)) (node (node (lf 59927477723173) (lf 127554087092260) (lf 59927477723173) (lf 59927477723173)) (lf 680011) (lf 138548666662936) (lf 9298086847040151207976)) (node (node (lf 136901614297241) (lf 855780690384781354) (lf 136901614297241) (lf 136901614297241)) (lf 8255266859) (lf 7600743184681767469072) (lf 918844280247222318))) (node (node (node (lf 10035389090457605750796) (lf 9298276022413756923988) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1646665) (lf 3326211) (lf 7379472332187444281368)) (node (node (lf 12953329809) (lf 101158828195852) (lf 12953329809) (lf 12953329809)) (lf 15101206673) (lf 3490139) (lf 6863008537417445982238)) (node (node (lf 61026049777679) (lf 134151156957226) (lf 61026049777679) (lf 61026049777679)) (lf 8389402717) (lf 105564659515436) (lf 7600878308063751618604)) (node (node (lf 35738222026797) (lf 8781695117560772362300) (lf 35738222026797) (lf 35738222026797)) (lf 15906709713) (lf 8264898028930557345808) (lf 9150449851752004452406))) (node (node (node (lf 2080579607) (lf 74769341120520) (lf 2080579607) (lf 2080579607)) (lf 13826097355) (lf 3408159) (lf 9150404799263056248856)) (node (node (lf 57728185999399) (lf 882793497424855054) (lf 57728185999399) (lf 57728185999399)) (lf 1777875) (lf 3482023) (lf 9298059819944828796958)) (node (node (lf 864788446778294416) (lf 846773490995822628) (lf 864788446778294416) (lf 864788446778294416)) (lf 778271) (lf 109963645616186) (lf 9298059827641410191404)) (node (lf 35738356244527) (lf 8121147447) (lf 918813493921431568) (lf 9150449853951027707962)))) (node (node (node (node (lf 109961364504713) (lf 9298059838636526469184) (lf 109961364504713) (lf 109961364504713)) (lf 4362575921) (lf 8389615675) (lf 7600959357463881646096)) (node (node (lf 1532059) (lf 8781478916191355863048) (lf 1532059) (lf 1532059)) (lf 100949364644900102929432590) (lf 3547567) (lf 9298077831044803428376)) (node (node (lf 24741897609229) (lf 8707709957593427836942) (lf 24741897609229) (lf 24741897609229)) (lf 15101272277) (lf 864770297789153296) (lf 9150422822457658785832)) (node (node (lf 35737953558553) (lf 846773490995822630) (lf 35737953558553) (lf 35737953558553)) (lf 13282196222757368004680) (lf 136354475212896) (lf 1135007169977434158))) (node (node (node (lf 10604380303) (lf 9298086864632337252424) (lf 10604380303) (lf 10604380303)) (lf 46734412161093) (lf 1139548160517701820) (lf 7084261376612771282968)) (node (node (lf 105014032031887) (lf 10737762316) (lf 105014032031887) (lf 105014032031887)) (lf 123709085573325) (lf 3457359) (lf 7379472335485979164702)) (node (node (lf 15839232173) (lf 10737762342) (lf 15839232173) (lf 15839232173)) (lf 104576584825608356753915930) (lf 112160789856286) (lf 9298167911833444024360)) (node (node (lf 12416524441) (lf 855787287454646314) (lf 12416524441) (lf 12416524441)) (lf 16980484301) (lf 6198817656675055681552) (lf 1117004865827602478))) (node (node (node (lf 97317584773263) (lf 1098953083653816328) (lf 97317584773263) (lf 97317584773263)) (lf 57729796874249) (lf 3326223) (lf 8264916047727113371672)) (node (node (lf 123708011454617) (lf 129749620178956) (lf 123708011454617) (lf 123708011454617)) (lf 64327135043605) (lf 3440993) (lf 7527109338470707314718)) (node (node (lf 35737416622125) (lf 1071960076145508412) (lf 35737416622125) (lf 35737416622125)) (lf 15101305045) (lf 116559775957036) (lf 9297978762848117375020)) (node (lf 12953559227) (lf 130857454665904) (lf 6715389541134645952528) (lf 9150503894947532996662))) (node (node (node (lf 12282175639) (lf 1044909887320260616) (lf 12282175639) (lf 12282175639)) (lf 100344237589254090412032012) (lf 3522847) (lf 7527109335172172431384)) (node (node (lf 31338833158153) (lf 792711602964316174) (lf 31338833158153) (lf 31338833158153)) (lf 2023635) (lf 3424633) (lf 9150512888952648220702)) (node (node (lf 16443187349) (lf 846777889042399268) (lf 16443187349) (lf 16443187349)) (lf 123709622460577) (lf 138550948364346) (lf 9298077842039919706156)) (node (lf 35738356146207) (lf 2039929) (lf 7527091316375616405520) (lf 9150485882748046737466))))) (node (node (node (node (node (lf 2617319431) (lf 9150512904345811009594) (lf 2617319431) (lf 2617319431)) (lf 106115691405495) (lf 8121131065) (lf 7527109330774125920272)) (node (node (lf 10330573011789929414664) (lf 1044909887320277000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 130306155323589) (lf 3359031) (lf 7600923333064909127704)) (node (node (lf 101716705222793) (lf 936826793187688462) (lf 101716705222793) (lf 101716705222793)) (lf 1777753) (lf 3375485) (lf 9298167906335885885470)) (node (node (lf 1499191) (lf 1062952873400696868) (lf 1499191) (lf 1499191)) (lf 843877) (lf 123158187999296) (lf 8265096202707324796972))) (node (node (node (lf 5033271307) (lf 8265069192104676802624) (lf 5033271307) (lf 5033271307)) (lf 106115691389089) (lf 8389566573) (lf 9150503874056812068880)) (node (node (lf 990895282853200020) (lf 9002893888271801679880) (lf 990895282853200020) (lf 990895282853200020)) (lf 44535523156041) (lf 3457353) (lf 9298113859841822457880)) (node (node (lf 33538393350181) (lf 10737729572) (lf 33538393350181) (lf 33538393350181)) (lf 16711950553) (lf 136349106503696) (lf 9298023796645367906344)) (node (node (lf 66524816023577) (lf 855787287454646310) (lf 66524816023577) (lf 66524816023577)) (lf 16712016073) (lf 6346364587667236257808) (lf 900825483422728238))) (node (node (node (lf 9346855575561) (lf 9298086866831360507980) (lf 9346855575561) (lf 9346855575561)) (lf 13691846853) (lf 16779165886) (lf 756688303369289752)) (node (node (lf 10805829777) (lf 96760244764684) (lf 10805829777) (lf 10805829777)) (lf 123709085556937) (lf 3473749) (lf 9150359766565317345310)) (node (node (lf 61026184060967) (lf 101165807632426) (lf 61026184060967) (lf 61026184060967)) (lf 2056395) (lf 102265856147496) (lf 954857684640055340)) (node (node (lf 1531963) (lf 8707709976285125509168) (lf 1531963) (lf 1531963)) (lf 13503516619794991923246) (lf 9297870661063897497616) (lf 1135030259721961518))) (node (node (node (lf 46730922074131) (lf 7674485120582419595272) (lf 46730922074131) (lf 46730922074131)) (lf 8560262142083443769540) (lf 3375385) (lf 900803493190025240)) (node (node (lf 26940786663461) (lf 936852081955274764) (lf 26940786663461) (lf 26940786663461)) (lf 9003002018649834406036) (lf 3195235) (lf 7600923336363444011038)) (node (node (lf 35737416605713) (lf 96760244813860) (lf 35737416605713) (lf 35737416605713)) (lf 16980353237) (lf 12482723886) (lf 8264979109117012951084)) (node (lf 12953559213) (lf 13724936103172250681444) (lf 7822194185559232315408) (lf 9298167919530025418806)))) (node (node (node (node (lf 40133852209157) (lf 9298167921729048674362) (lf 40133852209157) (lf 40133852209157)) (lf 12819325111) (lf 113643491687329514818043960) (lf 7379562399781945344016)) (node (node (lf 101715094446217) (lf 1098953083654062088) (lf 101715094446217) (lf 101715094446217)) (lf 1062970472298815684) (lf 3350935) (lf 9298023787849274884120)) (node (node (lf 32438747504683) (lf 8781442890692871716878) (lf 32438747504683) (lf 32438747504683)) (lf 5973385241) (lf 3383707) (lf 918826688060964904)) (node (node (lf 104465954168982) (lf 1062977062656868388) (lf 104465954168982) (lf 104465954168982)) (lf 7047258149) (lf 113263120072776) (lf 9298167914032467279916))) (node (node (node (lf 1171471) (lf 9150539929242110165056) (lf 1171471) (lf 1171471)) (lf 106115288670369) (lf 114852565098911132447113276) (lf 9298113855443775946768)) (node (node (lf 1302559) (lf 87970459795468) (lf 1302559) (lf 1302559)) (lf 44535523123217) (lf 3440973) (lf 7084306415907579953182)) (node (node (lf 59927477755949) (lf 101165807632420) (lf 59927477755949) (lf 59927477755949)) (lf 761939) (lf 112160387203096) (lf 9150503887250951602216)) (node (node (lf 12416639129) (lf 936856480001851430) (lf 12416639129) (lf 12416639129)) (lf 7449976939) (lf 7084234350616960499728) (lf 1008911876090232878))) (node (node (node (lf 26939175837705) (lf 9298113889528636407886) (lf 26939175837705) (lf 26939175837705)) (lf 4899528711) (lf 8389402689) (lf 9297915701458217795608)) (node (node (lf 123708011454623) (lf 127550328438796) (lf 123708011454623) (lf 123708011454623)) (lf 14027432081) (lf 3539287) (lf 864777994169073694)) (node (node (lf 61027123585067) (lf 127554087092266) (lf 61027123585067) (lf 61027123585067)) (lf 1810525) (lf 138549740404776) (lf 6863008545114027376684)) (node (node (lf 1126004373065261210) (lf 8781505966376422457404) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040960177) (lf 7527028265980833103888) (lf 7527136373262611120182))) (node (node (node (lf 14295441557) (lf 792721504474628104) (lf 14295441557) (lf 14295441557)) (lf 5302214667) (lf 3490073) (lf 6863008534118911098904)) (node (node (lf 26940786663433) (lf 1062977062656868364) (lf 26940786663433) (lf 26940786663433)) (lf 679959) (lf 3342697) (lf 9298023791147809767454)) (node (node (lf 12953460905) (lf 114354578341924) (lf 12953460905) (lf 12953460905)) (lf 2072797) (lf 105565330604086) (lf 7822320301741961707564)) (node (lf 16980091053) (lf 16980549845) (lf 837748699420803088) (lf 7600923351756606799930)))) (node (node (node (node (lf 40134926082057) (lf 7822320312737077985344) (lf 40134926082057) (lf 40134926082057)) (lf 4362592317) (lf 1121531562716496056) (lf 9150449830861283524624)) (node (node (lf 1269787) (lf 7674674271766769500168) (lf 1269787) (lf 1269787)) (lf 100949364644900102929465414) (lf 3473729) (lf 9298059816646293913624)) (node (node (lf 26941055131661) (lf 8707691943194918322190) (lf 26941055131661) (lf 26941055131661)) (lf 8120901705) (lf 100065222246416) (lf 1134999473395974184)) (node (node (lf 135252682399894) (lf 114354578341926) (lf 135252682399894) (lf 135252682399894)) (lf 7449927719) (lf 136353133035596) (lf 927841584031383598))) (node (node (node (lf 43433863667727) (lf 9150503904843137646664) (lf 43433863667727) (lf 43433863667727)) (lf 565315) (lf 1139548161054703836) (lf 6198817661073102192664)) (node (node (lf 10551960982613777367054) (lf 936826793187459084) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750395921) (lf 3359055) (lf 9297915704756752678942)) (node (node (lf 59926403915789) (lf 129753110380580) (lf 59926403915789) (lf 59926403915789)) (lf 679963) (lf 94568603549726) (lf 9150539916047970631720)) (node (node (lf 12953526441) (lf 1062946276330831914) (lf 12953526441) (lf 12953526441)) (lf 7181262891) (lf 7822104113566684741648) (lf 1008916274136809518))) (node (node (node (lf 10035389090457605750792) (lf 87970057707528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 57729259987013) (lf 3547567) (lf 7527046284777389129752)) (node (node (lf 15100813457) (lf 103358119886860) (lf 15100813457) (lf 15100813457)) (lf 696403) (lf 3318163) (lf 7084369466302363254814)) (node (node (lf 91277957943850287122169870) (lf 882806692772347960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6241820749) (lf 109962706092076) (lf 7822239236948668891180)) (node (node (lf 68723839311931) (lf 9003074060844199149628) (lf 68723839311931) (lf 68723839311931)) (lf 15906709681) (lf 9150341744470226436112) (lf 9298023804341949300790))) (node (node (node (lf 3691192343) (lf 792708304429416456) (lf 3691192343) (lf 3691192343)) (lf 1679437) (lf 3440927) (lf 9297978751853001097240)) (node (node (lf 57727112241161) (lf 78067876003854) (lf 57727112241161) (lf 57727112241161)) (lf 1777863) (lf 3195253) (lf 7600977379558972555294)) (node (node (lf 1378164161762451474) (lf 855780690384781348) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1843297) (lf 112162668904506) (lf 7600977387255553949740)) (node (lf 35738356244511) (lf 2040055) (lf 1008885487811018768) (lf 9298023806540972556346)))) (node (node (node (node (lf 109962438246537) (lf 7600977398250670227520) (lf 109962438246537) (lf 109962438246537)) (lf 4362543153) (lf 2072827) (lf 7822320286348798918672)) (node (node (lf 12684894363) (lf 8560136001704948105224) (lf 12684894363) (lf 12684894363)) (lf 1071971074416656582) (lf 3260741) (lf 9150512885654113337368)) (node (node (lf 59926403964965) (lf 8781496933888400261134) (lf 59926403964965) (lf 59926403964965)) (lf 14564368585) (lf 112159850332176) (lf 9297996775047603634216)) (node (node (lf 31339772715033) (lf 1044931877552914470) (lf 31339772715033) (lf 31339772715033)) (lf 13282196222757368004648) (lf 138553498501216) (lf 864793387331960878))) (node (node (node (lf 13825605775) (lf 9298113886230101524552) (lf 13825605775) (lf 13825605775)) (lf 97926681115941660810297348) (lf 1139544861982818492) (lf 7379409281792660979736)) (node (node (lf 720663361889681550) (lf 96767761055756) (lf 720663361889681550) (lf 720663361889681550)) (lf 14027448525) (lf 3539279) (lf 7527046288075924013086)) (node (node (lf 129754989985965) (lf 101165807632422) (lf 129754989985965) (lf 129754989985965)) (lf 1810635) (lf 123155906297886) (lf 9298275998224501112872)) (node (node (lf 16711622825) (lf 936852081955274794) (lf 16711622825) (lf 16711622825)) (lf 16980484269) (lf 6346391609265000529936) (lf 1117005965339246638))) (node (node (node (lf 97317584773257) (lf 720654014831771656) (lf 97317584773257) (lf 97317584773257)) (lf 99135754527527676485877828) (lf 3375377) (lf 9150359763266782461976)) (node (node (lf 123708011454609) (lf 846773490995822604) (lf 123708011454609) (lf 123708011454609)) (lf 102762974726248130400632900) (lf 3473761) (lf 9150422816960100646942)) (node (node (lf 26941189365777) (lf 96760244781092) (lf 26941189365777) (lf 26941189365777)) (lf 15101305037) (lf 123156845821996) (lf 7379535393577343860780)) (node (lf 1548475) (lf 129757943038128) (lf 6862963493724590800912) (lf 9298077847537477845046))) (node (node (node (lf 12282224791) (lf 74769609572360) (lf 12282224791) (lf 12282224791)) (lf 100344827885064449117683724) (lf 3195173) (lf 9150422813661565763608)) (node (node (lf 57728185999397) (lf 846754799298068494) (lf 57728185999397) (lf 57728185999397)) (lf 2023623) (lf 3449251) (lf 9298086841542593069086)) (node (node (lf 16443220117) (lf 1044936275599491108) (lf 16443220117) (lf 16443220117)) (lf 123709823844560) (lf 109964048269376) (lf 7822347323339725979692)) (node (lf 34638576148527) (lf 8121147509) (lf 9150404794865009737744) (lf 9298059835337991585850))))))
set_option maxRecDepth 524288 in
private def p15865 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b4c32d83150f0d2b4e18783090cb92b4606a85e8959f004427745e781aa179a563c443088a0f140f88ac705392b360198a8895970b7c532828295930d5c13e8a6505bd123e20e848e958f12fc23e80b495672acc0584ac5915202d2128c251053d2b0e1e48442958309b42474a17883e285a14bc24d052d070e19683a90386105a54dc24d15352afe239837a957b107c55dc3f7088509c6138800095730adc1bd4ab78496099a26fc4bd09bd2ad617183a309b60dea559c2f105312ac60f080aa955f080404c8a86955b0ce405844f3863a13ca238c075006611c40444aab83da0dbc0544a8387462a0c1704aa980ea00cc043830388d62a3a060c30301812a9e1d481bf0825295e1688a56954b09340198a8f094a098a517c26504c60b745174aa3864a0e02550c17d02f6029a54fca6b151d064e03f83fb0422064a54ec41f08792a6e01984e29533108c2224a97888a110c0f883c5016e0a6c4fbc4bd08f110fe21f836a810b27dc04242f385e6129c1314a9588ea0e8c26582df04d608ec1444a9386c628f2548c2650987130c16f4a8f88ee12ec2714a8d86c629ea545c0770346022a544c24d053129ee193837e886310c41a64a75847a0b8413d8a658962131a531c07307e1128e12f84a304f528561b18a1494af0c941c24a2b86c20e0a514c3630705289e19c829893f31324260450f883e111a284c361147514161ae831d06fd13fe1b4807307de07b451480aa89fb07b453a44f7883e110a14bc26d052d13d620f84d689e70d741c044ef833e289a273c27b052e12dc25544e386e629ea26bca6314c9135618a89f886e30b0452b40ef86e228aa073c0ef01cd02d61ba80b485330dcc14c42e385ae0b8a16fc2d705bd02e61ba80b881630dd405840b786ea02da14ec37305390a5e1b9829685370dcc14d433d89c60cf21c4c5050711134e28284f688cb1414232447f8a0a11fa258c4f50961118627a846088ab13fc22a44cd89fe13f2265c5090995123e28784cc84e3123c13844d1891e13ca267c48f09dd116626b84588713139c1c4433d89aa0cf2266c4d10679132e269833c85e7133417944a9899e0bca22ac4cb05e509c62548270800311540004a8780f202ce1ba80b294670c541bdc37106f50b9606f8a3285b30b641724a51883e2942163c325058d2a161b180d714652a0e03280a495030fdc20b42e786420da416c807305cd29fe1a0834b015529f61b680a494f702c419c829885cf0fb41734a2780ee27ae18a83710116289c4f54a7984e60a3250ec0751439284e1b783eb142529de1d3841094eb107c1b54a73891a11d2259c50d09c612ca538c24d04fa12b613084a3894612b2537c37500ea02ca52fc2ad14bd29b600b89e094d711ac04544a589fe1292534c0170bc1299e1b08a3c94cb0f24221844707f6084a531c3c90076110c17f82a294c312dc25042e185ae0b8252fc24d04c5297625b845e94b711dc244818894b3004404549db86ea08144ed4a5784a2288224ec05908c7127423144b78a1e12da175c011002a1952046c5e1002e169a042c08d05d60212238c47106e60a6c24e84be94ab11ac24a4a538bce0ac43bf424185b20902448c0eb112129461fb8444949f03940c449e78582279a241c4f5090506461e98448831f063c1818190949b01fc10889dc949705cc11a4a49883e291e1fd820b08891236284848c890f143c2434a4586520e02439c23d048621ca521c41f087a29061e68442947f0934264c50f09920bca51ec2d114770c941bf449b893a126a25ec4f5097928e620f8444946f004c045423f87de08fa51ac1e506d528ce16a838285470b141514a3186be0b2c1bf4a2f85e2021a516c013010d28ae18882b906f5106616c841888fb127423e4a29869610ea244c4ff0911289e26e846b89fe11aa512c36f0842078421d4a2384e628861e4829e943f0834060834b0889280e03b8201143927e61b8809906f613642878075040627e2239ca0308e5287618a83710132283c059436585b20d941734a1b85b20b9a4ffc07913fd28661b78a10942f0dbc21b4a1581ae0e02509c41f142307b421d4a0f93be0222506c07513fd282e20f8361087528261cc8199082d281e1b7843c940b0cb40494a038a1e13624fcc4730165138618782d713f1126627084e30931280619583a7082d27f619384f886d70dac1de843c89f303644fe420f841e13e24ffc37503ee026405949fd86c60e024fdc01310b1130e26184a38a12128a262c4ff098927e6171808913ef130c284846893eb108c1fb8209088911ee271847a93e711cc287849093e30fdc1f689ef864210524f5c31506f509061b2824105c9140e0d3831b011513e621184f187f6111224fc38b080a0e7a237c4e308dd10661ae82e6847f0d9c21d4237846e0b7411f441388260be420c445b8a0a116a242c5030909115e22b8470887f0d1c146443988720d0421f428f893e13c427c428b851e0cfc14542f785f20bdc4f549ed88be22a62878472914f22a412c88a693d70df42218347053d129e27a84a681cf03c4073887c93d30c9c1c04641813602fa1d2c0310c7600d432043a38a12130a1c3c3a5070e0e8a13ec26d04f9279e12882a293cb108c22342c7858e0d7c1bf49e386ea0c6c03a81a7016e278604589df88e6143c23349dd813603024edc0790165) (q (ReplayFast.packedGroup 6 0x3b4440487792be21da466c8cd1306047447348cd8242046c46648db937e236c099896e91af27044b588d7023e232a4b5c12512d527064758987023a270211fc23f024204cc4b8423f91ba046c46841b983d2107c2238a07141e07a420f844714ca281c11f83cf0371281e0f4841f140d06e610a8233046206e40004a6583d2107c1b7877094b30c2455a4a538816238a51fc46309c909be184826e943f0af41bf4a0f879e04524cac8bd023622ea4b5c13712d525b6087899491e3043c478495f81ee257a478c15b12cd22be06480ac90bf0a6c429c33106f5212604e80aa866b11e425e847706ea00cc1268455066a0a621a1c09d01510c7e1d5826884830c7c12040ad813602a2051c0a3068602b22f3c2b90bcd0b0616083c907b91e1e26784808f030eac1ee4779825625b23b8c3bf08790b361af82cc8ecf0c3418b86928447107c11140c181820e043b2c2f905f6287a060c34306820834060820d088910ee1b98a3e871b0d7c1c642f386e6093417942238876088c51c42cd859a0e0a245c31b00262a2a23dc47b091506ce0d980b88a1b0d5c11e8aca867b0cf4286474b80f2283c5434561849a158208ac1150eca1d2c4d9813311a51d960898129024e235a3a5c11b023a237a08ac11512ea231c0908966822b0454462812d12d51d1e08d811f138d045608b81151195140618985008d4701d45078a6e8bcf004c4f544fb89f6103a2b0c01315511406186831b0d4511be1a882e288d31a9418a885285030d5c1408a6505c5022603b808885c308f4170445b86b20d6c424443f847a2b221cac2c307050e361658382809f22bc42f804f11e10dc61b082cb077a10fa137c473005909ae0088a6884cf068c35d4257861629d2000c55501b200020d9c9f7053900062aa8001149206ca0eec1a914b1073e15f82a0836707a40648ad3083e009c0d9865b0cba2b6431c86510ca60dac557865711520adc26c802c8367157c013841f03d203240d985e70d861d941b587790e8e0d4c0e6c2b709a906ce57f8ad3004e07a406a80c9036607c429b841f06d614540e688a909b200b415b8558839b01d457e41b383d20dbc20f843d088e06cc1e782308367107c22383c903d20dac1a880c9033206dc2a181b30d7e1b0456a82ab15b906ce20f844703d20dbc21e83cb079a0dac51c83f305fe0be41a8802701aa03240e6802d156e116c0d941cd804e2ba41f184d909b6137445483a3099a158c16f840f04760e6c1338af4804f07a420f809d0412073a004c1b7021900060138555000207342aa855f07f6082c06a80c900121e2c3618355041e11243b283c914a62b9a004c0c900120d441fd820b01aa2bac0ee820f08920f243c282b115c907761a883fb0416083c22483c908961e0c3b4874b05621352000c001039b1974330844b0cbd000606480010d8a0026364844b15bd0006569837500ea0004004878715a21e3c3ac87710f1a0b5c1ac81a307ea004c1f2808b08ce11a423784c90746140416f8257081d0026000807515a600243c585e70f121dbc3ab83550399002603a80d506a22bac02980090eea1d743c881cd8572004c0d189ea8013073415c844b0ee5000603a837515a609540ee85610f0e2b443c787590f1a0b5c1ac81a307ea0f94270806900ce014c3b38099083a2abc23a84770746132c266846b08aa0b7c135840f011600241b8838d072a00443c083a104de133c00041dd83ba1e2c225878883bb0354575805303ba1dac3ae8aaf1152136401682b705621df43c2845384e60dc20eec075039a0a9415881dd0a8605bc22941dd802207740d4819f0eb51ae60f8823088a70eac1ee83c908961e0a0eec08b0896119c4548aec839b00b426c88a908962bb2029c1dd013a08240e640278a5615540648ad307ee009c1058449078a014c22986c50d862b5435e8351057203bc1e484d90d821ae425b8511849a00d414e445393ea114c3c587870bce1dbc3b2835505722b9a229c3f7089227d406a81b30abe114c22dc2b90562116a229c02d00ea112426c84dd115211ac2298099016200cc22d8013010e01940f18afa88b70f243b64453896e22a43af8a9b07921d8a0d9cad10bc2177c1a883c90bca176c15684d480a70fdc0d98a00804f15540648ad3160214dc2aa89f5004e1e2c3c385e70ede1d5c3b28355160a2aba013c55513ea035428a80270eb21d443a7835105722be2016c35106f5009e013855f0572155a013c55513ea06ec57b8aaf1152136401387750f1e0d440774027955e22a426c847908c211dc23584750746026416b807506ea0ff41ac841d06f6132c22987710a22004c22d808b010e067c03485430752104c3a483e300620b7c029823d004e00b257bc75f0ed61d9c1ac80ef09b222a457b4b05915213640774b0387921122580c3f70376280257fc3eb15d12bf653780b7013200c43a14afb94fe111257bc07515ee1d3c57cc4d50e812bde5788aaf0e852bd635e8751155e1d7a579c35109a92bc61028031016d2bbe10180b495db2b7c3ad8769013208045374aeb8bda112c56b4ae9883e0dbc0f4843a95cf13543a34ae58ed613543a641cd88460732556c033155a0a6a571c09901612b86058809701552b7e06486c695bb00444f584ef00ea032435d4adb806602c256cc0d50b4d2b5e06a85ea95ab035406485be95a7) (ReplayFast.packedGroup 6 0x1a5a0a3c189121224540a382c90f750c7e18983750c1a180455783f500e622a423e824109b218941bd824d065e12a2171c2e306f10bfe18f82ff06610de6189862d10121a8415c8099107a09043f18201034601943a5433186622b0a171c2b1055a1894137c0730481061653a80d105a6112c189818507f6082c22483c5079209a41378809109e1a8457987c084df09bc03a86810b761a9c3368099006600b4101847284df09bc306880b005a2b6426c426f813209bc01980b1052711e445484bd09b2217a137c0990c5e17ec101826e84d3082c1fd84490792166c1588528830b112c2cc844b0ae2112c53a80d115da061453a80d105a6112c057829306620b8c0f1826886630afc26a4269852209a40d183310c1a202c0198351005a25ac26c871f115205bc0db86b9016d0cc61fa831301322abc100826f08ee18bc235833512f2077441f800d00121ce2149c41b07ea112c18980af054a0de414984d506621a8226ac347079211c601e82a0866318b440482b9155e20f423b846b12f20774006873500130eac0b7800885270dd4158860d0c5e026455782d708ea11dc22a8293099506162258a7501a22bb4169833105fe0c7c0c282698d020804238418585fe0c7c169844b030a09a4171431f84e60afc51042e39012239c427426983460bfc17c831305c618bc4058033013227840068a1f00220b2413483ab0e710b8e0d182ff05f20fd4189837505ae0d4401689eb09b2137400688a9099211ac557824d14b21ffc1d582c904d1061617f82d308960a940c28a2305c506161bc8a7503c60b4c22582b1030a18ba171c2a505fe0be4316880905722abc41e847708d625e40ee800d063e1cd20c2c2a503460c4c158860d155e080450e847500ca0e8c17183e303090cc653a844b01a22bb41698ac3088a07c419884718d0216ec35386a101320ac4137433194ea2b0c22580d115da0b4c238862f1016213c3e182b1006613541988a9688e329d456182d30886111411381f103c6112c0688aed08e1136e01b810f120511c60d183c506da0c4c26d826f012e0ce404c80ab0c1a11c440444db834606040328a1d0c1a0ac440444d780622bba169c451089603542c582d301aa2bea169c4ff01aa107c1b7845103da161450c8a1b09ae0f8c2aa8583055200b44d284d909b6019445483a3015619a4569809709ea0b4c4664a75889611442c542e386da0b7c171823b00ca29d41444afb88a2220620f81ed06d6160227ac4f5102a2bec44087a695f71fac10187a695f31ea457bc2b30f4d135e20f84d715eb02740e8464983f61922578c07903f602da52dc24d054e0982527c079040a293a4edc079040a276c0728a5a93c301d44f080b095db01d403c8676956b1ffc55a880495d718bc312823d0c512b9e124828895cb05740b385fa93db27b402b4ae18f8200cc2fd479382c6015a324c1fd0f250cfe0ef8ae0852f08f43248296853f0bdc1e482c3067e0d0414f82ff08850a5e153829695c3027446d4adf83fa07ec3ce4add87820a32562cac509212b664548ad5896e2ab23a2c23b0e892b4616a83848c9319245684ad3847a2b46186835705bd27de019826d13ed19a61b78668959b07bc50d4ab184261112334c09d15611026018866884bf0c5c1ab823d05be102412f4669806619a24fbc0b713ee2b2a13ec2ab04f90bbe019826d06b60dd404c81f7083a02d4176847505de132a565c2ab05312b2615a826d1599106618e841880b30ad402c4ab788be015a3a2c0650e8917be01b85ee956b08f440542f787920b0c1ca82f706fd0bb61ba82ec953f0fec22142ed84da00cc15589c101620bb454cc4cb08e92a2e1268a9e950f1c4c0ae854294eb0d240554a1b883e1dc2324c4bd098d16de32480150b6d11c603284708507091c3a2427f84fe0cc414142098412286c1c04a6f87f611221b4c37506d129a6105823294cb0f9428649e584122792473c20111cd296630681dd0e3d28d610183b6943f20fc009862e8463082c1184a1b85f22a6224ec4e5056e1272507c0310169281e03a806515c1271e08781ca938309b401980b113ee0a62281c1f700ea0edc4ef850292cb0d8c18e89648e8f1d1c4db406f848e01ba261c34106960292247c4c304bd0da604c848e814f0da404e81df00e6029a4dfc363063a01cc50d42e186ae0b820eec31b03b9103e18d840e934b0d4452c474782261d1a234c50108d1267e03c8af092f30c6c545489986be287a3b3c31b0ecd1d1618e8898819f034c3a240c1819e03024bac36114f525be06e84f289cf09b4273440f87ea068c207496580e60b624afc06d0145236e1b680a8910f03443a2406f86d201ba07cc34b087903c6087890681cf03c44af80e712ca03e444348cd919a236a4b5c01113d50c8e46b8135047d01be191806e92bf03c4449897901d6267a473c09904df09bc059489986ba0b623a2c3631489176e2ed8745006217922edc0370066176a440c037016911ce23980b48f0f00d437f439f87260e7a1dbc09914dd0e7e1cf878701c50ed63d580330be101c603883f0867b0ed41db833d085d00b6184802c90ef0cb420b450d8616143207ec8df12ea04dc4e3406f80de0b62079c0fd12fe2594079887c81fb21dc07480fd110d21de44c80eb1349040e20f8a3481e321dc07d80f1020621d243bc8770202))) (q (q (ReplayFast.packedGroup 6 0x8dc14783e887bf078c11943b187620f7c3e2844d0f5d0f7e227844b0f610ec63e487c708a21eca11fc8d7047e04e409188c482ef0f840bb43ab871e038a044c19d01110de601b8079016d0dde18c8a3686cb0d4c15b8a32869b08340dc427784ee0b6c4394085810a0b82035c06300d50cf604c841d01720cd61368a98866728fc02a42bf950e05840b28748857710d421840b9813201e410080b8825b0db413982bf15b903f609680fc825f0cb420a40c38136030a096c12d025e049c09488ea825f1d1c096c135026e04ac46f40fd825a04bc463813901f904be09782ba825b25ec468812d130d0cc615b8abf133d0c061fa81a1149d0bfe18080be852f032c4ee42418846110a0e1c3c5052d06d61fb81c2832b02640fb80b480fb01f41fc81b50329040e01988a9096e0a4c0f88449078a0902058c04506ee02bc04180e10206020c057804505fe02c2006c03100190cbe184846e84a30c2412842e186160b8218fc35715050bf618c8a2e85930ec419e4231855e0cd20d9c2af153504361858a9081670a9c53840b1815e0ddc02280e101662c0405882b10572163a058c315008a02bc1bb80e101662c0405888a909b20dec1aa82e7063d02c602280af06ee03840598b0107ee01d404e836d021a02640c48aaf016200cc1188796821b0c5417e810d10121fec3d08355002603bc01884e50366118c0f3805702be1d8a086c075006602c405b833303e228cc22484d9078a2b52059c0af008a0bfc004832f066222a426c8479090611dc235810d062a01d40578377008a0384164834d06f60ac411887e10f7e0bc414d8733016605bc1d583c507be00341e08782869b0d542d0433180ea0cc2086c32f015e011400482ff00ea0cc445484d9021a20ec428835501dd043645484d9062a0ac40868a3306aa210a198c09905e202c2197c09d001215ea18fc8a909b20c7c15c810d005a213a18fc83d107e0ac4016410d857200cc08642fd85620ae43fd42f1806600c43df42e383f607f43cd410d849a0432169c2b100660c44077824d09b2043425b84e2857704c446541d18ba6004c394409d813a108c0ef81d08537004414d4069802e13ba007c00f00d2021a14dc19f011506ce03a84dd08d6136445481b2852712dc4548033052302dc05a82f1144d0a3603a80b684eb080c3e5426f82ce0152128c35105bd073e13981ce8463082c1fd8449088a078c0d58231079e0f4c1284269806e18b2128c34706820a32120caad05e20a720d9ca07010d062604c84d6830b09cc15d825082af043c0ab410d88f222a425e84d910a60a62059c16f0f010036101800c8013002420f818908a202cc2b980b3021a0614004841f08a20c4c04c888106a60adc1bd84d911522abc0d98443088a0f240f88a0f0f5506ce1fd856e82af02d40ab848308f102ce0c28009083e0dbc18980d103d229240dc836b03e208a405981b306a60adc1bd84d91152159c018899f016e01d433740b3837207c4524831304d222a426c80b3048109a604c8aaf076e02d401886628483107c1b581b3943609a2086c1850012107c1b7831305220ac4019824105fa06cc0f481b906d608a4086809704ea0d32086c36f14360434134c1150ab106ce22881b30ae509062218445078a07c414980b506660ce41bd84df053506ce0c28313013206cc086c2b106a60dec26c88a9096e04320d9cafb00110616004841f030a062604e81e103a1061600482d308a2061428d80d103d2292457481b907c607c411485190a2606241a98313076e11dc45484cd09b20dec152852107920f741cc840f0a2d062620f836b0a3d0616004841f06de0b4c189818501a207a452481b906d6286c0f8822703120d4c154837b09b222a40d985ad155e16aa0d9c075076e17bc05b4189815e0a4402086070bfa16cc2f185f50346136a0c2c2d308a2146a059c35315710026004805314e90026169844b14ea03440048313016615f20a3c3fb04161122059c353013214a415b837b09b222a425b8aaf016604361368033156502ce059807515da1a841fd820b160502ce05880b3006207c43ce83fb16061f02006c15f021e055a004ca7501a20b4c2258313030a00241fd820b08920f141e4800d0c522014423803305620a4c086400d85a60fec53a820b08920f241e2844b04d2166c53a80d105a6112c189800d00660a4c086868100ea02c45568333096e1364519410d813202d4058820300ea19b2006c60d0b7617ec04c8075040600dc0d9826f049a1892004c18514ea0344169844b15da043431488050d3a1f7c557847708d625e40ee800d00261cc40048838821b29d406882d3089602bc17f810d0fc618b440486a1155e01cc23b824108d6122c41e410d88960b4c53a80d1015e0bfc1718aed06260c7c019814705f20fcc137810d0fb61f3419a8ae2821b00cc08686810ffe004c126830312f104361898aaf066a0624557847708d613340d1897903ba280c006806504820d9439683e302de06dc0868399081d051e22582d314ea034457680af05fe0b8c18f8033062609bc0a387db0cee1f340098099016227842018334828f00cc1378a7501a2112c18981470d02068c3ff80131515051e1fa8033015e0b4c17f80d108960c4c557820108ee11e44548335091212f426c885f078a112411382290082051c0d1818984de) (ReplayFast.packedGroup 6 0x15540e08177064e02fc5468a15086a05d4046c5430aa205841618041011a176c2df80350d8107464ce890b029626ca0dcc23d016505de0bb8043037615542b2844f0abd05de509804281f7295c51e80e786ba0002069c077053501be527847b133d010e069806f02ee039c2a8802703a2158c20080bf0a860e6c0cc80430ea21d7c04c89da8087034c0378177037208941a680e70aa202fc0e883990a860b042a9855b0086039401b88fd01f623da069c06f02ee0d3429b406f81a601ba0e8c0d300de039c2a980d302ee0d342a880bf0a86066429b855f0ac60c4c1fa830115d2121c1f184fa82ef034c083c55f0ac6112c2b240e38ca201e431c40d381ce02fc0698215019e0712069c0d301ce02fc2aa81e306c60e0c15284f9060e0be455180cf09e6150c1c682e5072a008c45780e30ca21d5c3a8875304d609da071c543020e1e243b786c307ea038a083c0230a860b5c08383f502ee1954071863882ef0fd42a1807704d605dc0e885e10eda0774081846683a30fd42a180e38736038a0bbc6bd0d820e6c17941078cbe1dcc3bd801704ed038e011854300f2038c32d81d10efe215c17940e381c6169c32c82eb1549038e16b801705e609dc3bb40d381c6034c06c855481a7038c07380bf042a034c0e240e382ee041c071806f044e06e2083c1070aaa034432f844b0cb9038e33080e301a215520d5c2b7159d05de0bb8083017e039c0e282270a8606640dc81ab0eb61e441aa8ad700ee2b3c2f382b705621dcc3bd84530f0506ae0bb80bf01ce020c0e282270372112c00480c90d9105de04180bf01ce071411782270a8606641ef80d501921e343ac85e90d8a0c6c03b83f5053615442338487149d039e0d585630aaa11440bb80bf035e157c2a18a67150a008c0ba83ad01cd092e562822082ef05dc0d58554835b0d04523417782ee041c0714177842a02fc2a1855102c205dc108822b150a06b40ba8a9f06820bdc02085db11fa122c48741ad82ee08441158a85017e150c2a8816107f611041e48237006e111402080cf011b150c1b18a3d0046218c175808c82ef02fc2a1855102c2085453783c902ee08ac0fe8a85035908de3c2844d0f0506b602081750bb624320bbc3fb00fe065a05fc1ad02ee033c05f422b8d8e113436440bf837e05dc0cc80bf0ac60d8c0db8555089a1d7433083f500ee0c6c5428a3d05ee17b43ba878500260ddc1b9824d055e115c23682d7094e1e2c0c3c2610476259205fc17706c202fc51c841f05f2111c1bf83cd087a05ec21b41778abe02fc0bb8a51036e048c2aa4177837e061c3c6878f089a05da0c3c1bf030e038c0bb4187889e05de0db8554817f06dc0bb81ad007e0274109403f86c6032c21a809b05f602fc5428395007d02b60f680ac82ef06fc037c06f0aa9048e2288562805b088424c802c820f113c226878c81c71e3c2288790817b0d0455d406f8ac611442af406b886a1b22031c0bd08e2010200cc01900c6049445d4039872e0a5401c83c709a21172031c9290033047c09b88bc800b13fc46088bd0246230a001c25d023a13d428b813712a200141eb894f00060e3c0bd8947079e03fc205839f12a5000e12e811d09ea145c001886d026e25441eb894f000a25541c880e3020e08ac0bc8925128a0f3c1ec83e112a625341c9823700c6006412a8259004601bc4a5406380c613a4275848508ca05dc03581870106071211bc4050382008c12a82370032252c27584d304960b6c1f440e384ba047427a813712a225544a38391000a253c07f80e30902133c1e7849f0726254a12ec00309ea145c4358929024a24dc12e83d712690976092893704ba10cc0f4893b080a0e6408883870826041c0ba43878a4e00ac2cb425d824a24dc003c1110785000e27a85170742049408e893707ae24d41ec893300a20974001892f023a24d40928937079e24e41c9800709d600640bd893a80330e2c202839c800f04740928937045624d41e7893907260ecc1ec801902f624d449d840507160d8c269800712590066269839307660e0c0bd893b125a0e2c202800787c20f9c1c48525089e1472001c25d00a2000c2058105070e13b422c8019000e249a1d0c00309ea24a409b895107ae0f3c1ec894f12a625341c78101072609741d084eb08fe0eaa28bc517125204cc4a445178242047449844ff89fe2544090895a89ff04e40928948888b1114112817489eb13d427f88bd022622ea27fc129022e24a227ac943117e047449544ef80261e4a272ca55044112e60ea89c680df01bc1224291897211d4148427f80560eec13f44e386de2b3221fc31707ca10fa26fc24d005e12e414c44dd844227cc5064431818a10c2056c36f0159136e539846e87bf03641ef44d7822a04ec2aa44d5883a1b7a266c8bf008e21ba259c4b3099a1b540fa86ca899b07cc0fc86cc896707dc32444a9824a259a245c14d120108063cf86cf04021e52244c1ed141504360098502811f0d2c054405b847a043200dc08f020e016c00d4457849a0c6c17984a90816115c1bb4473896610ba237c41d03b2271a21ac363086910561088414886b032c1c0437983f208844f98378886301ec03681c11409105603f829681f30dbc07c440f864e0fdc20843f987ee112216ec2dd03a3074400b80110c3d0b762db8692851f0ca41c2423785ba)) (q (ReplayFast.packedGroup 6 0x28f414f8237054a0b5416580dd01ce02e41be8177089a1dd40b08147034e07340354177811a009c0c7808d000215540568027053e08dc51e8773049a0c640098177047608f43c482d900ca2aa421a822a82ef004c18c808d000215540568027053e08dc1268261094212dc56480cb045502e604680010aaa02b4013829f046e0b2c073826d05aa037415280fb147a13cc522838105f20bec1838241028e010c3c887890ee61da411e824d00260bbc130822b0942190425b802f1595010e01384f301ce00042aa80ad008611340d380b8828f00042aa80ad011a197c226866081f70d8c01340b981721e2c11e877481cf00042aa80ad011a1dec226877c81bb00042aa80ad011a17ac22685ec8003009c07d80010792039c06e81e481f7051c10a802702ee037c06e80fb0bc105de0a3802714ae2a142f040018356051c0bb8027018202b400086c90b7e037c16682e515a213cc35f834105f21b0c22183e50385000612a81470002009c0608043035a0ca406e896f15a228c429185e3048a08f402085db122506b60d5802701b20dd41268177062e051c056802709e60e3409185ed0b4e148c2f1807505ae0d5c1f280db15a610044fc41ab828e009c54285e4828f05dc00080270182010c022816101ce06b418b81470aa201040d985db035506ce1e2802700861b0431c824d055e00d4009829d122a12ec16583cd094a1afc48b88b304f2296a0a3c16101ce06b40bb8027018202b40a381b30d921b0435d863906e609341fa807701b20c5c01384f3071a1b0c35f82d707ca13242608ad28367051c4f2816101ce06b400081b30066058407380450002009c06080430355073601982af049a01d41818376836719643aa876300ea2abc4ef837681cf085407341ad804e030410a816101f61af4022800100861db401981ab81b201044794177804e030404686c7024617ac0bb832901ba25bc1478a3114ae1e24161877b048a1dcc11e82f1008223d20bbc08d024617ac01380c10d8e000410a80fb0cbe1dcc03a837708ce22a425b81b30f06039e1e480e682472a1401340e3864a13e205cc24312ad00060bb80ad004e05bc2a1800109e6295c1c680b90816101c0d080e3028e07943ae87570ea21d4c0d5875481c705dc0b78543000202e40d08027018202341e983c9051e0e0c0d681228173009c1c68a570aa205bc2a181730182023436385eb0ee61dec00a8031056a02e41e983c9051e010401188668173023401384f30f120b5c06086c706ea02b43c8838d08b61dec4f2814703ca1da43ad833d0f05000601381770aa205bc2a18215011a0374000850507a6051c05c875b033e197a05cc40d0806051c4f280270182085404680fb01c60dd40738123039a01e40d180370caa194c05c824d08ee08c422a85a705ae037c279865a8247009c10a80fb081a101c20586510ea21d5409180df059a0b942798753069e036c3ab40e7804e0bdc07381e585ee0b0c1a0838505f2110a0e6c755034619620d5c35b01b505de01380d9008605da0c7c0cf0cbd058606780268247038c3a887550bba01d400982af1549041e18c80131549038e36382670c7102b601380ad0aaa0d8427c80d903d20be45218382815b009c542802701c6032c05640e3804e033c04681230cbe17ac36381610f0600cc0c787730632038c083418f94ce009a0b0c02706c20bda091c123004e0d8417b855a8247048c0138a670aad048e0918515006614da091c1230a2902de1fa80b715e1048e07183170a6e041e157824d004e033c20f810708f212f4564829906722b1c17c83f3146208c403a8656820f2bc42a940e3855e093401380cf083e083c54f8551078a0a7425f847d08c61e4c0098639032a194a05bc0790461023605b8555004e0c9c21a8027064e285454680cf00860fdc20b83db0752023206dc30b047a0a9c126848e816f27f4013c0b7020e15540f4810701c60b6c06d8001016e1554013834d1492107c2af83510612010c1b58235149605bc2a181230aa2058431c86bf035616fa0b0c0e502c2169c0cf893e82c30394198893f033e195a091c74f0e821aec3288753039a177206dc0b7020e15545248553016e041c2aa834d0abe038c2a885370086079406d841f06d60d4418485150662156206dc0db1495041e2af8123142602de05b856481df0f141e487850a221d32071c0b70aca038c1f7855c81c7107c07183671421038e077855f0f12114407140ef80860fdc1f589ef0ab9038e5748554816f041c0b0855f089e155411380b701c614dc10683d107f1038e2aa83f70086105c19080010eca14da05bc55f089e155402180b70416063a05bc2270abe113c2aa835502c202dc05783f7008607c41fc8a0102e60f2407786550b4e196407182d281df02bc1fb8043140205bc0b983c907a2150c011826b0082176c434886501ea218205bc2270abe113c2aa89f502c214ac03a80ef076e02dc3a1803102e6177a077c1610abe089c2958075089e15541aa80ef07ee010c50040ef9152136423b846b062a05bc0b9854304d6022c0cf875101de1772113c25907da05842af844f0aaa010c11342598abe113c2aa804302c20fdc4f78227800205da0eec19d037713941bb416182c2157a083c425020d05de0f1823482c3113c2aa804300da078c0c040bf855a268a021c0430376) (ReplayFast.packedGroup 6 0xf6404781370e26172446682b705720ac4387870d030a1c42048c5171181023e098813d00360f5c0cb401b803604c202fc56b0ad211442b6401b80be024400d80eb02a2095401e808f157503ae55e854b08a2153200dc13d07ae017c07581490036053401e8a7f088d024602f81290ad1017e0a58545027a0f641eb81c3061e017c14a815311fd017e09e83d707b20c3c2b581cf029203ac227814d00be02440ba84e30046279c3e041cf8f5e1eac0e789e715f1070e4d689d501da26220a0c14103a1065e0a4822f029905461fc836c829305440a489cb01d226120aac839106e11344094153923603b447c414d9262250407689588293054407a80ed12f9023e1a0808e826f052c094c149007a0532075c0eb025103de48e88b5026e23e2075c0eb01da03dc43d414f84ce1b4a075c985113e03ac4d5414d832e25020a4c14d029e26b40a489c2829b26f44e7814d134d05464d5896301fe26820a7c153029e264a09ec13d0385052e0a589ad1326054447f414b82aa052c0a6891e82ab270c0aa890486072134421885501ce21420a2c03105c9050e181835c8283050c482814111fd050e0a1814486db095439182550e4e112c39242cd81ae0b321b5c5d10b6a005c30e40e3819e038c01140bb8176038212ac2550e76113c39f4303860618d4228863286071134181435d8c32185c225861484ab1134228873c848f0954123434f86ba00441a742e585ca18fc00a863686d316a401b85b486cf00c406e42e580220b921b0c361076a00c401b861286c3170437380350d9d0d7631080170ba90d3e009872a860b1be41828700869b1a241f2868c823b238c4be811d13710d264be813713990d161a285cb002e183a1a2c01300221c82108c0350641065e4ae814d129101fe03f821107f6065a19ec44d0e0d0ce6087893c866f11443554333889a171a05ac0b5006e0cc6198847883cb0aac0f240638692018a077c2a7087d013e15780ee809b11342dd4049809e13340268048866312f4190432b85e20c9636880350df90c8e0bc817b08310c8613682a7151101a6159806886370f0400040e786160a9c07342ff86be0bfa189c3731581066e4f9819a82d305a40004311856a212a187c9d1130603b44d44305847a1bca0cdc16503350c0e227863086030af453c40bd87aa0f2c05e8a7a8213042c08481710039066e0cd822085ff0b2c56e405780260abc02b42f7806609341578ac685db015442a41a18342276a00cc10f00310a6e176844f05350bb642a8451106102361b180cb07050156157808c8007000c02a42eb85d60bb44c28139119d0bb609a813711d10bae477898f0266274a162c0ed11050a8e06c838c85430cb4195801c80770f24063803a84eb11442bd403b80760b1415082a306920bfa0a2c1451325047e08f80008233046417540198032254208fc05d04ea047c09b84a8823f231c08f88d285d725dc4e4811f1369046608c898b0226271208cc1190ef1095e136825685cb004c358427580ba25ec4db811d11c1080622686fc83ff12cc100827503fe081436c427584ea1b5a16dc32b07ee29da169ca01065605ec20842c188d21404184830f0d510a764518427114108c61188ada825304a4442429b889620ba14cc2ad00d10a3e03e857082db05b40004129825226aa13cc1fd03ea1b820a5c14b02a226b2098c13b022a0002095c451102104a60808962822f04ec000404b83d60002005c04b0015017602e81290262045c4b8405d80ba234408988dc80bb046409588c4807b02ec02e803c84ef043c46c418d8e0a113c384418b83160634091426b86da2b9a134c6f30dea11343714039889a2012012ca9f0425002e0058155004a00e2133cae1006209a2130c3e515a50806259820081b70d5c06d422b863208aa0b1c16302be1552007c30f001d095e1ab825684bb0d843b8425981320624125c20309b503f607e813f827e0002120c97f01ee258211fc6ef046f1ba41f286ec816b00dc0fe80b484570abc2b04227821e0836072815b1321030e10680c2841707dc04c8033049508261df800083d307d425c41e5813201d44e041c380020c8c11f41b381ca25b20d5c2a7035506b603a82ec83570d6c16b823d06160da40c7c4ab098209ec0bbc42705bd05862538a5a828f0c9c5184123868a0c12083c31114bd03ee199837a81df01d40834039875e00e2024c04910b1039e126823d04da296c530829881bb037432380130e19037600880150ccd02e606388da815b0d8c104408d80260c5c03a8aa508160732035c24511d9010e1188455066e2b6a013c319145900060138001150a0372000c06b004e023405680010aaa03ec51e80b90456033c0658147071a010a035c027011a02b4000855501f628f40358551053e08dc01a83c50ee60934157829d097e118c06784ef028d02e60138a9300021554013808d015a01ac2a8829f046e00d41e280b9089a1dd415780ef097e11f457881890eba083c3b540b9806a1dcc12682af053a12fc23e8af103121d6c107876880d702340008555015a009c14f823701f628f4035838306fe0be419481470246037405c8773055e004c065822b00660734081821f156d02e6013808d015a00042aa80fb147a11343ba806b06fe0ca40a381a707060a7c11b81cd01961b22035c027011a02b4000855501f6)))) (q (q (ReplayFast.packedGroup 6 0x90c476823d0d4a00d441741258c4604a4092405786c60dfc17c802901e2032c51e829f03be07b40f180cf089a04940a4805702f7148c30180b70c25052633c8687016e1a22092c1f30c1d00a607880cb053e077c0f581e303a600a428289bf12ca0a941f1823b00020d6c1dd81490962142c217812509a905261dd835b04fe09ec13685c2824b10bc226841d0db100a606781e303da07ac1b18a3d019603c4134829f00521b1c2268554805300a42e286430dfa1c04015814d06320522014c44d0b821ba401486e681e302841b18a3d00ba0a0c0f681eb0002032c1b18a3d053e077c0f180cf00ba074c07882a5020604940cb815302ab18640dc868e82a702d4564803314ba061205ac60d013202d42fd41258c4a2074085c1bb0d2d040e32285c70dea1c24009815281e3032c1b1829f03be07ac0f681e3019e074c1bf82f9060e042c0aa819701e2148c17686a681e30934136817b06ae08f409280f104f6128c1e284ab095e12d41cc844907ba040c25284c5093607c40ac86350c32097c110419790561a843168013039d0496000804104ce04920bdc2b5054e18b20aac36306fe0be40658a3d03da078c0678625103a00d434b410b86c60dfc17c80cb147a07b40f180cf0c8a1bbc01a85c681e308f41ab80f0805300ac077400f80ba003c0f181ed03d6077c514802905aa0d8c4f48a57019e042c30882951025042e085844d0406189a085c62904de20e2014ca8506c627a452b81df03d607b40f180cf00ba13cc2ca81d30052042c30888130d0a15543f686e51042004c526801d07ca1f3c3d481a3021e222c0bd888e82170d8c4f480cf02160554000844d0c4e1be434d8167149a05c43ee415594ae033c30d86f100021a4403388368217033c40186dd0c0e19f43b08067834e000a014c8230c521bec40280010d3a20e4526816702e21f7a007c0d703c6055402e8255019e07b40f581df052e2a34152851f00ba0a8400785550fda09643d4400f80ba0a84297819700ba042c2ca830b05ae07741cc83f7064e0dd40e98075002607441548099083a07dc506847508ee123426584a508d6072c11c826305fa009c00782c90052093c0338270855301742bb42a180ba166214bc2950c22189c2268628852b033c14a86851042015414f881e852b033c101826e8523113434d42038406113440182590f7909be4268823100a043434e425580ba032c29e415583c601740aa81dd074e16320aac1ed00ba0d8c51e815484071554226877a8403113437d41ef8e4e067c3eb41e984da093415384c9095609ea0d5c0330526117c0c2c02b04dd055e1ad847304f505463f5881502a21b8a035c363147a207418c801300d503c612684e6816f09b40d5406b906208f41b18a3d00ba052441582c300d5016600980588007059c21a800305f6118414b849703e20882001c045011a10d406582a505f61904017800280bb033c02e4043849a0c5c1ba807907ea010c547409f862e00cc05b405d859a078c0a381ed01e2017430b85af0c32077c30181ad0b8202641ba841d058e183c18c835f0596141429182d706b20f9404f8a95076d027e10185f080bb051c078818503d207840f7809f000216b40d685a3013207dc51883bd05f213dc2d48369078a01740ab41e981e201340c2c1ed009603c40d681df03a60614226860b0b8a283404c81f708ea123423785f8830b18d42e3860d034e28340fb88a9092208840ae85fa81e3051c16380f103d21a0c1af81d3059628c4282808d05f218f40c2868704aa1a3c0f0841f040219e212ac2af0206141c26086890d1a0c5c1a6835905be08ec144828b068e0ee417b833b085d07a60f681e8824b22dc092890683d303c40a382c7059602340ef825504e614cc51882f9053e11343508681055e00cc04c81f705220bdc246841b068e19b417f81e9000109ce34b844d0d290956321820b889a1912100c09905ed027e1af82bd04e622641c182f5013e0aec18041dd87ee0c9c207817b082d07460e68a09009d058e03a81fb03b903c60d682c7028e0b2c51882f903a2015e14f81ed03d6077c00081f3037203c402b87ef04b21eaa02bc05500ae058c3d840f18dce1b64157804106c203c436741f38dc620743f582590f4d074651882f90596051c0d682c7006b0a7c0e981ed03d6077c0008167006a06ec0098057039e113440382590f7d073e4288503101106ee0b3829f037611343fe82590f7106ee421883d0ffe069c105403580020a7c0dd81c3055e00d422686df00821b4419280f0806b0abc14f86e100821b4c01a80f08387080437f41bb8de6113437a405780660abc081845f00ad06e641a882b00aa1bba0d6c2cb0119065e19189f0830b0af4282835f04e60b1c5734171833a01dc0f981ba82170d6408541538b8e1c0c37a86fb0dfe0c34015814882a302640d6414d8de6004c2e2404d809a16e20a5c1f303f21e920a4c357037104de087888882531bcc3fe883705de20ea085c35b0b2903ae0fe89e280bf017c15982a91029023e3d48af70f5d006e09e801b00c70f3c098401b803604c202fc819054e209a01ec5f10bee113c2fd401b803605c400d813d02de0f64047805f07f22aec01e8063068202a202fc12900bd023e00d813d07ae05bc0a5805f037e0fdc08582a1082d006e098801b02e6006c0b58001027a) (q (ReplayFast.packedGroup 6 0x60400cc1ed0031007e20f80250a1d006600180190b3e0064001801f03be15e200fc035003200a410a800303d6007c016855f007601f4298403b838e00ec1fb800303fe084c1fc804b038221dc1e883cb0231012e3258673036619aa016c03b03d6000c0e98001009600b429f404b8d660074389403b836a016200fc035003200a400f80690076000c298403b80c2007c10a83f7014a000c0f582bf009601440ba80230076043c1a788888077000c0e985f700761e62028c0c7003e0fdc05280030ad616442a58021021e005c436403b82e21eda00cc02903be113c2be81eb005200d4227800103a6006401d8535036a153c14781f7033627fa01dc019005207ac01a844f0002074c04180590a9e00b60fb8165034a137200cc0290032113c2a04019806a0b9c0ef81eb07ee00a40e9843100c2113c00080190d02202c3d287cd062a07e40ae8077033a08840168493092a0e8c235808b00761c7c05280170ffd00ee1fb81bf154e28041f187ff04b6094200cc029006a113c218853503a600a401a82e70862077c0f58061089e017c1fb805d00ce01a405280190fca1f6c38c81a5005a0ae4156860100761f8a00cc001021e0c5410a81d300ee0674110849508d6022404580650032031c0ba82dd11a600b40288625002e176200cc10f0032250c1e784c3157501a601a843100b1019e18a8029006a113c03082e707ee074c3e1879d06a201dc0ce8221005a124c24a83a308d6022c03380a50e2e005c3dd406787ee06fc5538a0107c61eec12d82de80bb07ac0148035089e000410f805d15ca06fc0638947022624ba030c1b10325017e0a581f50f3900f60ce8378803f07041fb805f003d00a60f1803d005201f401a4029807a07ac0ef8555006a0cb40da81c108622a042b9821307f215242b483d10051007e1fb81c1140206d4196807b01260254066801e80bf05fc097403d83c614b40ef8573007a162c0f5855500be00742b4405f80fe14e201ec06b0a5a077c2b98067006a0fdc01e80a5062a01840f787270fae1bbc40e807700bd01860f5803d0aaa018436b801d0f29018601a83f700ce07ac0ef82e7007a2ac41a380a50aaa01840cf808f04260fe41e480b300d21b8c00e87a681670b3c135408f80060d14070802310e205e4261406986aa01a414c881e80c31abc00e870a80bf29b4557403d83d6155401a82e703be0fdc03380a5007a07bc39387d70fee20c440e87b300ee0d4400b80e5021e179c30c803b1056083443f82ad00c2265a01ec1df0ae615bc033803505ce0fdc05281eb06aa15242aa800300ee067c02f8345004605d404787a70bce00f2047c15b026d017e0cf81eb0aaa000c01d80c70166023c40987a70776017c072810f041a26641ec8996811f0d5418a8017011e039419c408f8f5a023c3d587a9049a09b411e83bb095a09ea059c0c701360b3c53e857f0ad2160c0bc80e5017d02961d382d280d7000c2c34067806a01660df83f707522804084403580b200d42d0405d82ca057438b405980b200d400184510b3d016601a81e30b15015e1a9802b01f500d601a8057089e000c2ce405783c6162401ac1e30006113422585868053043c0ad88f1136203a44c8401d8132092c51a400f82aa2072001ca8503d600041b1800f00520e0418389e909e628f414f81df03c6033c02e81d300ce0d6c001801d105e20a440d868d0c2e08f4009802b016500761dd802914520a942798363147a0a7c0ef81e303a60074291860f0c06184c1f2823d006900761dd802914520a941b189e909e628f414f81df03c6033c015801d00ae01640a8814880b308dc28686e8803b0d8c0148381060e28a415284f3147a0a7c0f180cf01360074052806502f205fc02c806b00261a1c077868880d7216c203885c80b3205440b826d07ca0a02001c35b06c627a42798a3d053e033c00180af06ea113409480590a460494305400387760d6c1b18381060e0bec51482a513d213cc51e829f089a000c29185c50c4618ac11e809b0c8209b418f84de80070d8c1c0830713d213cc067802b00060c1437986430dfa05340594003805628a4152836313d213cc0678a4d013600740528065000627ec35282570d3d000e06786950fb206740014067801e00a451482a509e607b40f180cf00ce1864347802b00d5019e007802914520a941b189e909e628f414f81df03da078c067805d03a6019c081829f016e189405a862c816f0a7c0858153032d019e1b1802907020bec4f484f3147a0a7c0ef81ed019e01740e9809b0c82091401780a502f2019c31a86ad1086004c1814067819e019c57585bb0c1a17ec0d3810f1375019e067802b00ce1a9c13986810cda08f413b402983d600a40ee8a8d017a0f6c08f402983d600040508363147a01741418028806b10741368156805300a41ba80f106b6032c1b18a3d053e077c0f180cf00ba00d4152817b0252061402c882f105202dc3fa40598056059c02c867f05de1a7a02cc05908be22a425b8a0d1592201a094c6230252206a0bdc44d00ae05240bd8151889a0eec015805514ca209202bc35b0c1e1fac341841d02a100d6014837501e20d6c14f81df03c6033c02b8035030b148c3058617024b18ac2dc82d70132107419a8a0c806b017406781e303da077c14f8363147a032c0788057024a0dfc17c802b056a) (ReplayFast.packedGroup 6 0x25cc448899a804f01d4013828c81030fdc1938003053e033c1b18435151a27a451e825301420f4c1ed8abb08922a04091818b010102861fb80fd01422904012812303620202058c35b031d023618582d706b610ec04684c102ed02ae0e48ab480b70064055404d80b6048402640ad8bae193439d80b10d6901860308083803204c2030c019018a000411483cf0a1e001a02ec22f045a04c202dc0b511c5016600e82670b8d01364b488d5026626e2024c0d90006012411a800114520f6c1ec80d30171012607380d909e606dc52b8003150a030407d88871452038c026805900920f6c1ec8061008210e4081801d002a0e6c4344059809a2a1406c84f3036e038c514888706c603ec06080e70332295c007800100060164030823303e2020c02d83d5015a07641a1805c815b227c20288a28107000416e83e500820374041815f122101861ec804100b603740a282dd07ca2484215892280b3036451484f905f20164112819080b3036452b84f3036e0304443804d000608cc073876700c2289410387bb0e5a1a5c37a80590fb5018600180d9046607c402684f905f2221c1b180fb0182039c0db819914ae003c000805d044629a43dd872d044e1f6a02ec6db0cf61fe438d87fb00220182026c0d914520a942798a57110e1d9c54281b701c603ec06080e7001e0004001852301d201741dc83d907aa013405684890c4902b60018001001e03642798a57036e039c54280fb110e038c51482a501821d9c29180e900ba0ee41ec83d5009a02b430280410be607640a0404d8ece0e6c06d8523002e0dac2d9804d04da09341ab84a281b7227c449812710f90176000800f01b2295c27981b701ce2a1406080fb110e1d9c51482a50a4603a40718003048a10e406d80eb00ba16ec5758017114901761cd83e500b6005c02e40eb8002003c06c8a5701ce2a1406080fb110e13cc0db80e30ece28a4152852301d2036c00184390c4a0f944eb81d9015a181206dc0030872036c31283bb0c35036e001843901b616cc314801700b5036e1cd82d7077616ec31685c7002e036c03a83ff05e503a616b80030b4a17342e885cf0b7a08f41ab807501d20ee41dd84390bb103a6126826d0946100404640e781b2000400183631452039c07483d909e903a607c8aa081cf036427983fd07e102de05b813081a70bac20580d311ca04cc4c040b985d6294c2058348816b235408d88c88117022c07b409f813602e2047c21b0035010e1578042811b0dcc0f44047898e058426384b1098212dc11e835704fa011c1904037806e01f6198828c809b148c2d9823d0b61011600e80e6807b000c05a4035865618ac2e280370bf10076022807d029d003e1af8147059600d4001829f147a28c419482cd0222013400e81ad01d2042c01e844d001e1b4c3dd80550f81003e001807d011a003c07586f5055e1bfa007c1a702ce085400986f503fa0a344548491001e0882046c041042a000c48c800f811e003a03ec2670f0d00f6088801d00060d7c51e81ad01d2042c0b3829f009a051c01a832b007a1c2442187c910a207f400982af00f900f614f82cb059a06b408880e9003a051c195804100060d7c51e810b009a076c48c8905007a1efc15787b8807b059c087808d10761bcc3fe820f007a1f62046c2af100e1bf410781630fc100761c680cb009a0444166829f028e00d400180e9021602340ac809f0bf218d431585c5003a076c305820f007a17fa04fc08d053e28c417c82cd06520444074800306be28f4085804d028e00d404f8443079e04f204fc159042a108c007809f089a09e42fd409f834e088424888a906660a342268266811b000c07481150215013608882cd14620ca40a38035009a0e3400180cb022602340888215059a28c4194835f147a0a7c0a382cb006a000c0208119089a191434b86a1013e0abc33b8919041e003a08cc3a5081218ea046c111059a28c419482cb06be28f414f8147006a000c074869f0d2a1ab4157808d0216190c0ed803300822462089c10b01d104461c680d9059614141af8a3d0006044413582850279044600182cb06be28c417c828b05120d1c22183cf09ad042e18d8169027d03a600180e9063604f2074c2cd0546000c07481148017219444d889d10b6002c44b41038c9e1adc02a8734801f040c00781d50dc218344088681101201543ff410383b607643f787f50db2180c3f580550cf1016e14e842900b503ee1b180d90729017e1b780191539000602f800081e3138c00040ef825a0002016c02d000103a6088817481cb01b40e0802481bf19fc0ec86ac80d3037c03440d3826a04e446440cd8032031602f8089000102fe27181d5000102f60f080b4816f0f6409e40a1814204c205ac42115e902ce03a828d00fa11dc10f8a6a814b0314049409583e213c40ff40938032257a048c21d0035023e2118af480d70064035408b811622c409c88fa811704d409988b88113145c4ca809081070d9c172407d93da0a3203dc0b11099009e4ef802680d701cc0514069800608d2033c3f50341018603a82ab052627dc23382e90115017e0b581e702750126020804880bb16c42da80db0b65016e21588ac808700cc0214059933e277c06940578032006a028c2b700ad012e1ab805a80770aac0d5403580060dc2016c00304b900a600c8182804b))) (q (q (ReplayFast.packedGroup 6 0xc28280f4804b0254000402180060084514400d801a04a2008c0110002030c04080070cfe11343404023807e0002001c2d50005008606b8002803f0d6401d401b847a023200cc30b008d005e00b8a16800f001c0784017800e082200ac1cd043202ca006c2d1001900460678000800f020c003802a8017003c000400789fa00041528975001600340038003055e0ad40678a2b01960a7c01e869902221bdc422810d1001002e00082a50a1100260408000800b080437c4001800a284c0004005800202f40008057000a13f40298003001207540848115056e00aa004c57904ea02da002c0f10003002c000802914c60092000c09d00160004004800500ae007c0ea816900990026052807f0111001608f81150896002c08b40018016005c00080b9003601ea000c01700a6066400480e10032005403a80050022019401080e900022872010c01100ca002c02b842d08521384035812501e5002600b8009002b002c00a80908013026400b81990016024c0de81af00da04ac06d812107e60084004802300e10086005807d13b6048a00bc0530006066400580170182007c04c8021012606f40d7806d0256036c09083f3005a1fa403787c8805b002c00487e70047019c09140218016030402b821700a60664070801100d6019416086a3066e1ab200fc00b002e02d200dc44b0199005600a80ae8033002c06a80d30896037a00bc057089a113c0eb880c802b112c056400b8106002c04e82e7037e015c00f8abb068e036c0be82db0492006406e826b07ae00540248118802b0394029800b037e05f416d8023001a000c1738057002a005c21488a71155005e0068015002e225400d80ab1119007e1e780dc802f003415c80e28017005c034805101ca02741fb8a01001a036402b802d0752008402480a1000e0f441ed83d7003e21c444180bb001501262a381d70a9d00b600b80e507ee280401680210092152c227854e802f039404e83f7140200344f8805700c200a40128115022603b41f18065065e131c2538017005a04640108048802f0e641d48119002e041c08e80ef02120acc0254053800e020a00fc0150005001e003805300be02f41e7801e80a72a140b6809d00c5001e06380dd01362aac04f8083000e05b2001c003017a014a001c00300ae014c08d80bf0a31014e08d8529020a027408d85290102014c2278608820b1134082412994760032082c003020a03c409441058252015c08281d5017a182a04aca93001900060008094803f000400f412b80020db2094c001028502ee00080ba824f000411f412580020a6a091c001076104860008ab0823f00042c5411d8002160a08dc0010a3504660008548822f00042c441158002161a070c00101c1044e000852c8223000440f410f80021b92085c001104104260008580820b000430b4103800220a2080c001104903fe00087aa81fb000434340fb80021fba07cc0010dcd03de00087d081eb00043f840f3800220b2076c0010b0903ae000882a81d3000441940e780021a1206fc0010d190356000868e81a7000434540d1800219c2066c0010fe9032600087ca818b00043f640c3800219e205cc0010fe502de00085728163000433240af80021bb2056c0010dd502a600086e8814f000436c40a380021b3a048c0010ddd022e000863c811300040e2407d80021f5203dc0010fed01c600087d280c7015c030c0010116034a015c019005501763a2826480770a9c13682d7061608f418980b0805b04240148025036a01c2006c06100c614ec030805d150a02742ba8003053e163c040800f00c200342c982ef089a20da006c00100c2000c14f858f0066065423c848303ee003c057809d083e007c01683c5007600343da4063807e0172030c0010afd01762c8844f00ae02742c980f103aa15d2029c1d700ad0106067800f0d3900be03a8376803726344ec80ed135d00161a0834b00350006000802f00ba010402980048033006405b4059803202e2028c0190121013600c811680570064466401b803202a2008c0190145001600c813102de033400c801b01ba018427e8001000a15e40ec859e800b0064114801b000200140ec844b01b215ea002c0dd00c213f400c822f0452000402680d90032006c06480d501a2056400080510012001406f86350e12004403d836500561272028c7090c8a05bc0d486b6805f00640444003800600ba01ac1fd006d00be01a80cf0a36020414f8363147a00fc007802f089a0164028403580320d8c54e803f017a018c00f402f806a144c31186270b8a18ac01785f880a3144c2fd86290b8e18b4312802f83fa01f2002c0190e2a05cc0ac800100a200bc062800480a3175c39d80010192034405686b50c9a1cbc018831500a100be00c873b0e7e05cc2eb871502b2000400d81d90e3a029c39b8309067e1cbc028802f0062030c35a40e386222102024c04901e6038c162887881c7040412040d981b2037600c813c81b7006453f40d987f2018e00c806281a715cc0ec858a809303cc07f8048813f006404f40c5877a0182060c18d08a20cf205cc363109102d6095880e811f0c9c20b408b83aa076c2be40698032023a026c04d0239012607a810510e9000e0248003027901260078060808301040b980688083030414f80410102012401a800f00c20004001808a8143) (ReplayFast.packedGroup 4 0x42c1f9808e801f002c00d801d00020d8c0068015019e039c56484bf08fa020406f804301a2003c0c480b0802b002c00e801b006600041b1800d019e0054003808100460084007819508f212f419082910081008e005824d008607ec03c89f70d35008633b844d0ce9005601982af00260c6400a401d800e002c010800106c60034067829f0036007407580fd0222004c18c8075056a02040818023004a11d423b83a3094a11ac130802f010e0404205805c804b0a7c51a80fe8047000414f80cf003a03f40108363001a006c001800f00ca03fc07b8031040a009a00ec02100020d8c00680cf007e0a7c00d8023089a1a8400985030006003c032801d15be009a011c001010200841b1800d019e00fc14f801b0d3e008c001800f00ca0cac17180268047002c18c801b0026000414f8081108a0ad40fb82f101650086000803f053e03e400380810385006e010800080070164001401181ba0a1c123400f841e000e0008081001e1e8c0008023001e1b7c00181fd0022002c401829f012a00dc403400f8002001c005802300060a7c04a800f0006001c22686e0801f004401c844d101200d43d24003819a000c0008415014e0084008829f012a015407d4003819203341fa801100ee001c03d8025000200fc007829f014e031407d80550036)) (q (ReplayFast.packedGroup 3 0xd8c00680030a0a01cc18e836300220b62001c009001e00740008363001a00fc00d8007000a0194001805b012e002a002c0050026005c00a8700802f11340d380850e05002e0008363001a006c0098009001e007401f829f000a005c0228702800b002c0024017889a107400f8700801300041b1800d019e003c01f808b0632006c009801d049a0abc0048017030e002c000803f06c6003400e800f0036043c25084b70422028a00bc00b021e006c0548357047a006416f83e3002e049a00ac23d00320b82007c00b00020d8c006801d049a006c00a800f063201d411581cd009e015403281990732000c04c81e50462) (ReplayFast.packedGroup 0 0x20204004800f0002033c01f80030c86001c10540038002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15865 : (runProg 6 (evenMask 217) (s15865,get4 s15865 0) p15865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h81 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s15865 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5725,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,Z1584,(R u64 Z3057 64),Z4847⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6794 u83 83),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1967,Z3496,Z5010⟩,⟨⟨Z1005,(R Z7095 u85 85),Z1005,Z1005⟩,(R u107 Z2239 107),Z3863,Z5300⟩,⟨⟨(R u90 (R (R Z1354 u82 82) u89 89) 90),(R Z7449 u82 82),(R u90 (R (R Z1354 u82 82) u89 89) 90),(R u90 (R (R Z1354 u82 82) u89 89) 90)⟩,(R (R Z2484 u111 111) u128 128),(R u81 Z4558 81),Z5489⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5765,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1646 u16 16),(R u109 Z3141 109),Z4871⟩,⟨⟨(R u78 Z709 78),Z6852,(R u78 Z709 78),(R u78 Z709 78)⟩,(R Z2046 u111 111),Z3652,Z5040⟩,⟨⟨Z1103,Z7143,Z1103,Z1103⟩,(R u107 Z2271 107),(R u81 Z4022 81),Z5373⟩,⟨⟨Z1422,(R Z7522 u83 83),Z1422,Z1422⟩,(R Z2651 u56 56),(R u81 Z4722 81),(R Z5535 u87 87)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u87 87),Z5809,(R (R Z350 u69 69) u87 87),(R (R Z350 u69 69) u87 87)⟩,Z1768,(R u127 Z3252 127),Z4930⟩,⟨⟨(R Z773 u111 111),(R (R Z6923 u16 16) u70 70),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u120 Z2081 120),Z3707,Z5215⟩,⟨⟨Z1149,(R (R Z7311 u16 16) u83 83),Z1149,Z1149⟩,(R u109 Z2316 109),(R u81 Z4246 81),(R Z5419 u87 87)⟩,⟨⟨(R u90 Z1455 90),(R Z7601 u85 85),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u120 Z2776 120),Z4774,(R Z5570 u87 87)⟩⟩,⟨⟨⟨Z398,(R Z6734 u83 83),Z398,Z398⟩,Z1859,Z3395,Z4964⟩,⟨⟨Z828,(R Z6978 u70 70),Z828,Z828⟩,Z2177,Z3762,Z5266⟩,⟨⟨Z1206,(R (R Z7401 u82 82) u83 83),Z1206,Z1206⟩,(R u109 Z2358 109),Z4351,Z5456⟩,⟨(R u78 Z1555 78),(R u49 Z2902 49),Z4804,Z5690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5736,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u127 Z1602 127),Z3067,Z4854⟩,⟨⟨(R Z588 u16 16),(R Z6806 u85 85),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1991 u70 70),Z3575,Z5015⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z7108,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u43 Z2243 43),Z3875,Z5310⟩,⟨⟨Z1385,(R Z7458 u82 82),Z1385,Z1385⟩,(R u49 (R Z2505 u17 17) 49),(R u81 Z4578 81),Z5496⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5771,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1659,(R u64 Z3171 64),Z4881⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z6872,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,Z2051,Z3670,Z5048⟩,⟨⟨Z1107,(R (R (R Z7294 u16 16) u82 82) u85 85),Z1107,Z1107⟩,(R u107 Z2275 107),(R u81 Z4042 81),Z5384⟩,⟨⟨Z1433,(R Z7533 u83 83),Z1433,Z1433⟩,(R u120 Z2672 120),(R Z4737 u87 87),(R Z5543 u87 87)⟩⟩,⟨⟨⟨Z356,Z5825,Z356,Z356⟩,(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z4946⟩,⟨⟨(R u78 Z806 78),(R (R Z6936 u70 70) u82 82),(R u78 Z806 78),(R u78 Z806 78)⟩,(R u120 Z2087 120),Z3716,Z5220⟩,⟨⟨Z1159,(R (R Z7323 u16 16) u85 85),Z1159,Z1159⟩,(R u109 Z2326 109),(R u81 Z4274 81),(R Z5426 u87 87)⟩,⟨⟨Z1471,Z7663,Z1471,Z1471⟩,(R u127 (R u120 Z2821 120) 127),(R Z4785 u87 87),(R Z5584 u87 87)⟩⟩,⟨⟨⟨Z474,Z6743,Z474,Z474⟩,Z1888,Z3433,(R Z4972 u87 87)⟩,⟨⟨Z991,(R Z7004 u70 70),Z991,Z991⟩,(R u43 Z2212 43),Z3793,Z5271⟩,⟨⟨(R u120 Z1240 120),(R (R Z7413 u82 82) u85 85),(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R u109 (R u78 Z2362 78) 109),(R (R u81 Z4382 81) u87 87),Z5461⟩,⟨(R u78 Z1561 78),(R Z2970 u26 26),Z4808,Z5705⟩⟩⟩,⟨⟨⟨⟨Z158,Z5750,Z158,Z158⟩,(R u127 Z1617 127),(R Z3099 u128 128),Z4860⟩,⟨⟨Z608,Z6819,Z608,Z608⟩,Z1996,Z3614,Z5021⟩,⟨⟨Z1095,Z7116,Z1095,Z1095⟩,(R u43 Z2247 43),Z3888,(R Z5333 u87 87)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7489 u83 83) u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u49 Z2531 49),(R u81 Z4602 81),Z5506⟩⟩,⟨⟨⟨Z308,Z5777,Z308,Z308⟩,(R Z1673 u128 128),Z3193,Z4895⟩,⟨⟨(R Z746 u16 16),(R (R Z6886 u70 70) u82 82),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2058,Z3675,Z5199⟩,⟨⟨Z1111,(R (R Z7298 u16 16) u82 82),Z1111,Z1111⟩,(R u45 Z2299 45),(R u81 Z4102 81),Z5395⟩,⟨⟨(R u90 Z1443 90),(R Z7568 u85 85),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u49 Z2688 49),Z4742,(R Z5548 u87 87)⟩⟩,⟨⟨⟨Z366,Z5850,Z366,Z366⟩,(R u107 Z1815 107),(R u64 Z3283 64),Z4954⟩,⟨⟨(R u78 Z815 78),(R (R Z6942 u70 70) u82 82),(R u78 Z815 78),(R u78 Z815 78)⟩,(R u120 Z2092 120),Z3733,(R Z5232 u87 87)⟩,⟨⟨Z1164,(R (R Z7328 u16 16) u85 85),Z1164,Z1164⟩,(R u45 Z2330 45),(R (R u81 Z4314 81) u87 87),Z5445⟩,⟨⟨(R (R Z1517 u85 85) u89 89),Z7782,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u120 Z2873 120),Z4792,Z5665⟩⟩,⟨⟨⟨(R u90 Z501 90),(R Z6769 u16 16),(R u90 Z501 90),(R u90 Z501 90)⟩,Z1913,Z3439,Z4992⟩,⟨⟨Z996,(R Z7056 u16 16),Z996,Z996⟩,(R u43 Z2223 43),Z3823,Z5277⟩,⟨⟨(R u120 Z1246 120),(R (R Z7419 u82 82) u85 85),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R u45 (R u43 Z2383 43) 45),(R u81 Z4506 81),Z5476⟩,⟨Z1572,(R (R Z2993 u114 114) u121 121),(R Z4816 u87 87),Z5711⟩⟩⟩,⟨⟨⟨⟨Z164,Z5756,Z164,Z164⟩,(R u64 Z1632 64),(R Z3104 u128 128),Z4866⟩,⟨⟨(R u45 Z634 45),Z6843,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2018,Z3618,Z5029⟩,⟨⟨Z1099,Z7139,Z1099,Z1099⟩,(R u43 Z2251 43),(R u81 Z4006 81),Z5361⟩,⟨⟨Z1413,(R (R Z7497 u83 83) u85 85),Z1413,Z1413⟩,Z2628,(R u81 Z4642 81),(R Z5527 u87 87)⟩⟩,⟨⟨⟨Z323,Z5794,Z323,Z323⟩,(R u49 (R u1 Z1697 1) 49),(R Z3206 u128 128),Z4922⟩,⟨⟨Z750,(R Z6897 u70 70),Z750,Z750⟩,Z2067,Z3682,(R Z5208 u87 87)⟩,⟨⟨Z1115,(R (R Z7304 u16 16) u82 82),Z1115,Z1115⟩,(R u45 Z2310 45),(R u81 Z4214 81),Z5406⟩,⟨⟨(R u90 Z1451 90),(R Z7588 u85 85),(R u90 Z1451 90),(R u90 Z1451 90)⟩,Z2734,Z4748,(R Z5556 u87 87)⟩⟩,⟨⟨⟨(R Z379 u16 16),(R (R Z6715 u16 16) u70 70),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1849,Z3357,Z4959⟩,⟨⟨(R u78 Z819 78),(R (R Z6964 u70 70) u85 85),(R u78 Z819 78),(R u78 Z819 78)⟩,(R u109 (R u107 Z2129 107) 109),Z3758,Z5258⟩,⟨⟨Z1201,(R Z7365 u16 16),Z1201,Z1201⟩,(R u45 Z2335 45),(R u81 Z4338 81),Z5449⟩,⟨⟨Z1528,Z7818,Z1528,Z1528⟩,(R u120 Z2882 120),Z4797,Z5677⟩⟩,⟨⟨⟨(R u43 Z531 43),(R Z6783 u82 82),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1962,Z3464,Z5002⟩,⟨⟨Z1001,(R Z7073 u82 82),Z1001,Z1001⟩,(R u107 Z2229 107),Z3847,Z5289⟩,⟨⟨(R u90 Z1345 90),(R Z7429 u82 82),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u64 Z2449 64),(R u81 Z4534 81),Z5482⟩,⟨Z1577,(R u107 Z3035 107),(R Z4823 u87 87),Z5717⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5729,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1586,(R u64 Z3059 64),Z4849⟩,⟨⟨Z565,(R Z6796 u83 83),Z565,Z565⟩,Z1969,Z3540,Z5012⟩,⟨⟨Z1008,(R Z7097 u85 85),Z1008,Z1008⟩,(R u107 Z2240 107),Z3866,Z5301⟩,⟨⟨(R u90 (R (R Z1355 u82 82) u89 89) 90),(R Z7455 u82 82),(R u90 (R (R Z1355 u82 82) u89 89) 90),(R u90 (R (R Z1355 u82 82) u89 89) 90)⟩,(R (R Z2485 u111 111) u128 128),(R u81 Z4562 81),Z5491⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5766,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1652,(R u127 (R u109 Z3147 109) 127),Z4873⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z6854,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,(R Z2047 u111 111),Z3653,Z5042⟩,⟨⟨Z1104,Z7168,Z1104,Z1104⟩,(R u107 Z2272 107),(R u81 Z4026 81),Z5377⟩,⟨⟨Z1423,(R Z7525 u83 83),Z1423,Z1423⟩,(R Z2653 u56 56),Z4734,(R Z5539 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z5814,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,(R (R Z1778 u97 97) u114 114),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z4934⟩,⟨⟨(R Z774 u111 111),(R (R Z6928 u16 16) u70 70),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u120 Z2083 120),Z3708,Z5216⟩,⟨⟨Z1151,(R (R Z7320 u16 16) u85 85),Z1151,Z1151⟩,(R u109 Z2317 109),(R u81 Z4254 81),(R Z5420 u87 87)⟩,⟨⟨Z1459,(R Z7602 u85 85),Z1459,Z1459⟩,(R (R Z2785 u114 114) u117 117),Z4777,(R Z5575 u87 87)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6736,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1862,Z3399,(R Z4967 u87 87)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R Z6992 u70 70),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z2178,Z3763,Z5268⟩,⟨⟨Z1209,(R (R Z7402 u82 82) u83 83),Z1209,Z1209⟩,(R u109 (R u78 Z2359 78) 109),(R u81 Z4358 81),Z5457⟩,⟨(R u90 (R u78 Z1557 78) 90),Z2946,Z4805,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5741,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u127 Z1605 127),(R u64 Z3070 64),Z4856⟩,⟨⟨(R Z590 u16 16),(R Z6808 u85 85),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1992 u70 70),Z3578,Z5016⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z7109,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,(R u43 Z2244 43),Z3877,(R Z5330 u87 87)⟩,⟨⟨Z1392,(R Z7464 u82 82),Z1392,Z1392⟩,(R u49 Z2524 49),(R u81 Z4582 81),Z5497⟩⟩,⟨⟨⟨Z263,Z5772,Z263,Z263⟩,Z1662,(R u64 Z3173 64),Z4886⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z6876,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,Z2053,Z3671,Z5049⟩,⟨⟨Z1108,(R (R Z7295 u16 16) u82 82),Z1108,Z1108⟩,(R u107 Z2276 107),(R u81 Z4062 81),Z5385⟩,⟨⟨(R u90 Z1440 90),(R Z7534 u83 83),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u120 Z2673 120),Z4739,(R Z5544 u87 87)⟩⟩,⟨⟨⟨Z357,Z5830,Z357,Z357⟩,(R (R (R Z1782 u66 66) u97 97) u114 114),(R u64 Z3276 64),Z4947⟩,⟨⟨(R u78 Z807 78),(R (R Z6937 u70 70) u82 82),(R u78 Z807 78),(R u78 Z807 78)⟩,(R u120 Z2089 120),Z3719,(R Z5223 u87 87)⟩,⟨⟨Z1160,(R (R Z7325 u16 16) u85 85),Z1160,Z1160⟩,(R u109 Z2327 109),(R u81 Z4294 81),(R Z5428 u87 87)⟩,⟨⟨Z1490,Z7736,Z1490,Z1490⟩,(R u120 Z2867 120),Z4789,Z5653⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z6764 u16 16) u82 82),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1890,Z3434,(R Z4974 u87 87)⟩,⟨⟨Z992,(R Z7005 u70 70),Z992,Z992⟩,(R u43 Z2214 43),Z3794,Z5272⟩,⟨⟨(R u120 Z1242 120),(R (R Z7414 u82 82) u85 85),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u109 Z2363 109),(R (R u81 Z4402 81) u87 87),Z5462⟩,⟨(R u90 (R u78 Z1562 78) 90),(R u90 Z2985 90),Z4810,Z5708⟩⟩⟩,⟨⟨⟨⟨Z159,Z5753,Z159,Z159⟩,(R Z1619 u87 87),(R Z3100 u128 128),Z4861⟩,⟨⟨Z614,Z6824,Z614,Z614⟩,Z1997,Z3615,Z5023⟩,⟨⟨Z1096,Z7130,Z1096,Z1096⟩,(R u43 Z2248 43),(R u81 Z3974 81),(R Z5335 u87 87)⟩,⟨⟨(R Z1409 u89 89),(R (R Z7492 u83 83) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u49 Z2576 49),(R u81 Z4614 81),(R Z5521 u87 87)⟩⟩,⟨⟨⟨Z309,Z5781,Z309,Z309⟩,(R Z1675 u128 128),Z3202,Z4896⟩,⟨⟨(R Z747 u16 16),(R Z6891 u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2060,Z3677,Z5203⟩,⟨⟨Z1112,(R (R Z7301 u16 16) u82 82),Z1112,Z1112⟩,(R u45 Z2301 45),(R u81 Z4110 81),Z5400⟩,⟨⟨Z1446,(R Z7569 u85 85),Z1446,Z1446⟩,(R u49 Z2694 49),Z4743,(R Z5549 u87 87)⟩⟩,⟨⟨⟨(R Z375 u16 16),Z5854,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R Z1833 u67 67) u97 97) u115 115),(R u64 (R (R Z3289 u56 56) u63 63) 64),Z4955⟩,⟨⟨(R u78 Z816 78),(R (R Z6959 u70 70) u85 85),(R u78 Z816 78),(R u78 Z816 78)⟩,(R u120 Z2094 120),Z3735,(R Z5233 u87 87)⟩,⟨⟨Z1166,(R (R Z7329 u16 16) u85 85),Z1166,Z1166⟩,(R u45 Z2331 45),(R u81 Z4322 81),Z5446⟩,⟨⟨Z1519,Z7787,Z1519,Z1519⟩,(R u120 Z2876 120),Z4793,Z5667⟩⟩,⟨⟨⟨(R u90 (R u78 Z504 78) 90),(R Z6772 u16 16),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,(R u109 Z1918 109),Z3460,Z4997⟩,⟨⟨Z997,(R Z7058 u16 16),Z997,Z997⟩,(R u43 Z2225 43),Z3825,Z5282⟩,⟨⟨(R u120 Z1247 120),(R Z7424 u82 82),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R u45 (R u43 Z2393 43) 45),(R u81 Z4514 81),Z5478⟩,⟨Z1573,Z2999,(R Z4817 u87 87),Z5712⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5758,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u64 Z1638 64),Z3105,Z4868⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6844,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z2020,Z3619,Z5033⟩,⟨⟨Z1100,Z7140,Z1100,Z1100⟩,(R u43 Z2252 43),(R u81 Z4010 81),Z5364⟩,⟨⟨Z1418,(R Z7502 u83 83),Z1418,Z1418⟩,Z2648,(R u81 Z4666 81),(R Z5529 u87 87)⟩⟩,⟨⟨⟨Z335,Z5799,Z335,Z335⟩,Z1731,(R Z3207 u128 128),(R Z4923 u87 87)⟩,⟨⟨Z758,(R (R (R Z6917 u16 16) u70 70) u82 82),Z758,Z758⟩,Z2076,Z3683,Z5210⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z7305 u16 16) u82 82),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u45 Z2311 45),(R u81 Z4218 81),Z5409⟩,⟨⟨(R u90 Z1452 90),(R Z7590 u85 85),(R u90 Z1452 90),(R u90 Z1452 90)⟩,Z2754,Z4749,(R Z5557 u87 87)⟩⟩,⟨⟨⟨Z385,(R Z6721 u70 70),Z385,Z385⟩,Z1850,Z3373,Z4960⟩,⟨⟨Z820,(R (R Z6965 u70 70) u85 85),Z820,Z820⟩,Z2155,Z3759,Z5259⟩,⟨⟨Z1202,(R Z7366 u16 16),Z1202,Z1202⟩,(R u45 Z2337 45),(R u81 Z4342 81),Z5451⟩,⟨Z1534,(R u120 Z2885 120),(R Z4799 u87 87),Z5678⟩⟩,⟨⟨⟨(R u107 Z545 107),(R Z6784 u82 82),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1964,Z3465,Z5003⟩,⟨⟨Z1002,(R Z7078 u82 82),Z1002,Z1002⟩,(R u107 Z2230 107),Z3858,Z5290⟩,⟨⟨(R u90 Z1346 90),(R Z7430 u82 82),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R Z2457 u16 16),(R u81 Z4542 81),Z5485⟩,⟨Z1578,(R u127 (R u107 Z3044 107) 127),(R Z4824 u87 87),Z5718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z5730,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1589,(R u64 Z3063 64),Z4850⟩,⟨⟨(R Z586 u16 16),(R Z6797 u83 83),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1975,Z3553,Z5013⟩,⟨⟨Z1009,(R Z7098 u85 85),Z1009,Z1009⟩,(R (R u107 Z2241 107) u111 111),Z3868,Z5304⟩,⟨⟨(R u90 (R (R Z1358 u82 82) u89 89) 90),(R Z7456 u82 82),(R u90 (R (R Z1358 u82 82) u89 89) 90),(R u90 (R (R Z1358 u82 82) u89 89) 90)⟩,(R (R Z2486 u111 111) u128 128),(R u81 Z4566 81),Z5492⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5768,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1656,Z3158,Z4874⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z6865,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,Z2049,Z3654,Z5044⟩,⟨⟨Z1105,(R (R Z7175 u16 16) u85 85),Z1105,Z1105⟩,(R u107 Z2273 107),Z4031,Z5379⟩,⟨⟨Z1430,(R Z7526 u83 83),Z1430,Z1430⟩,(R Z2654 u56 56),Z4735,(R Z5540 u87 87)⟩⟩,⟨⟨⟨Z353,Z5820,Z353,Z353⟩,(R (R Z1779 u66 66) u97 97),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z4935⟩,⟨⟨(R u78 Z804 78),(R (R (R Z6933 u70 70) u82 82) u85 85),(R u78 Z804 78),(R u78 Z804 78)⟩,(R u120 Z2085 120),Z3710,Z5217⟩,⟨⟨Z1154,(R (R (R Z7321 u16 16) u85 85) u89 89),Z1154,Z1154⟩,(R u109 Z2323 109),(R (R u81 Z4258 81) u87 87),(R Z5424 u87 87)⟩,⟨⟨Z1464,(R Z7608 u85 85),Z1464,Z1464⟩,Z2787,Z4781,(R Z5578 u87 87)⟩⟩,⟨⟨⟨Z459,Z6738,Z459,Z459⟩,Z1863,Z3413,(R Z4969 u87 87)⟩,⟨⟨Z941,(R Z6997 u70 70),Z941,Z941⟩,Z2203,Z3764,Z5269⟩,⟨⟨Z1212,(R (R Z7406 u82 82) u83 83),Z1212,Z1212⟩,(R u109 Z2360 109),(R u81 Z4362 81),Z5458⟩,⟨(R u90 Z1558 90),Z2958,Z4806,Z5696⟩⟩⟩,⟨⟨⟨⟨Z141,Z5744,Z141,Z141⟩,(R u127 Z1608 127),(R u64 Z3071 64),Z4857⟩,⟨⟨(R Z591 u16 16),(R Z6812 u85 85),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1993 u70 70),Z3591,Z5018⟩,⟨⟨(R Z1040 u83 83),Z7110,(R Z1040 u83 83),(R Z1040 u83 83)⟩,(R u43 Z2245 43),Z3878,(R Z5331 u87 87)⟩,⟨⟨Z1393,(R Z7468 u82 82),Z1393,Z1393⟩,(R u49 Z2525 49),(R u81 Z4590 81),Z5500⟩⟩,⟨⟨⟨(R Z272 u14 14),Z5774,(R Z272 u14 14),(R Z272 u14 14)⟩,Z1663,(R u64 Z3174 64),Z4887⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z6879,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,Z2054,Z3672,Z5054⟩,⟨⟨Z1109,(R (R (R Z7296 u16 16) u82 82) u89 89),Z1109,Z1109⟩,(R u107 Z2278 107),(R u81 Z4082 81),Z5388⟩,⟨⟨(R u90 Z1441 90),(R Z7536 u83 83),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R (R Z2678 u114 114) u115 115),Z4740,(R Z5545 u87 87)⟩⟩,⟨⟨⟨Z359,Z5835,Z359,Z359⟩,(R u43 Z1789 43),(R u64 Z3277 64),Z4949⟩,⟨⟨Z808,(R (R Z6940 u70 70) u82 82),Z808,Z808⟩,Z2090,Z3721,(R Z5224 u87 87)⟩,⟨⟨Z1161,(R (R Z7326 u16 16) u85 85),Z1161,Z1161⟩,(R (R u109 Z2328 109) u111 111),(R u81 Z4302 81),(R Z5429 u87 87)⟩,⟨⟨(R Z1515 u89 89),Z7737,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u120 Z2869 120),Z4790,Z5661⟩⟩,⟨⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z6766 u16 16) u85 85),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R u45 Z1892 45),Z3436,(R Z4977 u87 87)⟩,⟨⟨Z993,(R Z7016 u70 70),Z993,Z993⟩,(R u43 Z2216 43),Z3799,Z5274⟩,⟨⟨(R u120 Z1243 120),(R (R Z7415 u82 82) u85 85),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u109 (R u78 Z2364 78) 109),(R (R u81 Z4410 81) u87 87),Z5474⟩,⟨(R u90 (R u78 Z1564 78) 90),(R u90 Z2988 90),Z4811,Z5709⟩⟩⟩,⟨⟨⟨⟨Z160,Z5754,Z160,Z160⟩,Z1625,(R Z3101 u128 128),Z4863⟩,⟨⟨Z615,(R Z6833 u89 89),Z615,Z615⟩,Z2006,Z3616,Z5026⟩,⟨⟨Z1097,Z7131,Z1097,Z1097⟩,(R u43 Z2249 43),(R u81 Z3990 81),(R Z5337 u87 87)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z7493 u83 83) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u49 Z2578 49),(R u81 Z4626 81),(R Z5522 u87 87)⟩⟩,⟨⟨⟨Z310,Z5786,Z310,Z310⟩,(R Z1677 u128 128),Z3204,Z4901⟩,⟨⟨(R Z748 u16 16),(R Z6892 u70 70),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2062,Z3679,Z5205⟩,⟨⟨Z1113,(R (R Z7302 u16 16) u82 82),Z1113,Z1113⟩,(R u45 Z2306 45),(R u81 Z4114 81),Z5401⟩,⟨⟨Z1449,(R Z7570 u85 85),Z1449,Z1449⟩,(R u49 Z2699 49),Z4744,(R Z5551 u87 87)⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5860,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1837,Z3327,Z4957⟩,⟨⟨(R u78 Z817 78),(R (R Z6961 u70 70) u85 85),(R u78 Z817 78),(R u78 Z817 78)⟩,(R u120 Z2095 120),Z3739,Z5247⟩,⟨⟨Z1167,(R (R Z7330 u16 16) u85 85),Z1167,Z1167⟩,(R u45 Z2332 45),(R u81 Z4330 81),Z5447⟩,⟨⟨Z1521,Z7788,Z1521,Z1521⟩,(R u120 Z2878 120),Z4794,Z5669⟩⟩,⟨⟨⟨(R u43 Z519 43),(R (R Z6779 u82 82) u83 83),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z1939 u69 69) u97 97) u117 117),Z3462,Z4999⟩,⟨⟨Z998,(R Z7061 u16 16),Z998,Z998⟩,(R u107 Z2226 107),Z3830,Z5283⟩,⟨⟨(R Z1248 u87 87),(R Z7425 u82 82),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u45 (R u43 Z2395 43) 45),(R u81 Z4518 81),Z5479⟩,⟨Z1574,(R u43 Z3009 43),(R Z4818 u87 87),Z5714⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5759,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u64 Z1640 64),(R u45 Z3115 45),Z4869⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6845,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z2021,Z3620,Z5034⟩,⟨⟨Z1101,Z7141,Z1101,Z1101⟩,(R u107 Z2269 107),Z4011,Z5370⟩,⟨⟨Z1419,(R Z7503 u83 83),Z1419,Z1419⟩,(R Z2649 u56 56),(R u81 Z4698 81),(R Z5530 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u87 87),Z5800,(R (R (R Z347 u67 67) u69 69) u87 87),(R (R (R Z347 u67 67) u69 69) u87 87)⟩,Z1742,(R Z3208 u128 128),Z4927⟩,⟨⟨Z764,(R (R (R Z6919 u16 16) u70 70) u85 85),Z764,Z764⟩,Z2077,Z3684,Z5213⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z7307 u16 16) u83 83) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,(R u45 Z2312 45),(R u81 Z4222 81),Z5410⟩,⟨⟨(R u90 Z1453 90),(R Z7597 u85 85),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u120 Z2774 120),Z4768,(R Z5563 u87 87)⟩⟩,⟨⟨⟨Z387,(R Z6729 u70 70),Z387,Z387⟩,Z1856,Z3390,Z4961⟩,⟨⟨Z822,(R (R Z6967 u70 70) u85 85),Z822,Z822⟩,Z2175,Z3760,Z5260⟩,⟨⟨Z1203,(R Z7367 u16 16),Z1203,Z1203⟩,(R u109 Z2356 109),(R u81 Z4346 81),Z5452⟩,⟨(R u78 Z1548 78),(R (R u120 Z2891 120) u128 128),Z4801,Z5684⟩⟩,⟨⟨⟨(R u107 Z548 107),(R Z6788 u82 82),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1965,Z3467,Z5004⟩,⟨⟨Z1003,(R Z7083 u83 83),Z1003,Z1003⟩,(R u107 Z2233 107),Z3860,Z5295⟩,⟨⟨(R u90 Z1349 90),(R Z7444 u82 82),(R u90 Z1349 90),(R u90 Z1349 90)⟩,Z2479,(R u81 Z4546 81),Z5486⟩,⟨Z1580,Z3052,Z4841,Z5722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5735,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1599,(R u64 Z3065 64),Z4851⟩,⟨⟨(R Z587 u16 16),(R Z6801 u83 83),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1981,Z3572,Z5014⟩,⟨⟨Z1032,(R Z7101 u85 85),Z1032,Z1032⟩,Z2242,Z3873,Z5305⟩,⟨⟨Z1360,(R Z7457 u82 82),Z1360,Z1360⟩,(R u49 Z2490 49),(R u81 Z4570 81),Z5494⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5769,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1657,(R u64 Z3169 64),Z4880⟩,⟨⟨(R u78 Z720 78),Z6867,(R u78 Z720 78),(R u78 Z720 78)⟩,Z2050,Z3656,Z5045⟩,⟨⟨Z1106,(R (R (R Z7293 u16 16) u82 82) u83 83),Z1106,Z1106⟩,(R u107 Z2274 107),(R u81 Z4038 81),Z5380⟩,⟨⟨Z1432,(R Z7531 u83 83),Z1432,Z1432⟩,(R u120 Z2671 120),Z4736,(R Z5542 u87 87)⟩⟩,⟨⟨⟨Z354,Z5821,Z354,Z354⟩,(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z4938 u87 87)⟩,⟨⟨(R u78 Z805 78),(R (R Z6934 u70 70) u82 82),(R u78 Z805 78),(R u78 Z805 78)⟩,Z2086,Z3712,Z5219⟩,⟨⟨Z1155,(R (R Z7322 u16 16) u85 85),Z1155,Z1155⟩,(R u109 Z2325 109),(R u81 Z4270 81),(R Z5425 u87 87)⟩,⟨⟨Z1466,Z7656,Z1466,Z1466⟩,(R Z2810 u56 56),Z4782,(R Z5579 u87 87)⟩⟩,⟨⟨⟨Z463,Z6742,Z463,Z463⟩,Z1884,Z3432,(R Z4970 u87 87)⟩,⟨⟨Z990,(R Z7003 u70 70),Z990,Z990⟩,Z2204,Z3767,Z5270⟩,⟨⟨Z1215,(R (R Z7411 u82 82) u85 85),Z1215,Z1215⟩,(R u109 Z2361 109),(R (R u81 Z4378 81) u87 87),Z5459⟩,⟨(R u78 Z1559 78),(R Z2968 u26 26),Z4807,Z5700⟩⟩⟩,⟨⟨⟨⟨Z156,Z5745,Z156,Z156⟩,(R u127 Z1611 127),Z3076,Z4859⟩,⟨⟨Z605,(R Z6816 u85 85),Z605,Z605⟩,(R Z1995 u70 70),Z3613,Z5019⟩,⟨⟨Z1044,Z7115,Z1044,Z1044⟩,(R u43 Z2246 43),Z3881,(R Z5332 u87 87)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7479 u82 82),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u49 Z2526 49),(R u81 Z4594 81),Z5501⟩⟩,⟨⟨⟨Z300,Z5776,Z300,Z300⟩,Z1668,Z3183,Z4892⟩,⟨⟨Z724,(R (R Z6885 u16 16) u70 70),Z724,Z724⟩,Z2056,Z3674,Z5198⟩,⟨⟨Z1110,(R (R Z7297 u16 16) u82 82),Z1110,Z1110⟩,(R u45 Z2298 45),(R u81 Z4090 81),Z5394⟩,⟨⟨(R u90 Z1442 90),(R Z7546 u83 83),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u49 Z2682 49),Z4741,(R Z5546 u87 87)⟩⟩,⟨⟨⟨Z365,Z5841,Z365,Z365⟩,(R u43 Z1793 43),(R u64 Z3280 64),Z4950⟩,⟨⟨Z813,(R (R Z6941 u70 70) u82 82),Z813,Z813⟩,(R u120 Z2091 120),Z3724,(R Z5225 u87 87)⟩,⟨⟨Z1163,(R (R Z7327 u16 16) u85 85),Z1163,Z1163⟩,Z2329,(R u81 Z4306 81),Z5443⟩,⟨⟨(R Z1516 u85 85),Z7773,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u120 Z2870 120),Z4791,Z5664⟩⟩,⟨⟨⟨(R u78 Z498 78),(R Z6767 u16 16),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u45 Z1905 45),Z3437,Z4991⟩,⟨⟨Z995,(R Z7027 u70 70),Z995,Z995⟩,(R u43 Z2218 43),Z3800,Z5275⟩,⟨⟨(R u120 Z1245 120),(R (R Z7417 u82 82) u85 85),(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u109 (R u78 Z2365 78) 109),(R u81 Z4474 81),Z5475⟩,⟨(R u78 Z1565 78),(R u90 Z2991 90),(R Z4815 u87 87),Z5710⟩⟩⟩,⟨⟨⟨⟨Z161,Z5755,Z161,Z161⟩,(R u64 Z1629 64),(R Z3103 u128 128),Z4865⟩,⟨⟨Z618,Z6842,Z618,Z618⟩,Z2017,Z3617,Z5027⟩,⟨⟨Z1098,Z7133,Z1098,Z1098⟩,(R u43 Z2250 43),(R u81 Z4002 81),(R Z5338 u87 87)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z7495 u83 83) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u49 Z2588 49),(R u81 Z4638 81),(R Z5525 u87 87)⟩⟩,⟨⟨⟨Z320,Z5793,Z320,Z320⟩,(R u49 (R u1 Z1688 1) 49),(R Z3205 u128 128),Z4921⟩,⟨⟨(R Z749 u16 16),(R Z6895 u70 70),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2064,Z3680,Z5206⟩,⟨⟨Z1114,(R (R Z7303 u16 16) u82 82),Z1114,Z1114⟩,(R u45 Z2308 45),(R u81 Z4194 81),Z5405⟩,⟨⟨(R u90 Z1450 90),(R Z7574 u85 85),(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u49 Z2700 49),Z4745,(R Z5554 u87 87)⟩⟩,⟨⟨⟨(R Z378 u16 16),(R Z5965 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1840,Z3339,Z4958⟩,⟨⟨(R u78 Z818 78),(R (R Z6962 u70 70) u85 85),(R u78 Z818 78),(R u78 Z818 78)⟩,(R u45 (R u43 Z2103 43) 45),Z3756,Z5248⟩,⟨⟨Z1172,(R Z7355 u16 16),Z1172,Z1172⟩,(R u45 Z2334 45),(R u81 Z4334 81),Z5448⟩,⟨⟨Z1523,Z7792,Z1523,Z1523⟩,(R u120 Z2879 120),Z4796,Z5670⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z6781 u82 82),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1943,Z3463,Z5000⟩,⟨⟨Z999,(R (R Z7068 u82 82) u83 83),Z999,Z999⟩,(R u107 Z2228 107),Z3843,Z5285⟩,⟨⟨(R (R Z1278 u17 17) u26 26),(R Z7426 u82 82),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,Z2435,(R u81 Z4522 81),Z5481⟩,⟨Z1575,(R u127 (R u107 Z3031 107) 127),(R Z4821 u87 87),Z5715⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5761,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u64 Z1643 64),(R u127 (R u109 Z3134 109) 127),Z4870⟩,⟨⟨(R u78 Z700 78),Z6851,(R u78 Z700 78),(R u78 Z700 78)⟩,(R Z2043 u111 111),Z3637,Z5039⟩,⟨⟨Z1102,Z7142,Z1102,Z1102⟩,(R u107 Z2270 107),(R u81 Z4018 81),Z5371⟩,⟨⟨Z1421,(R Z7507 u83 83),Z1421,Z1421⟩,(R Z2650 u56 56),(R u81 Z4702 81),(R Z5532 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z5805,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1755,(R Z3210 u128 128),Z4928⟩,⟨⟨(R Z772 u111 111),(R (R Z6920 u16 16) u70 70),(R Z772 u111 111),(R Z772 u111 111)⟩,(R u120 Z2078 120),Z3688,Z5214⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z7310 u16 16) u83 83),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,(R u109 Z2315 109),(R u81 Z4234 81),Z5415⟩,⟨⟨(R u90 Z1454 90),(R Z7599 u85 85),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u120 Z2775 120),Z4769,(R Z5569 u87 87)⟩⟩,⟨⟨⟨Z396,(R Z6732 u16 16),Z396,Z396⟩,Z1858,Z3392,Z4963⟩,⟨⟨Z823,(R Z6973 u70 70),Z823,Z823⟩,Z2176,Z3761,Z5265⟩,⟨⟨Z1204,(R (R Z7399 u82 82) u83 83),Z1204,Z1204⟩,(R u109 Z2357 109),(R u81 Z4350 81),Z5455⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R u120 Z2892 120) u128 128),Z4802,Z5685⟩⟩,⟨⟨⟨(R u107 Z557 107),(R (R Z6793 u83 83) u85 85),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1966,Z3489,Z5009⟩,⟨⟨Z1004,(R Z7086 u83 83),Z1004,Z1004⟩,(R u107 Z2238 107),Z3861,Z5296⟩,⟨⟨(R u90 Z1352 90),(R Z7448 u82 82),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R (R Z2482 u111 111) u128 128),(R u81 Z4554 81),Z5488⟩,⟨Z1583,(R u64 Z3053 64),Z4846,Z5723⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15865 ok15865)
