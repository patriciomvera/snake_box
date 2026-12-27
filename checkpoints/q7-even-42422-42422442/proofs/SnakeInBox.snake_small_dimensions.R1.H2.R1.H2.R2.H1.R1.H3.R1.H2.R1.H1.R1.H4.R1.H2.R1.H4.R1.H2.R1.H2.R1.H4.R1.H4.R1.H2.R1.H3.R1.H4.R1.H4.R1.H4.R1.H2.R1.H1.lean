import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s39581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2039929) (lf 8707718980185845383210) (lf 57349)) (node (lf 15637733541) (lf 3539321) (lf 15637733541) (lf 15637733541)) (node (lf 4228341807) (lf 774702703892070424) (lf 4228341807) (lf 4228341807)) (node (lf 778319) (lf 950363986791481392) (lf 778319) (lf 778319))) (node (node (lf 9740205143286557491204) (lf 17249034431) (lf 9445795913116475555890) (lf 9740205143286557491204)) (node (lf 12685025453) (lf 107212987531294) (lf 12685025453) (lf 12685025453)) (node (lf 40136939708425) (lf 6862972508620426952734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 8707601867903835865096) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3195173) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 123158389325900) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 936862535504150670) (lf 8265069182209072152622) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104396091621) (lf 6936804512115580141582) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12550627467) (lf 3359055) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 1080959575597105168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 9298167936022699835476) (lf 1777815) (lf 1777815)) (node (lf 132507192074417) (lf 7010609514903689986084) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1597573) (lf 136905641238713) (lf 6936804530807277813808) (lf 1597573)) (node (lf 15637880969) (lf 94568939094032) (lf 15637880969) (lf 15637880969)) (node (lf 860289795624386718) (lf 7600878297068635340824) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 942183) (lf 1044951124375568440) (lf 942183) (lf 942183))) (node (node (lf 1400971) (lf 70926889525345) (lf 8781713129760258621496) (lf 1400971)) (node (lf 61026184060943) (lf 1116987276527599660) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 927828389892030494) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044872) (lf 9002803816279254106120) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14295441557) (lf 3326251) (lf 14295441557) (lf 14295441557)) (node (lf 133603213631667) (lf 1135030264486920288) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 8265096208204882935862) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143398363182) (lf 9003056021156922195982) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 855771350710796430) (lf 3424599) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711622839) (lf 1008908577555300368) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 950367282642059272) (lf 8120901705) (lf 8120901705)) (node (lf 8892402629997261095088) (lf 8707908128071660404772) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4630814725) (lf 2056427) (lf 8560145030894435418160) (lf 4630814725)) (node (lf 129204361732267) (lf 123158389325840) (lf 129204361732267) (lf 129204361732267)) (node (lf 1056817) (lf 8265042148516679974936) (lf 1056817) (lf 1056817)) (node (lf 1990851) (lf 1044951125180874820) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723237347941498886) (lf 141303956250849) (lf 8707800054874742849596) (lf 81605370723237347941498886)) (node (lf 131403519221931) (lf 1135002774548742190) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 6715398563727063498796) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 7674701293364533772296) (lf 16175145161) (lf 16175145161))) (node (node (lf 12282159251) (lf 3211577) (lf 12282159251) (lf 12282159251)) (node (lf 16443187365) (lf 1116976278524854288) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670280) (lf 9298276008120105762874) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8855513644349823500462) (lf 6936804515414115024916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1368227) (lf 3342691) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550665770) (lf 138546787221520) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778315) (lf 950360686377500692) (lf 778315) (lf 778315)) (node (lf 66528306045013) (lf 8781496947082539794470) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2617368583) (lf 141304224768237) (lf 8781713125362212110384) (lf 2617368583)) (node (lf 59927477723179) (lf 900827138058944536) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276696404162) (lf 8855446045267516456984) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 7231763262812585050120) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600842271574514024582) (lf 3326217) (lf 8560226103384309628990) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 1116999922454822970) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 1116987273641558060) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 9445831918823750402056) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428007049) (lf 3195205) (lf 119309428007049) (lf 119309428007049)) (node (lf 65424767508519) (lf 837764092583575568) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 1008919572671742028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186161) (lf 7010528450110397169700) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 56628540203047) (lf 3408241) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107771) (lf 6346391613663047041048) (lf 8389107771) (lf 8389107771)) (node (lf 2056347) (lf 1098994318696153126) (lf 2056347) (lf 2056347)) (node (lf 139104664461525) (lf 8707664936990316838954) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 548869) (lf 70926621122665) (lf 9445615764733333897258) (lf 548869)) (node (lf 12416508041) (lf 3391869) (lf 12416508041) (lf 12416508041)) (node (lf 4228243487) (lf 9150359763266782461976) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929471084095537232) (lf 1071972721602969648) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110511187370119) (lf 16846348479) (lf 8707709980683172020280) (lf 110511187370119)) (node (lf 15906218149) (lf 1008913529518686238) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 6863008537417445982238) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047))) (node (node (lf 1243006692703223812) (lf 3326245) (lf 9445804936808404729936) (lf 1243006692703223812)) (node (lf 131953275027628) (lf 954876383787122766) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 9150539919346505515054) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 7674692289463813898254) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1810581) (lf 3490127) (lf 1810581) (lf 1810581)) (node (lf 9076653869361651826838) (lf 900819985864507408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 9150666047623862812768) (lf 2023623) (lf 2023623)) (node (lf 141303419347177) (lf 8707709969688055742500) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1597575) (lf 9445854497302812360888) (lf 8781478938181588418608) (lf 1597575)) (node (lf 1044936279761125512) (lf 100066497314832) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 516153) (lf 9150404799263056248856) (lf 516153) (lf 516153)) (node (lf 1892581) (lf 950373883201585212) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 8658034801) (lf 8560145037491505184828) (lf 13624270987)) (node (lf 34637770743823) (lf 900827139535339566) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455598217) (lf 8265069173412979130398) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 6936804508817045258248) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295408773) (lf 3408175) (lf 14295408773) (lf 14295408773)) (node (lf 12416606357) (lf 1135043458626453624) (lf 12416606357) (lf 12416606357)) (node (lf 62127843418129) (lf 8265042167208377647162) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 6936714443421567451156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6509813777) (lf 3490139) (lf 6509813777) (lf 6509813777)) (node (lf 16711622809) (lf 109956263641104) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 1044951121154342920) (lf 14564368585) (lf 14564368585)) (node (lf 1990771) (lf 9445795905419894161444) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 2072701) (lf 9445588746434104508464) (lf 13221568645)) (node (lf 129205167055019) (lf 136352529055760) (lf 129205167055019) (lf 129205167055019)) (node (lf 581699) (lf 1008889885857775640) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1062965524495695952) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3219847) (lf 8707908141265799938108) (lf 96217938911371)) (node (lf 105015240155279) (lf 900827140072210486) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053955576127045770) (lf 7822203208151649861676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976939) (lf 8781532959386884407304) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 3178813) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16443220117) (lf 819741997224149008) (lf 16443220117) (lf 16443220117)) (node (lf 1080987069898670280) (lf 1117002666804346952) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946257) (lf 7674692292762348781588) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1315075282931302404) (lf 3260777) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 103916399648939) (lf 1117005965339246608) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 1062965520469164052) (lf 614427) (lf 614427)) (node (lf 13724936101522781798484) (lf 8781587019075087368230) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11208302727) (lf 141304224653533) (lf 9445831940813982957616) (lf 11208302727)) (node (lf 59927477723173) (lf 954870333587488792) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276495052932) (lf 9298239960631389061144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 9002650693891923230728) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473615) (lf 3293455) (lf 8781695118660283990078) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 954873085252239432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 9298113870836938735660) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 59930564993069) (lf 7674584203072756809742) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104730989123407855638) (lf 954857684640038928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1080987063388209228) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 8781415881189735350308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10847144912192639614982) (lf 3506545) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685107373) (lf 7379409281792660979736) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 950362886877184042) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513108) (lf 8560118005998136262698) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 155659) (lf 113643749955258445950943320) (lf 9445669807928862441514) (lf 155659)) (node (lf 11879620745) (lf 3506557) (lf 11879620745) (lf 11879620745)) (node (lf 12819325111) (lf 7822203197156533583896) (lf 12819325111) (lf 12819325111)) (node (lf 123709823844560) (lf 950373882530496562) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13490004101) (lf 140754267586750) (lf 7674701319752812838968) (lf 13490004101)) (node (lf 34637904994347) (lf 900827139401121836) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 7822257243650597011486) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876947) (lf 3260711) (lf 9445795942803289505896) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 1008922877850550356) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 44535523155985) (lf 9150666020136072118318) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930598572) (lf 9445579720543152078862) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 4228112399) (lf 3375445) (lf 4228112399) (lf 4228112399)) (node (lf 8120639543) (lf 1008906378532012048) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 116009886015530) (lf 1777753) (lf 1777753)) (node (lf 141303419347121) (lf 7674701308757696561188) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1597587) (lf 9445854496202495295672) (lf 7674692308155511570480) (lf 1597587)) (node (lf 32438747488267) (lf 109962102112272) (lf 32438747488267) (lf 32438747488267)) (node (lf 499769) (lf 7600896311467144855576) (lf 499769) (lf 499769)) (node (lf 1876131) (lf 1062952873400983612) (lf 1876131) (lf 1876131))) (node (node (lf 1417349) (lf 17249050865) (lf 9445588753031174275132) (lf 1417349)) (node (lf 61027123585063) (lf 1008901980485435427) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 8855392005370522796062) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 7231970428395444469768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691192343) (lf 3244337) (lf 3691192343) (lf 3691192343)) (node (lf 16443220147) (lf 819738698689216528) (lf 16443220147) (lf 16443220147)) (node (lf 62128917192721) (lf 1008908577555447866) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 6789167512429386874900) (lf 16175194287) (lf 16175194287))) (node (node (lf 794649) (lf 3440993) (lf 794649) (lf 794649)) (node (lf 34638710399019) (lf 1080973869248479248) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 950349690858405902) (lf 16711950553) (lf 16711950553)) (node (lf 16443662515) (lf 6936768496512700645414) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 68727329366077) (lf 9445615768031868780592) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 878288798956634136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1613893) (lf 7822347312344609701912) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1062977069569114216) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3350935) (lf 8781713131959281877052) (lf 113810124955783)) (node (lf 96218744414351) (lf 1008913531129298998) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 9297942734051098345516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893641) (lf 3375425) (lf 1677893641) (lf 1677893641)) (node (lf 1098981675520901268) (lf 927828389891653648) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1745107) (lf 8265096218100487585864) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 9445579723841686962196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10773348923200854310916) (lf 3195245) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7010609527555859234970) (lf 1117009263874179088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 950357388916310052) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 9445804913718660546598) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 9445872513900345131228) (lf 7674701316454277955634) (lf 13355835527)) (node (lf 130304007577771) (lf 1080971123154092056) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 6862963501421172195358) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 7674512142180183867400) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957257) (lf 3195157) (lf 9445804926912800079934) (lf 5435957257)) (node (lf 3288719405) (lf 1117002669690388552) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 9150666019036560490540) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 6494019603950962294798) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1302683) (lf 3424585) (lf 1302683) (lf 1302683)) (node (lf 135802102669491) (lf 1135001672419213328) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 1135039055815114828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111225898279995991730552880) (lf 6936768495413189017636) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15503581351) (lf 3309941) (lf 15503581351) (lf 15503581351)) (node (lf 139100906021037) (lf 8264852997332330070040) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 950373881993625642) (lf 8389369933) (lf 8389369933)) (node (lf 2040055) (lf 7010609518202224869418) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1106053) (lf 113643749955257345633878072) (lf 9003074050948594499626) (lf 1106053)) (node (lf 15637717129) (lf 89620398407696) (lf 15637717129) (lf 15637717129)) (node (lf 105015642808479) (lf 9297942723055982067736) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 1098994319501459506) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 2105473) (lf 9445669815625443835960) (lf 2885804043)) (node (lf 26941189316623) (lf 1008913530458210348) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 8265042151815214858270) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820872) (lf 7231916385199915925512) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10268876933) (lf 3195179) (lf 9003083094431732973676) (lf 10268876933)) (node (lf 12282388627) (lf 1080987066810892384) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 8264979114614571089974) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995278) (lf 8707800029585975410702) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87421510402190) (lf 3490133) (lf 87421510402190) (lf 87421510402190)) (node (lf 1515703) (lf 900822184887795728) (lf 1515703) (lf 1515703)) (node (lf 5973385241) (lf 950356287525617672) (lf 5973385241) (lf 5973385241)) (node (lf 132506789224625) (lf 8560172045895129923620) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483101701) (lf 16980599027) (lf 9002857881465015205936) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 113260637044752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1056829) (lf 9150422813661565763608) (lf 1056829) (lf 1056829)) (node (lf 1892515) (lf 1153037515701092412) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 17248952545) (lf 8781532987974186729532) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 1080959579020197934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262138234951729288) (lf 9150593953745941037086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016101) (lf 8781496930589865377800) (lf 16712016101) (lf 16712016101))) (node (node (lf 10671562903) (lf 3277107) (lf 10671562903) (lf 10671562903)) (node (lf 12685090981) (lf 927825091356721168) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573321) (lf 9298113878533520130106) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 7010555462912068419604) (lf 16040911055) (lf 16040911055))) (node (node (lf 319523) (lf 3162467) (lf 319523) (lf 319523)) (node (lf 33539064422427) (lf 116553870311440) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 1071972719321268238) (lf 16711884953) (lf 16711884953)) (node (lf 2007157) (lf 7231970444888118886438) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 114852675792889672121417788) (lf 9445669811227397324848) (lf 1006706695)) (node (lf 33538393350187) (lf 878301993096364056) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681115943859833552900) (lf 8265096191712208519192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1099008065611399276) (lf 7852564549) (lf 7852564549))) (node (node (lf 927828394254614662) (lf 3178761) (lf 9445804925813288452156) (lf 927828394254614662)) (node (lf 131403384971407) (lf 927848738104918074) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285802504260) (lf 8264979109117012951084) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16846282987) (lf 9445777875628221857800) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054252196339615170568) (lf 3506497) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930803) (lf 1116979577059786768) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 9298167929425630068808) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 6936723459416915230756) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1876133) (lf 3244399) (lf 1876133) (lf 1876133)) (node (lf 9224218816401005428890) (lf 1135030259721961488) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 950352991003951142) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 8560081977201117233194) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1122313) (lf 9335178535360133824700) (lf 8707800049377184710706) (lf 1122313)) (node (lf 12684992683) (lf 819744752982736926) (lf 12684992683) (lf 12684992683)) (node (lf 13893165191) (lf 8855211861385427648542) (lf 13893165191) (lf 13893165191)) (node (lf 7986815079) (lf 6936714436824497684488) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3490073) (lf 9445777908613570691140) (lf 1204243)) (node (lf 3288702993) (lf 113262784528460) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 8264961095818015064110) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623227781164) (lf 7674638246268285353998) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671579283) (lf 3440973) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841255) (lf 95662612267024) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 9298167932724164952142) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107217) (lf 8707655926492527198244) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8486322024707295297670) (lf 3424633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2072765) (lf 6420241640352802766872) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 1098994318964588586) (lf 16980353237) (lf 16980353237)) (node (lf 16577880247) (lf 8707709972986590625834) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 66528440393833) (lf 9445588743135569625130) (lf 90117)) (node (lf 12416589991) (lf 3187075) (lf 12416589991) (lf 12416589991)) (node (lf 4228341791) (lf 7822194189957278826520) (lf 4228341791) (lf 4228341791)) (node (lf 778271) (lf 950373882396278832) (lf 778271) (lf 778271))) (node (node (lf 9740205143287027277830) (lf 17249001711) (lf 7231970454783723536440) (lf 9740205143287027277830)) (node (lf 130304812916909) (lf 927848736225869854) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874311) (lf 8264925058224903012382) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 6936723444023752441864) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3227941) (lf 9445777915210640457808) (lf 12013723795)) (node (lf 11879702701) (lf 131954482479180) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074416656526) (lf 9150512897748741242926) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057823917) (lf 8707691943194918322190) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269909) (lf 3408207) (lf 1269909) (lf 1269909)) (node (lf 9076653869361651925158) (lf 1116988373152940048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 9150666041026793046100) (lf 1728711) (lf 1728711)) (node (lf 141303419363537) (lf 7231970443788607258660) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1138823) (lf 141303956185273) (lf 7674674293757002055728) (lf 1138823)) (node (lf 828759099600830600) (lf 107213926793232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4228358193) (lf 7822239225953552613400) (lf 4228358193) (lf 4228358193)) (node (lf 942187) (lf 1062965522885083192) (lf 942187) (lf 942187))) (node (node (lf 1663115) (lf 8658067569) (lf 9445795916415010439224) (lf 1663115)) (node (lf 34637770743847) (lf 1116999921515298860) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147913) (lf 1008893184392658974) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860028488) (lf 9445525674049088651272) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1220741) (lf 3391789) (lf 1220741) (lf 1220741)) (node (lf 8929061901273685835922) (lf 1117024662070427760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 8855446061760190873654) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503516619794991923246) (lf 9445777878926756741134) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579601) (lf 3490135) (lf 2080579601) (lf 2080579601)) (node (lf 136901614297241) (lf 1080966172666970128) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 936823494854443016) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464107209818288) (lf 9445777891021384646692) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1122437) (lf 2056379) (lf 8707718983484380266544) (lf 1122437)) (node (lf 102815948431499) (lf 131952334995472) (lf 102815948431499) (lf 102815948431499)) (node (lf 11806492702015303909424) (lf 9150485864056349065240) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 1990819) (lf 1062965523690389572) (lf 1990819) (lf 1990819))) (node (node (lf 81605370723245044590043146) (lf 1157563659344281824) (lf 8781587031169715273788) (lf 81605370723245044590043146)) (node (lf 105015240155303) (lf 1135014320159031342) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996939) (lf 6862972516317008347180) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 8560145008904202862600) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671546503) (lf 3277113) (lf 10671546503) (lf 10671546503)) (node (lf 16443187349) (lf 1134990677302771728) (lf 16443187349) (lf 16443187349)) (node (lf 123159329751240) (lf 927851479636213832) (lf 123159329751240) (lf 123159329751240)) (node (lf 1974385) (lf 8707691946493453205524) (lf 1974385) (lf 1974385))) (node (node (lf 1400995) (lf 3178857) (lf 1400995) (lf 1400995)) (node (lf 94905178124558541550600218) (lf 954876376337989648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778267) (lf 950362885400789012) (lf 778267) (lf 778267)) (node (lf 68727329300565) (lf 9002857875967457067046) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2617434119) (lf 139105067245805) (lf 9003074054247129382960) (lf 2617434119)) (node (lf 33538393350181) (lf 89620398833688) (lf 33538393350181) (lf 33538393350181)) (node (lf 954873085387358340) (lf 9150593950447406153752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 7674485120582419595272) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973577) (lf 3162383) (lf 8781587032269226901566) (lf 1140973577)) (node (lf 7010555477762724118670) (lf 1135014320964337722) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556239) (lf 8265096202707324796972) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 6936642382528994508814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 828746454143238280) (lf 3227973) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307680295) (lf 900814488306286608) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 1080977167783411788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 7674611236765148987428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10846928735012479320070) (lf 3441009) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 68723570860077) (lf 6420178589958019465240) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126020867216195738) (lf 950356289807319082) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16980549861) (lf 9445534699940041080874) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 90119) (lf 70926621122617) (lf 8560226092389193351210) (lf 90119)) (node (lf 15637880999) (lf 3416479) (lf 15637880999) (lf 15637880999)) (node (lf 34638576148511) (lf 9297933715856727310360) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345474257) (lf 1153037514895786032) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490004103) (lf 16846282943) (lf 8781496956978144444472) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 1080971123556745246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 6936741458422261956616) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981044251920580612) (lf 3162407) (lf 9445831958406169002064) (lf 10182981044251920580612)) (node (lf 1466419) (lf 1008919579315667022) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 8855446057362144362542) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 8560136005003482988558) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1810621) (lf 3539279) (lf 1810621) (lf 1810621)) (node (lf 9076653868811560468630) (lf 100060658843664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 9298240000213807661152) (lf 1630359) (lf 1630359)) (node (lf 132507057856721) (lf 8781496945983028166692) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1204363) (lf 9445854497302812229816) (lf 9445561724836340236336) (lf 1204363)) (node (lf 1044936280432230536) (lf 107214597963792) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 516145) (lf 9297978751853001097240) (lf 516145) (lf 516145)) (node (lf 1925349) (lf 1044951124644003900) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 8658034785) (lf 8707718990081450033212) (lf 11476885643)) (node (lf 61027123585067) (lf 107214061273134) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595131529) (lf 9150512888952648220702) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 7674674271766769500168) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 3522863) (lf 1237015) (lf 1237015)) (node (lf 16443187379) (lf 711652306021711888) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192777) (lf 8855337977568157040698) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 8781388850795878055956) (lf 16175194343) (lf 16175194343))) (node (node (lf 794655) (lf 3318163) (lf 794655) (lf 794655)) (node (lf 16711622809) (lf 927851479636181008) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1062965519663857672) (lf 16711885013) (lf 16711885013)) (node (lf 7852679219) (lf 9445804912619148918820) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1220741) (lf 70926889558125) (lf 7674728336952530599984) (lf 1220741)) (node (lf 6862972516324592599178) (lf 138549404860432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1614019) (lf 1080947480969445400) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1153035862406750288) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955787) (lf 3252619) (lf 8781695117560772362300) (lf 113810124955787)) (node (lf 131404458762415) (lf 107214598144054) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928551710789) (lf 8264925065921484406828) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 9445615746041636225032) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 3244349) (lf 1253401) (lf 1253401)) (node (lf 16443023509) (lf 837756396002066448) (lf 16443023509) (lf 16443023509)) (node (lf 131956429430984) (lf 1135017065582264392) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 8560136008302017871892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1315106069726666786) (lf 3309929) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 105015911276715) (lf 1135020364117164048) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 1153037513016737812) (lf 1007643) (lf 1007643)) (node (lf 13724936103172250566740) (lf 9445669805729839185958) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 13355786375) (lf 141304224653501) (lf 7674692309255023198258) (lf 13355786375)) (node (lf 11068532865974057410602) (lf 1008895936929988632) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1630279) (lf 9298275989428408090648) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 9445372551661757775880) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435957263) (lf 3375377) (lf 9445777905315035807806) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1008916278633300040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 8855446056262632734764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 8707601871202370748430) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 972878684850667656) (lf 3293511) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 93696104730989123407757334) (lf 1008900880973791248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1117015860944044108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926083956785) (lf 9002776810074652622884) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88859811120685952352403462) (lf 3178869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548475) (lf 711652309108768792) (lf 1548475) (lf 1548475)) (node (lf 8389402717) (lf 950363986388828202) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 113643749955258445950943288) (lf 8707908131370195288106) (lf 548875)) (node (lf 15637815461) (lf 3539325) (lf 15637815461) (lf 15637815461)) (node (lf 105015911243935) (lf 8264925054926368129048) (lf 105015911243935) (lf 105015911243935)) (node (lf 140752589652184) (lf 1044951123972915250) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13490135177) (lf 140754267521214) (lf 7674728341350577111096) (lf 13490135177)) (node (lf 26941189349391) (lf 107213927055404) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 8264979101420431556638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8707628889501600137224) (lf 1908841) (lf 1908841))) (node (node (lf 10268876947) (lf 3309863) (lf 9003083092232709718120) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 1080980471888609364) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 9298239972726016966702) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399366828) (lf 7674701296663068655630) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 86441664369572064459407374) (lf 3391829) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136281) (lf 1080963973643681808) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 950340894362599432) (lf 6510288981) (lf 6510288981)) (node (lf 132507057660081) (lf 8707718976887310499876) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 7158066364012550996100) (lf 2056315) (lf 8560136023695180660784) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 109964249595920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8657543225) (lf 7822257240352062128152) (lf 8657543225) (lf 8657543225)) (node (lf 1925351) (lf 1071972722408276028) (lf 1925351) (lf 1925351))) (node (node (lf 11543855236) (lf 17249050849) (lf 7674728343549600366652) (lf 11543855236)) (node (lf 61026049777679) (lf 1008901984982138926) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 9150539910550412492830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 7674692286165279014920) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3691241495) (lf 3162419) (lf 3691241495) (lf 3691241495)) (node (lf 12013838485) (lf 837753097467133968) (lf 12013838485) (lf 12013838485)) (node (lf 101553901283135817486237712) (lf 1135009369000869946) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191861423) (lf 6936741465019331723284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 794641) (lf 3473761) (lf 794641) (lf 794641)) (node (lf 34638710399003) (lf 1117002666804314128) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 950352989393338382) (lf 15101272217) (lf 15101272217)) (node (lf 16577880243) (lf 7674638259462424887334) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 114852675792889672658419804) (lf 8560226095687728234544) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 774708756306296856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734412161093) (lf 8265069170114444247064) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 1071984268823871592) (lf 7852630117) (lf 7852630117))) (node (node (lf 113811198697607) (lf 3449251) (lf 9003074060844199149628) (lf 113811198697607)) (node (lf 131403384971431) (lf 900822190994817082) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458500) (lf 6863008545114027376684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825410069) (lf 3408193) (lf 3825410069) (lf 3825410069)) (node (lf 1098981675118133396) (lf 954849988058529808) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728707) (lf 8855392028460266979400) (lf 1728707) (lf 1728707)) (node (lf 70926084202577) (lf 9445777882225291624468) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1417381) (lf 3244397) (lf 1417381) (lf 1417381)) (node (lf 9224227824150620029098) (lf 1135023662652096528) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 950362886474530852) (lf 2056413) (lf 2056413)) (node (lf 16980549875) (lf 6789194546121779052586) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11208417415) (lf 9445872513900345131196) (lf 8707718984583891894322) (lf 11208417415)) (node (lf 103915460059301) (lf 1116999920173121560) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 774706002426953758) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 8707529810309797806088) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398537) (lf 3277077) (lf 8560226106682844512324) (lf 44533509398537)) (node (lf 3288719377) (lf 1117002671837872200) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9298239971626505338924) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 6936741461720796839950) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269907) (lf 3457353) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 819750793317302288) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1135043453861691468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225898279994892218925104) (lf 7010555471708161441828) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15503646887) (lf 3252619) (lf 15503646887) (lf 15503646887)) (node (lf 16980091067) (lf 8855148807692109463576) (lf 16980091067) (lf 16980091067)) (node (lf 15101305045) (lf 1044951123436044330) (lf 15101305045) (lf 15101305045)) (node (lf 16712130791) (lf 7231970447087142141994) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1138821) (lf 136905775554793) (lf 9445795908718429044778) (lf 1138821)) (node (lf 12416589961) (lf 107212584452112) (lf 12416589961) (lf 12416589961)) (node (lf 12819292335) (lf 6863008534118911098904) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 950362887816708152) (lf 876645) (lf 876645))) (node (node (lf 2885902347) (lf 70926889590897) (lf 8707908139066776682552) (lf 2885902347)) (node (lf 61026184060967) (lf 1080958479508570156) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 8855337962174994251806) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 7674638242969750470664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1253525) (lf 3244331) (lf 9445804952201567518828) (lf 1253525)) (node (lf 16308953267) (lf 1080987068958376032) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412305) (lf 7822320307239519846454) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503521126143666995246) (lf 8781587005880947834894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 104464276209814) (lf 3539285) (lf 104464276209814) (lf 104464276209814)) (node (lf 12416639129) (lf 102259682131984) (lf 12416639129) (lf 12416639129)) (node (lf 6510288969) (lf 950357387037261832) (lf 6510288969) (lf 6510288969)) (node (lf 141303419117745) (lf 8560226089090658467876) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630585349) (lf 16980599019) (lf 9445579739234849751088) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 116559171977232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 466993) (lf 9297996766251510611992) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 1153024867290570812) (lf 1990891) (lf 1990891))) (node (node (lf 43433863553039) (lf 141304224751857) (lf 9002893916859104002108) (lf 43433863553039)) (node (lf 97318524510375) (lf 1080971124630487086) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769480) (lf 9298167906335885885470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 9002857859474782650376) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893319) (lf 3359031) (lf 10268893319) (lf 10268893319)) (node (lf 12685090965) (lf 954846689523597328) (lf 12685090965) (lf 12685090965)) (node (lf 132505178595529) (lf 8855446063959214129210) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 352291) (lf 3195235) (lf 352291) (lf 352291)) (node (lf 67624059232299) (lf 123151745384464) (lf 67624059232299) (lf 67624059232299)) (node (lf 9150593986187708924056) (lf 1153037512614084622) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528306159701) (lf 7674692302657953431590) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1543577607) (lf 114852565098911132447113276) (lf 8707908134668730171440) (lf 1543577607)) (node (lf 59926672416811) (lf 837759151089598488) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377215173) (lf 8855392002071987912728) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1153055659186454644) (lf 7852564517) (lf 7852564517))) (node (node (lf 927837190347636870) (lf 3211529) (lf 9445831947411052724284) (lf 927837190347636870)) (node (lf 105015105872015) (lf 954870335869190202) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 900814488574951468) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 1134993975837704208) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 9150666034429723279432) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722695761) (lf 6494019616045590200356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15369347237) (lf 3285391) (lf 15369347237) (lf 15369347237)) (node (lf 9224227823600260169882) (lf 1117024657037197328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 950356289538883622) (lf 1728667) (lf 1728667)) (node (lf 16980582645) (lf 8707655929791062081578) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 40133852274697) (lf 9445872510601273245884) (lf 8781587025672157134898) (lf 40133852274697)) (node (lf 15906218155) (lf 878301993499017246) (lf 15906218155) (lf 15906218155)) (node (lf 8486430125394151096454) (lf 9150359766565317345310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 7231862342004387381256) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3359007) (lf 9445795923012080205892) (lf 1543675923)) (node (lf 7583703085) (lf 116559171977292) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717199) (lf 8264979110216524578862) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 8707655914397899292686) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671579275) (lf 3457357) (lf 10671579275) (lf 10671579275)) (node (lf 135801968418983) (lf 927837185984806928) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 9298276019115222040654) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 9445525689442251440164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879637157) (lf 3449251) (lf 11879637157) (lf 11879637157)) (node (lf 16980091053) (lf 6715389545532692463640) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 1153037514493132842) (lf 1810645) (lf 1810645)) (node (lf 2023655) (lf 8781496949281563050026) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 155653) (lf 70926621139049) (lf 7674728333653995716650) (lf 155653)) (node (lf 11879637129) (lf 3219847) (lf 11879637129) (lf 11879637129)) (node (lf 4228309039) (lf 8264916047727113371672) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1044951123838697520) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143287027277828) (lf 17249001663) (lf 7674692312553558081592) (lf 9740205143287027277828)) (node (lf 15906250925) (lf 954870333990141982) (lf 15906250925) (lf 15906250925)) (node (lf 57729259986953) (lf 9150368773764572102686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3260709) (lf 8781713142954398154832) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 136352529055820) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416623758) (lf 9298086850338686091310) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104396091565) (lf 7010609502809062080526) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1548443) (lf 3440975) (lf 1548443) (lf 1548443)) (node (lf 9076653869361651925142) (lf 1135002771930857488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 9298239993616737894484) (lf 2023635) (lf 2023635)) (node (lf 141303419363505) (lf 7674692301558441803812) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1204359) (lf 136904835801273) (lf 8560118009296671146032) (lf 1204359)) (node (lf 1044936280432230564) (lf 95668450738192) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 516157) (lf 8264961083723387158552) (lf 516157) (lf 516157)) (node (lf 876611) (lf 1098994319904112696) (lf 876611) (lf 876611))) (node (node (lf 10403045515) (lf 8658067553) (lf 7231979464182001549372) (lf 10403045515)) (node (lf 25841409253391) (lf 1135001675037114412) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 1116979577060163614) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 6936777487219280986120) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408773) (lf 3457325) (lf 14295408773) (lf 14295408773)) (node (lf 12685090995) (lf 1135039058432458864) (lf 12685090995) (lf 12685090995)) (node (lf 62128917192781) (lf 9150593966940080570422) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 6272631656766815633428) (lf 16175194347) (lf 16175194347))) (node (node (lf 253977) (lf 3359067) (lf 253977) (lf 253977)) (node (lf 1515673) (lf 1116994970222805008) (lf 1515673) (lf 1515673)) (node (lf 8120901657) (lf 950373879711924232) (lf 8120901657) (lf 8120901657)) (node (lf 9445818464106941382832) (lf 8781713118765142343716) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10000343173) (lf 16846315707) (lf 8781505959779352690736) (lf 10000343173)) (node (lf 129205167038635) (lf 131954482479120) (lf 129205167038635) (lf 129205167038635)) (node (lf 1597507) (lf 9298059816646293913624) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 1098994320709419076) (lf 1597603) (lf 1597603))) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 9002947960054632546364) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 878304194132918326) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772278987) (lf 7379481350381815316524) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282224791) (lf 3359035) (lf 12282224791) (lf 12282224791)) (node (lf 12684927125) (lf 774706000279355408) (lf 12684927125) (lf 12684927125)) (node (lf 131955422773448) (lf 1008916274136842312) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946281) (lf 7010609506107596963860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466531) (lf 3211625) (lf 1466531) (lf 1466531)) (node (lf 105016045559987) (lf 1008919572671741968) (lf 105016045559987) (lf 105016045559987)) (node (lf 679963) (lf 950367283447365652) (lf 679963) (lf 679963)) (node (lf 13724936103172250681444) (lf 9445579733737291612198) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 9597689991) (lf 141304224719085) (lf 9445795912016963928112) (lf 9597689991)) (node (lf 59926672416805) (lf 107212584878104) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026930679425286276) (lf 9298167903037351002136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854089) (lf 3211535) (lf 9445669818923978719294) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 109964249628744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 8855392013067104190508) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 6272631653468280750094) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 3260741) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 30239992635415) (lf 94563100622864) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 1117005965339246668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084153425) (lf 8560054952304818077732) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10847144912193109418018) (lf 3457393) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8389107757) (lf 6715326495137909162008) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 950357389318963242) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 6936804527508742930474) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 155655) (lf 66528306077753) (lf 8707800044979138199594) (lf 155655)) (node (lf 15637733513) (lf 3441021) (lf 15637733513) (lf 15637733513)) (node (lf 105015911309487) (lf 6862972505321892069400) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345441489) (lf 950360688390766642) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10268778629) (lf 16577847487) (lf 9002857885863061717048) (lf 10268778629)) (node (lf 1433647) (lf 1116999920575774750) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 7379535385880762466334) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7231889363602151653384) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243039678052057092) (lf 3211559) (lf 8781713156148537688168) (lf 1243039678052057092)) (node (lf 11289668611578869858322) (lf 1117005970372755534) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 9150593962542034059310) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 8707709957593427836942) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 120958896783508) (lf 3244369) (lf 120958896783508) (lf 120958896783508)) (node (lf 1515577) (lf 927841584031383568) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 9298276029010826690656) (lf 2023575) (lf 2023575)) (node (lf 132507057856689) (lf 9002857874867945439268) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335435) (lf 9187586568371679461560) (lf 7010609521500759752752) (lf 1335435)) (node (lf 1044936280432214152) (lf 102265520603152) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8657559601) (lf 7379535382582227583000) (lf 8657559601) (lf 8657559601)) (node (lf 1990885) (lf 1062952873400885308) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 8657969249) (lf 8781505966376422457404) (lf 13624500363)) (node (lf 61026049810447) (lf 927837191689322542) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 9298086841542593069086) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016103) (lf 8707691939896383438856) (lf 16712016103) (lf 16712016103))) (node (node (lf 2080579607) (lf 3178801) (lf 2080579607) (lf 2080579607)) (node (lf 12685041829) (lf 774702701744422928) (lf 12685041829) (lf 12685041829)) (node (lf 53331750363153) (lf 9150485882748046737466) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 6936723450620822208532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 204817) (lf 3375457) (lf 204817) (lf 204817)) (node (lf 1531963) (lf 954873077803057168) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1098994316682887176) (lf 14564368537) (lf 14564368537)) (node (lf 16577896691) (lf 6789167522324991524902) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1351813) (lf 70926889558077) (lf 8560172052492199690288) (lf 1351813)) (node (lf 8633913991695816810658) (lf 138551552344080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1630403) (lf 1116976278525280280) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1153037517043269712) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198697611) (lf 3285391) (lf 9003056046445689634876) (lf 113811198697611)) (node (lf 131403519221903) (lf 927848737836482614) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 8855220876281263800364) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 13745439023113) (lf 3277117) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777896962130068) (lf 900806791724777488) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728595) (lf 8265069196502723313736) (lf 1728595) (lf 1728595)) (node (lf 70926084202601) (lf 8707709960891962720276) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10773348923200854310916) (lf 3342697) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015911211163) (lf 1008922871206674448) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 950352990869733412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028083) (lf 9445777892120896274470) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 10134610055) (lf 139104664527069) (lf 8707709977384637136946) (lf 10134610055)) (node (lf 103915728511147) (lf 1008913529116033048) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302198343) (lf 6420241643651337650206) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 6272559592575707807752) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 3490065) (lf 8781713133058793504830) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 1008916280780783688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 9150593961442522431532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 8781388847497343172622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 972878684850651272) (lf 3375433) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091763) (lf 1080958476085461008) (lf 105015777091763) (lf 105015777091763)) (node (lf 8117540287063797563540) (lf 1135030259721961548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991999184976) (lf 9445498667844487168036) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282355879) (lf 3195253) (lf 12282355879) (lf 12282355879)) (node (lf 16980091067) (lf 7600770210677578252312) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 950367284923760682) (lf 6241820749) (lf 6241820749)) (node (lf 8121147447) (lf 9002839863767970807850) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 548883) (lf 113643749955258445950812216) (lf 9445777894319919530026) (lf 548883)) (node (lf 12416491657) (lf 3383707) (lf 12416491657) (lf 12416491657)) (node (lf 12819325103) (lf 8855220865286147522584) (lf 12819325103) (lf 12819325103)) (node (lf 140752589652176) (lf 1062965522482430002) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900803497552822404) (lf 140753999085758) (lf 9445615772429915291704) (lf 900803497552822404)) (node (lf 61026184060971) (lf 954870334929666092) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 9150422816960100646942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243913) (lf 9445498652451324379144) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220755) (lf 3326247) (lf 9445804950002544263272) (lf 1220755)) (node (lf 92487031319406406267060242) (lf 1117009268907638868) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434569) (lf 9298276001523035996206) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 7674728318260832927758) (lf 1957999) (lf 1957999))) (node (node (lf 105014032031887) (lf 3424597) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639513) (lf 1116992771199516688) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 950350789967396872) (lf 5973385289) (lf 5973385289)) (node (lf 141303419314385) (lf 9445588739837034741796) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1089541) (lf 8389615675) (lf 8707709976285125509168) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 10939367440) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 499761) (lf 8264979098121896673304) (lf 499761) (lf 499761)) (node (lf 1990887) (lf 1098994320172548156) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 17249018097) (lf 8560172059089269456956) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 1008901980485607470) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7969930299079227113608) (lf 9298113863140357341214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 8560136001704948105224) (lf 16175145189) (lf 16175145189))) (node (node (lf 3691175943) (lf 3195187) (lf 3691175943) (lf 3691175943)) (node (lf 16443138213) (lf 900803493189845008) (lf 16443138213) (lf 16443138213)) (node (lf 101553901350691461298454544) (lf 8265069188806141919290) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040943823) (lf 8781415872393642328084) (lf 16040943823) (lf 16040943823))) (node (node (lf 1297089471254298640) (lf 3490145) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 67624193466427) (lf 1135017065582231568) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885001) (lf 950362884998135822) (lf 16711885001) (lf 16711885001)) (node (lf 16846315699) (lf 6936804525309719674918) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221798021) (lf 114852675792889672658419772) (lf 8707800048277673082928) (lf 13221798021)) (node (lf 1417261) (lf 878296495538143256) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 9150512885654113337368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1099005866588143720) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198828687) (lf 3514795) (lf 9445795918614033694780) (lf 113811198828687)) (node (lf 105015105904783) (lf 900827140340645946) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124497688531386436) (lf 8264961094718503436332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726091) (lf 9445669789237164769288) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 3440961) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675520786580) (lf 1008893184392282128) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1990867) (lf 8855446071655795523656) (lf 1990867) (lf 1990867)) (node (lf 70926084202545) (lf 9445795896623801139220) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 15369347237) (lf 3342701) (lf 15369347237) (lf 15369347237)) (node (lf 9224227824150620029082) (lf 1080987063388209168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 950373881590972452) (lf 1810587) (lf 1810587)) (node (lf 16443662549) (lf 6936768498711723900970) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13356032135) (lf 9445872513900345000124) (lf 9445588747533616136242) (lf 13356032135)) (node (lf 11611234469) (lf 1134996726496591896) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 7822194193255813709854) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3293461) (lf 8707800059272789360708) (lf 5436219409)) (node (lf 7583703087) (lf 1135017068199903304) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9298276000423524368428) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 8707628892800135020558) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269899) (lf 3375437) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 837765192095219728) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 8855446074954330406990) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 7674638258362913259556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15503515783) (lf 3375481) (lf 15503515783) (lf 15503515783)) (node (lf 1548461) (lf 9150296712871999160344) (lf 1548461) (lf 1548461)) (node (lf 16980386013) (lf 1062965521945559082) (lf 16980386013) (lf 16980386013)) (node (lf 16712130743) (lf 7674692304856976687146) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1204357) (lf 141303956283625) (lf 9445804915917683802154) (lf 1204357)) (node (lf 15637881009) (lf 89620801110032) (lf 15637881009) (lf 15637881009)) (node (lf 12819292319) (lf 7379517368183718068248) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 950367285863284792) (lf 942181) (lf 942181))) (node (node (lf 1171595) (lf 70926889590881) (lf 8781695115361749106744) (lf 1171595)) (node (lf 34637904994319) (lf 1080958476085649452) (lf 34637904994319) (lf 34637904994319)) (node (lf 110514274869385) (lf 9150485867354883948574) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 8560081958509419560968) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14295441557) (lf 3260715) (lf 9445831973799331790956) (lf 14295441557)) (node (lf 12550824083) (lf 1117015865977405536) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434513) (lf 8265042165009354391606) (lf 62127843434513) (lf 62127843434513)) (node (lf 110620845065368920025317422) (lf 9445669792535699652622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 104464276209806) (lf 3359063) (lf 104464276209806) (lf 104464276209806)) (node (lf 16711622839) (lf 927843783054671888) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 950360685572194312) (lf 8120967257) (lf 8120967257)) (node (lf 9445818464107210014928) (lf 8707800041680603316260) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2483200005) (lf 16980598971) (lf 7231979457584931782704) (lf 2483200005)) (node (lf 102816082665643) (lf 116561319460880) (lf 102816082665643) (lf 102816082665643)) (node (lf 8657510449) (lf 900803493458673688) (lf 8657510449) (lf 8657510449)) (node (lf 1925315) (lf 950373883335802942) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 141304224751841) (lf 9445615774628938547260) (lf 43433863667727)) (node (lf 105015240155307) (lf 1116988376039227438) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262142083443753096) (lf 9298239963929923944478) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 9445579717244617195528) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12282175639) (lf 3408183) (lf 12282175639) (lf 12282175639)) (node (lf 16443220153) (lf 1008889885857349648) (lf 16443220153) (lf 16443220153)) (node (lf 132506252353743) (lf 9150593969139103825978) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407143362735) (lf 8707655917696434176020) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 417827) (lf 3228003) (lf 417827) (lf 417827)) (node (lf 34638576115755) (lf 131948912148496) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 950350790772703252) (lf 761931) (lf 761931)) (node (lf 68727329415253) (lf 8560136018197622521894) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617319431) (lf 114852675792886373586534460) (lf 8781695110963702595632) (lf 2617319431)) (node (lf 33538124898341) (lf 878304192119652376) (lf 33538124898341) (lf 33538124898341)) (node (lf 117111478853765) (lf 9150539907251877609496) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 6272532570977943535624) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837191354310794) (lf 3227913) (lf 7674728344649111994430) (lf 927837191354310794)) (node (lf 131404458746023) (lf 1008913531397734458) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139599) (lf 1008900880974053420) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 9445795890026731372552) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094446217) (lf 3547567) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 783720896249823248) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 9298239987019668127816) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 6789167521225479897124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1368103) (lf 3342703) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 1135039055815114768) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 950362886608748582) (lf 2056395) (lf 2056395)) (node (lf 16712114405) (lf 9445525692740786323498) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9739988966106397196292) (lf 17249034487) (lf 9445669812326908952626) (lf 9739988966106397196292)) (node (lf 11879686309) (lf 878304192522305566) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 9297933719155262193694) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7674584199774221926408) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3244321) (lf 9445831951809099235396) (lf 3422724115)) (node (lf 62125695672337) (lf 116561319460940) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405532684431) (lf 8265042160611307880494) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 9002803819577788989454) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12550660251) (lf 3490125) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 954858784151683088) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 8855446078252865290324) (lf 1777863) (lf 1777863)) (node (lf 141303419363561) (lf 6936804524210208047140) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416508069) (lf 3473785) (lf 12416508069) (lf 12416508069)) (node (lf 1564735) (lf 6862963498122637312024) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 950360688256548912) (lf 2072797) (lf 2072797)) (node (lf 2023607) (lf 9445579735936314867754) (lf 2023607) (lf 2023607)))))) (node (node (node (node (node (lf 286725) (lf 66528440295481) (lf 8560172049193664806954) (lf 286725)) (node (lf 15637815463) (lf 3375485) (lf 15637815463) (lf 15637815463)) (node (lf 4228309023) (lf 8855211858086892765208) (lf 4228309023) (lf 4228309023)) (node (lf 8657838161) (lf 1062965522348212272) (lf 8657838161) (lf 8657838161))) (node (node (lf 10268778631) (lf 17248936127) (lf 8560136028093227171896) (lf 10268778631)) (node (lf 12684992677) (lf 1008895937332641822) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 9297942726354516951070) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 6494019600652427411464) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3309861) (lf 9445795929609149972560) (lf 1220629)) (node (lf 16174686381) (lf 138551552344140) (lf 16174686381) (lf 16174686381)) (node (lf 1071970524325265550) (lf 8265096203806836424750) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104127590573) (lf 7231970431693979353102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1548437) (lf 3457359) (lf 1548437) (lf 1548437)) (node (lf 9076626847213796245654) (lf 837769590141796368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 9298276022413756923988) (lf 1728663) (lf 1728663)) (node (lf 132507191877809) (lf 8560136017098110894116) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335431) (lf 9445854497302812360920) (lf 8707691961886615994416) (lf 1335431)) (node (lf 1044931881714614408) (lf 107214061027344) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4228325425) (lf 8855256894083166552088) (lf 4228325425) (lf 4228325425)) (node (lf 106994141370981130044981282) (lf 950367286131720252) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 70926621089889) (lf 7674701321951836094524) (lf 11476787339)) (node (lf 61026049810471) (lf 1135014320024813612) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 1134993975838081054) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 7674647250169005228040) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1745045) (lf 3359023) (lf 1745045) (lf 1745045)) (node (lf 12416606373) (lf 1135039060579942512) (lf 12416606373) (lf 12416606373)) (node (lf 53331750395921) (lf 9298167919530025418806) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 6493992585651732906004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 2039993) (lf 1135009369000722448) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 936823495659749384) (lf 15101272277) (lf 15101272277)) (node (lf 9445818463007429755056) (lf 9003074047650059616292) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 11074084997) (lf 16846250171) (lf 9002866888664269963312) (lf 11074084997)) (node (lf 102816082649227) (lf 136350381572112) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 954846689524023320) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1153037516237963332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81605370723245044522893318) (lf 3195139) (lf 9445669817824467091516) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 900819991971561526) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 783720898263105580) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227))) (node (node (lf 12282159239) (lf 3522875) (lf 12282159239) (lf 12282159239)) (node (lf 16443220133) (lf 783713199668314128) (lf 16443220133) (lf 16443220133)) (node (lf 131956429430990) (lf 1080973869248512072) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084202605) (lf 7231970434992514236436) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1351717) (lf 3228009) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 1080977167783411728) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007691) (lf 1044951121959649300) (lf 1007691) (lf 1007691)) (node (lf 13724918087124272316500) (lf 7674701309857208188966) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 10134560903) (lf 141304224719069) (lf 9445804919216218685488) (lf 10134560903)) (node (lf 59927477755949) (lf 927848735823216664) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670170696942895236) (lf 9150666008041444212760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 8781289765007005958152) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 3244303) (lf 8707908142365311565886) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 927851487487967304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 9150539918246993887276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 6936714440123032567822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 972878684850667668) (lf 3293509) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 65424633258023) (lf 927836086473162768) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 1008922871206674508) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084153393) (lf 8707628904894762926116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10847144907794593103878) (lf 3482023) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1423205656064114732) (lf 6862900447727854010392) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321749) (lf 950360687853895722) (lf 6510321749) (lf 6510321749)) (node (lf 16443547861) (lf 7231952432688632627242) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548871) (lf 70926621024313) (lf 8781587021274110623786) (lf 548871)) (node (lf 12416589989) (lf 3473789) (lf 12416589989) (lf 12416589989)) (node (lf 105015911309471) (lf 7600842268271616311320) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214430691536) (lf 950362887414054962) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110511187370117) (lf 140754267586798) (lf 9445579743632896262200) (lf 110511187370117)) (node (lf 26941189349415) (lf 1135014319085289502) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 837756397210255390) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243039678253408260) (lf 3227943) (lf 9003074085033454960744) (lf 1243039678253408260)) (node (lf 11289920815357227327522) (lf 1135020368882270286) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843434573) (lf 9298167915131978907694) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399415980) (lf 8781496933888400261134) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1302559) (lf 3293521) (lf 1302559) (lf 1302559)) (node (lf 3825655833) (lf 954863182198259728) (lf 3825655833) (lf 3825655833)) (node (lf 1108004269683425430) (lf 9298276037806919712880) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141303419347153) (lf 9445579732637779984420) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1597579) (lf 9445854497302006923448) (lf 7231970450385677025328) (lf 1597579)) (node (lf 32438747504683) (lf 107214866432016) (lf 32438747504683) (lf 32438747504683)) (node (lf 4094107697) (lf 837753098675372056) (lf 4094107697) (lf 4094107697)) (node (lf 1876163) (lf 1062965523153518652) (lf 1876163) (lf 1876163))) (node (node (lf 1417355) (lf 17249050873) (lf 9002866895261339729980) (lf 1417355)) (node (lf 34637770711055) (lf 954870335063883822) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 8265096195010743402526) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 7010609499510527197192) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910023) (lf 3211569) (lf 1677910023) (lf 1677910023)) (node (lf 12685041813) (lf 783709901133381648) (lf 12685041813) (lf 12685041813)) (node (lf 62127843385361) (lf 9298059835337991585850) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 6494019607249497178132) (lf 16175194319) (lf 16175194319))) (node (node (lf 6509764625) (lf 3408225) (lf 6509764625) (lf 6509764625)) (node (lf 34638710399027) (lf 1008916274136809488) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 950340894765252622) (lf 15101272265) (lf 15101272265)) (node (lf 16846332147) (lf 6936741474914936373286) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1613957) (lf 70926889492541) (lf 9002893910262034235440) (lf 1613957)) (node (lf 8633859947400709554314) (lf 734173610880778264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 1134990677303197720) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1153035862406848592) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3318163) (lf 9445777904215524180028) (lf 96217938911367)) (node (lf 105015105904807) (lf 954870335600754742) (lf 105015105904807) (lf 105015105904807)) (node (lf 59929625468997) (lf 9150368781461153497132) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675520901284) (lf 86866519113744) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 696403) (lf 8855365006862502707272) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 8781496937186935144468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1315106069256880132) (lf 3178861) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 138001528610987) (lf 1080980466318344208) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 950356289404665892) (lf 1810643) (lf 1810643)) (node (lf 16712114419) (lf 9445795906519405789222) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 11208351879) (lf 139104664527037) (lf 9445579740334361378866) (lf 11208351879)) (node (lf 11879686315) (lf 1080953530968047640) (lf 11879686315) (lf 11879686315)) (node (lf 98531217785703672605851654) (lf 6715389548831227346974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 6936642379230459625480) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473609) (lf 3178773) (lf 9445795919713545322558) (lf 3288473609)) (node (lf 1450033) (lf 1080973874818842696) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 9298167914032467279916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 6936723447322287325198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3959676955) (lf 3408201) (lf 3959676955) (lf 3959676955)) (node (lf 101717107957927) (lf 1116987273641295888) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1117024657037197388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279995991998988336) (lf 6789194542823244169252) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11745419399) (lf 3277173) (lf 11745419399) (lf 11745419399)) (node (lf 12685107373) (lf 7822131139562495524888) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 936842186552115242) (lf 8389369941) (lf 8389369941)) (node (lf 16712130803) (lf 9445561721537805353002) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113643749955258445145505848) (lf 8781713122063677227050) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 136352529055779) (lf 15637880997) (lf 15637880997)) (node (lf 12819325087) (lf 9150368770466037219352) (lf 12819325087) (lf 12819325087)) (node (lf 140752589619408) (lf 1071972721737187378) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1138699) (lf 137455464202430) (lf 8560226100085774745656) (lf 1138699)) (node (lf 34637904994343) (lf 1008900885470511148) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 9297996769550045495326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 6936768480020026228744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295408787) (lf 3162411) (lf 9445831971600308535400) (lf 14295408787)) (node (lf 12550856883) (lf 1135023667417153620) (lf 12550856883) (lf 12550856883)) (node (lf 44535523123217) (lf 7379535399074901999670) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856700463) (lf 8560226076996030562318) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 105014031999119) (lf 3473749) (lf 105014031999119) (lf 105014031999119)) (node (lf 1405189058262908952) (lf 1135007169977434128) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8120901717) (lf 950352988990685192) (lf 8120901717) (lf 8120901717)) (node (lf 141303419314353) (lf 7674728330355460833316) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1409359877) (lf 2072827) (lf 8781496952580097933360) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 13086851088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8657543217) (lf 8855274908481676066840) (lf 8657543217) (lf 8657543217)) (node (lf 1892547) (lf 1153024867290472508) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 17249018081) (lf 8707746011679214305340) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 1008913530592428078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 8855446048566051340318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 8707709954294892953608) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3227955) (lf 10268893331) (lf 10268893331)) (node (lf 16443138197) (lf 83567984181264) (lf 16443138197) (lf 16443138197)) (node (lf 101553901350691461164236816) (lf 8265096210403906191418) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040943791) (lf 6936768486617095995412) (lf 16040943791) (lf 16040943791))) (node (node (lf 303139) (lf 3514795) (lf 303139) (lf 303139)) (node (lf 33539064487979) (lf 113254932774928) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 1062965520066510862) (lf 14564270233) (lf 14564270233)) (node (lf 9224480056519836713138) (lf 7010609516003201613862) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1105927) (lf 114852675792889672658288700) (lf 8781587024572645507120) (lf 1105927)) (node (lf 26941055131685) (lf 878297595049787416) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 9298086838244058185752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1071986467847127148) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3383707) (lf 9003083068043453907004) (lf 783713206178758790)) (node (lf 131404458746027) (lf 107214866579514) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249124504285802504266) (lf 9150404810258172526636) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825410057) (lf 3473729) (lf 3825410057) (lf 3825410057)) (node (lf 1499191) (lf 1080950779503951888) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 9445804903823055896596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351813) (lf 3162479) (lf 1351813) (lf 1351813)) (node (lf 9224227824150619963546) (lf 1117015860944044048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 1062965521542905892) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 7674638261661448142890) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 7305658333200028598407) (lf 9445872513899808129212) (lf 8560226096787239862322) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 1135014318682636312) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 8264916051025648255006) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 6493992579054663139336) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750792) (lf 3424537) (lf 9445669822222513602628) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 1135017070347386952) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405666967695) (lf 6863008546213539004462) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 6936768483318561112078) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1532059) (lf 3391821) (lf 1532059) (lf 1532059)) (node (lf 135802505339063) (lf 900815587817930768) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 9150593980134220103758) (lf 974919) (lf 974919)) (node (lf 141303419363565) (lf 8560081973902582349860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 127005875364007) (lf 3408249) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091053) (lf 9297870665461944008728) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 1071972721200316458) (lf 1843421) (lf 1843421)) (node (lf 2023667) (lf 8560136020396645777450) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1335429) (lf 136905641238745) (lf 6936777509209513541680) (lf 1335429)) (node (lf 15637815433) (lf 107212987154448) (lf 15637815433) (lf 15637815433)) (node (lf 12819226783) (lf 819738700165857304) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 950373882933149752) (lf 876647) (lf 876647))) (node (node (lf 1269899) (lf 8658067577) (lf 9445777902016500924472) (lf 1269899)) (node (lf 61027123601455) (lf 1080971124496269356) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035271) (lf 9298059819944828796958) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 8707655911099364409352) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268876933) (lf 3309867) (lf 9445831974898843418734) (lf 10268876933)) (node (lf 16308986035) (lf 1135030262339436640) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395977) (lf 1008906378532192310) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666798638) (lf 8781695092272004923406) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 104464276177038) (lf 3408215) (lf 104464276177038) (lf 104464276177038)) (node (lf 12416639129) (lf 954865381221548048) (lf 12416639129) (lf 12416639129)) (node (lf 6510288921) (lf 950362884595482632) (lf 6510288921) (lf 6510288921)) (node (lf 9445818464107210014896) (lf 9445669804630327558180) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630683653) (lf 2056435) (lf 7674701315354766327856) (lf 4630683653)) (node (lf 96218878664843) (lf 123156241842192) (lf 96218878664843) (lf 96218878664843)) (node (lf 1056825) (lf 7822320290746845429784) (lf 1056825) (lf 1056825)) (node (lf 1925283) (lf 950373883738456132) (lf 1925283) (lf 1925283))) (node (node (lf 81604190059559036492267526) (lf 141304224686305) (lf 8560226102284798001212) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1116999921649516590) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 9298275992726942973982) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 7231979435594699227144) (lf 16712081641) (lf 16712081641))) (node (node (lf 10671546515) (lf 3178809) (lf 10671546515) (lf 10671546515)) (node (lf 12416491669) (lf 1080947480969019408) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353737) (lf 9298167921729048674362) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040714415) (lf 9445525680646158417940) (lf 16040714415) (lf 16040714415))) (node (node (lf 1351843) (lf 3260771) (lf 1351843) (lf 1351843)) (node (lf 94902964506261946789871642) (lf 136347495530512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007709) (lf 950352989795991572) (lf 1007709) (lf 1007709)) (node (lf 68727597867093) (lf 8707709970787567370278) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 4764803079) (lf 141304224768245) (lf 9445777897618454413360) (lf 4764803079)) (node (lf 59926403964965) (lf 900809545872900120) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907571875973) (lf 9298113859841822457880) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 6936615357632695353352) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837191354310790) (lf 3293449) (lf 8560172060188781084734) (lf 927837191354310790)) (node (lf 131403384938639) (lf 1080971125435793466) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 1080958476085723180) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 9445804897225986129928) (lf 16846250155) (lf 16846250155))) (node (node (lf 119309428007061) (lf 3178821) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772698647) (lf 819749693805658128) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 9298276015816687157320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186193) (lf 6936741473815424745508) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 30239724199943) (lf 3375473) (lf 30239724199943) (lf 30239724199943)) (node (lf 4094124077) (lf 1135043453861691408) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 1044951123167608870) (lf 1663131) (lf 1663131)) (node (lf 16712114389) (lf 8560090984400371990570) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9740205138888510980100) (lf 17249034479) (lf 9445777898717966041138) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 900827138461597726) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 6715398556030482104350) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3178789) (lf 8707908152260916215888) (lf 10134659219)) (node (lf 7583703057) (lf 123156241842252) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656582) (lf 1008901980485681198) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127639725) (lf 9445525677347623534606) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12550627475) (lf 3539277) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322663) (lf 1008901980485435408) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 9150593983432754987092) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 8707691955289546227748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11208532105) (lf 3506553) (lf 11208532105) (lf 11208532105)) (node (lf 4228341815) (lf 7379472332187444281368) (lf 4228341815) (lf 4228341815)) (node (lf 794719) (lf 950362887279837232) (lf 794719) (lf 794719)) (node (lf 16577781943) (lf 7674701312056231444522) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p39581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28410983351d9a3a9c33e80fd061a24d4464890d03ca0a34158824f0dba3b4211cc20f1d5603847608e8506ba0d8476981b9234e39c415183b104260cd47668ea70cfa03f40f291b1061903861b08ed309160d1c7598ecf01c23a3c13086cb1d0a06e48d38e71041e3aac19a8ea701fa0d6c1db830d126e232c48d919b047103861b08ed31d0a469c13e820f1d5606fc15e804d04260cd47668ea706b602847388ea701fa19f40dc8da5049e092c31e86e10dba0eb41e68ed1061a24d4464890d03ca12f415980571cc600cc082858b032e13fc070448b86c23b4c24588d3868e3aca245c3611da619bc74281b9234e39c413e820f1d5606fc6d288d309163a3c10983351d9a3a9c33e80fd06b60edc18689351192243447d847f1cc5234e1ee820f0f22444a245c6d7057a1c2c126824f10da218c1e69184872f0cd475343619d0a0e5c1b082131d990d8613e893f1d4e083c755835d1d820cb475981b90cfa0d844248851109a3b3c76a866b0f221c2c36386d10dae3b4474782a708fe398c04c88fb121a232448c823b07c608da23fc2c906110d861078eab0cfa203432691a71ce2250434f847d13921f2c4f588c51216083c755880d0c9a469c738867d12821a7c23e89c90f9627bc46689650d360d841af835d00aa11fc762405588960154338846488ff469c738847d139209f41078eab101a193476087b91b4e368c6d2844708a200fc245847f08b215e44ce89a111ae234c4d68985236a339c6848ecf099e1bc43ac860919d23b5445e8ce29a13275c3a1867d1b4e19ac38686c70da21b5c7688e8f1d9223ec39184c109d1339e3a1827d0cfa339c0ec86f11d9e1c3436886d71d1e3b2447d8d090592398a4f6ced5110e3b424e4c5590aba3b144a1c44b00aa19c42334941841e3aac406864d234e39c44e288c913da1f2c2ac855d1d8a23d622580550ce211a2478c6d704a10e5e74291a71ce2083c75582131d9a1934406867d11e215642ae8ec508960154338846708fa1a7c4e488cd12860e5a478ce8504263b3433e820f1d56203432691a71ce223d4762844b00aa19c4478869f08fa1192478c1b91386271446288c9121623c425e8001128123d61098ecd0cfa083c755880d0c9a06e48d38e71007e23d43a1869b1386271446288c9121623c425e8941801a043247ad1a71ce200fc228844704263b3433e827d041e3aac406864d037223d4462890b03ca0e5c4a088c912c227b422b91b70f950e5e1cb8eaaa36f09f449f8ea7109246dc7678851065a3aca8dbc66b0e161b4436b8ec891eb111c326895f138627ac22c869b0f961bb4424870f1d9d233e46788f4a36b17ec2b951ad9406245a49fc20f1d560d6c0dc87ab234e39c407e83111266231449f82131d9a20341cbd129072d469e13e820f1d5646b4767866b03f6084c1a2833306963a147668eb31d4e3b4c0dc867d06b619343d591a71092213476a87910e161b4436b8ed11d1e0a9c1db91b383ca0c3c8d8c90d235f281449a51ad868a0ccc1a58eb31d4e3b4c4288653234d46ae0508250a34f1eac0de820f234e3aaa8d4c5ad02d5469e0fd82131d0a3b341ad880d0f8a27ac462890b126612f48d2c00d0621468e2db84baa34316a48cfc5fb0add258e4f98962a33b0af4125519b84fa025c02680b2a3330d04769519793a646564f98902a3271b840568250a3230f2475949bd919626f4313518f9cc63b448c6c0a723171b7412751198cee1a6a389c5f30b4e1842387c70f0c561c4a47dc1bb00c20a940f340df942a23ea06ec0dd0046037a6a1cd432232462c290850b178d350e6a1918b1762143c5d54d439a86351c2888d4e9a8714a428e8d42a2273acc76a84331d55443e8879112a23314bc29185171ac5443e88c910f0e8e445a889d1192225462e5db8bbd0a2a2ea28c4c8092311447e02e867d03cd446688c87590e8a447a88cd1190e9a44728c4c7591096363a8c3c57b02ea461605685e2a3071ec433087e8a30302a42f1517f814e1b5c129517d93f227ec4aa517b84b20edc661517993fa25ce4f38972a2ef3a1474d828f1d1d45d65f48bf30d2e2fd2764d175054e3b442438ec8a2eb3a3c2438e8c982b0bfc1798c14a2e716c44608612a2e305c40cc516f85a645b636e8740a2d70f2c191863b04a545a636f824ea2cf0f64422c847108a191a8b2c17b006512f633e81e8896f12f42be84b6a2c7112c2b4866d08d145862258671024e11a28afc28d016e457a36cc6db0db2178a8afcbe301762fb28aec17302ea00ca8adc5b702d545664d786a39416264a350c6a30c321a828abca0b135d455626084d2a2a7131c2835151837e070411449898b1e21f42f148898b1e22242f148d591aa26221f8c83d047a0fc41eb514f88e214128a6c4710a7214028a5c8431125452641e8878a28f1ff4421889705b20f5a1e9c6dd04a505b6125824f02ee1b7c37085e282c705b42c0816287a30f4c2f083d0a28b1b2c37a51438cee1b3438e5141827e05e40d0513f85be07e289ec6610d8944ee37f87070c8d44e60be819aa26f024c25c51358b4a0e4c40a51338e9e1d248645131a25e32e40d38bd6a25f06ac0d98b58a25744ac65c81a518c544b60b8819aa25706c40d58bf4a25339c40a98eaaa24f3b44767874b1d35449604f80a30bc5448e0dd82ab076208d2890c1b70399) (ReplayFast.packedGroup 6 0x18e7428e9b071a0c2c0e280071cfa06dc485891706520c941958e711d663b4c01e82630392240c4f989d3234e27c474791a507760ec41dc8ec11a12018c4268ed5110e3b4433f86cd13d5018e0038e7d036e00f40e4890513b627bc32d8da71b4646cc11b861f0c461b3c0f281e70f8a1f2403187ed0ab60da42e6893d1416269a8d9c0071cfa196c0db800b03ce188433e87c91d9a157432f91279d8a013c8ea4d09800e39f432d8e9b04c63b3c4289145224e1d8468449f1800e39f40db8e9b1d66098c01e81c9120627cc4e9865b23661b7436b89f1224d46ce75980071cfa06dc74d8263007a072448189f313a6196c050825104a609ec7678851224e0b5c4ea51279d9e3b4489391ab8d921bd28d3c0071cfa06dc74d82631d0a0eb48d291631d1d469648b890b046a08cc30f800b03cd458e1e589d588463b024e3c0071cfa095412b82511d1d26fe0db82570465232e1298e8e91931d0c38448c58b52163a418c1b70ca20742070c05322c5001e00381fd1d56038421d8e9a905320a42bf8830802708dc0098626862724c413bc9f3138d003e0c0817f0065001e4ea83271d4e074c189891b119624dc4ea800f01c245dc0038277137d001e742800f1d1e06ec070917713aa085c766867d06262464464890d03ca0d8c76088fb1cc6079c0068001122e231449688ef000e3a6c1708ed10ea20c0421a81ad1d6604248ccc1871ce10c4e74289d5042e3b3433e800f01c245dc747800706260edc19c8eb2862706ec11a82330c46002c00881e723620c4a4eac00f01c245dc7428e8f0376001c75589d523323a9c1ad81e5121a232448c8935234a3acc1db89330c4608d28d2c00f1d1e06ec1a28e7101fa0c443d591d0a333038475591991d3545ee0e9870c93d706ec485891703ce002c11b49d58c42038400791771d0a3a3c0dd91a513d63acc19683451d4e39c48bd80fd001627524f5c0e113d63aaa8d2c0e11d0a3aac74d835b1d4e4666196842f1d6527b64f68ec0a31f3b441708e6284ef0eb413b517b801e03848bb8e851d1e06ec003861f0c4219f411b8ecd1232246c10b88c911963aac486893706b646940f151199236464447d4a9d8d9a3b424f8c8511d9d275618891b103c526fe0078e8f01c23a6c19c83271d6645ec753400f81c23a6c0df800f1d5610bc2138eb31d820d141e38347065a39c47698ea701fa1eac0de89bf1d0a469c1ad8311126a232448681e503c619fc0308ed11cc60b5c4ea49bf801e3aac0708e9b084e3b042178eb3078e074c0df82cf0142092a4a4c2d100de093c31981f8926706e41ad830e801f24cc36e800e926707f474281b9042e3b3400380e11d363b443a881d306720d041938eb31da63a9c32687ab001e1b5c76787a110a22a748e4400f801e074c1d681bf2355003e4f8800f04ed23362fe887884ef07f474281b906820cfc7698e710f5603f4189400f83fa3a1410b8ecd0cfa24d4464890d1392038474d81bf001e0a6414d8e631da2029c36e81d3049d003e007919884e7065c06b400f83fa3a1449a88c9121a06e410b8ecd0cfa079c0308e63014e003c4e48939119a26fc49988c51292001c0df864d0f56189c363824f04e609dc7598ecf10a20f9a4e4c1b9051a07940f3836300c23b0416a8e62800f038474d81bf04aa001c31586650cd619bc7668ecf1da6096c1338e8f1d6602841278251051a0eb48c783c71d4e3b040de87ab13923aac0fe8e850cfa0d8c8d949c981c23a6c003866b1d9e099c759825b1d1e18ac12a81bf014209441e384271d81001e0708e9b23b63acc0038ed3068210bc755400784aa476c75980e11d36099c76782591d1e1b5c0df80a104a20eb4127828d1b4a473c762800722323aac0fe8217064e0cfc74284b71d4e39c40dc89c92399478614681b906ba07940f1867f00c23b4416c8e62a3bf1d4434d511981c227ae2178e9a800f00040028007007e39c41a58333067e3b4c7538eab0cb21eac1898933126a231446489c313d6243488c87c5101a3b341008e8506b6078a88cc849109a1c2c76a87430eee1e247688ecd101a44628e7c04d089611a438881270fca473a8edc25501c23a6c0df8da523b63b3c12d8e8f031702841f5818b030a464c12891dd8dbe178a8edc2551b4a47661fc818b030a475e6738710a3ab15642ae91c51d89474e22386590aba11628e8c3471da5473e22584690e2201542fc85a90add47363d580fd021a0c4c47791cb940624ca4f8c3271d4d233e3e4810d119e27c28e4c6c90cee1bd431389cf140626e28e3c2dd1d8121ce43985d310f547162258468a38701d42c751c1907e1eda8dfc44708b246f63e491bb92ca46e64ed89eea36f27448daca05125d469e14680e11d3606fc14d82991da2398c4eac0a707a5234646889d4a337280c48544378eee10da8c8c8cb121d270631388d113811a26226807109fa1a2423d518f84b6099c889d1911d1d3b2636582349a13221c76a4ce98e12339e36986d50bc525064858a03125923c61e488f091af24b41804437886e3b52469c90d06c3281448c40e183f60d8476980e111a5122e07e830c872f21bc38542398546235c74740e181c23b041b08ed304720ebc1cb42398472122c747493f82ee0f5246bc28d05620abc8c7448b9d0a09f41078eab01c23b041ae83611da606e48d38e71037e)) (q (ReplayFast.packedGroup 6 0x3b4c4f789bf0f8d0cbe0e291db23fa47548ce8e8f23a23acc0038e7d036e27ac73191eb123627cc481832e93d707148ed91fd23aa467474791d11d66004c4f5806f1d0a061c153912902c62fe24f5d1fd038a476c8ea919d1d1e0c243a186cd000e39f40db80db09b6481c7678657039623fc50189d713d63a141bc87190cea07e2903c0131d561e4421f8ed4a33b02848ce5205803202ca6d3c1c51b4d47568fe83c523a9480e333887491c7238c4855201851a0aec1e48e8ea3ff1fc42c751fd9d8247ee00984291d5547e63c8886b0e1d0cbe0038e7d036e0cc41978ed31ce2196c01e81cea3ef01bc0fc4437800e10dc73e51f58fe220b28f9c0131d5620341988ed2a3e3202c3e251ef8d9a27aa8f6ced11cc647ae36682ad013208da0e4c0071cfa06dc0e451c79cc6156e03082a5036e156c0f386190c3e072c8e391e08ab706dc485890d1406281447f89190396186c8f041c98396156c0e486571da627c476751e980da163a8f3c43f1d5525364ed894ca3cb04040e280071cfa0c8c3d487b1065e3b4c759865b0ab6213448291b90f89478e41b8874a3c302641528236a3b70a048eaceb323a3004c2188eaa93d70a9c33f89eaa39f06dc0e451cd91e6276c48251c98be615ba8d5c5b50d8620b28bbc1b7056207928a2c2bb057a3a148f08ec0a24f17dc30a5123814e46aa889c667129717f443a48e3940623fc0e743c9800e39f412e81b7224608cc7688099059a398a11cc61f03d5004e11c80071cfa449c767801304d2097c8894013a24e3b3c0038e7d06563b4c32d8239075a004c0db83c905023acc428894b000e45dc73e43c9800e39f48bb80071cfa0cac769865b047206dc0e888e31d1e0f241e58eb3084a3b02471c90313e6274c47f8a03122e449c76780071cfa0cac769865b04720eb400981b71d920a344718ec1078a3acc18488510e8645128e3d1ad11fd449e11c8177224d46ce142870e92cf26ac4b351ab857e093a893c013050a449a8d2d19b11fd45de01e83291ce1449e00983251d66449c38785fd06520632893c79108723b52762c5fd0bc5252e0e8890313e6252c1f349ed88e612ea471c2a304063a12234c5fd031908e600981c5000e39f41928eb3047210de12e82691d1e3b3c05086d71b4508e60038e7d06563b4c32d83291ce200f41928eb3002607140db81d111fe280c4858917086e11a4191835706da0dbc7608e8511c63a3c13780a11b46092c11c86dd057e3b44731867f138f01840f548e385460ec411a82330c3e002c0f54469800e39f40db865b007a074448289db11e6071407c810d0062007401585590aba3b1423488e31d1d11a66d1862b08d1238e2ae8ec5000e39f40db865b007a074448189f31296274c47186630cd23b347678851228a0f9c6848759076227b2471c55d1d8a1564018801d08d110de0038e7d036e0cac769865b065239c401e81d1120627cc4e983251d66004c316863b0c821ea4471821d1d9a202476a8437224e3b3c4e3884922c70a1438549c7865239c41958ed30c5a1ea40038e7d036e196c01e81d1120a276c4f789c6a24f001c73e81b70cb600f40e8890513b627bc42887c90ab21574762804f08d1368e13782509a131d148d54437800e39f432d87430f0a1e4421b49d588ea00ca4e3c7c9137f157489348e38f5218ec31680071cfa06dc32d803d03a224144ed89ef0f8a212442688511daa3b3c3c88708886f3b4476788512355018e223855d08ad004e74d806300260eb44e3828d137e3a3c21b8da3000e39f434586871da23b3432888e2937f3a6c0318013138e0b3c1e489be938f0eb41b781c5000e39f421b81f904161a2c7668ed10ca2238c74783c9079626fe4ea8eb291c7001c73e81b704ae0a5436680c7046910de1d680071cfa01bc73183251d66342447f8a03122e458c7478293013226fa063c91b13e6240c0e5401380c60dbc74d81c5000e39f40db88cb234a45dc8d389c704a63a3c8d986350f521ec40fc8ed300ae01bc105865b1cc63b34192809903963acc47f8a03122e238c4dc8237137e004c36583b11da23b3c760843708421d040c784db018d46ce8d281c506de469c1298e8f11960c8c19280251d6607e4684820b0cea1a2c47f8ecd1da2280c3a886cd13ae1c6a8d3c1c50c6618ec0fc8025064545de031917703de46ca8bbce9b00c646941b788cb038a001c73e81b70c661a1c4e38ecd234e0c943288e8f03963acc21188ff1d82280c16d89171cc602648bb51b39d36018c1b788cb234e3a3c6d1d1b31b45004e3668677002546ce0038e7d04ae0dbc0e28d0911fe280c48b91770132398c89f82db1da23b04891c6cd2245469e74d8063059e3b0419284231d6546961b788cb038a008c015809706460c9431a8eb303f2342447f8a03122e45dc0508e8ea2ef001c73e8263036e08dc4df86cd0762471c76848cb838a0a344658da7804600ac0fc86350645232e14681c51b4e07e4012806f0646398c31d82931195369e14686330d16094c76882951d1d018e74d81c51d0a018c146829922ee0a6c14b8e631da23b0405386dd0796094a031ce9b00c6280c47f8d091b470c9475948f1838a001c73e825504ae09947478ecf014223c2684c0071cfa098c2ad832b1da527c633380071cfa00d4020803d1d8a39c4225856908d1156e0db865b0395) (q (ReplayFast.packedGroup 6 0x16a42fd856c84db0284169918a847301fc11ac90b140623620e8c68f0d1a163a0e7c84303931ff4448418b8c9a202434d4009936e23e2002c0051d3600242158ec0818f197c38640179d82004c75383bd1d1e070c1d78eb304f236940c5400580123b0414680131d4e001c73e81b7002e3b4c32d87ab018e0ef474782bf05760b047318e851da201841b1867f03d6242c4868a03140a23fc49a8311000a073a063c0131d4e005c76987ab000e39f40048ec1051a06dc0638e8f03923a14162826d1cc6026411d891b13e624dc187835904063aaa0e4c0c71d1e004c75380171da61eac0038e7d00123b0414681b706c60c3c49c89db122224740e88e63059a3b44366867f0391074604c8061047208ea063c0131d4e005c76987ab000e39f40048ec1051a06dc15f82bb0582398c7428ed106c6018433f830f236207aa00bc0071cfa005c06386490cae19447678ecd0f1a074413886d70e19074600b80c700123b040098ea7000e39f474783bd03a2398c1628e8505060d8c48d89f304690a0e0048ec100263a9c1de80071cfa005c06386511d9a195c767828d07920cbc75942358c3a06dc11a41d1801207440038e7d002e031c3288ecd016a081c17641d1802e031c30c80091d820a340098ea7000e39f40db82c1058e0b347478e851cc60ef41b18061013207ac469823a802f0024760828d00263a9c0038e7d036e1b1c30f826d1d0a0d8c00b8ed105820b340e88e8f1cc63b3c1de80610132199c3bd81eb121a281448c8233079209541cb8eb2802f004c75380091d8209b474283630c3e1894363828d000e39f40db86cd0d923a3c76781c3057e09c44f88e6300c207ac4868a05118e0a0c1d683af04a23acc04b801701fa0d247384283851a001c73e81b704da3a1430f80131d4e002476083630d9a3a3c15f8e6300c207ac4868a05126a188c187426d85760b1c54e8e8e818f002476080131d4e031c13683631d0a0b1c7688677040e3b32136c0091d820a340098ea7000e39f40db826d1da20b0416382cd1d1e3a1473183bd00c2026411d891b13e6243c0f1426d8c420024760828d00263a9c0038e7d036e19fc74282bb058a3a3c73183bd013208ec48d89f3046b24dc18740c785063b3c0e880c71da107460048ec1051a004c75380071cfa06dc16082c7059a3a3c7428e63046a0d8c030891b232207aa063c2831d9e0024760828d00263a9c0038e7d1b4a031c5028901123224d411a8e8f038607441d78eb304da062a0e8c0131d4e002476082bb1d0a0d8c0038e7d036e07441348eb3091646620e8c0131d4e002476082bb1d0a0d8c0038e7d036e0c3400281d0846b06dc1de825f1d91031e48680091d82001c73e80c71d9a08747559129040e3a12063c90d05063b3c0038e7d018e3aac19e8eb3046a00f41a18e70818f0024760828d00263a9c0038e7d036e451474783bd04be031c764428380123b0414680131d4e001c73e81b713e2199c1e38ecd046a3acc141886f097a3a3c1de88e31d0a0b1473180990476246c4f98903000e39f4478c1b7039d238e0048ec100263a9c4f8828d000e39f40db836311c6079225ec0091d820a340098ea7000e39f40db82bf05760b0436b8e631d0a3b44385806106c61d0c25e87c7921e27cc4ec871a846b002476080131d4e001c73e81b7046a097474782bf0576398c742806106c6238c25e43c793e20024760828d00263a9c0038e7d036e0cbc759823504ba3a3c15f82bb1cc63a14030836311c607aa11ac0131d4e001c73e80091d820ebc14681b703a223fc501890b122e08d49008e8f1d0a0afc1b189c71cc50cbe141878d10de1c3a0e4c1eb001608ea004c0071cfa06dc0048e8505860b3c16e82db1d363a3c7688e6304ae26fc8f54009800e39f40e48e8f00123b3c12f832e80130f1c0048eb2878f072474780071cfa0974197400980120cbe0e4832f1d1d00260e48e8f00263a9c0038e7d036e095412b8e9b05920b2c7318ed10d9a19fc47d890b121a280c50288ff13760f1c769865b0f56073c0048626878f369433391d88393004c75380071cfa070c15e82d71d363b4433f89c91216280c47f81c904c609947598ecf078e46d2197c1c911fe280c0038e7d23de156c8c74013800e0cbc00987c70445232e02580328f8f475447881c9120a276c4f78901140a271447f8a03122e0cbc74d80131d5607140038e7d036e47ec7608379119647448d38da7238e094c7318e8f013247ac11b8ed10c36187c31186cb0d163b3c0fc87c7004a08b419188870cbe1ec476a8ed30e1221248f851d1a3f63b0447881c911fe280c48b80071cfa06dc16782dd05b647b474751c793d608b2478c32f1d36001c73e826311e23aca8dac6d7014209ec1285177a36a2402894c35d0cfe45da4f5c68723ed26fe48d89f3120607223e3c0131d561d0c3bb87751daa3b34407869a886f02ac2f1432fa3fa476c00981c5000e39f48ea919d1d1e0cbc21b825f1d663b3c8fc91e71da90cbe0e291db23fa47548ce8e8f000e39f419782c30592471c742432f838a476c8fe91d5233a3a3c0038e7d0f8e3b44197809d1cc6156c74283791b4d1f1e8ed8013000e1f1c184878104511f1e8fe81c523aa474475980071cfa06dc1bc82070d163b340fc88870ca247cc0128ed50396479419189051ce218b43d487b113b6) (ReplayFast.packedGroup 6 0x282e41b888e89cf13042734a0983da0e02502c66308c1280e035858e93f717cc30749f9828200ca25ec8b5097927ce2f58a0893cf19648df416d838605b24eec04d22c1276e0e2916a93af14ec92241cd8cba07324a4c1c3129127463258d08939b09bc8ce49bb8386368a4dbc1b923c125760dd8ec883c706e40f14315838244fa0dec1bd06290c460de8310861f06f4187430d837a0c320f3c1b903cd07ae0dc81ea83cb06e40f24237837608da119c1bb046508ee0dd823a88ab111c22a4457888e115a22cc44708b1072e0db81ca89d3180427445638a9e158a2afc54f0abd15962a785648c1317fc30441938c06064a277c60109dd13b630084ec89cf180427344eb8c0213aa4a3c95d128d17364db85cc933f26dc4cf48ed936e23b246ec9f311b9269650289a492c328144b04901940a24024dcca0513a125ee4f3897a924b279c492457993f615e24d5c9fb13f1268650589a092ef282c4bb49239416248a4d1ca151345251650a8944924f2854493494f929e27724d4c94f139925a64a7896888df26ac237498f9356263a474c9ab11d1237e4d588de91e7276c47946279406189a4d3ca0313ad189e4dc8626934b26ec31345cd935217324d1c9a50b9926864d385cc8af326842bc499f934615e24b5c99f0af111be4b5846ea52319f40f4c1b903d124662ff8918a4ab05c409c819aa26b1fb489a523f8b7249524c9c837247d0e8e1d1899284f3154413c51d3807e474a4f5c1c113d547ae0dd91eaa247070c891426d838609b28bfc1c322fd45be345916ea2d3070c8b443d383860f4a230c44b08c1119e22584668f6f15543db41058aae04120fcc1c103f1092e0e1824a8ae715442b9456d8aa215b22b8c5510ae1132622784c888c7112c23144658896119223dc44d08f5094e0e18252849b070c126425183860942127c1c3049d39f60038e7c9d4f004c7534323838a0c8a91dc8372475455e3fb9156a36b070c8da51938386464a947c033023204dc0b2528d8bee4a2e2d78612a51322648ea52878bee4a162d7853f0c214a0e3f8882e8adf16ac2fd8551024e15ba940c5d303191f7e09f91708adf1f7c2b752778bfa1f6c93b527f8d7a209a93ec17d0826067293dc07902b11f5e3fd87d6a4f320dc9285277906e49d61fc8874a4e71f4c4df52298bf615440939228a4e31bec908487b8e021f8c43d526f88e2163a936ca1112fb26dc4be526b93322842934c46d22aa124c471c8e312ed12f6415882f0f9e12f247cc8f90921499e29f86169413167444e8a0910ad49964fb8810a4c70e6c917524f8a26493a8bed17d088549862958770a4bf20ec41c8646a4bb178443c497193f625c292dc647078e1fbc41352598e024962920c5f52481496637d8646a4af17d445f8612926f27cc49b52558fea0e8c41752538fda205a755c5ad1d55494620e81c88ac3153c2b0524f88da1252926c773249727e44fd89e2a49322bc923c7f110550cbe208832e9d571f94755524588e246624ccc9b71331490e2d98612930328544c04939838624e2920c8bf241548fe4588731112527964f389e4865f0c5c197523d8fc621e291dc8af24731fc444851478ffa451c7694283882e0a0a755c5510bf23aaa495c95d125548de29d914e865f0e6c1974a09902a0e0e1c18a08a31b240c4a95147908610440be923707ae451c8c651c1a4422052465c115119504a609491c0a46f051491ac17d034148ce2fc8878a4631cc446144a18942163a906c5510bf6049c9064383941627da1c0c3810b1a0e0a917c11d027a48b62d68166a457153c3df8562a4531f942b741cf8822073a913c5b323b304f41cd91d8a44b13dc06e5223862e0e6c1a852218d4627da90fc171243b051420e819aa34315448d0521b8a9e114c2af5219808602ca49dca15127524762fd891ca42f1cdc90852158236484e0bb9200933b28544ce8578a4231fdc3fd8646a41f1b44333870ca33f15448cf520d8b5a15ba905c53f0b5e183a4adc95d12b548261ee81070319481e08d92018bfa0fe40c6498793ce261a8fec837112147ee3f285f910e947e634b86ed219147de20b9138a3e722cc8f8c5f50c2547be2d088458d2e205a190c845064147b608d81629233166c2958608864310341ea83d7064224628f3c5511d5547960648032a3b704e48ecc11b02cd47562d8890ea39315448e448f793f623da8e8c6ed2239471e3f987ef0c8d470608b8032a36317f441e83f310e9466639784fea31f22442f0819aa317210441f8646a2af15548e05145855a40da769c843082e225a768c5510add15ae2a8856a936b26dc4da4eab823a15ba74dc6d10eea031a742c41f1ce31cc444a4da582862a7623a858e897b1ac425e49f18e6e1cec32349ef8f9e1f7432349c9906a0f8442b49c78bfa21da4dfc7250e56191a4cac5b902cd264e2dc83c892df16d435e882e92731b5c12749358236063248ec11d031924661248646823304640888032922f17dc488c5b1116e184a487c5f70c25242e23884ba9207282c50448f99326238e505896e918f27ec4ca440f881e051489c43978b620e5a437c13902cd1f5e342888e8c4b455c50444bd8fe21a94323884109171c9444743c9827a059a1e3c7cd0fae191a1cbc5f5117a184a1b1c9b5136e27fa197c13d0ffa0e12141c1392271073602081cc84f3)))) (q (q (ReplayFast.packedGroup 6 0x42aa7b9cf73208609a4816542da85a50bc577852515c950be295851f160550b658d8aed0a2a2c2aa15c8a7275950a6160942686c70d8c40b54278dba0932a12c01f0042484218ac68b0629508e2f985a70c255086a1085270a62312aa10cb3f0a4a2cdaa0fc893112a1fec8c553978d824e5aa0ec5e90c11506e2f485250c1111be06880cb00651126224867b08de272c34e54198a86505e3d384f70f3d50560e081bf044d504e31b863d0e8150463158740a81f07e43fd868b112d50362d49396a3cb05e49ff912d02e20674092814323c9502e0e881f8a813131c01954078daa1322a02c5a909754ce602593389e5f3a1c0a88f2ea807197c113516582f2067c0ce814322c950069088894a7ff17ec896817902e216040a1819d0ada02740278032a7fb20d442b53fb813a036a9c3c529270d4fe68c592179122485c44953f78a761cbc3d253f591e24fce34e93f1935224229f7c17d03394fb62c0858b09714fae3289121234a079a0bcc179027e066a9f4d35508a946760bc919ca7cf20541c1885ca7cb17f49f1c17103194f8634e807f27bf237c4e553dd89ee151a275c4c109d54f6e3828876a7b31774449529b82864a6a9ebc5970b4230fa4cfc99f102d4f5602192c4a7a71cc43cf53d1a4d225d44c080e309d14f3e41a86ed10b1499e2d79266992f03540ce41a3992e30ec0d18ba6a79b18ec38653cb82e613242f153438bda114c9a145cd8b9a28429e4c7ed27414f1e4208896a78b1bcc42c53c384ae09941318ff8a783097412f9034a77f03fc0a453bb8b3a4eea9dec05323894eee2cb85a518b14ee6256849f0b1d4ede9db85008b3f31742cf8d7ea76f0b8427f53b58376095c0e653b384ba098c7ee53b18e0a02ca2b0c4530ac14ebe4da8608a75b20541b1c3630c114eae2299154a75314f430a53a784f624e29d2c23d07ad4e8e1228646a743165c9cfc7bf0bde4b9a9cec5e103194e6e1b0892ea73327dc481885707ba06329cbc4710a7612ea9cac093073e04f48ad535d82ee4d7213cc45d024a09e29bed37d09654e4e3f18872a7231efc40a46bd8b6a1af4259538f8d0e07e29c6c01b01294e2e05380329293029c4a4538981aa141a9c3c6ed09ad4e16361854aa7071b74169824ea7031e4c307537f8142093a66dc5270a5a336a9bec04923894dee22785e2a6f31cc48a553778d7220a29bac45321654dce342918aa6e316340d0536f8d0a1984323536da316223a9b5c1ed04494da635786bb0c8d4d9e33393658da2191a9b1c17726bd4d864b38454a6bf0c5c9aec84307a94d6e16f8740a6b31b0c4175357a2424d564b48908a6a716cc48753518d7e20a29a7c7390e6a191a9a6c66908c905ee0bd80cb03314d2e23d858ea69316cc8f953478e2e1dba9a2c04325b54d0e2af92a509b145562f69155254a157a4ffc8351345267e4cf89fea68304e499fc3a502cd251e4a38a12a67b16b408e85fb0ada3b4433683a502c60234232533b874a058a99cc04f0ad94cde4218896a66b162425d533388e213fa998c08702760592997c9ab12e22852968c6ed25a21342996c2d922d949c63809270a65713044d153298afe16340b253278ce64c960278462a647013c990c66d08cd4c7e23684e6a63b16e435f83ab105d4a862f385930a3e114c95040cf8192033c019525d8bfa497218ac06f06294c6e92a9171083e036a92ed20107f2497298cd15d03194c5e2dc83a909790fb641e83ed10f14c5645a9282897b1fc425e52498b720eac3ed9248a62722bc41b93118fe2223a987c6b90c8d4c3609c9170a617173c0c65183869a460c1aa5309930e26ca983c50d09cd4c1625a84bb2607198c980c04f23894bce08d92f2a5ff114425c52fd8b8e135a97dc13b251d4be62c285e2a5ef11c42a352f58da21c32979c3a902c54bc60348224a4f322cc93c52ef8b12141a976c5510ada4bae02792b6a5d30fe443b52e7a382158a972c1270ad94b8e0278464a5c349ac42952df92ee136296ec0d122e14b6e04e80b2a5b316340cd52ad8a764ab296bc5af0c214b560a29170a5a7135c968c5c710a54b3e1a1833d03194b360a287fd083a0e12965c04901294b263fe841d112d4b1e36186b908c94afe0bb83f3107a4afa962c06501294b0e20b92c190862242951c17710864a8a54ec06d15394afe43b88750bc6199c36a870ca57b1b9426c52bb89724ae62c4882e86371fe418d87b6a56f449405949fb8b4e27ea95ac4c50e4e13fa959c9b913890c6631a87e88283050418c52b1a422223a957c0430166008c04a44fb8db213ec26452538726494a956c4710a014aae92f8874a55311b427449a58d3626944e252a78092118a4fcc6670e15051e0a389f8917b16c445e860ea2b345642af52a592f6265a951c88f09e2178a8b5d16b22e14a862b086a3135e182247cc5ed08a623e42b0529f8b4e47ca46ac8d513d14a7609387e891c7124447184d0a53704fc01952998dda1dba94bc58122e10c6618c8104a52b19b42325221a442157a949c5f511661852922c5b123c317dc30844818fda16642a787bf0bde44d44fa89f7133a1a8c240855ea37f179c44e87bf0c1245642b1519d827e04128b5c0b509d1458641b8892908b229c4224d099166342289fc66308c93b260f68388942b28544084da3913a1efc89a4d098ffa47f250ac5770921) (q (ReplayFast.packedGroup 6 0x161c0b350af827601da23dc5db22ba163c31c847aa08f07140e083869e733ce42158425207b40bc81c855d1e6d3ce68578435208e3ce42ae903ca15f3d14852855d215d552eaa5842b084a40bc81884cd2069552eaa58435207e410c266903caa9742ac85284cd214d40ae8158431087640ea815d02b086a423aaa4c4bb096a48c633191c4830b05d40b9811b074a058c0218184878310541e09231266d551e41b87311162223a83ed01120fa0edc863554582e60714191864122b9550e0d581b316b555060d38bd8aa7f54fc0d381b3195d54fe5a9953d83562f32a9dc5b7288204742548164934314a4292850f178920662a785ed1341021627588d50ee1020e04180010109204e4098575103148862f68597244148263f683910f7e4822910c69708a6488440c553982de27fa2b1c5970ac53b2620d87fd027a0e7c7644185830a02cc0e9953786aa0d343d88322aa6b06341fa80b2aa6703348a9553194962f4c526827922b929ee6588a43148a09e40194a7994f229ec01945cd8c062e1c5c68b93172e53c441a816f09821732a97c403080e2e1aa96c13b01120592a95c17707d624d2a94c093267532c65e781a719614af608e919ea4bb4af492e533f82364cfaa93d1f10afe549289cc4132271549641b841f1121232e4659200aa4717eca90c17707d6547e093818caa2f0f7c17d8442848f0fcc909804b048d4e86376951710a948262cb93e724124e82a8ec5af0a721842a8dc5f108a64702123c83d07e20f5c12380b2aa2f16842908a0d141e26ac4f29516aa331ee4a8855178dda1a5c40c843b0ee554462fb9510aa2b2fdc0d38b42aa2717c43df8453139249ac2af55118b4e049c7684419828a1064896550f965a069c5f0550d85f20f7c221550b8bda1582a84c14301fe00caa83d5032a0b069c0d58b3caa072fc40d98b2aa79f17c49e748458b36211247cc59511f1510e32881ca894715f425153c184ae4f022cfd3bb0b3d4d7e208935ea4a7169492952e18bce4b822b4c66d0ad10df6039837ca7af1b74a2153638b4a4f5a0e6c41126c506de0db81cc939b070c4e655018f6618ec31a87410f6a225a987c5a7261d22f62fa88bca9ff0c7c8ab54098a0a140c23c9408a9fb26cca7dc9e50ee553e63fd87f7231626fc44948c58aa223128e0c7bf2382157a9b1c3eb26c513ee2f180a909f553de1aa834d0f621fa2a7ac17d03314b9622585fb25c9516e260945aa9e722944558b28a3ff154c22685b923fd53c61f093cea75f1f6c4394a9fa75e2842549ca930dda1bcc54f4a9396061bbc54943a382360e8aa20c5fb288153be2d7853923c117ce2d385f30ad553b622594eb8b4e17cc97254e98f7e445aa73c44b288153960e983548ac71efc2b154e38126536aa70d0ff20a61d2c88054df906e21daa6eca730d2e2982a15c5e9285550c6a188b1aa9b7112c22685b7097153661e685e2a9af512414554cb8ffa532aa6ac5fd089e154c57cc177107a178a573caf90a1a147c5734af995f2144c57254418b5a5102a69c837089e154c2fe81710bc54666227844d23311af6225844d0d7949de4569276a9a30fe44a554cf8bf615b2a66c5b90aa611343fa94cb827a163aa64c145071149de32388a9163a226445192771641531e09c858ea98b069454449bb84ca097c8108fe5014226eaa61c4c70a01530645a9310a97f516438486d3111d4b862c986088ac717bc9708562a53314a494c530f8be615b22b4c56908cd0f0620a92c0877f0f042e583be90bb1ab4987485590aa16fc42e54bd8dde1dba8dfc59d237d518605386dd28c152ee00c8023016552e602794b78cd24712394c72d0e52191a560cac11586191aa5ac0b91a0152ce05d8caca74f02849d354b1838a070c1ec494180c2250288fc1b9223d52be8d288f0a95b0cfc0c654aba7e21a6aa54c20b0f41529ea4e88f0a94b028412554a3834a31daa50c03d0d364fc4478549f934e270aa4ec8df120d526e2708bc6a93301a403282e68c3b187418854978d9608daa4ac6c90ded524e8d2947e8f8b196c3d587c4a9230174a3c548f86ba0792a46c92f0601522e02e81e8a91300cc08a818ca90f1b3411b4d4d8a4e14442918d4ca90b19443a8867727e6072aa41c751290319dc34e547f80c20acca3c547d8d921d1c42786f4a8f7055c03e54798cfe079aa3bc74328b151d604e80d8a6d70e649b5547380c219f40f35471814e0f4aa37c1e728db1a74a35c9a9122951a603280d8a8cf16e44175465814e0b441275463807244829adc6d10d161de427b935aa8bf0184a2f546185b2093aa2fc67d12830a64180894103cd517630c861f0ded516e236851309d12bee57e8afb00650df62c6888f11221a2c16e837d03f151663688708a8af152c27f54558956198c02484668947162c2518164a68716549a154538cbe199c41354518b36144c304544f8b3617ac304544d80de503aa25d2fb02c951260508252a88f1ae441654458092198c2558464a8870b041275441823a15b2a1fc9e5136550f623e86c4a87719a433688729fb33f647fb8f8704ae40ca7eccfd904b2098c7b24fd99eee09747ec54398dba4dfaa1bc72f0a861e9aa1ac35502020c8aa19c151010150ae2ce85252855271e41b89c6a8632c7434b8aeca85f009c01492109ee73dcca178f9304ce3e02a17c26304ca) (ReplayFast.packedGroup 6 0x148417a8a150f720d5402a81d30612412a50ac5a114294b465ec8baf0b4255e45e69513174207349688b90aaf34cf42b05553827a55e2272c16f0a1e180ca8b82fb12a2255c06f899d13ca064c2729552abeb0fecafa5625a31a110a9f3c7ed27cd57de22990baa78b17c41f293c4aa0b17c44e448fd8106237447e4561834e1582607c0b7181d4cbe3f187d30c8d303e05c8c0e8ac35414b1281a50bee158459c88b3265e2cfc287929f167657dc9458b34abef11f434b84530a8a440c50290f6a65f20dc50d8a192c01497617d955293c707b41134561ac4a0694b158b3f116620dc2fb951d23e6508c30a8b350afe164459d85090d2e114c44785ed0e2a1cfc59782f52bee27844f189770d464cbc92e8560ac5758942fb88bf275158960d2818f0b7e5452b0ac5af0a72183a4bfc95b12fd55be3fe841b2c2928562af89970d4625cc4fb8a148b7f069c2df53a1908655bc1eb91558dc213222dfd155034a589459d85970f7e4e8459c9287167e143ca778b33039a16fc5985625a2aa06949d08b392a324a1c59f94ef2a462ccaa77c50f0dda13042f8962513914e86a779155834e45522dfc7ed072216fa968c7ed0722546a8aac1a522aa571c9b185f116762cd422987bf0d2e148499792d0a44348843df8431274145568aa81a5167d58a622894eaa2ab0694b1395c726c62cec59a8b3908a61efc2859154ac4f17dcb075625942225f426b56238b0a223ab10c69724a555b637686f116e14de620a9378a7b716bc23885390969275622689d4a5a722fc9ed48d587ca55b2429c97712064b4a40ac52905ee23522dfc5ed0dda1efc40a885313ee25dc2df48f98bda1a5c2b088f90d4615dc4fb91eeac3f05dc0c6561da74e0f62ae3c1272b8d57c645c81cea6fb497caf852fd8a7211c42d7937d25f934e62298d38ac371ff420d8896ac332e7c5cc9221174539c63fe841b1ce1585e0578146ac2b22e473856138a521bc426b561187ea53929b5c30326d5583e45c93a8a5a325e450692d0ac1b1ff4447560b84ae3e3a8c2d18502d958264798108ac0f1fb41c88814aa0b0694a8256058cbe1b1240cc4c1103155fe2f8957eac07580c17a82fb1995580e68582f119d558061fc85fd116221dc938887aabff21e418d913a8fcf049c3f354f786aa199ca7b55fd8f7e215a939c1ef044d21ee41b83f90bfa22c443d927329a157ee3f187d313e11f9e3f3919e878720d42f883c2abf31f843838878abef1a5c2908770abeb20dc45893daabe7143c05e9556abe321dc43a87d12275261e4c38996a497204c925876cabdf069463055ed83f211dc3458506ab7318a4adc55eb8c5e18dc36244c7889e131c08c55e9844627ac11652e78b2e4b9aaf3c5070f061402af2c09d2bc1578e138870eabc3019406b55df8dae094aaeec779111d576ea1d8460abb31bc43b9525d820e1ee492e55d782e60c8aaeac0a104a150d6a1a834eaba7027406b55d18bf6573e2b991a12b424b8aae6c6310c7e1c32ae5c5a723924a5498755c98306178aae3c5a723924c3cae2c66d25c54f3605682529d5b18b49e645bd84c63ea226cc6d704a1135626a85bd09b139ce7398eaca9f753ec50755c3ab7a19a42f188470e1144fe253913ea457165c91555c182ee210c1eb55bf89e6178aadec6690daa1c22addc65f0d8a56e63198708ab6f214488843858afe16041c255b5817213a2ad9c2890e1d56c6315863b0fd156be2cb85a518b539ce0a981571ce542860a98f4ca137409c84d8751214156b6117826aab5709bcacb55a98cda4c02ad3cf432b2556963fe8894ab47210412855a18cce19a42b94f438c5a18ec3844ead9e86054475655398c0654e2acfc5970b423542acec4750975566e36b824ca72f16a49cb55998a1a5072429c8531029565e05080b2ab2b090c1eb5273a4e6223aac9c6670fd11ace39786b2ab233ff47ee82631ed9563e23c8506ab1b17ec2f1558b88e22312069c0d3006556262fd8572a563147c2938b348d67275c9fb85dd098a1acc9585587851602ca978d2f1045956161178ffc878755fc1f1822f078555fe41a957eab071bf432352f1a5e20252a1bd4370f3d05060b98140ab03147c2938b888787251c1e1557f87c64f129b5c1d326d555f637984d6aaf7074c059550982e244b40ce809d2a114bde25c92f7096d55e61cf8168aaef558ca5c84b6aaeb114c87b5573823655ca8acc51f08a6456430455738b5a4cf448e952d22b955c6281850708e2152aab7c843230a0f5aab6c6f310a955ae48189770be21bcc9695569837e0d32ab3c51f176155963dc920caac716a49145561845e0f0a98cc0b107ea4c62aafc383102548863df9220aabb0bd417d8bf8aab7110c8c6885491ab1c5caab88d50edd556629487172aae235494c55578e2e13aa9d2c0190036035a97ec5af0a72242a926d24d102d16fe2df92fc9a13106c68451fd916647f2429c38310a5406635486b523153f6e7bc93c11fb53e9e80c90d304ba3e9a77ac41510863bd2839c11b2a51395e7038e510ea2395a77ac17707de4e92775cf0d1dd6097477a4fe19fc2400483983b721553f86aab8ff9075e3f82aabc3bd076241b2aaac44d0aa6163a9e5c02b0aae4f2aaa9c6f10edd4af6a2085ad252a4af297dc58125f50c7618e954eaaa315ec2c38164aa9f04dc082554d8af6))) (q (ReplayFast.packedGroup 6 0x353e28d8d4ead2f05c49bd46b18fe61fbc32383c70d615a5627f850308f2035ab49c5b910555a46030829903cd5a3e0b8819ca69707449a5568d906e17d44598874849b1b7c126568b8bfa20f41f98876a65718042f4932aad13073c3fe82530dbe223ab43c139033d5a16421888ead07123422a4233813208ca661c7f1116a4c72660c6e1049d31b644d85bf18da331c2f88cc119921efcb4189f7120627241418cc29983331c9318cc12aca0e44376889b0b7e31b41418cc307c20ffcaad82ff16b95a0e44d87bf0b2e581c4b98cc1272a3312b40c107275959fe8c5922a8d571adc355918aacfb009c01680d6ab3f17ac4509634aa4f22cca9355578a1e555aaa2c1772a8953c645194f0aa171674acf53cd8b2a542a8d3c6e12799369e1bc82cf0796369c8d38252a5bf17b496f52ed8bf64bb295fc5fd257d12060988480a4d3142c93454f18be253c26a7c5310a5a353a977d2ef11294ae62be92b8acf722b45ed4d03817202dc6815679915a361239ec73d0a0d59de20a9336aceb1cc4a604a318a3228c2b39c85d045959c62f585e71b0d59be014802f089a035c28046b18d6220a2affc8372c3657ec39d95feacdb4254246909ea2f719ac8bd566b906e0fe42fe88b12c0221dc016801f276148f6027923cacd30134b17537b8aa64deab33c5eb10b15996714825d1be157763c795dcaad30714ab4566384321e9a89bc5b7226d59861ca8c1a92cb23cc4b2565f8aae15541915635906a1bbcb1a565d8d8212ca069c0bd1795033606680d2abb325844e242fd85fa57620a0c11502811dce37782fd0ee520463df8810acb70fe43f281272ba221cab2cc3a50119595e08e8162acab4c243045653a2ae26fa904c399241153e6a7c8890a47b4714a5b923ca96305dca585651a30a02ac127564f8072593632b88f0ac97114c580535f8cae072a3ebc7d72c0a44f44384cf787220e546124569a2fa47ba1e8c0530ad106063fe839908224d7c18b933707a206049c18380880f101c67b5649929e2452930c69724c115b62b692951da1473608491cd224105fe089817e933f1a0c4cf5647920223c2b22c1c503820e2a61ec4971879590e8f9857f23f9590609491a0ac7f07140e183d0a4670dcc44851798fca48ca248c49122f247bab1ec5d3112153fe44794ff137d15ae33486670ad50e4e2d283930fda267ab1dc891111e1cc4210563783a608f41f4828aac6b0f8c42c51e980e247a2b0cc7d5063523e629088f8aa37019401953918b2e4e42a77c5a12a3516fe2df96190b6658d40d581a70bee53bc24b96370c2158e61f083e516c158de51b8b8b173628d4b1b8bb90b2e17bc3df960707062722b1bc11b2882483499e845d095255cc19e8162ac6b16fc9139619835654ee0d38d39892e2eea2dfcd39034a069c2df8b369a7306940d58497189134ce6978d391a650c765e98bb508a62f020bfc17f063954c6a9882f305ea2f72a98cb8505fe344aa97c2f105f22e12046c08d023e058a682cd0501722e12a96c7bf1391544e0d38bba99ef102467b48ef91de04221e4c39b079153be2fb952aa75b17dcabc5331a24a132298fc06f01ad4bfe285931ea45727c4b0d520983da1ff420d8388982b305459782f5167d47262f7922aa15f168434b846d0a9e267a409d17d1025425e2f789c89963253c4844b9d8bd629ee2ce93ac94630beca5e446b88d64bfa4fec2ff16e525ce29096388c0714345ce45618e5e4b4224bc4970ac2425c2d985f70c22063c08d952b0c06510494f91c9267a539c13c953b09521ee4943951d2a5a04dc0b192cf02ea45740d38a7b2a6228b4a778a388c07158484b93490ac2425c913849713fa158484b93530bee125c913952b2c3225cc30187ed034e2f4c5d68b9f23de0f841c193ce93fb0e443014973831e22e46584603834e2e3a2e6c2ff05ea0bec5be8ef516d1091e0bb824689cb114cb1a4497834e425c2b09353116658dc51887bf092e0e445cb44978ac2425c2d985f70c224d4c45988b9034e58dc518811b09ca1734a9587bf0b2e153c2848603176a54bc5258a4d172e2e9c22986970fda04cc0b7899f102e11ac4fa89fd1402037c49d897312b6064c1b584972a2e02d40ee807916e242bc98c45cd8f7e2f72272c561212e17dc2d99353116622e40d39637146254ac08d87bf0b2e153ca8e952d0b9a2f74a978a4b149a2e9c5e593190fda04cc2728b708b9b17b42a7951d0b9928c62b090970bee046c2d986110a12544cb1c9637034e17b4b0c963b0dda0e949988163171228cc518808d22ba4822b1dd6190ac2425c2fb85b30c221424a899639034e4d4c4598bb4ac3341cc2b05513ac6e069c84b856126a622e4a8983911725544e2b090970bee54ac0d39353117222cc5ee90730b2e15645d895132c3158e62f684530d2e2852b1bd097244e15821f7c3ef031953961d294e4a12f069c84b56358b2e17b42af5633906e58029d0d3a10bc558c6b18872f0e623402b18cd750e7e342a911c11b07d6488ab17c2752b2d58b612a92b6ac57075c0e992b6aaf30facb0f52d18ffa104499b50978ac241cc84b44618cd2118284bd2d1106e2ebc5208a3f0ac23aac5e684532af22e441c883a52c022f542a586970a42425c5029092aaf33b241cf811b16fe2ebc5e684530bda20dc5208a3f07f258045ea854b0d2e) (q (ReplayFast.packedGroup 6 0x6341fa93ff0aa2508c2d3933911024adab91c5b5105d5c8609b8994ae3f22649a9571d8b1212d2b8dc5b5097558f63f8963d12210e060e281c107015a0e3279682ae3305f4421841707ad5c5e31081e8ada319fc36682a72da15c568cd91ad11f6187c4db57139fee3ef41528f0a9f93403c1528fc8a00b079ca35869a9e2f3c5c731ce63091a3c52747d005091a3a3ab88c48d1f2d5c3e32f8708ae1b43647fe82a71f895c2e20f80d5112e17742f085070b160682b84c3a522b7024c8ad4113826e044cb8156fd82764b72b7dc7db2df30e9c9a856c788a61352b4dc027005a036ab43c13910de086c0b256118bda4b9a429c5ed0dda4e443df885313ed56fe8c69634ab6f20d464a5595972e5b745a4554d9a220bcc5ed553599e633c4b6e8c78a44f2f6c5ab96dd17b916ce9a988b90b6617dc8f0952b244e046c1d29073267e5964aa6858b0a8a06146669535013a454aa9ec0d927f6411620f925487df05dc1f7504381c63a7a054c0a901b5322608d933a990303641734c7f8be255f2203c407190232242008c7e99030ffc2028c80999b21fc8928ccd0bc5410682090450e8a410a203c403080d4cc699885e2aa1302940b880d8a9eb4cf4231541d8382070c173413d827a45c4210413d827a04e42104ccd8db213c42644ccb8f360c22636c1952b7d2d765ae8cca97f305dc1e7918496bb31b45fc81ad16b931b66368917199d31b62fb85b30c2622cca0e8ccd18da3342a0ec5b30bee22e43095133a83a44cc85f87452181507686190cb0eb643429e0d41d27864f047ea541d9ee23e2412d8f5ea72756dc88b527ba6ae1152933c033001e565292bc701272545ae393933299cb175c9374bd3806e1934246855d08ae576434f4bd18072522c5e7d1a522412f3614d871c978704e4a7a4bb9906e17f40b891f3116615ec2bf8581111e13ec8b84bad8de61bb46724b9f8afe184a5c7c1232a112df62cd851f2afe1896312941c8b7f49c43bd8a0a87c720d41f19560801300245e685bf2df254fa1f8c17d07e12d4e92885e1243916fe2df8b5317a600245e68171243a58445cf82832df516fea9e80098b7e226400496fd16a516fe0048b530c0a16fc5e9839717a2125c5dc4b698bee45ca59dc3a703a6217411245cd97a616fe0048b53122e5b745e843f188260fc2004c0090b9a2eb2004c9170b7e17dc90f85af001247cc5e9400997a22f3c454817100122e7c51ed1f7082e210c2c38a3b8b1a5a3c27d88968b9b245c5e8921f171e16fc5e788a907221fb48f789f71206168434b81710bee2ee429085cd17a647cc4598a3a8b9b22a4a7886ed173e173492645bf8b7e4a1c5d685f71172583c487861517722f0c2c08509130711b4260916a8b7f245c5e88a3d17a6227c9438bad0b42487c5c787ed0722260c4c289031356205c45c890f177215fc2c092c3225a2e7c1fe957f07c216fc5b44a3d82e217dc92b88bf147715ec2bf85812d8e45c22dfc8b924ce4d4c2fb83f50c26583c99290b10b025af420f969b22e100265c7970917a21fb41c8961107fe0f845dc94f1140e28445068a13127600244d5895b0886545c17782f516d216fc5be8b53083e28ec59d81310b4a494c1b5869303ba17dc0b8927a947705e451e8a3b2d0e5964067527b87ea074c0c68227020e49eab84c9172c235c245e685eb114a2e3c1ff83e1106a54fc0d88b3b0272495408d81672e0a16442db8bd1175a0e443f689f30f72107c5be9611088625644da86090a3e2ee2b08c2f12c222da2b84cbcd03620e9459d51e18b664782b83c1392e0b046cb81c3a913295c060a2912cadff43547c7825f1ff95bf69a981a516755bee0d88b3aadf305c40d8920716755bde3ee865f10514cae286941d265626b254ec2cd27ba13dc30693fb0a8a220c54e56f58eb2062a88cd119136d5bce3f888948f9719643e556f18cc6119ab77c4cd09121152b76c5b30c2d51f601e947ca377095438647cb8aba018c8dd87ca8a671d242708532add72294675547d8cae09a4a3e919722415ba6a7996e79642227c58e4d159a2a229444f8d0c9a2b34544558d0ea927524c47856e581da13845bd56e38eaa1dac3b09104adb7097cb6d56e18cfe2502b6fc5070a892e7644e8b9cadbb227c2df56db8cae448447f91ad0d9626daa4ac74929295b66b6c803d00823d1ab6ccf29007e3e0a3d9c7ad0f660d4ab6bc90511e60432b6ac65b007a23c2b55c03b2d5601fa48fc09923d60304474891eada7194447856a386b65a8a490c91512425b460f3800b046d5b3e2f081a0ad9b1cbc908936c930f4f344c384e8ad9701949fd56c982e2481a13cc2792ae55b1e41b84fb111d5b165a781ab1775543ea8781ad034a2d12b61c0fd02115b060d681b116d55afeb5b92f7a5ee152ab5ecebd091a42f2b5dc02f004202cab5cc02d003e02cab5bc5b50b62152ab5ac041120225840db86f108a95ace2628506ad63009401580daad5f1da42478bb0ad5b1d443ae911aad5752740db43638b3a0d8ab54c0a704a55a9e11682252d4b01a40fc56a3a336472ca4586210621102e053824a8327064c82f874f20b1064e3ab8751220504ce0b781330816064ab50c64b0cfa123c3ad869cad3f193c88f969d88aa258448656478cba591ab4dc065012a5a6600d80daa743210c9d0537189f64dc28f3c5ad23cd) (ReplayFast.packedGroup 6 0xe54bc28a832f0e2b64a698b0f243e2b343f694eb16115e1e585937b908617dc0bb937aaf0b5dec0d28a6696175dec5858a66af0721442685781aef6299cbc08b0b83622c2abc0d77b14ce245c586889f161e534c0d28a8296132c249c887bf13ee5df64819096aef75dec2d98b0aaef75decbbe96c9161d5df6bbe8b0d0896510458487bf2dba2a0c92a96dd1506105c90f8ad9159a0f84bbfc8350fda0e444f9577da3fe04e4bbdc1ab15055de60be937a8ae316b42b85555828a5552bbbc8650e1151962ec858ea49f166c92751978d92195c37a919728c51c8636b946483db07b4184471f8e3e187c39055838e06560abbac0f1091e020abb9c64d091a018abb8c13902415da644d9220ae4b0d04413569b9d2e48b60748e5ea40b027490293fa8243048491655478d7e1e7a4e0c1b90cfe27029f3c11902c53d069f38f4102ae39ba9f3c15302a23aa21edc84307b54e3e111938f04594d9e1c7839118114d2e0d68c08a5134a245dc8b708fb31f6443a528996e24d24a8747d7906e1f5a679c5ed2d351fd63fa86bf074220ba677c54f07252dc66798b710b6606cc677411d8b5a483408e85fb02e24b3c4374571824215c289cc3a70455302e049972e980f0b341844bff892e2dba529c139227128862d98a2117fe06b45b14a21980e28845294be1872229562cb87bf27cd294e5298a55180216bc25e85f72516184428491f3181622dc6048be1243e2fec1c887ed10a65c946014a21980e16bc8f98a2094470b34165968e944316bc2fb86110a124a2c0d68b652a1e2dc45108a23097a22dc90f8b6f16be0e543f688532e4a173267ad1a5223d301e9438c07035a2db25f0cc0b154f5b745f044bd99ea12f444c9353154d33c620e95a4954f06b46788aa71812227c6054cf599e22a9c5b7889f16e133c625e8bb9097a226467a4cdb804e00b406c941c954f4a2425e4aa5a3864d2a550c43f20412a6e15f840a952f336c5b2851f16c524de258854a8d4b1fcc352882e90f71fcc3f787a726ce1e9225ec4bd2a8e21ec44c88ab115a24dc67887f1152e5a4c0d88c06952f22b445587db19e124deaa384bd126e348c25e493791562a8c55044bd952e24dc54d84bd113221ec9a844bd952e2a6c43d8937154a2a9cbb4881f09795da654b9547153622643f8887b28ce5da2b41c03b2d05551e54b8cef1a462a5caa38cee952f229454b4149805200c40a49554952f2a5cbb7cc05035a2daabb6c7f10b6a1aac4174b9f8e6a27ba54bc849126e2e7c4528a99152e4c5a9b9c7f12de64dcc448576b9f623bdc1528fd4aed306c4605571f8eea4bd2550caa12c655bae29d9332ad37114c934561d8a12449a67ad3532a1d21ee43d971f19e921ee43d928919e921ee43d960f113e33ce60581ad16e121ee67a887b2c8524de49b8cef115a33ca49bc8a32dd521ee1d3893719ea0e941cc887a98fb577430a487bac1e227c146889910f61084b0e8c7d181558761f588432d1a5a2c195960090f722a444f828d113217dc48781710afe16040cc976927525a6cb0e8a2310f62dc2b0ec28d2c395da65dc8cf2ac3b17dc44c889f27525a6c0d68a552c66302ab07cc81181158060bb961c99eb0e9c5cf8a9b19ea551e6768a99152e22a4b198cea99eb2e7c54d88ab115a2a84551963319e133460d98b6e973f229444f8cec953733bc4558cf4926f0e9c49b8b5d1156333a49bc937074a107c89588ab2946301249bc93715362e7c20f8c7a990306b45b74b9f913222a45cf976a953724dc66888a9074a32040c785f51536551a640c1a514a92a6e01381c1005a070c54d83050e62583c6405547906e58040d28c0699a30e946684b9f8bea2e7caa34cd1834a302249bc93719a20eacbb488a5113e16cc6765769913233d4455935319dd3346bb48cd1113222948ea8c05083e528abb5c41f18f15da6668889f1812107caecc1a518f53346605841f18fb069463e493799a222945ae4455854a018447d80bf11d2244a0ddc64f090e1d3c22a95d90d3100560dd823b123624dc4de801503795d9e368877b0e1902960ca80a52ecb5a5406e57639a1622ac4528d112626344abb0c8370bc55d7e33192e2aebb1d6c406848f0d415d6e4d486a0aeb3055401b8080aeaf19dc34e89c323360a9c88f546b8cfa1a74a3588faaeab269c38e5753875a0c8ab4fc79b118551b633e848d00761954b4f911f0de251b2031c03f00c55a8e07e96a292cb474c01f855d12c951be33e806128dd5d4625494f501295d3e027846523424712063c78d018d5d369a9854aac8f591c4e2574b91be0202802c67d20095d26024934cae8f19f4a4557458d3e4f7c040496592ca043aba1c47d01295d06387870d0bfa20ec89248cf8aba00fc07e87ab119d56feadf9516aac30f7cab052bb8b6a4aea9acc5b50fea0e849ac573f8cba115cb9ed355036d5cee0218094ae7322a424b5737a536163ab97c5b92e5d5cd637984d4ae670e44221557d898255f2b98c09d27615cbe1d5816aabeb17f4afa4e538e961d7472949878982261a51dd1f7082e210c51d572da4da21629ecc7f125854bbe9ec92eeae371b0cb8d572b8bc20662b94c5f90bc54eae2d087bf27555c9e2e7858e9a471f6c41b88af29a1309e093919e8db71b6c2644b93ae4e309c2d98d2303662e4ab93c1ad17255c960b885fb024e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2497f4427ac962c421b1c6bd032650b42a095eb14ce2bb45748ae525c2179c26089ad136626044f2930724ba15dc54886e706061a54829910106c6221c21390e08dcf299c27583ad0c7a00bc31b802904a62aa43a084012be63f248718a7f083a07e234acaed15d24b844d989e524ba2a444d789770bce0c0c26b875d20ae221c441903f08060ffc53f8ac90c4f555476485ba832750b42a095eb14ce440ca18869715d22b9497085e7098226bc4d9897713ca064c92e91091522504c18190590eba135a0c9d1030c7a18bc38b874503262aa488383030e1906a6a6981a914fd15ce35e8b1d29a65e52222c8130d7a1254af58a67088a18f432086450c6e18bc461857319de49dc54a8b1d142e2bccb388b29162a1464a27883507c226bc48189c910b258d43e187bd0dce2a8c73186950eba1d1431381d311fe072c7d58f7b0606504a731c3e11cc52a5632086450c5e204c31e863714ce1af424a88c30ae633bc93b87e92bd62a54a188b2129d22c4254ac6410c8a18bc409863d0c6e299c35e8495118615cc67792770fd257ac2258a9515ee2c5c34b90f9222e15747a9811b0b352a5653386bd092a204c461857319de1464a8586410c8a18bc31e863724ee57ac1f085eb0c1226bc48189c92c6a1efc54a8ae90d2e398e1fa90ce99df2bbc5918b1b164e2c4c28988ab25c21efcbbe89ae8ae71af4533844b0ae62bbc5918b1b164e144c45585eb289e26bc48189c90f7215c40d88a708ae71af4533863d0c82191431b862f24ee15cc58e8af316521464a2789af120653c458245738bf615cc32086450c5e18f431b92770d7a57ac53394e714da2984a6e85130a82440a2b9c6410c8a18bc31e863724ee156435e95eb08960e542fd81270ae6398c677909e9cc706c4a184cef99de112c87c86410c5e4a74195833d06823d4c83f90cf1f4600fc07e83df2dae4482677c44b21f2196432e911706823e8a1c9c13107252c2e0d68a729027125435e85b310262bcc5778a6111522c2ca6981a514fd2c2e2d98a6115e61694a768af715d206943df909714fe283490f89ab2c0e2b22409c49514ce11b42d985f70d7a1804017802916165e04a69969729da398c06d841f225a1604095890f113233bc50d8a7714e629c45348a5907c20bfca6e87bf07220ffc4094cef913206b45248a45001228ac34b8cee9cc745c4b4785811102243a585c5b3004200a404a86bd2bd6299c320802f0c5e036458594ed0fd2398c0d28a8d151e287c5458a8500f61a5c3df8ed69cc7190431787e92bd6286c53b8a7314a229c453480b929ba1efc7904b0b804200a404a95eb11662c2c50d8a7314a229c405c88a929ba3c8a585c1a5151a287c545807b11521a5c76c4495892a16cc7318b0b1436069c5284e63917200bc014890f0afe1604742977a930706b45264857835a292224ac49515da06cc51941a9835228ca2cdc1b114ed125624a898314ce53cc35e85430b3656644d6898125fe1c54a2d89b112e226bc48185e90982144c2368e631d9a20d41f08b7d10ae21643728f1514922a8c05d9799060e2afc3d08693208a493c03d8a729e2b1ee4766844b0f7e06cc4b680089d9b00840148a4d2b6a02ec5478ac3208a0254a2880049cc7534c804498394ce1af4a79898309292bf67fe903b04b643524c1c51313062c1ca6981ab1501260e41a83e10bd6513c4d7890310ae1ee42258b050f7e2bf44b6c1272b11125624a8b0089d31004ab044958d7a2c74533844b0a1629042a1849509d201ec2468a6d12da02ec0728ab7060a412a4b6c44b005e00a4a9e8f1489d3299c35e8b1d0a86142c24a8a4108960084017802909d202540028ab701b602ec73144e98a161304236896d2b6a13a4544496d8b42112c4c289710926114cbc744e98272142c4c144959482142c26085a108da3b34bcb849512da260497f84e92b6a1c5405a80bb15122adc182841f000a08341755797948201e403d8c8914d93b36520844b21e6114c5888ecd00f651045364ecd889643cc2298b11004200a47669441012953ce35e979729e622aca6996e6af2f1af4bcb86bd2f3a22ac520579daf3222acbcdc1a715115e6658e81a915195e5e58e979583562a32a79cb1d29a653cabc9c02f00524c6e09c931aa5cb16a4972526590ae240c932565d889611342d7853f2cb95e4620e9251028a5b3abc5c8b51ce15e2616f80daa9b7164c8ac545194ee01ec57b4b0981261b0ca6d46bda8a22c2456c86bd034e286a35ec5b328a22c2435e8ad914ce29b4bc484c124922c84bc58cc316355e3ea208b10af1b17c42a784530b2a54e44ba899109a2212c2af578b8be2112ca788a07288254e42a78b10af131af45805785834e2902a28c6bd15b25c1c48b8a6c96132c2435ec6bd201306ac0d98a1e8d7b2b64533978523fe1af4586d4d314ed1af62f591ff0fe20eb4225863d005e15bc53486bd135a26bc4c0890328a229c445a8e85161a295c1298a6114ca4bfca2d8453055a4022a28d4f114c91af6a2892e114c2142428c86bd14e15e1e0d98008af0b229456c94d314ee47fe09c91feaf030514017802908325dee06d9170961f1f6c1d38828961b0e9c4b74b0b835a069450f4b09922e2a22541c7f115052b6648b81b1159b06b45204a83916a3a12533cb0b14ce245c5864a6796165e04bbd8a670896) (ReplayFast.packedGroup 6 0x3416b068420958700e48e7949d01012afe33f8bd095771ff42104ab7836e2a0485b498d9702228c4568b850bea2dfa469c6cd054e52444698236879f0f3ca6c453397c212244b1898d0a652abe55782f305fe342a557cb7f05ea2f52555cf091fea3eec2ad8f8495532aa482e875920c12aa63a3874d20b5034e68280b701a5295e9a79312944f289c55b44e58f7e1392513c1492c4e2aac55b8abb0292112c010802915860e5c2fa91f311664d2455f951d0b4e1f5c52b8aa9155e1a5c2298a27012a01ec7634ac3956e2aec0a48ac31e2a2afc2fb94ed2a3a2abcbb48aa89e2b245c55b4ecf891a3b3a55bcab70366289a22bc48d08ad3b5e3c691b29d9b027427b806f2f112746325867713a24acc34e4e638f0e4f723e5c03f0f9516fe45885be923f0ab448f4da385425b92677c0f32d5d330632e96b4959b0bdc5664acb8bde2b2a546c041151928ae2f88a2a919f19644674c9780825cfa5f0c6552ddd2f0e3b396ac961b17a4a6d44598cba116253fc25b14fd2bee45b963c95d313148b540638cb2018a562c44f158902b6056915495cf02b46604ae3a332052256ec84329fd2b461fb95fe91f3165c47c4acd81765562042c50f010926ee13489ba9597165c8e042fd8a520bf240ac0bb10292b16b378148954717d496944598082116254cc1f900e6470a3f9c7f30d0e519a0fbc1f707112a569f991ce952305540404a8f8bf64712546c65d24f52a1602794b9280a4d32540c657224129fe1498099292d29f62f18587033529e62868bc694d3508459e8c610a523122533d2b1167a148c6204a658cae518a52cc1511e75294e2c385e294571444abe4a178b6e023c0b249f585b251c2419ccaf19761efc65c4813860658da401c73f2e151f0e20f8c968bcb20dc45888928ae7074c1d2822286c71f0c590414da206441c3a29108829315cc2f2836302920534b6e8b20829b4dec0a645e5a9aa0532276c57f141505360a68363034e28ba1b1c1490bca05344018a5d0b4a13b456e836302e217dcb4b8833072a20dc90e8ae329da2b1444f8adb0fda4e7c2f787bf2722041c9cc4803a6f613b41b194d5164205242f28a6d10025b9c1ca880315a21fb4098881316221efc9c889f513ee24ec48183eb082e4d741858b0106d223542028a991dea2ada409c5fb10865de2401c40f06c517ce98783430be515d63f68131133913b61b1814d09da15d42f2d79306c517362e68ae889db05f4401860502922004225844d082e210cbbc85e529a647dc0ce85810b1a02d49618ed311861c543c1877d096605242ce84ed15ce59522b8c5711da513b65338ae709d613b42368ae4900722ac0a44577a58615c62c691f686c705242bb8a891156053453e880314ce15dc544881306c600c40108029005e285c53c81490b3a17ac30489b113561fb422583912c0e4e443dc8570942f204c0a68a7d0292488ca6a88010c8218bc93187e8902705242bb814d14fa299c0188021005200bc5448a5129aa2a3c40981cd14f1204e2f5889d0b3a0d8c30489b11356112c6d19135150a1ee44b645718ae22a12401d4d5151d15de0a6937b14f905262bb814d0292285c53e4149902605340a494cd142e069452e4149900615dc40985b10fe222dc9a98148942f4dec401c5770ae65e1454445778ae605342bb8add142e200c5364a178ae62b342bbc917102515d60d88a5c89cf14342f485750aee182498484e692e31fc445a968490af16d425c48458fe222d49614813829a2b849bd881314e629240d78b1c9027292440981a71519204e0a68ae1100700bc0148bc314a6036a3e1c7bf16211ef624b8b008d7b29a43df8a768d2b2c4c3df8b268b9b1efc57b43638a1a2a020d4cff51fae098c7b1414d83520d8c2b986bd0b9a06b40a68a892f2629b20a6c14d0bee4a2c44c85cd035a06a41b185730d7a16cc528869514ca29c4a76978107c217c43768a6917c229622e6c14d03520d8c2b986bd148a22a452085af0bee1ef450f8611145628dc28487ed0722534ca768a4d10a6173235ec1a70d791ef6bc08a1e8d7b2914b9c8a3686c70d8c35e978120111b9e5668a6c8d7b0d8c0a692871482069cbc08a8886c706a40a686bd0ae60d8c9438a412f265e6a1b1d65d15a229b467b87ed16021b9c1b18b210be2124c9728b108927124ca9646e786c65b9a2b9c5730c4d1a565868a508c4f06c40d98a1a8ae700bc014931b201112561f085ef0b2e20d444f87bf24c9124e1c19390888b16dca6541a98d7a06a458e8427836629220d4c6bd035216cc53941a98d7a215a0a6c14d089651044098445035229b41b1c1a529a62a220d4c1b10356534c52841938c7a190432286370c5e49dc0c98b22829b111440984950ae60534454819391562c6a0a6c813092a50b42a084450ae6542c35e95eb14ce1804225819315de2c6c5898b0308da153c97085e72542114c8ac89ad136243cc401880d12e226748498493029a0e94538419390261254a168541088a15cca8586bd2bd6299c41b81930e2a1c5c1b181a915d90d8e225869721e6109c313941b08a626c455789ab2c360d8c5674627804200c4017802915f62aac970961b13622b2c4d583638fda0e4442241938d7a064ca1685412a1657ac533844b06c61a5c8799101110e504c44190e108060ffc21386951502189c5654695a836)) (q (ReplayFast.packedGroup 6 0xc946f983e90efe13bc6d9805901ca01f42d1899f1be60bbc08682550502379c0e38d910a9a5a4414c86830d02078c1808131133a277c29b8df505161d846fd882307ee230a29bcdf30d0a1c541408de70dca5814911876d100220840e288a31bf21f146f244ef9b2e0bdc1928df307d21dfc23e830d09ee15221f4cd9705ee0c941f48df285ef365c01c8871120e237c1c48db3061a0bdc6f984ef0a6b1dfc9ee44ef9be6365c1f4c03910e223fc8cd84ee85ef00e4438890711be0e246d98909135223fc8cd8651290637dc7668dd900ba19f488f807f05ee1a72186cd970072071c1868de310e2241c48488df135214dc1f48df30ca20c941c48db3044e3b34a418df687d3378c1f4853489df13bc6fb499fa49e376229ac03910e2241c46f82811bce082c6ec805d01de01fa1f4c2811bce14d423e8de301de378c29b803910e2241c46f82811bce01f44cf8df70d0a1dfc1f483a72c090fa608681c7051605441f4499f807221c447f919b09df0a046f384ef130b0a6ca484537807221c448489a9120e263c46f86051b2215342a88df1025e37cc29b847d091228146f645378502379c079803910e2241c46f807f0a6b0174277c20b1bb104be07980390ca21da424783890d3a1a8429a807f010614dc33b867b0cf21694260812f0af22614277430d9b2e00e408682811bce0874181820310e237cc6ec890900ba19f44d4830d1be25a84413430d861a00e443889091352241c46f8651021a0a146fa83250bb617642eb85cf0d3a01fc3a280e31bee36cc27b888714fa0372186c03910e224244d48651021a37ec1868759104d0c366fd85510d3a062c1864871821a09548e7486b8d0a488a413c2851be91f26486865b92025b4a1e2ccf511e10c962a89046821b0c941e2865b021a0a046f388271b2e00e410e8df30f9223c448489a910d60a046f3810d0406376410e8df3104e365c1e2865b007223c447f919b223e0a34184486b8e8637aa413c10d0502086c6f347c98cfa1be61018dd8864b1be46f48dfb078a196c3dc810d0502379c2ec85cf064a37943e4884910e2486c10e88f11be6241440491b90f891f261408de7021a0f142ec8585111e22441658dfb0f72160c2bd83090ef61e1c3c0821b1bea37c46f988271b2e12ec4258809091e357a37ccdfb097a45642ec810d0b0a223c44882cb0ef60c221e2cdf90502379c2ed85cf259d0d9e2e7857b0f224e02086c2811bce378c4cf810d067a37e2086cde306ce09946fa8551297237b490d865b133e0a046f388f1120a23cc192833b1bca36fc07e855d02190d9e1408de7097a37ec1e28367104637ca1b3cde3133e0a0432d81cb11fe241c8cd88df24ba36fc01e83c51bce37cc1058dd90442365c6c8832507320e946f2815106cd0f1632d8de3039624244d488d1120a46e425e8dfb133e32045b8886b1bea15443ae86f50df2187c311869d0f9211f422983c4a4bb267c140833b1bcd32064cf925d0cb60a046f381cb120a23cc19d8dbf007a32041928de49903379c19d8dbf01fa5b0c08687bf1901497614083a71bcd267e21a8de886cf017425e854d0aa23024601807d17f6165c179836706ca267c0f3524f8502082c6f352238aaa154c32f9364a437154402094b91bd924ce07196aa85030a0449951c381c601fa8e0c5d92c4537ae34e879b091e37c2186c47d091a37e49918dec8503061c1868dd9238236fc0a982051b2e37ac01e8281040e37ccb69890711be5dd46f88ccb087e37ea6f5c2c3085237aa8e0c43b1bc5411e23e848d078b4c946f6438980b2039403f430d861a0e241ad8de50aaa0d5c2ab8323078a24ce2188de887130e2447f91cb23360c340ee838d038e10c46f489332386411c6cb948b0cfe37dc90d8de30502470290dc2ef0445411e8e1821f1bc6411c0f281e30c42003403083111b6637940e29198a08f16142c38299053636cc6fb806523324fec27b90471be203d451451c3851a07940f1867f00c237dc1708db2926707746f9867d2522522c0308d971b66466411282812d710fa60c38dbe871315441c4855107d10c362a8830d07d3197432b8ded297237d2186c30d121a24042a8838991e2072c020803d1bda36fca5c9159030e37a2186cdeb06ba154418691cb11fe0e2494881e91be618644788041007237b4a2a8d9687131544000805d11e25b4c6cb865d1be651546f6430f80c20abc0f1430d9bd60d742ed85d90bae173c18681e529160a341578d971b6629f4af2430d861a37a46f5835d0c420c3c6f283111266003420081e2861f19f46f98deb225237dc1ae8585071a161c0ee83890aaa155c0e2832307d20c3c0f1828d052e378c8e0c78106110c3e030805d1b6646646cb430d9bd60d742c2838d0b0e07741c485db0bb215542ab83dd07ae0c8c6f283af061a0c3c0069716a333010c2a98557013a546a8b5d1591bae09846e6515984d209746fa4dbd9b8605546cf4d959b2a05546de453381ce133429951558cfe51fc89ad6490e394406b5188d8a1f351fc48988e901812a5633b8039091e2a52879c79b0a95438e29685311a8d427e2a8958ca12700a401780d6a0ff544c6514fc98b2a486a7d1c5230a3e2f5a791cd5f114a355a790cf210a5214945d74f21975214c46a24f158b12223427f4d8788a6361a27cc58309f2178a763c89f1ad9) (q (ReplayFast.packedGroup 6 0x2a222cd73d08b14c2600f80270b7216d404a4fdb8baa0f620d4c1a9261209747ed5309a6123e129b2c0392637017433e93e0a6173a5c12e8e869e673cdc12b8f328e3b3fec1508ef28c33186430d871ca61306a412c8f749fb73fd412b90309ef356447bc960b20753de69d982591ef53d9e226844f09fe05227add3c11fb63d6c12c82671ecd3d6e7bc82611eb53f6e9e093c304d23f6a983c0a125ff46d4ad188769f9317b47e452e580821974a494f6f9ede3df47f2825720413dbe7b78fd304c63d727b7c25d04b23dba96ec5f910721f4443a47298e66052439448198c022062969c2991f5d4ace2a897289d13033c8b24e6d8a425b1a0a9ce6d02a2054c7444e6d9cda055c79840ab8496102c0558198a563167430443198c520c62950c73b0ff659da8f8c7f12e4513b627691f0a52320fc3d68896a4ff4a342a2527b869a54dc0c680252a8949960659152a4bb1e3cbbb51018bba222c28345c98a521bb42e44fef8272059266bd507035a44022a6c54d26ce335a7f6cfed1fde20247f4524f8b0a4dc2911c4fb0341486e2da87f1116a49fa8efc17125364b7446551b9a65e497ca68515982725c0a880d507036206945aa5047814e036a72cc7810f0e12ea6fdc8970f0a22426fcc4f70a8937de03e8235292137d66aa84531af937ce0d58c9a8f9b1f343db4d119a22342c4548d0c9be30e9c4174ded809e2a3a6f5cd131a1637a64518d0e9bcf22b4559437586ea163a139c06d04e537961e3894a9a2322b44558d109bc716d425a4d13914a22b46894dd982924fe43a045cb84b603941498a7f27360c022e4c5c90b965cb426b459f8b3e4eec2c9859918c5189645086249b9b0a2c9e084bc9b7f3abc74583bd1d4936ce41f884113e250026cbc67d2231364675d8ebd10963ada640d0b1190241ba67ac1c103860b924dfc83f108226fca004c81877a3ff2312c5250c4a4f3a5e9c56b0e112a66226814921261cbc2834a918c961b2434d8a7da93e1c6a0e8c1d115312816337918a933f0c547e2498f854a0ab47e048718cd6500a413c6ed29f653c23e2c2d508151db60a8810e8df30b442054683874e511a340c35510ca53da0f2c29b03c9168e15083008a93152472845539b9239642ae8e428a9b0e549b38bfa8a9339644068e22850f0a6c1434297852e523a29bc5550aa64dba277c379065910be3bc9458867319dc326880d23bd0cb634582dd03f10a1e1ad81e58cfe0792140c35b03c904be14a9486821b04346e68281043204346e68281025e378c0df91991b6603a40868dcd085e0d1c6fc82871bda15441a28dbf0aba0022143cdf3021a3734140842f025e378c0df85510b0a161c2bd8943095237c48cc83471b660ce419681ff1bf220b40768de71bca0e1c6ec880d06b62e52140c42f021a373414083391bcd0a061438df31b2e04346e6842f071a0d146df81550af6161c0b485510b0a0d1c6fc882d101a31742ae8ded0502250a143c10d1b9a365c0978de3071a10bc2c285870af60a1c1a28201065a36fc0b48dd9070e379401b81552d4601741ad88d917f60be403e442f9bd204346e681e3025e378c19f842f1bcd0cee3a195b282d7161c2bd816a850315442c1857b11ea12e2097c12f1b2e04346e68281069636fc01b81fb041e084c6ec8de71be6017433e833b1bda123454888d9233607a41ad83351bc90cee02e810d1b9a0d2c6df80370aa2250c23e8335152244046f24281825e04346e685511bf20a040fd820f042637646f38df30c9a203447a8df30cfa365c02e810d1b9a37b4246869f1386466c0f4835b06663792140c10d1b9a0a041078de6850304bc6cb8dbf006e04346e6855102aa07ec1098dd91be6017433e864d101a2f4c6f6894308fa5d12097c10d04223732086c2811bce04bc10d810d1b7e0a046f3833b1bd210d46f143f78f1e1c22186c67d2d2104360868df9020e0a046f3833d03c50bde02494b6821b043412a803d061a37cc3289121025e0a046f382f71bda0fdc6ec821b061a37cc33e812f009224244d488ff233615446f196911b6613bc233847d09520c943b48df089df18c48cc43f78aa6155c0978049038201a401980af02190c96328867d0d390bde0868255007a0c346f986512242241c4b388ff233604bc1408de70aba018c23e821b0412378c6ec867d2d2236cc9ea810d04aa00f41868df30ca2448448288f305ed0c3609782810442379a17bc14b021d078e2ed930a825f078c0978de3050208746f341e39b2e37cc1928df31b2e00e44388909135219440978de3021a0bdc6f881e31bee19dc34e8745104d0bde6cb803910e224244d4812f1bc604341408de7050a37d4b5086f883c737cc0f18d9705ee038c6d942f7825e378c3c3830d27b9078e1408de71b2e00e40978de310e2241c46f832500fe017437c412f9b2e00e41408de710e223fc484919b1352078c6f8812f1bee26146ec820b1be619442479482825f365c0f18df101e600e443889091352241c4c788df1b22153417b8df3091e04bc1f4c1b101050bde6cb81e31be203cc01c8871120e237c2a8868505ee488c0e0801f1bb2017403f847d09125bc46f642f79b2e078c6f8803910e2241c4b385510b0615ec6fa8be11bda198c027954908cd078e6cb803910e22404497890711be24148dc88ff23360c3428482f708fa) (ReplayFast.packedGroup 6 0x275c48e93251932564465747d7990632a406e8cb316a9111669c8bd6873f11141cf8cd7072e1f5a659c0bb1e2132960d2941299233294aa28cb2991b32346485513aef200242298b4c8faf11141cf8cd70fae069466b87d72827069c9a4cb41092e2cda3ebd3490bea4a2c3eb90cf035a4e565a68b590d2e2d5a9a4c5f528464a2caed977a933f0a3c1498295133d492636b91a7086e094a1cfc445269211149248445106e17f443b88750f72199c1cf92f5112658341fe922f196e32e463b8c8b05f6596c8be8597195d0e7e1cf922faa7644c21cfc8370bfa21dc37f88750cce1ee45448a87196e328c65c94db242222441cf8a87151220dc43a95fb08410e7e1cf922f272a32bc4b98c98a44334f4b2a8d0c888b4884a0993532f1e328c65b8e3916aa0bfc294903b218e152c2a38471088a0c0c21084072161504e91093532a26125c898979321aa069ca095795ada23f12bc9c5b928095e3e38787ff21a95e262a590c6a8071fc4b5b9402af032eec2a38d610a3a431abbecbbb0a96351429790c6aef742f4aafcbeb17de114c5f452278f7e557a910ccd728465ddc2fb928d12225de491381ad17ee2fd45f98bef24422fa2913cb59244e2d6c004922116995de65a781ad17d55dde0d281a723ce245c5a057759a86151486357458516535c8eed1a723b9504e5ec8bbb0dda2f523ffc7ff1b16504c6b65741834a32da675c64b20091ffe3ff8ceb0dda33728a4c255229221e4ad18f5aae7f010c97847ff8dde1bcc6b441f78ffe07da625d73f18d21bcc625573f8dde1bc4627526ba4d61392b9ec2a31fa930c640a8c3099f733ec2008d18ae471fb40989722ae5b2d1c17a8b56ae5335a417a8cfeaa6f0754a9b5723880a0da24cfd0d9133e3c42b4bc7ed0722205a05cc0b7017258c2a4ec039010252743f75487ad2e521ab8bc6cd00ba19fc153970b8f8e079a67dc3ff080a33eab7dc2f105f22dfab78c4531ad94ee63df917c8ae70c1c2b941df9152227c6c5413583be04d21b5d3b90d8904d609a836aaddf30742298c1eacc30e44b3056e793822452b72c89f0f7e165c3f683912d2e45f42498b7505ea2e8ab6bc7ed092545f61c8917d2c0d5b3e32e88f0ad8f1fb41c8849293a31d144e856b5809e53d2249c5ef09252f3633f8bccad5f5354b1954099ece5022341c7dd0d0514ce01d853288af193c22b552d8bde54b29c4c44d271113b645984ec8fdf00e441847cd8fde1f325f0c03b17c144fe027913e95d314ec57456ad8e561c9439781490c8d214e44d8852ace702bcba0560187d6580254ec7871539591eb1f8b8eaac35584b39447b829211ea518c8ad1461124e44f849294ab17bc52a48bb807a591a358c8bb0d6106160bb81848aeb16942ba552d913e54b222ac09908a951be328946e814b177c05253ab8a164eaa8f3cb432dba2caa090d1e7067a04825f2c391072a2f92b51c9d509755a8627082b322a95a5e1ff840516e959e64518c66990b107c6d94a3b9a06321405d8caa8dc705f451d42458e4e091437144c5898a5b32954c4c125514e263178641271116fe2df96718f262b8ab37d18b112d597690895dca42f1134227939e9b6736cc90b5655845e33b2954c50b2551361640e91508703106cb0d838113e12eb66c28bad16e1592e4f796f8a2835ac48a0563d91765beab1bc58d2355588e45688a517b9582e2a8856b19d135f6a248dcc9ae335f445688a51ae135f66b488a31ad9359e6b38d7d11463602affc501029151463769450abe707040e182e2ab6b339c38555b38b020662ac8c453217956363dc8b0ca7131ca422793890291261e236850b130d5626284879caafb176c0d04c8fad661512646cc8d08a6323aab0c1c1037e088a91bc72f246d556665c88a5197d55564568d8caa9b0bec17f8b6eaa93283c492826aaa8b114c64e553daa0e5532a9bc6290d6a5a9aa8dcd2507fe34f2a85cb9507fe2e92667d50b05e60be4667550b97060bc45b7550785ea0bfc5c154ff974a10045c154c9828a10743fe94c906520e2a6fdc7fd108610446fd54fb8b1a50c2a64c7fd083a5322744c41f29f205e40a48e88a9f3107c40180d50b1a067a8c7c57f0b02463aa79c7fd083a50c2a74c89329bb2104b545235a46a3b4aa18c8952862225aa6dca0b0dfe48428a2cef7228a3f52a6cc4172295532e44a88930b1a5b3aa4fd2c3246b105c2c69234837719dc0dd4a99889e2a6200fc027003e02548a8545b8c6a516a4f8c73f029227c2a47d18b2621521e5c3840116e551c69a780dc93fb0bd44fe545b8c761d02700c4051c0132f6a2d88ad114a32f2a2dccbb114632daa28c5250edd513e39f9676a88f05ec0688032a86320dc46146e3898a1b8aa16c5250a3e354aa09c6f116e136165d686f11b0918e631c863f0e8150163f89403a8a652fa9fcd5710a8d4fce2ee85df07a94f8684482651ef94f163a79032937f26fca7c53c3849a4c424a3c59d115a17ac41a83e10886254c4aa8959120626ac4da8859102e1d6c30443e3ac6a251c1f153c1878e21d29ddc6650cde20b29d9d3a71ef14e7e2838148a7371fc444b4d67914a59e2623cc472f0e359a623c5b3188e4e660d68008a7031cc420f8892a6e3105c42181710bee44b42b8968f0b0e13ea9b7ca2b24da4f129b3c0ad079d13e61269184815301c42c185e309f2)))) (q (q (ReplayFast.packedGroup 6 0x210c44992c109e215fc30745b18d6616c2371cc3d17d116c62fb928d0c2616c465246b38bee38e4371444588fa150a0eac0c90aee032422281d48d330c347e244958e4a1cacb254445a6f2125481d87bb19ae2a64421869929623c449d280dd0d661cbc99e94f512e242f422282f319f91eee5aa82f3190512569bc84948d331a6405e80b7088a2f1439789708d331d0c67f8b7f092e02e44b88d0c892b37ec66b8177123a2a6442194b12c660c1c66191312a76328c63b8c8b195e32ec1c886f314a90e7e27b932c83ab03240ea8ef519ae05dc48e839f1e224e94839854b29ea431c85e94b71bea35a21cfccd70fae0e7c5aa84450fe20eacb498a41108652c49888739173d0e7e07580e3218e3af4049854a83ab38e495f978e832f107c39894ca8193065c3a1839f02e2032448791270bee4d4c94385810b4e14f40c6912d22e24c9404e804b258a02cc75e825503aa0a3417082c905b6436481d8fc5130a03bc196d19b11ad075612a818d00964b1475e90bd1c724fec02b806f1f8a075481d902b01de0cfc7c797452d561e2c47e41d59d7a42f43a187990f0e273486790d91ffa5af43279756836b0e64815417b84aa02ca064c1970e860e7c06481451ce21074bc88cf124a21ff4858872f13ea20fcb2295912d5a05ec8638e630ef240ec57e82f316ba0754145417b82f6100469885111a6905ee67f85112c6103261cf8171032e05ec7428a830e62411420f93810f8615fc2c490b129960524064951b060a33dc67a908f190a40643cf87a50e0619a42a195a309720824172417b873e05c40cb818f02f640ec81596fb085642c419681b5074a13d4179899f17422dac7fe95f5234e45fc4fa94dd17b250dca60888f213e1a4ca0987eb092a00220dad03b0d8206d427a899f1ffa45fc4fa879e836b11f40a580931d7a03bc0da432d9e224c348b884f502860a8414c90d9065a3f120bdcb7302f61a642a190c72caa03c4b658ebc8d332dcc05a82ef0e8611f434c84f519f61eec0d68ba117220e3c847844312a2249c5588715060e26f2558c2ef056e08bc0e847bb986a0c1c205958518091a6623e817b16e605c471c9255027224742db83fd0d321eec183915b137b102c101970c8f7722346d293fa8d330bbc3a18cff156a2ac45bf8cf91a0e340428890c71cc61e4c3cc90d921aa433c32586c90cee1c6c4ec8277137a1a643dd859722f905ee5b9872f019603440bd8e5909ea33ec85893e7035a2e8418396c1081656129f3ce391892299c86395450f26319486a86f3060e301272cc17124aa247499290bd19fa2734b8681c103f20814101863727cd33f667f8cfd08a6341a0bdd5131566289c27a813902f52dce788930d22e25a3c27a85810b1616345b98e590a86576c863965597762f142858bae9cb31cbc880888e96e73c4491b95db17222cf41c7908f0406086c7e28e5916e5576e0d680bb18a5544e39780d113ae17748d3888f2e1a53ee3fd81f882f705ec06889d7023217449f1431d8baa174c20f831c96e70acc86c48fdad7a433a18ed2d91121065e1cf819702e217dc0c6804b121e16040cc809d224e02cc12a85af1bf243648968e392eea31b406880d509b64d4c9628ebd0b4e4c9485e85b117722d4c42096a91ffa1b3418e903b04fa0a1447e8f8f21aa5c5c5328fc511fe07e44d386750e310c76a9e80ef133e002418e96e516e523f612a827d050a3e3c86a8a650e8a23fc867919b235a081cbca4197832e1f5a0dac8fd0369065e0cb839ea96f5df42908f20a4df14845dd419782e21f0c0cb8d691a762f546858aaf080240ec8588309083a09545c98689211e074423e85232f111a261c8838f1b125c1c63041d1843a086c1078203219e3af47c78fc50ca2518c9f88324832f05c43e181d1296e065c8638a6916a6544c86385290a422e447908aaf071e11c481d908f04365c6a0cbd4b70fe2152c71c96b724de07440b887c309ea065cb4793dd2de5065e0cb8688a96f0744a7d94b6ab232e842008b7ea96f431c53481710f8652dca89c1ad177552de8638a690a5214845eb8f21155e0e54238903b211e0c2410e821b0162433c25d84b70eb616a4a5b90d4a9f707440b887c316a613d4a89968f225a4f74a7d55138d124f74a895545906e17f46365513a1b213d4557903b282633dc847821d0406433cb86874522fe4352a09cbd710a706b463146898a9611c40b88f11033244041be8fc505320a9481d89cd1ff913d65bf81ad182507460b887c31c72495409c930d2dfa10740bd951309ea16e43f881d124de163c344854b2826431c2948b7e89eb05c43e196fd027205eca899255083a247427a8853218d544e57f8b012e525df408c903b0b6e5a1a429c529148228fc5c8800917ae0464b72920117b113d609c817b24aa1074b7e8171123a4c343e18e390a12152c9ee84f509e616dc93788890fd61fec2fe81f92826214c67f54139f8a4364986970d0536070cb54903b0c7a0464b4348539a1a33e46878d070722214a3ebc547218e1f5c6b48bd50a2235d23ebc547218e2684bc0439f8fae0e7a61ecc3d18851f5e3eb85f7250e45cc652d423264a42f49a98ca52a2648be0d6955e8faf1f5c6618cd699674c5c66b47d7a45e32e466b87d71ce2322c1c883a5211d1f5e66b8ca31926320c20090b10fae1cbc68285dd0bc2) (q (ReplayFast.packedGroup 6 0x436429ac909135216c20eac36f219e152c3c390d90cee010cad58ffd040a0c1c7e280b3223207521b7c799126d03ee02d80c901f6435481d860506de431c3b180432c5e3ff457e86cb0c4211f410c90cf0c9614d465246218c0a0dbc863966310210dbe81d804321aa58bc7fe8afd06de11f42588621219e3c443ae809901d233ea1b7c0432c5e3ff481d90d50a96150c55a8f11043229fc867891b232207fc34c40fba1aa40ec7c7805b01920dbc07d90d51f1e40ec132836f08fa431c0a790bd288a1e9c3028093036229a20a7c4cd151903ee23e82650cae38dc71d8509095212c485e90cf008206dc64b875d120a24242c992e111e623444d489ad13621a7435089ab0c3e19e433d86f5133a46fc9c8814f01f604221b7d0d520763e3c132836f218e1c9c3d38811937a1fae29390e28e4f195ca2290bd036e13344848a8d11a214b42899495137a2edc39790d886df435481d8f8f04ca010c302854b0a86136c3f5836f0f3e3c4439987272b2e4abc7fe94f528820a4c85e8cc9198a114c66347278c0a152c2a190d5008640ec7c784db0fd61e7c39384f10e660dbc71c828b29ae204485e846329ea17ec04a83cf00ce067e0cf8cd690233c4486790d520763e3c13281b711fe466c1868fc5041240aa3f5c74304ca51143bf90bd21b206dc36488ff134e2f3404dc20d1f89016e02d809b1d7a435410990cf04fa0134ad580b31ffa02743658f110fd607ec7e282a528da42f4338804d151e02cc0ba89dd03191fae0fd8d971f89026e02d80c9009a026c12a959715f90a7621590b0837b17f4b459306813740ec75e90d50c0a06f4867875d0136431c3d380f3053a12dc47a85a91216172e53c8bbc81374354867864b20761d7475e809b08fa188478880e528be172c7e28ffd014209d49c190d929060c4e18985a28c434354867864b20761d74026809d016609d47fe86cb0a6a3f1476690d90f3e520c33b82950a8e270c26d97548a6b0a3c33e869d1352248204dd03b21aa3af41b7809b1e210dbea0c854a853b01543eb90bd099a2ea20dec2172055026e026854b0e86172cb178ffc80bf2614b248bcc80b73af486a80c91f1e00e432b805b2076099453288ff120e242448091cb11be26a4497829d08fa0e24788805f219e1d74a41869d064a43643108fc5062a3b341168357218e0dbc1b980f320de42c403f8301080200340de405f84ca299448388df08fa026c02f90c6813700e41328a65120e237c23e83891e22027447f91ad0c0a38dc71d8509227e42f45468c970bd2132c2c992e1135a26c44d5853521b21d2c8cb87eb1ffa04bc14a809b13fe25723f5c69300720994532890711be11f41c48f1111fe466c71c8985232e3f14343806f05a2035c4f586bb0d861b040a2836b2a7a1fac408429d9d7a43547c780c900b640ec1328a65121226a448388df0cae00e430288bb11c2433c3ae829d2d7a0e24a4183251e2243647668fc4853b43547c7903b04ca2994480892f11fe46b4027829d1ffa0a2c53f92db1e210a7602784630bf6028481d90d5219e1d7471c854b0a861e7ca0b84f10e660f4c78883cf01ca42c414e830092d3055c04148e181923e3c81d90d504ca299448388df117640ec1328a6511fe466c06486050a961dfc86c89851f8a082c81545a381ca168a45dd03b218e1f5c02fc0f307d1016e86a8f8f00b6097c7fe80a104aa4f5c86c86571d7a181402f847d11c2431cad5804b009e3d4485e8969219e22ec2d84969ab56013c85e847d01424f5c86c87990a8e136c18486c9051a0afc15d8f111f8a4554a3f8cc11219238623e825f1ffa028412a93d721b2195c01c850912d23c4402c80e700fe2364470919b135251fc2d88fc5040e433a4b4c0a127ae448c15f86e12666481202fd0d50cae181402f90c72b56152c025804f1ea242f445d8ab083a32404b27405f81424f5c02f90bd009e56aa02fc7d721b243543a48509099a2f846a389690f3a2384ad5805f00963d4202dcf8f0cae3af401c860503a2431c532805b11fe241c484913f009e269c46f89a9219e56ac7fe8cfd08fa16c486c8e631e2201648e14cfd8d96431c302854b0a861d0c3c384db21b219dc38c45b18e8a520202fc207043a3f14847805d2eb1016e85e90c70c0a3af432b81b7121226a4558854b08fa325c97089ad0b2638dc71d85b1219e06ccb55805b00b2017c788899d1cc619e486c87450d3916c60db890711be00e467e96ab00ba16c267ec5b100ba06bc0404ab18e861e643c390cf21b21234a4041d19f1e33f485e804f0a12195c75e803914ca241c48488df11a226a45588cff0cc619b486790db091e1d6cbae81d1211d33fe0278ebd25c6471423e85a900fe015c02c805d1e223f1410382c512164fea558c5270a6256ac55886f699fb3e3c32b8ebd00724d5c5f04cfb99f60c04498892d04ee46b411b861b0c3e1a7267dc28f194b07fc7e24c858ef24f7261ece63040a3c447e28b9fae2a23fc0db4b7384e2578c95f94292b3654cc26c4b5d84ee2374a41807f0712436402e8f1126b63f1255ac219282d2ac63658ffc937b26f42929566937b2ef42958ba891af19a497147d7891e1224867975f21791eee38686d71ef116c61038fc486bb11f410f82050952433c7e290c70eb60c92187c35d061d075604e8f10819303242d881d48d67) (ReplayFast.packedGroup 6 0x3ec41328fbe91770284168968912911f5e7d88f591f7e3f0477787c994ca45dc2d147bba06a40dc81c86c910961bd2350c05b0d421cb62208fb08d4309543a1913f00b6082c34c86a10e4f3dc47c18f8b1efa3b9c072803b0b46016449888dd28f51a863508721a10610f481746a184aa06dc48388df00721d0c350805901c601f4367815720411b3e0db8901125e168c353c43d21151a86780843d1ded1a6602d8dcd0cf7028433cc2d12d1227aa26bc2cd0f0e0c22251c2c10dba07521b7c65d00820174244969d28f10c960209492846f123cbab41d584de4dfa0bac5b92bca1fc4a63412f934e1c6a07dc76301da0a644a08301236e5172064c2650cae525414d89cf13a6466c8ca947900022a0204dc2dd1bb1025e4c2867f05361f1a02dc0c900b603ec04b809b04223e3a04dce39012e0a1407d8043016604bc86780a3013a05d4ad58ffd013607543bd91b30bfa5d820ead0c71e2243643a784e10d9a0ab48aa82051f8904be3c6865f2ce5026e04b828501f6010c059809d1e2256ac7fe86051c721e4c1b784a32366433ca1d90bd040a01047e2867d0f9223ea04bc0fb012e0854815409781f6025c863903b0086026cacb80b31ef202740518a971e2203b45b2850d0a4a2d9c9568b6c813703ec04b90c71f1e40ec021825504f602bc7fe809b219e1da4097823708fa075485e844b297219a454784d7064a3f1226bc28f05210c960e0806922ba04a40c642918ca219f419289c3138a466c48081e7000244820ead03b03aa0a3c4cf82911f8a42c41b9902a846f2044ba490bd090e2a3428685270e5e2eaa097d0cf0ca240ec86390d90f4a204423e9483138627148d68901025e000c890409b84f63ff412a9445217a026c86c8775102211f4a2290bd151a149410681d5051e3f120ead3b5151a2404293948c81374ed447f919b235a5b4404d40979f1e40ec02186e50c0a142426b959701663ff47bc8097013a075478890d905261de497a854b0e1e50ec23e823689af181428486e504aa09ec7fe81d521b21de49ee854b1e2211f42548293013208de85e93b5192e2a3447f85e725c246b44d7823712ee1b3c26b41d583aa433c328867908fa12a4a4190bd138a24049da4679852a075486787510a865d2426d90bd228632c49da41d58f1624da07dce3901f60a140ea804d042619ac0fd90cf2ece436425190c70e9e43647e2804d2c5e02cc7fe970d013a1b3478884e122a9128e14287932ce602ca1f4d4a700fd07567c784a3219e19440ea90c71d7a03ec1428e392d765ae41f484b7009e19a45428a8f256e11cc369925f0e210fa624786051022235c790877b217a436433b869d138a272c4b088df2d06149c1f444a383aa431c75e80fb050a38e43c6865f1dae031cb3985fd19ce060c7a881510c0a20440598a69009e16dc25184b483ab3e3c07d82850c0a1e4c2a58547236617f40ea97670cce478a11ad43f2835075675e803908fa11c471c8b73236617f40ea90cf050a08d4333943b21b621d485e85dd2ae20274059804b1ea21886b6a93552ee508d68d985fd050a38e4b39870d0166339c025804f02e24fb450b8cd683ab0a1471c865f2e3e031c86c8ce70306081c7a88fc52e1a054402e9491046a020207dc60503aa03ea261c77925e90756335804d051206fc81d8ebd1c7258bcb5d80b31ffa05d404e96731e22039414981d5218e130c86787a5091e1b44388957723721cb45bb44c3a0760134b178ffd051202cc04e8f110526039410087750d820b9c3eb8b7683ab0a4c75e80e50e8619ac71c87790f16436486781d508fa0d7485e88f5151e558c8eb435d8076193c1c493df2905075675e80550a8642f4b5e84db0076193c5ae89d9228503ee75e903b1f1e00e471c80fb218e03cc0ea90cf0ed2123c328931b1f8a07041ae84b70896013ca5c8669150a17ec239847108ea4574673864725ba1c4405789d52c821ebc9e5435da19e40ec75e90c701e63e3c01c87690ca2123c98d8fc510222ea43d2822d0a1a2eac39993a716ee3ff44cf829106e642c20ead03b1f1e197c0ea835d04aa3de4b5c96bb01421b5c26c870d0e2246c4353932e86bb11f432f90c701e61b04357835d25ea516405884c3217a112c8e292dd227628d42928a42898717f471c8a8d2d56149402b8059148629148ae8f1124be13ea1aed0c701e61b0432f8e3921b23d9c3ab8a430b962db499985d10bbe536c67441d58cbe40ec86380f31f1e2044baf87d70eea42f486c81d504aa3de4acb80a10dae136402592130e21075632e94632d562d8c47f800b04f646b40978ffc81f73af481d8f8f0072181407d90cf0ca2075423e88f10ca200e4483890911be26a41c494831e22321486c41d59f1e194475e903b0072152c3bc90d911ae42f4b5e9483138627144e5919b1202237c0db838904aa3de47888721130a3f1207dcf8f2076197c3c580fb04aa1eea07dd13f217a1974302878b0a9611f428480390dca518c64b8a8d11fe241c2f392e1233646b446f89af071225dc78884d7190a130c86c812f130a3ff47e282d1274d016e064805b01f608447c790d5008656ac7fe825f0c0a075431081d5218e010cad58ffd04be11f40a790bd0cae0d744e28901039518868638a97060e20420eac0432b563ff412f86570d960dbc86781d508fa12a485e8c3d036e))) (q (ReplayFast.packedGroup 6 0x1aec2a04ab7ae4a20ba55ad28d0d8927be62488a5189d125624a86bf0f4d12564f781bf0e5e052424a49ef8e5e052439587251b9a070c55a89ef24352ad63bf8b69286d2ac62919374952f38bc71484cd1c4d22ee45d800895234a6c8b84a8d84ea50e253fd29b034129e6420923f133d0c9e19383412ca5273e3978731139d27fe4ff8ef3051e3bba4ffc29325a5273e0e992048d9f1b3c75980ed1cbd267e112868b2d4d2106b9f822c83771dfc89340979912335a01fc05b012e06f44e789ff23aa40d49d790370e8e4c44534883f1082210c40086c9037e2174819864b0cee1a6c54889c3051a269c38c84db007e08540fe8e971f625c5c1598fd529ba3bda01fd033100206fcbb6899f00aa150479b902f206200fc26681ba94d32c9c4528b1a93ff273c0de805b012e27fc819903514d221cc1a08aa094d340dc3a39189207229a44078341204129a66b78d8f0de6074c25e4a35938e077e0ef8d89114a363a4ffc1bd012e275402d4147828e0e1a4eac2171541273e04b81bd00b61e7c81a821904023a5c81b8fb10e8e0134b1797171fa9270633f970a83bf22ac0ef49b98bb2223a0f9c8431082462ca0081f303e210824cfc34b1051259e20d95a491a315f42bf869126d919e6053867891773f0c7dc855d1e591f5e36496a08f8f0274abd47bb9c6a389c2ae8dc28f4746b4b6847278e3a2f7c4558bd88e3b227c4528bd68deb03bc916467b82ee459a0c5c71d052a0a4c78740e184ca432204bc05b012e06f474b80e104aa062a21ec43d13b1062e02195971b9903860de805b012e3a5c33d87a3206240d481b87470d923dc437a8ef72d423ec4070820d2065038681a90370e8e195c33b8967205e03844e2818b0b6240e423e95c481c340d481b87470cae24044dc8a810f7600f40708f368deb010c3a38657133e40bca2287d7206611f44e885b11096271481c890101c22a0401e8f368cf7016c04b81bd1d2e010c81a90370e8e1b247b8867b1dee1bd43cf90330e4e01a47d882b322aa0a4426d87a988fa1512393c6572ea21c9c817847d0a6a06da37ad13f041a40bc45d8fb08cf7025c0de8e9700ca016c0219035206e1d1c7b886570d925d4481781b7121223444d487bb0dea212433d87c708fa12c42d890328cf706f404b8e9700b6010c0328dcd2ea240bc2238f71206a195c81b86c90f3e19ec25886611f624b1435f89c1257a1ea43f449bd81ea43024d6c92d0e3f269c38f47d780861f5a4cfc4cd029e2ef423e852d258a4d4c6b44967890e053a49bc29b28f124ce480892f124303a418048e18cee19fc7de48bba8fe46940db412f81d22502000c67f025e2a04000970a90374fc40db47d7a9ea4b123e3c0650e4f5d3404a4721a9f6223a097c6c9025e23fa33dc67b0f3d196e226939e887b4654478409780b6025c2208f71206a40dc81980390cae196c33b85b12dea11f4246843d20711aae2d8865b8cb62712350c47d08c90d76246835c8d33123c32887ef27e2520a33cc2d1263d10f6ae2902e837b110402d409780b6373405086990f4610f433c8097206240d46ff90370e921b240de87c702da17dc30387fe812f016c34c843d0cf212f402e88e10d42261448988df012e43047c480f3007201fc353c47d09125d7c85b467980ba095433c90311ee240d481b87490072299436486570cfe23fc4838909134e259c46f88d117c25254817975f08fa01fc28887188cf30174470867921a2430c7c580f300722994483896711be2f8403f90b908fa5d7a33cc985053624348cd8901125a0c040798f8514ca430221ec05b0d32373421e90311ee240d481b8fb10cf209543538ef70d5614cc8174679807240c40508a65120e259c46f8be1205e5d7c23e86791dee0164073807e887b016c21e84bd0e42082c39346ab809e565a353c949039e1be221ec05b11c2095435387d70d5643447c5820b08791aae12a820b0d551b3e07980e51e111aae02d88e10d321e8c45d86cf087a5d7c8608f0d229e03cca4d443d80721b3c532975f120e11f446f838908791a9e02d86ab1f82082c35346ab80b61a643d18dcd04aa23847b381c30cf63d647df8fbb232e03cc4258bbd1f86227c266866117b6206c7dc92e30d56223a46ec0f902111a8686882651f151a6634c81dd00b601e411186a108823dc481a90370072195c46e94931ded23762209035206e1b243a38dcd2b2e23743e3c67f051a1f1ca4848dda94a53649d2476d8cfe44d4a48472d929e1c7a350d13f04aa11047b8902f206a40dc01c8ab70cae111c3a386c9120a24244e0919711e623443d488490f76198441087e9068615643b68f36812f1b2404b469980b61a6425e87211b9a082c35087271ee224dc77b4727924222ea350c0a100de1a82390c8dd1eb11a8637c82d11292103c06b469984aa1a8434c87211f623efc7e0874b0fad1c8689f820b0e423dc47c48f8b0e961c9a390c687227e016c01c8ab712122344367902f1dee40d481b865d0e8e1eec3308059227e40bc499847d0d8a152cb5b890e8d9f238439086cf087b10f4780469980b61a6439648e18ec21d5486846a180b61a847ac8f71041622ee21e8f7c8d43016c35084bd11ba016c25e8dcd041622ec4708921126f40d481080e300b200e40ab807d03a2236a490c4bd04ca23ee21e908891c33bdc1328f0c91bb) (q (ReplayFast.packedGroup 6 0x1846628aab054a086c21f8fe4998b3454660c801200932f632586511f11186e30d90c89967181c27a4aab837610f4b898ca1054a194474580e7091e4d92157c10d1b6a0a946ee42a98ca2072c55589090a465d6a151c2a91dde0a8c77942a9855e0aa47d74cb19cf23adc12f8e8a994b3c147db82a51fe132867af8f59054a3b9a332c665218100d64e3803493773df44dd9088992f038c0758004990f3fc47c0825f215530f60d987a693df15fcb8e4035806a013401f827d01660274b5d95ab007e084c0df805b13de07ec10786b71a2a28163f8931110524ae43488a0493df0c1401f498fa29653a23cec97129ba4c42374d14b049a224a359c971278500d601f8305006906ee0dd8fbe8c373e1c12f8ff6898b034c643443d835e3c3201ac05b007e131461e94bb2d725aec25e898f006a10f466193112de6335c20e861b04365db4957461b8fe25bcc98888010f3a1d0c4f7854312de080c37486b7035e06ec35980610c36192c4e090ca93df177488095ed08ee462c32486b30dd343447fc8eb72e2e3efa359c6b7035e06ec030900521963ad4b8b8ff68d4b1a940fc443da9760274ae980b302e2012c9409310806b30f44c7803f00b6345401a843d21a23fe41568f0c887b263c02d803f187a00d468a86b7040a2ad439384bd01c606be773825f1de500d668a84c50f3a1c9ca5d84bd0e86027490295d30166136c29d817129b233c401a804b0086013c64b818d0ba617ec4479329035e10f47df90d1054e3fe221ec6b30caa1bcc3748d33045e3fec7af88e1087a1c620d7c7a7035e27ba64bc1f90d1a4a044474c3d860e00fa5d6c65129561fba55bca9119ad2ad67458eb9055a397a546c2a71d050aae54682ab1f820a8c7fd4a8d9fe242b41538fb685570ac41558fae94f3141c42b8542931f00fc02d826f0142263c15e89cfa6f2568c449498f898a1e740ea826f297656ac025804314f2013c4e7898f0c66080c0fc92bb0fea150c2be96b294f352940bb80a122d22b9c8a5909f079656c41a949cf84de5294a5d94d92ba5263e1d382288f4f3b1c6b544c5898a43443d38ff9060a081c35f8fbf054e34523d3d5ab00960c1413780a122d2263a262c9cf0f4e1e647b38307097a5ae433286bf0d6a1b043548727037a223c44984c51e2927567dd8e8301ce3bba4e7d5ab00961e9c4c782bd1125263e13794a515ce05dc10e86bf213e460a35bc6b71f823ebc1568eee8f4f1e9c44ec3072d711e9e3cc8f6720311ade35b898f054e3c3a35bcffb05663bca359cf8304be3fca332cff504be3e120decd4d113a14b428b8d6083773d6412f8fae807f0e7c01f85f529bd00fe0dd839f037a016c01f85f7122240d433290330d66462481c8dff009a19bc2fb94230fd2074c41f92b68d6737347b890350cca40cc8c490390eb217dc6ff86b322de273c7d8828d0d6e0b6423e946f1ded1ace7b88dcd206a192c2fb8dff0e7e585461e94392b8a05dc4218255205e178c02084f1106240c448384cd090e4d82332c6850cca1acc39f85f724fe40c430785af1a8519963328ab48a832eb462341bb873e2da401f839f03761e9c29e853f037a40cc02d872b0e6205246ff9035192e17dc4e78055284640bc2a090390cde462cb1549cf9b9a30f40bb936727411506404884b0a82361c6b946b7851a4d4c81a864b1b9a3dc416982d928464c947d88ef7205e19f4030946f0082079c246890d1d2e2404957825522411506404884b1abd06ee01f81bb073d144e6a78bab0a2e35d224ac735269e49dc534439f873e016c01f81bd0a2612544e3903513aa1fc42a085b5156d150602a8540892b016c01f8495073d144e4e78dcd0a260b4c7d882d91dee018416b828d206a3dc432b86dd1002325c39d873f1bb2151c818875f1a86401435b9032939f1cc4289cdcd206a30f4b45851327b2273c819875916c632f45ae80b71dee19e4af28226939f50e405886c3258e15062a5902f206213346b84513987a325c39793d9029232ca24fca7926b2267a1cfc1bd00b600fc2899035192e28d43ac875f138e40cc81896e90d0a0e7c332821904021b1474b849f095a15046d982e11dee038c39345419f625ba46ff8c971a222a347ea976b05460134912809d205a2234b9b439fa06a28d43ac90330d0a271cb74875f2062325c6e6839f1dee273c39f82d70a8236ca4e7c9c7187a3444a4f8727016e32f23bfc0f11d2d144e01f87310a2515de0738ef68a2706f402d803f138e1c9c39785132dd215dc8198d15151a1dfc810880f194202ec4e78ef6994335ec4528d768eff07f44e7976a8aef1cbc6ff8c971b9a30f4050943902ee210c0589437015a178c0c4857719ae024c2db944a8a27271cb74872f0e4a40d464b86b50efe1b0490889bf2062144c65082191d2e015481784cd091222766a28d49113a352a650c9c71a2a40d46e68c3d28724b0c05880dd252a1c9c77b902f016e02ec2668ca08a271dfc81886c10d6a1cbc81a8c972072594c4258ca5042e40844058d7b1abe144c6c64ca59b9a0f2c61e4c97837e070c6e64c3d9b9a1b746be4be1a59e08925e6c09319ad2eae6ae88a51aa92dce20f8cd696cf3fd41478fba96c7344c6854b5dac462f5257ec3ab19ad1ace2fb8dcd0dba1a148b68d7d02ee1acc44691270c2615ec95146b390861acc97c92c08a83) (ReplayFast.packedGroup 6 0x128496293f72d9512862ee87f12382001c40f9217175a32f42da84a0997b02542a1806b0a0d32965bf88a5170930f695787110cce486a592c04305ce2a0ca4c809d258a4fdc06c496792ce001c5928a971a291dfe07a877e92cf001c01f896705ca107c173809d187a088402194990f4a328606c853b074a025261ec007164a1c9c11386c10f1630f4650903101de0012650c52313752c963828a0b2d725aec938496785ca107c173809d26f2259c11182250086526435486c10d6a1e2c06c80951ece027402193b1288a02cca2086fd2d9a190c3f49434952f00fc2208a96814b0e9c112403f807e02940038ab1850a0c223a9d15d19cd00fe052803f059211a6b79916103bd05a62c3816885db4fe455885d1164900fe23482ed242e02940038753083e051c01f8afd19412c962ee920288d30bb4052841f03be282c2bf858d08d12ac638686d527f111a699f8cd685532f6c4558bd483bf0aa40ef42ab9a2a2ac42df40a5800e1e4c7b3878d014a0e9c65040a5994a027418380070f260c1459282ab0a6e0294234872701e248645334469a762012c2344ca5800e1e4c7b3878d060a0c1c35b8b252de625c4a608bad194232941d08420994b5caca604ca18fe208a4b7b882f261223425d6c7f1262616042c594530d221aec8c54b25964a34525d5cdd31bfe095c0864b63a4e2282a592d6b90b7d2c6640f82e70cdd2b060329499103e19ba55eca0b24e22ac655988ab15792a5e7d88fd5054e40da546c70729b528d61e392aa8cdf5d8c68893130cdd1b3e4518bd88317062c8a245778d9e15dc74b4a038542397a4ffc6f50e4d1fce91f87f303f1270615986c913811bd637a969a829f40bc244814e93e31cc468a45778aee40c237ac6f501c63bda4eac47d0a95258e3258061101e0acc802484b81e24302033c0671405207e4ff976a8ebf203c5d6475992c6474a0a3c14716311d4e98982cb24751cd62ae8f4e8d77190c31f8ac1114a2aca33dc095045119be6898de8887b36f470d439fa1921d1c865403f8d7200fc320844f13e2196a01fc6ad0d724dcc165948e800f0e7c01f843d04fa001c184443d873e00fc0fd803f073e001c02d827d042606fc10796bb087a20a433787cf13e228122d5c74d0eb2434201fc03f000e016c1cf843d0b565adc1038203250516ae01f839f000e081c02d843d040620a41028a8d2b8a1d7c4e38d7116ba1fc441785ab0cf5144e7f2908904be3df201fc00700b600fc2a5843d0d865adc3f88df0887b28d44e382a9915a22a44518d8c807f016c003803f0ebe28d4400839f087a0c2412a826f138e2d746b88b630fe20aa42da882f0436242c25d851308ea4fea154c39f00b6001c01f875f146a10f4184826f138e2d746b88b630fe202c412a83a70551144eb8989d5194232f433e8bad1d663a2c72f852328d50aa640085132e260aa465045379f763fd415390c28a27519c9628228807f016c4e38513007e051e45188ad163d00fe01f839f000e10f435686b9138e14dc02d821d061202bc058826f0d761cd428987f124ee1554320883f028e4dca35dc6c300b6350c35d4513807e0e7c003843d0d5a1ae44e3853700b61fc4184826f016202bc361975f043a29a458c8d7126e6462c54b8513092a051e0a38ca50f6d19ee6b38ab11755051e40f87b1028e19ec210817125365cdc27e81988a272d7428986bb887e421229bc00700b63d9c3a98b24807f016c0038a350ea61a141cf84a3138e5ba421e821d043e0c243938255015e02c401f873510961aec29b834f038a462c9b49211112232962aa81c506aa0c6c18f81890306331421045378d7614dc3218ca48a6f1a1435d8cc10e6a14dc9b492110f6222440a3867b084205c494d958b23060624662c4fb1521330641f918b194b4a74ab4484b8e4e1d4c342913d1126430484290c51016212caaa48938a5e3c8201fc7530d0a1d0401f862b1f0a3eec8608eb3210a1b1432b805d28c600e423e890702ae5d2a21ec00700b60e7c1468893194a152c2a3847d060612f40dd843d1982186c65e867d03ce24544d4869d0e9a1d6439f90d099830c0cb5d96b908e21abc35d8db30e7e462c1649533111e5acca1280b2994b0e7c02d800711260a3418196b92d7612f40dd8665087a32943af861b146a32f46604ca5800e271c65286ad0d861ae46a1873f291d3296003805b146a1c9c3a9873f007d10f602e806119624d1421e475f8ebe43043ac90be8ebf1d7c3b290c8964b523c58ccb25114a2c623a9c75321861d1c860403f8a5200fa3a9c7530ebe4342449c4a304de028415e88932296568a555c06f208d2a3695c971a94cf3a2c5468eb8940b06fc50249bb9e4622ac44f8d588f4f3a2466b42af9506335a152cf8b04be3fea151c06f27f500d601a90b5091e3ac201fc7a70a3622ac6b24035890e122475a4007854a00fc0fd805b054a00fc13e8035094606fc4e387810f0e08441078305000e4d4433787cf2d59001e02680b3014602740df96bb2976457468a872705460abc652888b256e427c0c488f5187a058c7a084b714ce001c0718f08854b016c01f8035138e1e042518307060a12f4a5d861b054a1a2c10181f90e4a1cbc6fd89bb101e481421e979119ae330caac8d030e4d0a963c084a3060e12f430d8cbd0f0e199418289c70e8606ec3979205087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a204fc705276212f4051809f17563b1204dc1470a6e0a3401f800701365ba40ef89f10f4a4de40cb89ff03fe08248da82ed097a3f647b7880f22610bb638186fd038207ccb2e409b807e07040038457007e0bb40e08007106e010c04d921723822a34303409b906e1b44889809a85db00fc0e0800705da115e3988441a42e2d8a176c147007e070400382a90aee151c39f921705d90b7622b8fd9091a11020a3c537007e0704003814703fe0824b7b92b905ba13f490b87a50e7616348e396b30a8645c46058cd68e774c744b7884089fb082441481ef03821de4226887b263a25bcb9d42dd807e051c104800703e2070416e9217033d0b76b7b84fc828f00fc0f885370382001c16e873b028e1e923a9c669009e2a3c3a98710828f485cb3a948f0bba19a40a38a788e771cc416ec70b05ba4c4a385c007051e500c2bb42dd807e0b7491d46cf8b962f5229bc03f0382001c103820d0a6e1dd43c586bf242e15dc5b187268a6f00fc10682070382001c29b92170d760aa40ef857705db2a3417646bba42e00fc003865f0d0e0704a474537807e001c32f84fd8da2026a22bc4571d2d13665d98fa3177d1256319871088f742e478382ad1fe5115e74582571cf111067c184d9205d0eae01d8456864f3c2c1498ff685c74e9c0c5419fadee523a0adcd1103f2062c011893881371a2c0e0873f0135051e2be858928a500fe01f81470e5e1cc40cf96cb02b6001a0cfc007007e051c3bd8731274e207c0cf87790eea1b44113804305c612f45d581a9064e1c044f88cc318790c9e398872f064e1de4571872b2316181c4f88cc319650c9e5128ab30a362ab2171c19f007e001c0a387750ef6089c0218731274e207c3bc8ae30e561c1438189f10d76330c502419f800e00fc0a3877b02b608544a5415b8ef22b8c3ba877b044e21c4a0a83270455051e003803f0da2056c0ef87f1028e0a1438596f728a60eac2c08309180e0b2c0cf414782b6001c0ef940305c61dac5348147007e1b443878f4316750b8e003815b007e1b44b87428f96ba588c367427383a61c2a111c1470e7212520adc007007e056c14288370bfa483c43a41758ba221b4280857d248d056e003803f0da2056c34287390e764e9c0ba881f2d9645ec1134175961e34420adc007007e1b4441b917b16ce056c9d381750ed6089c11195e502e217f427d91991bfe2ae41798a42844720dc003803f0da2113440f8b7282eb001c01f86d102b61d049d3883722f62d9c17184fd02ea344415482232bca17f40b884fb1bba37fc147810c8447001c9d3877f163105d604e88370fe248ec361827308f6088c02192c502ea11046ff447b90422094b93887485c7001c32f815b274e00fc368917b16ce113440f8d110fe21b0c17182210a6e5a4c59283c685c7001c9d3881f1a2220dc1118abd1042263443a415b800e00fc368883722f61cfc5cf822702b60b8404e8065112251a42fe9509249d056e003822702ba010c01f815b05c5057613d865a82b70894113873f083e223466b8093010e05740b0815b0bfa11ec0c64b9f807e1cfc00386d1106e45ec5b3865f1d36095413d8b9f05c20274448858d285e44b406c4b9f85c6107c5cf86c305522f342bb4b9faebe350c7dd90b31f0a3c245cf8ff496e7344455c8de496cf00fc5b387390a8d2d9e003803f0da2151c9ee854b0e7e4e9c40f8d11144e1fc4b5b86c328a6496c592cde715712c665b3903095f317f40b985e29583064c89d42a985522b04453967a958322a45eb4abd844e4e142bb4537808602540138536956f42fc759848d21651dae55b876b0eca40ca3dbd25f0f6e44ea55bd0310ece42fa502c0af156d136612b8ff2889b113422795fe807f001c01f81c309b211a450280a705aa24e48bf88432622077c0c98a8c940b1364003803f140a077c3f896852369281690b81c3151a2af226cc007140a13623cec79d05aa5bca26cc007007e028449c937909b12af68da86d70e1a199c8d84aa180464e32533c5fd15f114de1e38536940b09ec01f494b88822a8232dc0a1243114de92f894a894342e439a90d6807f1284003803f0cd6299c55e803f0a6e128498885dd008e086410a8cc3140a47c4962865a8a6f001c01f8a670a6e19ac2508abda622174c8e085e1051256d229bc53709422af489c4a6789422c3c29b8abd14ce2c6255ec6bf094114de250803f000e09fc33581bf23824c4c3f893110ba61784ada878d0f263d9c468972514091286003803f05120134250853725b62c6254bc66b037e1bec8dc44a18942299e003803f12cf013414492da894314dc90b84a08e3b0134b9846b789fe3c5423b936c8a6f001c01f804d0a6e09fc0ef91c1106e181e2fe92b68a6f00fc00387930422013418282ab0d6e14dc533809d0c0e03c49d8871d17b11286003881f05ce2af468a403f92ce001c98984a1007e2c643f894052f2652fc2da93d510e1259e25081df1416162441b9161007e2c6404e8967044a089c56085fd10ea2a5c06c8be10bbe2f34a2b4a97832a4b3a4b3c4a103be282c3fd9161000e58144b3809316e6128454b866e92cf001c25081df141616242c6857f22c200fc58c91c112ce151c27985fd2a8a22240c1932919ad259e50587fb2c0a16242bf8837096a47eca5c44a1807e259c35f94c119861e941138043164a) (ReplayFast.packedGroup 6 0xfd442486050e1e181c24f866f001217bc2cc9635141a26ac0d28b590f7e158cb0381072b2a0e647394687974a5b745a5466f824e544419e8e728c0f1bb43778c732dba33822dfc3a1117222dc2d983eb07ea16fc61b84958b66319c5378a71092a05c490e8b9307221fb4249856918b516fe1d088b9116e0fac1fa81ad148a290c5d18bdb072a06945ab8171243a2e4c3f68493001215a62d3812725da22049ff4537977a0be466f4535835a2ec227ec3ff0fda15a2277d1e71681131e5538c08893f2d945ff8b44892b2fccb6e8c6688f74794004445788d6115c5f9446b834a11a60d38b3e874316cc1fc8469074222dc0d68bde88d30fe41d088b718d50e861fc83a086eb0ddc1ba4457834a06b45ab43a191720fac1fa928911320f741be82fd08820e841e3d4ed0b4e049c97688812d724ffa1d0d21f251222641d0921f251217dc44c85af2a3a184428481ad072a169417d8bc1172e2f2c5d380092ada1fb409883ff0c02153c92695170d2625444a9899d08d64b7a17ec37d05f6181462783c71876312c5a18529243e30ac1c887ed07fe54344a9895512ae248c4bb89ab13ca09ac26a91ef05fa08bc2288c450d2630649f6841f22590df61be8c68889b05c451e4441835a0a4a1e3cc69189e5ce45fb43a1835a0e161ca8ba7176a2e5cb1083ff1402256ca8b437d835a2f721bcc1a717cd0c9e3bb8f66862b55fc9368a2a85db06b45f742e3835a2fb216fc2ab05250b760d28b5a855706b4a8a42a98bee44b42c0861085272d6c0d28b4284e717bcafe42238bee4a5c30841bd8316067e0d681a717e9062e5a08147834a2d6204fd3491655026eb6e8b5080b7194429a87ee807f016c003c007013e051c3bd818b013600fc162806f060e574c67881f90c521a3c3c982c505464ad4388418b800e051c04f803f01360b140cf4147807e027c04d8007058a2ac204fc147013e00fc04d806f0382001c0c5809d2ba64fec0cf96e90e5e33c44f581f90f4a18a4319868d283e1c44aee81950ba602c4a44419f80de574c04e93b100964f920c5c147013e00fc04d806f2ba6077c41b9251062a1c820bad4d323bd056e3d589a4828f027c01f809b00de051c35f817503fe08243f9815b0b6a21020bac3a7028e1afc04d800712ce08b20adc7f50d4900d601a8ab6828f027c01f809b00de051c10681ff04121fcc8f88840828f027c01f809b00de001c0a383a103f218a434694bf007e026c0a383a1062a4c4a0a3c09f007e026c03780072dee051caf4815b27f6574c6789251107e088a0add23b013e026c0a395e9007e001c1bc9313106e107436887cd212655820a3c007007e026c04f806f040220a40a3815b0fe207e44178335070a1074ae9415badee18cc1394147807e0804587409f813600fc0e0800705be0b6c04f8043013a5bcc23493b12dd202cc3818db2813f00fc04d82db05be0b440e08007013e11a40a3820b03fa056cb7488951b6615fc2c486690e0612e425e82dd1375056e2f28468828f026c01f82df05b6027c23481c1000e051c116865f0f163d9c6d9414788d200fc0e080070cd6051cb7489be828f001c234871d0135027e01f809b05b60b7cb79409b807e051c102809f013605d40ad8d1503164e9c003415b82b6051c01f820903fe08343f8873a82eb056c0a3803f041207fc106809f0136001c4cf877902ea1c9c68a872f2f224e9c66b8093037a40c47fa82931e1105d601f8147041a026c0ff8209093d056e04f81df000e00fc04d8147013e056c104820d00d21fcc6f587f1262247c40c596850da62a84129415b841207fc106849f03bd027e01f8147040a00fc0e0800702b61104003815b0e02051c01f81ff03821a2c3bc844d24be1c1432d8043013d056e0cf809b007e07040038175242e20dc5468a0b2c1a1a340ad4175828e00fc10481ff041a067c034809b0382001c368868b133e1d043fe883706fa22440e797910552344427793a702ea0aac25e82f31ede3bdc7ea880f016e08bc64a42ab8086064c3838ac10f6e155443691250066457457c8105098e335a0cfc03f028e026c0e08007041a07fc104819f242e0aac37d86b10e750aae01f8147000e026c0cf82e30cdd067e034820d04121fcc41481ff03821b44345899f078e4d640108094832f18a424a4147828e026c01f81c1000e065c10382ed242e067c22b83070f260aac393832723824e9ca5d8753156a12dc23d848d1375115e0cf814703bd067e1769217007e065c10182070382001cb7b819f26224c542f095b303e5067e01f81970406001cb7b82ed242e051c0e0819f0c66458a176c197028e001c3bd82ed03bd0c9e7858eb501ce42fa176c0070da200fc0cb877b0406051cb7b9162832f026c00393a7032e062c0a386f51949065e0038147032e077c3bc85770e4d065e01f868b000e1b440a381c10e161de4226964a828f051c01f81c1000e16fc00381470e0a5aec01f81c116c6001c0a3870529765aec380809b007e0704345877524b2497c54b81f9045a1fe491941478136001c55881470dea0aa20bac3272065051eb1e8147089a00fc0e08007262620dc2fe86d10d164f020a3c147007e070400396bf0a8e112c33494b925ba295a0a3c09b007e070400386870cbe082c36186bb0a961b443a08175089a28d204dc09b060a026c01f82c70586)) (q (ReplayFast.packedGroup 6 0xfac44f81590cde1c040ac83dd063a304c59e82f3045e1394624431d906a056490f8cf707d609541ee85a509ea06b420082f1045e290451f8b9108861fb4098917d12a2255424987b9128a26ac0048c2712da13a492985510bf6049c9ff85a9063a4bac2e185c5004e2ebc440899d090a3a52337c3eb02b219bc380cc350d8706b45d0466f878e107c0ac921f19ee05c43e181490cde06b45358c2523ca1fb42498c588cdf28fc5c891e50fda124c00446078c4a2faa2dfc953120655fc65145378bd6567c28c8a9e89cb1bccaa4957e878f056466b4385883e4b64742433d883e1cfc06a92ee863b15ec0b6824d230d0bf60d68b4c8317227c24b415987ea17dc0ac8607063a062c94482fd16da508c4888a2100125da45b742fd87ea0fac2fb815926a60f7417e891126950bf694493531002508c272418b863a181c17e86f307f20fd438785f702b24d4c1c29423224e4a3448880090a120cf40c58b4117b62d4c01388a30cdd0cf644f87bf223a0cf48519343072a2cd21c2c2fd0de60fe41fa870f0bee05649a99423224e4a344888545070a067c2fb86130b02244417c935322e244b423f81ad2cf241921c2c2f90de65b7444f9065264a0c240d690fb29f2557a17ec5f71222056494683eb07f24d4c30282fd17be2f745a1973911522d6c5a9838485fb17dc488815907f24d4c17e81ad18d50bf60ac83f907d64d4c1ee82ab0bee24449469353004e06b417e83c718d10c761f583f50bee05649a9860707ba508c488831d14424a24b0784e500121c845b044e5aa1e12f45a9854d035a300c5fe853717f50c760ac860707d60fd41fc83dd0d864d4c38085f10bee482cb1384e50bee184c2c8891128464d4c18e8c91193a2fd465585bf24d11c2e0d68c4289cb17dc30985912846482c44f870b00121efc46a8a11141a26644d584e52c0e2d343a9cb5317111c2e89385090bee2444a11920b2c4e4d4c18e81ad2abe2fbc3df870a8e7706b45f4431d8bee184c2c0831c8d8705642fb89112846482cb1383f926a61cecbbb86c28e7705642fb86130b02589c1fa831da2e20c74902470b8be21bccb9a897b141e216cadb889f10a91b0e5fb8b5b193e32fc03d86c2863b107c18e918f0c25181e0ac83f90c0e4d4c380c18f2eed181e0ac83f507f24d4c1ee86070bee184c2c8858112224d4ca118c472ef22d4c896841f07fa1a2c0d68c4d1802307c3df889f05f245f2345cb65177e2e2c5bc87bf113e1a1e178917c8c0f2f040d68c4e8a6f1fb41c144d1898211b4285899d12ea134227ec59519e5127e0d28b4e892b069c5f544418982142cbc643c79152228c63541f383e623421d0c7ed07220e0e3df85ef27220e0c9fe437d80863a220acc8b3116e16cc0ac83a109de05642d988b7037a22cc2d98159088222cc0ac85b32eee0e841be88b70bee22641fa83eb2a1e1a1c17d8b4f2afe127c5088b4d12fa16bca8e861116a214242608c7e8787049c00443a1835a0df40ac85b3116e22cc45c83dd07ea0fac1e1951486fb22e40ac85b308ad0da60d28b5682b30df42fb83a10b66009c2d786110a12113423e921f116e22cc03c889907ba0fd41e38a21092a00240ac86ef06d22d0427e8b3086d317bc37786072c6a284c4ad868b072a545c52a948714520244744415985f62d0c5cb8ba717be2f042cc8131071e1fb41ff86f12a2e45f44a8895312aa24ec96f88f706d2233c0ac449586fa0e842fb85b3004e11f41fa8a2111720f1c226951d116e0f7424a81ad078512562fb844d243e16cc45b88b3113214dc24a81ad18d6317c62b8c2b189e17b426083912c2625fca864537892a0ffc3804495835a30ea1bec4951172487c5c983a10b66009c23e88b7116622641ee83f5078e288429b82f90e160df437984fd0011125645c921f172617dc2d9844d116e22cc44c83dd07ea0f1c1be849517462f6c00483ff2b5e4ee224ac73b035a125239dc1ad186d0df62d9837c8e4349aca96471d81664adc04e858722e11c2eaa682f917b51c060d68c2a8d8732d464f8ca7195a165c6794027804e00a4b9d4027ae762a8400c802700ca2a421e3c3f5078d1aee91382728d634a6c89646a5a0863bea347c2cf05a25a3a346d46127dd172630090ae8b7f327403d8b588ad31efc62344fd8722295224fc6970a42209a1d0c5bf0742212445c88b70b660fac1fa889907ba127c1e18b33165a2d0427782fb0dde05c490e8b3107220ffc52a955b2a3200221e1c5b311320bfc3468171243a0f0c5108c0917fa2fec2a684fc8787226434685b30dde0f0c2b4883502e248742fb8899078e17242f785970f7e54b45088a0d133226ac2af9607183e5bbc9b7951d184117266118c4707220ffcabf918d2a1915a60b8921d1132297452d8c1b2cc229542b48c32878705c490e85b3113230e461483ff189a20d42f8936f0b9231541e187c3182d1a362d985f7098e1a340cf96dd17d620d417f852926de209c5f6951d22e91a3661c96dd17cd127e2df83a1117222dc2d983eb07ea226424f8171243a06b43468a2116de2d845af854d08fa1fb424995c700111a361fa88490e1e19be37783eb07ba19bc00485ef0c0e20d4b1a8a1312b61a2c3df8563020e0544739833d1db51a2e5ca950b071e545a303cba5170e0e5452a449f8b7e22dc1d088b9113206b41f58687106a) (q (ReplayFast.packedGroup 6 0x5645f882b7195e16e483986ef0bde2d5464c96350a5e283c4f287730d2620b43dc934319450c6e0ac8ec914da29ac18d43dd851e078418a83f50ade0564ba0815907ba228c2248579034a0adc5438caf05f61bbc18d85ef190658d411795488af30564a62444991460564a5181a5195e322c2f783ff071e56fa147c83503c20c540ac83dd051e0fd42b79707180a316463086ef0bde228c42c8a0f124a15e42248c128af305641fa8c050dde0bec1ee95ac889307840ac828f062a5c1c63088a3106a0fd460287f110062cf4629936f18910a3e0ac81ad051e06b418a815917aa487c0f0856f07ea0c5422444df87fe100467c4449835a20d40ac83dd2d822e441ce80090dde0ffc1c785ef2c4a21621d0c3a70fba4dda1cec2fb05fe2daa0f0c315015605640f083f519d907ce45a87f1074e1afc0f9896f003d0c5626f831508920e720f9d317116a1fc41d383a102421afc0f94449835606c41f588b50fe20e9c66183a102421afc5288a4f03e758ec3ee9315137e222c0f9439d873a0c54aa1439d862a0fac1ce81ab03662d2a1cec31509be15bc1fa83dd036206ac0d9839d08924bcc5ab88a50bd6567c50889b51232024c5a6444987ba2fcc5f785930c0d0e762b78c7918ea164c3128c728637112435686b923160c6a18ac4df062a0e742bc44e59fd23cc42728f5c873b5c1c1f581b103662ccc45285eb06622a0c45a81712e0e1fc41d381210d7e25bc3dc87cf0fba0d1c1b2801f262a2724b5689bf0b0216444688a112982523c0cc89b50bba07d4304809d0a121adc06d4331873a4b341988120862b0c5426f8579ae0e14de0d885be862b137cb8381b103662cfc0d981b109be5c1c2b783eb07ea1fc41ee83150af214dc59988a50bd65c1c5979635141e249437795ac8a6f06c4b83856f07d60fd41ee8c0317fa164c3128c00862b06cc0d888a507d6200c18a800916662ce42c985368af306c4aae43a18d7e0e82271c3a90fe222d48ac83492d25137e05581e107ea33421c0c8a10a6d0c6e1ce831b07011376b1a8a07141e037ca9c89e50266137427194bc890b22d4a1386b288930e643fe9209083611221d0c3990ffa22d4b7c896f003e4c54bc587cf0fba2a64b5683a0889328242c0833110590c6e3e7831a874307cc9884365805218dc01081f90cf5054e1178152824322d4b7c40ab86ca2004055812102b20e841fa8b6b034e0adc1dfc41d24a90e861d2815907ea2dc466a83eb02361fb41c88cd916d6124c0d38ce3056e16b4437436582b2048440080ab06c9048640080ab07ea2dc4b6e81b3077e2d141fa84bd07d60f7490f813902422d7c5b083a100110efe0d981b106290d961fa976e862b0fd459642b782b20fd463b41e1815607840ac8d8d03662f7a09ac1b117ed02ae0f0825502b20f7424285c32a5e17142ff859d1156550c09c83eb261a495490f8121015602d41fe81b3174e2e145cb8009045e0e443f6917d0a9e0c5422187c10e8625444aa8959124e24ec4a289ab136a0ad415b8135077e205c97083650af2120c26f84488b8b07842e1952f090a09540ac83dd163e2c845ec8d0f07d6046c69f8401045e069c65d813902e24c34055921f024202d469383910b8a110c4a8894513020efc185954f2cb254a4a238d6d1ab24aa46bc45c582b2360468783eb1a7e08bc08d8899074a5964a948c891fa6356410f8fed26425bc47f345c3890a41142e181e12a85170e0f0848502b22f6482281a7197513a60d68c64890b078424284e90b7f06cc5a144e9836212160f08159078f319418ec1ad17b10c5646184e883c3056418e83eb03c234f40d98ba483c30f1c242825507d6411418e8159199e078418a81b320e62ecc5be8bbe862b0fac0b8815917ae0c546b544e986123f720f0d04504aa333c09c80ab0236487c45188a51a2a349491083a5191210fc7e98f31040a087c1088fad1fd23d740f084e58ca25282242c31d02b2504c0d881b316810f1e0ac831d22610c560ac8d3d04aa0f74272831524421f0c6bb431d890a0c741418139225a0ff490f904502420f1c2ce889f07ba06cc00487bf09d22e1c3438b7489d31efc2ce85eb04aa54b45088a0d036626d44d586092c0e41ccac0868a890b5b741f583c7063a227c0ac83dd090a06cc5a59595106a0e443f6838313e65594a9f4485adba0fac1e3831d113e47642db81b316962d345be8b4e88f71efc00443c7863a227c1e38283027244b4822921f07fa04840ac83dd08f62e8468c8d3705f2165c9dc41218bf6048223dc47b02b20f7468382f1045e1394623447b906a05641ee85970f7e17bcafe8a0d1356581c5c88cf905f208bc2728d1e878f227c1e3815907d65b746498c83045e0bc41ee84e520fd0f1e0ac83eb113e0c74b6e8c9316aa3b24645839107fe16fca86431d913e0f741f583c7063a17ac2ce847b243e1214b3081b1181a306c178840522fa110c3dc87bf12b230cc4da812723421824616851f185d12161e3889f063a11ec1f583dd036606c441a921f0b3a17ac12a86271432521c5988b2f07221fb4178849313e6251c22180090f722cfc4aa89590aa217ec09393ff12da26ac4da95cf25d65a5c304888111161a4cac4447b863a0f1c0b883eb113e0f7420f87c30292487c23d81b103662cca23dc1b10366286459883910fda0e0c23d431d878e) (ReplayFast.packedGroup 6 0x27943b884bf0d262bdca71859a8bd70d8c0c985eb0f7b06cc52645eb8062064cb7483630bce109c461862f0c7a1c2432087e92f0e0a3490b90930b3a3d9c2848609135e240c3df952d223a17aca6c8ad68bd71bb40d98a44884f0d8c01884268bcf064c2f385eb162d10ee00f90da86c700c40c996e91622290458e83630c8218bc3f481490896113c21d8b010f7a0d2451382f30fba1f643f589d715c62bb48798453209d1fae0a4844b21fa1334229910b0a762bb23eec03103265ba4320862f0fd21f74b3890688fbb1e3c57147d98062064cb7486410c5e1fa488e90630f362b8a3decb0100622c740c9836316425ba4320862f0fd218f458d870911864742386c1930d2e173234ac19300621a545914645803e3de20dac1ad14c1064e0c981b529a6402421dc031163a1ef454441b5832605240da873f09d906d60a488b32c4e17d441b815910ee18f431794d30e1a53541429643036a10820c9c193113205242fe93a929a61f620c9c1930c6e1914320862f0c7a49dc44c9353006222a45858a488327064c58d889926a629140d68a70832700c4302819287f70fec21a843b21110fee81a8431204d00c656c80311436245c0d98a6c8643121c761431b84d23dea059c3fb039d00c6a668021005e02cc01881590bee0ea408d831a80630c8401887d98fb2287c0d98a888fb34024bc2443988720782018c02100621914067930c864347fc54c8ac50b662c242a541cf8fb20c840e781b303562dbc5a281712d92487c141840d16e22d7c5b096390fd61efcbbf47d9839e0c84b8381b303562d122dfc7dd27760d522a6c84302ee4d741ec841517f1131e41b88af0fb110362fd801f2a3d0c860e781b103662cb20fbc40d03ee0c8225ec1d90b7d073e3fa81cf117222dc25e85b32512212426395352bb2288494487f32dba5da463944bd8b6617dc0ac87cd02e2487c0c6854d020e583c94484bd0fe647249e488c719a61fe6506952c839f1fd42fb8159039e05c4487818d0b02012c96d8198839f1fe43fa9289097a203c4088c7b0fe60e540e78c6f0fda4f242498107275a31c20e7d28902b212f40e78c7107c20e648474811922e1fd2407c1a50ff31fd43fc85b30bee4a2448884c68ff316cc2fb92890f9a2d4c5fe8bfb284624443f58c090a9a5b5a3facb6b0ff25b04602930d208a1fd406592048feb1fd40594803874e40aa3fac4bd0086013c66e94410fd61fd466c91ed071a0e6c1d48cd519da125c3f68c77092605c49038b708feb1fd45b547f9834e31da3fac1a7050631da3f9c7eb144211f4ae347ebaf0e338c2d9939918051f360ac84e28ec30bbc3b087b68f875bfc3e18fa904c23db23e1c25d04d2406a3e0c5f92bf11d6e0e193a28af315e4829905b0e9241722bcc5790eb61d3c83045798af241523dbd4e10eae1d8c88647618ea21da488247558eaa1d8488647b384c23b923d2c0a715ce45a42f1479da7c2408239bcf5b0142529412895a30e6e586a3bfc83f2c311dae3b58811175e49bc5ea40b7816e52d23bac5f926f91dae3f5876a8ee759f4849947087af05dc1eb476b912635542918d688e4302c4b0b431b83a60c6a18ac5fb29ce0c52380d1dd04a51b0e3ad90328d73396c723855d1b951ace045959c8d5b0d54080834e8d1b17a453d468b816a03da343cd3916a91a0675180e91cd519ee65d84971ad919d60f090ce8cdf41d41db90028c0f078483745ff909e3b6a2f2d2112581170e0178023003600ac2e145c59692125c5c545c3ac7e499a0ebd465112d047e08f81d68b7f1f741aa45b1a1ca0ec480845ad838a06fc1a745798e8a415a118c23111a513d61d3835489c7105c27141db8c56076c38194d683af075c1aa44e583e20b4cb3744e38ae21a34b8c42378e9e08da26fc8b116c513760249750897f229c9304449803e50d221fc55715f1100e45a879c87f3192c2d84245908e09121fac01f29c9060600f818087d70b4455542a3858a0a8a1f1c01f22f10f7600f9256873b007c3d9436582b22a8a1a9c01f06a50d4600f835086ab007c1aa434f803e0d3a1a6c01f06990d26322938886630564b46431d803e55a218dd57924f50c5600f957285f3007c34042b79146209a15ac3eb2c8d0a3e00f923c83eb007ca7b40cf81aa052406741f391425142003c0072075078644c8006803f0fe400f416f916220dc68285e482a70694651412183562faa055c2f917a9007e18a801f02b207840558c652e0e550465d40ab803e056418a831c803f0c5400f815901560fac649815907d6069c5d040ab803e078418a815901560fac06fd707186902ae0ac83eb003e0c54361401f83c2037c00f83ad116a1fc41d38cc302421afc0f9896f068e008454c830525e1007e0ac831503c2037c1988a8309be0eb41fa848509c622d43a187f101560e9c09086bf074225bc98a92b90f721f3c1a48347003e0d94b56948f0b022344a60867503ba07d42ee815318263014178822f09ca45c405a93fb056a13fc21f892918921424ab541538fe222d44b783ad150612140ac96c109ea009c0a940df83c20c540ac828f07ba037c65b81590267069c5ea40df914615bc1fa87f102b20e7415b840302de069c5b5953f0bde0f8c5bf831b172215bca9f854f0bde228cb1a8a072a7212fc06f81a70266137405a8bc50e7e55c215bc3a70ade)))) (q (q (ReplayFast.packedGroup 6 0x5447a640ab815604cc4938cb68157362c05581cf003e2494630811b17aa104c44c81e1109e077c1f084330b725c1c1d487f11a7632dc2df882b1dea5a14a5f87cf01721dcc7814413924a31845ea84132e0e1ffa209c92518c22f5400f88d10826069c65b8171123a4c946b4854b0ed637d487b441397aa069c65b81392e11072620d81c8815704cc65b84f90156104c69d40ab87be1a2400f81e1026632dc27c9255261a232c16480ab2075104e20992550d1124a600f81e08fff069c65b44f989f2362c1f28255003e580c38787ff061240d227cc4f9124e32dc90a95ee924f5b24344c92518c113e612a96031a1634ec11783df026632dc0b8801f0d1217f41848dff09f23f52344c133196e34ec1ef8d0b08020954b01892717261a2412a96031a1634ec20083df1b16007c0f0844312a6240cabf8d68924f007c184841d205924960d68bd49233007c0c648f783124492468c5b31185232e46596c911a1232e46588d18b6632dc0d98b56919716ccb8388c2916f069464d48a7821a229c12c82571ba5229e6ff825d1b9d22867db8eaf214a42a4a3690aa912b012c95b4893a112203486447a3a3361e8a448c1d307320d32445c1e121a921ee0c495c890e343047c28265206121b60aa885da94e02020fbc6dd0c11008601081f684f3008413c477580421dd23adc0210eb51c860108720819b0084066446f804211ba2f2c0210bc9216e010967e89cb008427246b780421ada26fc02109bd2166010941e90ab0084b9b484780422a42420c02114fd20fe0108a8c905f0084a2348278042560a412c02124b12086010932e903f008494d48178042590215ac0210569204601096cc901f008491547f5804259aa3f9c0212bf51fae0108ad08fbb008456e47d9804258ca3dec021171d1c3601092fa8e0b008480c4129804204a2373c02111951b3e01093188d8b008442e46bd80424ffa358c02122c91a5601091e48c8f00849b4464180424d3a31ec021251d18de010925e8233008408c462f80424842314c0212315189e010915c8c1300843234033804200ca2f5c5eb1f42097480945eb84d209847b240e18bd63e1c07090328bd717ac131826920b517ae7d082671eed179e12c8e748b9b32bc24b8d7e801f00842c3806d001e460401945cba2961fc4461459b8cba010424393e92da515a601086b08a37007c7be4511807a043a25fcdd50bc5113e25f844f0ad2144428d8d688ad31b3c25fc9a1097e146428e8bba897f26845db847b8a623582227cd750b96149c6b1444b803e3fda213c705039d0fde0e181c507b705dc1ed438babea073a1b1d01b1f9e0a9c88d4349845e0f7c7fe41f387e607ca19ec7fd0382071420e814507150c9e42194b0851718fc318861107ee184a11ac28b1eb6073a0f9c83d296106d601081f9004601bc54840af815e073a0c9c5f702b24f8a0a4c629282100c677a81ce805f00840e1938a80430084225944129da1b9c010844b2882189a014c171081900860188235004200a4451889f164500a60108235032600c459488a9164d00860a481f3005e4d4c01080290bee585404a862f0c6e08d401886c5032606d434a832706920d8c03d833d1db21c345944363805e05240f985f72c2a064c01885cd15e50cf60da8349064e01ec19e4349805e07cc9a9819300621af4539433d836a05240f9802f26a6008401485f72c2a025411a8159032618f43178ebd10a21c2476e432783260cf452641b5829207cc0179353004200a42fb9615012a18bc31b823500621b1432081930fd2112c88b8ee121fa12340da8a32805f07cc0a4802f069214f41934349805e18bc0c9863d0e1100be0f98031029208d41a495eb0a7200bc5628f67110e0aa21a4c193006208d40f981590c8218bc3f4814925fa0d8c1a48aef15e62bdc37685cd26f6434c1f08ad4869307cc11a819306c616cc9bd834903e60564018844b084e0f8422786ed23f242dc2298b14889f07cc0ac8641006218bc0c987e908962c4c34a95f6884f00c456f8ae12ed22b6a1b1c62f03e6052497e81590c8200c40c987e9160e15a45828b0315ca1a5c86683e126f62b5a1a4c98314ed0cf6018847b149100be31781930c7a1c240f981590292112c010844f005e4f6c29c914d25fa3d9c16682d90432561a11ac1f32c4e05220f9c1f3144e08d41a481f3144e00c40c9814911860d8c59196dd067a2a2a1b1c0310326230c317863d0e120d24b7486410fd2109c1b19069223a0bfc3768a3686c7109c1b180310326230c317863d0e120d240f98a272dd215a4376906505fe12fa2b4c0310ad22c1225fc01f21aa0f844098a2e884f0d8c0f98303144d0d8e0188193118618bc31e870906925ba40e78a9307ca007c86a434986c6064c3de423586c60d2480441f383260d8c3de836303e606cc51b41f383e60d8c2138149089e08d4b7584bf0f7e5e1a25fc03103265ba41b185e70b3a3d9c2848609136226ac4d789032a0a581c25f8b0d15b64b4456744bf95aa4b44564423583e61cbc0a441f3897e18f42f587150062064c461862f0e120d8c213859d0bce5ba432087e90292112cb6e81f316261a545818a8b21fa44742668609221626bc27b8903293e54b456f41f38b3a0bd40d98a37046a07ca25fc5eb0e2a0d8c213859d0062064cb748b27160e506c29282f51366) (q (ReplayFast.packedGroup 6 0x40b251bca3704c209747c94a379ec209a48004a158e521e7a2c8c8750b2221ca4ddc0ad280e08d2242c485069126869e692a51cd9265e0c6804b105526460e08a7083b70c1c0ed4987860e26ea4bdd44904691dceb718a368c9f00ec327433d867a1dca4bac1c1147907de0e181f6848b1bf412244bd874e12f2263c5f9098d047e1d2811e907307ccb574753838a1ec4304470b809a05ec14444d18c02134235bc7311341185635b88588b8f114c4ba89912f063f222c8c8391049120639d8b4c817b28ec5e48b59017a2e0a226c5d31fb50e1631881bf0c7e16fc7ad4273917202d60b885f72846184c9d492430b0245c40cd80b507fa1c2c1398009188e12040d68c510b224aa444f898b12b611341c28b531866304461183e105e65cca2c8cbb918bd1206a118273001217dc9439243035a30fa139c70b0bee064c9218107250e09cc2408b35072a2ee45da889f27921d4a240c5f72486064c0839287090247244638a0d2a5a06b42268c2c890317dc9219287035a2ee462242738e1617dc30985810326012c8b889af016a4a1c92180270c2a14242c8942308c64ea40838481130e4f3422985ed1322265c35188c7130225ec4fb8a0d2552134c13981ad0716315a139c5c7113e1efc13981ad142a3b2cb038c210d2610c41cc966c930f17dc9218193020e261c8e481ad118e2834226952d185d261e2fb92430b8306b45dc8c4e89031c2c24085c117722f022e0c5f724862cdc1ca8193020e227c9e48b531715120638585f70c2616048b880b5250e490c01386150a12064c025942308c64ea408393cd08a617b44c88997130225ec95484d3167217041ca8bb91796227c7658481212a0e645c6470ba50e17dc8b993a9284617dc92186130b0245c405a8a910326041c4c3870b1765261e5498bbf130e2f22549ca93035a3132549d3cd1322260495481ad18a92a4600481ad18b920be40f8847022a20ba546c40d00112a2e9858e7694ff043453f825904c2381a53fcdff04b638ba526ca4d1d31131653f84c49513397c1308e5c94ff034ca594a79a2be303c5f14a778fd20d4a539c077006529c6b588a3c8a27144c5388f5d04d23faa538c25d04c23dfa0d1c3e507be068a537ca6f1b9e375c1338dd294df29bc13182691c0d29be71782651bfd29b68b5810d1c5e097c6e945ff9b2229b42ff8ee094db21344288edc8f6f25443db969480c74d540314a5d94ba4152534c123022a00ca530c1292b95295e5308a6914ae39da534c26504ce39e2530ce9f1d02098c75b4a5d84d23dd252bc2691d2d29461318f98949b098c73d4a4984c63e5a522c115024600ba520c32306a528f604e806f006508e602e823913091a166cc85e282d315ec0b441f78d0a07da405c59d10162034a7e941a8303060418b81ce8db70c5c1cd834c89e313c436d4921925a248251bca370eae1d8c88d4a37a20e1d2c8844a35a04a1d148144a338c5e5a12517c629112d28ae037940a944f06b462c4a258f4623fa067c0cf108d28860d88b34943f0afc15e968e94372cd40d98c4094132fbc0d88cae940f20dc20f9525249e4582502cce70cd216fa2e5c5cb266d280645a9238824b04942a88129108e01c442a43f3aaca00221ebc83d07e60f5a4ffc6dd04a127e60d884688f6f1b7412746c5874e1b144144761903e06622bcc5790ec21d743db49f1803e4f8a4e4c1e11c71244670d82591bf9193e327848d263511a623485f713e111a64f889c918d211a45f981931222487c0838c671726227c1c893c9024e316a4e4c46913922fca4f8cb3f139f06cc05543e3824e1f94ae883e293932cfc0d98bb90155090e1218895816215a201fc01f007d095612a8894937f095497f489184aa57520e7c891039d150612a85408e3b095438e44e384aa138a2a6c2550a991e9612a87a48e6f095439b47c18f82073a3bac775039d1d6e3ad81ce8f9b09543e647218e42073a0edc1db039d26eea9b81ce8ae715cc0e745c38b86073a0cbc255032d26be12a92da890b0954242447f84aa11fa374c2550dd1269612a94ba8cb7095432d44d784aa135a4d0c255139d130e12a84c2848b09140e743f587ea073a41fc83f039d267612a9306931b0954b28498384aa52924bfc25515351f1612a87c48df3095437c4827904e073a0f6c25503d925de12a9204818f0954063496f84aa4bd24b6c2552ecd256612a92ea92af095460343ef87de073a4aac25519950fc61f881ce92a70954ad1424d84aa0932205c2550815254612a8ae692970954b5c494984aa27e23f5c7eb039d060612a81809027204c0e7436586ca073a4a2d36b039d24ee12a918492730954acd492784aa3ab2492c2552b9920ae12a95968d9f1b3c0e747ff84aa50e23e7c25528c11dce12a91468e2309544a4470f84aa448a136c25504d91c1e12a91928e0709548b446ff8dfe073a144c289039d09fe13f81ce84eb09d40e7427d84fa073a142c285039d09ee13d81ce816302c40e7427184e2073a137c26f039d090612081ce847f08fc0e741d383a6073a125c25504950c2612a83088dfb1bf40e74307860e073a344c2550e1d16fe12a871084a30954128424f84aa093a27cc707039d104e38181ce82db09540b643038606073a11ec23d039d090e12181ce83bf07140df811b07520d32099c1e1211d02e6021804b1d6e) (ReplayFast.packedGroup 6 0x27c5a1883502e2227c1a88b3d04e6064c2348107024e1bb42b143518c0a027c5a18347081a2cc4b638008868b027c277891719ad0cf600f8006813f027c4598cd70167007c04f88b101660d141848b2f08d20bec2fe883702e20d441ef8b33067a5c6420b8b311c0224ea1a8c171003e027c45880b3068a0c24597846905f617f441b8dff12763f54b8c822f16650d1600f809f1166335c50c841f034705c42fe87bd0319027e2fe809f167a068c0d58b2b02e2281a0f1c01f138d068e0598b2f05e2348c5a0809f167a22ac2fe88371432007c3ec94d1138e068c18483df1c164ecc59983350a99027e6918b41106e02cc50c81590662271c3ec846905f622a404f830903464ecc1ef83352c022cca04fcd23168228643ec846911521814a93809e834711a418488a9207502ce50c838b08d2068c66b80b11d1230541a2838b08d220dc05985fd143221dc0f186ff09f218ba1a2c1a3167a22bc5a0859d115a20dc05985fd166e506c4d889ab068a21e43dc960716620d1e90f8cd6868b068c59e88af168216744568b37283626cc4f287432842305459786e50ede1c5c59c8a1919ae09fe05780b102e9078e0d18b3d115a20dc05985fd0e8621dc50586e5166e508438a876f13d226d4a0d92e10b3a00242638b40834718145dc8b2b166e5ce41cb8b40830f0e6c04e808d02c605ae032803282d3176c033862680ef049c0c94051810e00ca009c21104fa004c02884c30bb2173c2bd816b02d22ac40c3834b066621e403b843d0c8e043413081a30f36184c4e441a38aa2173c2bd8611188e1bcc62f81b11b0105a613e801300a217642a885cf1562061c1a5833310f201dc2a0843c82ab007c43c4013802616143c8877b1371004e2e7857b0026068c30840138026130c0aa82131c41055626183451b8208446ce815102d1004e1a2821100a215441008943068e004c0b481551b8a0eac4af81fb071e466cba38d9482d3130c108816900a21544100894318b230fc234852b091a068c71f4013868a078c13f86890422364c2a88201128636843498051098616142bd884910ca0d444168dad10d61f2c6c18d7f0a56068c009434784220d1c1098da8868f130c108834502d2078c00f827f0dca014417785510402250c1098dc71c5605541f28e41068e219462f43478aa216142bd882d1b8e39540aa896518ba31641ea8468868b078c10886e500a2130c17785510402250c2c285870af60d2c10981fb066620b41c388c310920d141a383671c82377c6d48e551c2600ec1ad87ab13ce34845c983d5a85a202a1b3c5850b0e130c1c380510aa208044a1886b101a38647228de1091a0d6c68d43479c3a36747068e251c421eac32c91bd07550d1602885510b0a15ec261834b042620b46bf811b036231720f1c27f0cd625b48e04051803e01420d1c27f0cd608042eb858312ce1e4c4b696de80a3078c1a385db0bb201441a2833303460f6436b83d48347130c108816b0b0a084c0fd827f0cd608040df85550b0625b40d18691104a17642c185cf0af605ec4d7871d22a615143088cd6834717642e7868906ce1e444e4871d03450d1e1a3833315610d1e2ed85cf068e246403bc27d009a06fc2ed85d90aae160c2c3818707b207ec0508033042226bc03b486b9b3a20346d6434784fa084c26185510402250c2c2857b0c8e04341a38187069620b421e82611c4e38ac71a886b045e08446cf946d03f63772435c4c304fa191c08682611c36084c715880d0aa208044a18e271a5a12341088d9e887b16142bd84c3042620b42ec85cf10f2191c086827d1c2a152471783b707ca35021a3c647021a084c26185510402250c108816910d6390c7118dc91c2a154c7288dab068e12340aa843d076e30b2435c27d003e098421e464784fa01340df81fb014225fc1088a36887b084c26185510402250c2c285871c36389c7078e2b042207ecaa88d9f087a0e1c6ee848d06b63072261c5cf003e176ca5643d58bb617641ec83d5057a0752100c2010aa223d2100c1d3003e0804261966914fd130e2c1857b098508062c1857b0402130e10982110971080655883330696007c0df85551222389c71a8dff1c1e111c32c87ab0986086443586470402367c71986c71bba5b9c4c244c395620cfc00f89111c360d2c71a8585235619ac02881bf0bb2175c2c185cf0af612e42598e2b233207fc261880d0e3a36d4283966905ce02f2488cab1067e007cb34810d08622442559c0af00652ac600f81e28bcf2a2c13185e6955b007c5598ab1155a05442f3c5e71ced2ace5598ab502a23cca55ad30b04ae3a2a559cf2902a239e2558c26304ba3cba556cf2704b23c922b1c56300112aae673810d04b2380a553ca9f19ce46ea551c5bb00cd2a7e43486889537007c11a4a99813a55c2538c54714e102de05b8c83017632a2069c4c501a62d6a54bc509089e453c3b54a9382360d520fac11b03e92a467cd826921fd29ce4a985e2946f161c2c1855714e51ece51b8c86835f3bac0d782690f6529c622786658cca29c413082691ec529c6806825d1f39238e73a82611d011ece3d98eea900b405c868825d1f49186e3de81928bd713b4344896f0cce0cc2268cfa704c209a47b544378bd6186a126cbb50de62ea2125c8e3100a1342015c951049a10dc125401d805600740bd4a3dae7a))) (q (ReplayFast.packedGroup 6 0x10fc3b5863b03c2431c714886514ce21ec1a9880306a9034e00f8f9f218e097480840bd817a034a277c6df2b6221ec1aa44d1803e10e481543d586a60d543da880286db007cb8c4251803e0f54128879b0f0a0db44a5801d09a256ac4d785630cca06bca0484e109de007c12884d12b5626bc0d783d50f3603ac33244ef978a06ac5a8930d03622ce2268c01f04a20f543cd8797060a0db4027804b008612dc1aa84d1130614ac00f83a50a811346025835506da252c1218433874a335a128c01f06da08d453780a104a210cc26884ef0bf6138c0bd804f0a6d13be00f836d04a208d453784332c3e134600f87d903121ef4277443382ee028443883cb082a24ec0c4835284a3007c11a80a110e229bc383873710f60d4c00e825087ab007c21983d5046a028453793791ce221c444887070c76134400e83228a6f007c79c953e8867007c1ea82350ffe10ca1eac3d509460c14219c0a10e062544219898289a321ec1a94433a3821ba443d83cb06a50f5600f887306da0f543e1872703c2134442684330a5603c43328799086e20240d98d8c8867007c10d84330a250db645c961d003e17dc45c920b28464c944d282730a320f541b683050c1e574c29b8c470aa6199429e86588aa7007c050882b02da012c3dd86b9109e154a307c01f0bee0c1435b86650c1e02842bd816c8d6f007c13989a5060a574c2fb853d0f0e034c0d780a1105605b40258daf1b6a36dc6dc8db128fa36ea29bc5f71172269413983d50de614dc29e947506da0c143c38659014247040b64659803e06bc3e180bd913e02f21b6c01f0bee22e400e823514de0284415816d00960d4c1aa836d0d6d14de00f85f70f9619947248305014205b228cc01f0cb113d600f88cc89a3007c26843d58d7e007c5b484f50a3208d405083d50f421f3c3ff89ff24fa2bf228cc8b526a113d61ea83a706aa1ab49a8804b11821464ad5801f0cca144c66b84f50a5603c443544f58b5a05ac013963722e10f1e29b83c6805717542ed817700550f5627a83a707a913d600f8235014213d44afc04b02f51a3e00f868f04691d9e00f843886db0db41e58251864618ec1284527860a4f4a286c5290a4e02aa273c50d09ce29ea0b5c043013a05aa3aacaa90ece1d524a9c953222a44443a5905e834305c452981a092a72f0c83287450eba419a4a4cf551eae1d147a94945a0624f1481b49118c6218fc38487d891c7439421290c6915f15fc99a48ad9e7a3cdc1348f269157013c41545bf9e563cd412e8f4e89171e4c3c889fa832f065c2df862909152296b888e7c86430c8476090dd091a4382190c3211d7e123c86f432189120c821c2c1c3070903163838a72818715fcb3b400b8186002c06247e19cae394c70287451c111f463e887e10c111d8e20688f484b3096474946c3914a1d8c36148a5a17e1d748184879a06a43243a890d090ef01bcae948719086254a435c157013d1a5e82086970eba1d2c87446978d2e439a09ac13519751eae12983d3278d00563d58014905b06cc65d482987d6089a412c70d02c91a5e3a890ec89231a5c2d08490901f11bc423480b8c5e225a03ac58f00ea502ca278aa4900b201413282671f15201686882631f490b6616a82d928611dce1828a148e931dcc83290670e924162347c68f19ad200e1cc83228fcf046c18e47d9837e070c11a47cb90e2297413382631f391dfe368862e819b0334ac7803284f34834a2082792b891b7641b871c8d77003c07f91f6801f210c20b91f7001e5a3a34ac18d2672189a348c8b329bd196645f88728c8f3c342668f068c07149c30145ef803e17ba321c0cd281117be20a95c08b3b01344d74563900a0a9413082691ed1153641e89528a83199421b848f143603c40d88bae8a5732c4471826904ba3a4a04dc09b0a1a1a1c5eb451987522a4a277d52b19ad131e1f28bde89873c2c7778a8928da3c1a242c1e10909026e5e5809b1791121686a8675217a3f14a368ebc887b07143218a76883307847c2879b1f1d0a96152880487ab1e643cd8828875717f4b4589be87374954164930c870f007c21b4383803e39e21c0ca79013d04b604f812d02622d221b3c97b06a31b74368823482b32bec04f8351034a0e3c1b383ff02b22d6c5ac83e1113e1fb41c1800929d6049c7a281510e26571c2548eae86cf05c41398193020e1ef45258a43148e103445193c900110d4604f83511452069430d8b4886a317dc0ac809f08320abc5ad8b59143a20d41f08395113e55bc1a883670b4e049c3f3877f273a203a1b3cb5716b22d6c00495b10d761a4c1cc89450dde2524844435182b2544400487bf07324232157c1a5013f027c5a182af1682227c1a28a1909de487c20f8b310d2a44b41c887ed001216342f787bf25ce124c0838b3303260f02157c345122e0abc04f8b43122e2cf44528345143211a466b8e8929f2107c59c86950a32002497089b313ca0d4459980310b961c5451843518b26027c5a1838101610d161a88345122e2cf21a2c34506a215bc004859306ce0e1c45a809f1686229400f82ef10050e1e5978351003e0d14599809f168622942b780090b260d9c1c388b507c20c1c81d4387916a12121b3c09f16862ccc1f084690c4a2cda1a2c3451432090a1a8cb41068a28641a88243803e5c6420b84e304850d461a28b33166e) (q (ReplayFast.packedGroup 6 0x9ac47f829f003e008475b804500160194106802f1f7e03e4080906d06b6087c81a81e5121a08e48d7861c84d7007c02c90c900423adc8cd820d1f7e007c844800b04d60cdc8368287043e40d2156c01f053f087c11a426b8b5a1ab40b54059803e002c0108eb721823e2434986510cee1d3c11c890913521a6c34e889300b2434a11cc01f008a3e244d781ca80b3007c23e848707a242da010c01f1f120164010801f21821c5486491330ca22a52010c01f00b2008481a8f89040e3efc095817d84de3fe2095c0390f4623fc8e74059803e4304010903500b204ac00582bf1c5e25fc38a80a712a25d940be87a50e1e18ac1038fbf00ba3e2401c8ded216e1974244821d2112055c42e412b803e3e241038fbf00723fe40958157043a4222095c2a72922244c46f86cd00ba020403e85170a5e1db202cc01f1f1200e48608715219244cc3288677091e4fd2010c01f00f24304005871505de08d4010805921921e84677822705a20fac4a8933280b3007c010800b05de08d402c8fbf0cf21be4207871080b3007c7c490c101e600e435382388043007c17782351f1243043ab80f300161a64864832d003e43043ab80f305de1c541688021053e42ac1688679083a27aa010c01f21822e043d086c10d4e2dda005c01f1f123c340059035046a0a840108eb7007204ac86084e10eae01642d18931125a46544d3861928c5016600f903521823c34072805902ae42241358fbf0472123c35390c884d7007c81a90c10eae3c3427080e50e2a09ac28185d10bbe265a135d4a9178d016600f90c10eae13840728059054201f438f88d88257007c786800b206a008475b80e51f1200e402c82350256052c03e88db120201a4455812fad9e42da095c01f1e1a002c81a80211d6e03947c48039046a027c09588ab216e19740ab90890df6007c00590351e1a008475b8235115642dc1ae820b219104ae00f903500b21c5403488ff1202466c49789370b460fec7df4069803e1fbc0db90c9227e42da010c01f001640d478680210e8604ac0348fbf0cfe04bc060c01f00860302095c01f02560084021800b046a40d47c4826b21920c941568094864b007c328847d0952520c32d881b216d0ab600f87d900863e2411a80a1006603e40a581191e9a00f4b69803d2c122412135c01f0f2a088447d90d48257007c010800b046a40d43ec8f0d1f121c5486087a101da007c3a180a10cb6511409580692dc23efa095c01f216e19740208043006603e4095814b023247347a6412b80861b0404a4021803e010c00590351e1a1c5401090c101da13843ab8bc7229e14143b5847923c20252010c01f0086002c786903505423e2438a8021041a01a443c812b09ba42dc49981b68257007c060c82b0469008600f800b046a40d47868f890e2a3efc03089370cfe24344808021003e40d40db90b7227e12a4b5a887908d206b44a0402191564b9485b400b803e3c340058eb7004209bc7fc91eb1236464400f82050e5501fe10f90c88043007c38a800b1d6e0bbc7868f891c5a38c410d807f040a087c84490c122663efc86496a100c20acc32886c70d9a4014a378ff904d61684403880d090e120c0e181d51122248c4b590d3216e0c140bb812b06be19b40108b9280ff007c0058eb71e1a3e2410f90c9040a19447df89a509ba0c9485b400b80f2007c7868eb701c6007c7c480391e1a016438a864f00fe1dec06082ad00160c244aa87970c99002e00f828d057a0aec855800b1f7d0ab600f87528183007c7868ff9055a02647c4803900b21ed439b80c11f7e239c10391952da643223dac01f09b61384538879b21811dee00f826f1ff2247c3a9c4db09c243043cd854680ff16cc04f807f003e00e438a81572112087410190c90c9a3efc3288955179e51fa03fc01f0072016438a828d060a0c0c0ab9089043a080c864864d1f7e447c48988df00fe11f424690b711563fe42a2809909b61cda327c01f111616cc04f8715003e4354445928d2846055c9929089216e087410190c91f7e16ac327473780c20acc87c472ba8fe3efa005d47f0322244c474800a87f721e410583fa8df7524c7df46e9910e42aa373c42b21551a9e00f86a68d7f19843a946b9910e435235bc05d053637da32cd1271115193600f90d121824324899848f0cee194498d869d1f7e272c10188df12d24222307c05511ea22bc462422b84123efa0eec01f00f243240ee867d0c9e447c11590b7122a01544d4847d06821a7432690d2865b3efc14d832d1309158e3bd8791111d138e00f84e28aa7007c45382548a83007c2aa88a703861b5c3044537803e109c00d85fd106e22c40b788750e56252c410401b8bfa006c2ed86d30dfe58b402181710da232242768cd68037007c2fe818d00961b5400d86ff0da21bec4d784ed27f110fe2c186d112ce0804647401ba526006a21cc01f2cc9006e37f86d30c7e17f421c8171134a1c7400d86e6887310e48398cd68873007c37f86fb0da617f43b58439009a10fc714962c887f10e402686fb0da61bfc3b585fd087e176cb16443f8dae339c0098aaa88731bec36986d50dfe1b5c3b585fd0a6e10e40c1855310f510e600f84390a6e1bec36986d50c561bfc36b843f0ed618ec2fe80d310ca15045538553897e0974086454186aa0d4c0bb88028a6f007c37d86d30daa) (ReplayFast.packedGroup 6 0x4362041c01f0bee589c0bb93a126ce074c183823480d316cc1574047834e09cc010801f117217dc94285b328464c9491790bc807b245c0de4021803e22e44e385b304e6245c0de889f05bd002e00f800b21a200f401085f704e622e448b96270e621a4486a80dd008d00be2fb86908043007c017800b21a201a4010889f0d71008600f8069005e020c010800b21a22f6c45186b880d3007c01e80830bee0084034869117bd01a600f802f007a17dc010800b21a21a444438bdd11524352017c01f007a17dc01090ab0d2200bc0538069170a10042048405174e2d6c2078b96814f007c01790ab0106008400590d117b6541ca7f903509465702034c01f2156227c034402f803e00f42d985f70d2242ac0418021001643440ac802f21aa10b481a82c12b822e9444f8ba6805f007c01790aa8107245c01e4069805e4352023c0bd1e1900f600f800b21a2222c374802f803e002c868842b085240d48448785005e0c2410e821b0406083c8648eb71f7e3e2433e805d007220c432888ff17a2466c20281e6805f007c21590350042002c868828d059a0b1c1608f0d1f7e3fe40c88061013200bc05f88e711ca46441b089b70466187c1ff81ea805f007c00590d10f0a255c786830905823fe404c82c71f7e0184146802108aa02fc33e88e72192464410e80688043007c0109035005e007c00590d1007a011c445807d8f064f72034c30f2111011e00f8021206a00bc00f803d004240d43ec800b21a213dc02381930f7a03bc17096cb1d6d011e00f803d0016434427b8021206a0274a3480ef1d6d00f600f8021137a40d2017c0e91e19008600f800b21a200840178f0d01d6038c8608eb70f0e086c1849089059610a4855402f803e008400590d109ae255c3c2865880430c1c00f80211f7e002c868802f1d6e00f486080eb1e1a087c864867d04fa3e2432882cd00ca574c0c793fb0086086ca2189091352011c85b806908fa14bc29692c511965bb40554069803e422486490c101d63c34021800b21a21a7434f85310eca224c86a90d30cda37b403492c52ee24c8a034c0932a3a33dc4439700808f1944243859b0a521a7201ec01f04fa002c86884a31ff200f4786801f0ab63e2201ec065059a13dc9fd402f803e002c8688e2f01e2038c8608f0d0f0e4f746fc8a9d2519008600f800b21a2081475b80211d9a038c7864021803e08144258eb68017007c010802f007a3adc81a80ef00161c5410b81fd10f23efc14d81dc807b007c75b903501de42240ab803b9912027a017c00b03a6002c2ce801f004200bc005803b03fe3efa01dc01f1e1a40d47fc82950d9a002c38a867f2d22245410c894f10f21c6a017c00b04ea007c0058021206a1c5410c90c910f219dc10a81ff21123efc01d8f0d005e434c19c89c323360a5c14390ab20da0f2c3e2402f803e002c02382192192085484481ff1f7e00ec78680a700ca00bc14d867706960cd4836919d050251a448a84db0e5900ee00f829b0cee002c186890d122a46bc4d4894f0672434c1a58f4d066a41b41ad80fd0622188c38d4021801659a400f8ff9003e002c02680211d6e083c10981fb211223847df815700ba0a9c0f3891311be00f404f807d0106595c01d847d128642da01ec01f01c63c3404e817b04f90086108800b803e00f411a8021001638bc05c810b00d23efc08080b112e904061f584f310ee05e46d3810103124672034c01f021602e400580691d6e04bcaf24069803e00f481a80211f1226148d28068825f007c01e80b90216002c3ec9035085642ac14d867f046a00847c48e2f00ca05acb6584db09e6040426e8189216e46740db83cb11fe5aa44d386c70e45042e00f803d046a40d400582d50dcd02e600f800b007a027411a90351f1201fc85b804102160b447df865b1d6e03bc35b80b902f5042e00f8f89001601fc85b8041046a40d420589a52ba6103c38889af0cb63efc05c8eb701de1ada080c0a7032a0f3c380403d803e040401e8eb70042002c7c487151c5e0274085806904de23fc4848ff913521e8c7df81c100de081c15188772192194433b8203060e422409790d502ce1a7c400889321a605f4b4f886710be53cc636944c82fb007c86a860b14d21b3a0b3c01f013a11f424690b7009e118c530854a825f007c2d5875e8217007c1848955111614f44bb4101803e3e2401e8eb700720084005828d058a3efca48890d120201a4097807f809e26ba01ec01f00fe002c01e809d00b3010c0bd403d803e3e2432881cb11fe08147df87a302f9008600f80211d6e00f410d801f00423adc01e822b003e002c86080211d6e00f481a875704423e248648043013a0a6c1d292c508fa05ec148403d803e002c0108eb7211201947c480591e9a0c7401e810102160794b6a88f121a6197485b84ab28aa01249658567005e04dc0b341e5803e008475b800b1f123d3401e890511e642840b5801f11ba3d32085c01f02023e2402c8f4d007a002c0108eb700ca430438a90c92266194433b96d3120a24241aa88f313521a7423e8487216e01243368467259600bc2ac814b01f2042a080c01f1f1201647a6803d063a002c0108eb721821c54021816b01f20ab486491330ca219dcb69890512120d5447989a90d3a11f424392c5216e052c33684670ab2042a02cc01f2112008475b80592192))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4023405b8d6a1c144054047803e0c1411a82d101421cc43d08227044a010c0328ca08003007c0038305046a1cc4146802103c21d0c0058047059e017c00090371e1e3f04402805b219603a4a2f405b803e1b0435a8795218603ec26692e32171000600f87430d92016c77b8ee71dde0994000405b803e1b243a1805b1f623d6413280831f761e54470871b134e2482041c0ed09c226b4180405f803e43647888fc500b701844e04047803e001c39883050fb208d405082eb03de011c44b858d0afe008499f868e80a34cfc3d34047803e174c2f08a690319001e00f8021008e01643ec82350142017c02883671086016c0588177015a427c04180a7012a471423186b5000e1e0c66b85b701261acc31e4007803e078400340a7803e078444384332055025600f80590042078404a8007853a001a04ac01f00b201441b387d926ba1df404a8673066e0cac0c0899e812b007c9ae831f2d59020e20b884080b71c9406e80bd082e1df435a85e480a3007c0238059046a020c05e87a100a2008402f80a10fb21d0c00580b10a8611f404a80a70952016c05c8f871dce39e418983f88173007c05c8f0b0f923ad205cc01f0cae1b2433b83f9138627144d389010e36518c501405b803e3dc4819805b1d2d029e00f847d0016029c7b8902f206606dc9f883f8814f007c36480b90542029c7c3867714fa0fe205cc01f01723b9a05ed6cb105102e600f94851e15029e9af82a11265025600f847d219640dc7c580952d96022c2548f0f006642e435681b7041223fc7e0919b0619025600f8f8b206e089c75c899114ca00e4787890711be0e22041c01f00a2008402c805f046a1f64023800b0d821c142a180ad2ebe020c71990c31f16435c85c887b099a1cd422c4083803e1b0402c805f2ebe011c11a80ad0fb21c1405087430016020c04a902f1c4e42cc43d8da306a6191caa580dd2d6210744ed4095803e1b04baf8095099a06dc8628e29120a21ec479835306aa3d2418582210aba3a9c0a88510812b007c7c284cd1f05020e00f86c901063e346e98f851f06194c43d94951e521d644e94083803e195c37b89d3232a2a040db96d91c4e21ea028c05900a201d645a954680a3007c0238059046a017c056838b014201440b8857104a61b7c84f95b080a3007c0238059046a008402f80ad071602c405087d900ea094c4218177213e0c6400f8059046a008402f92d1016202843ec808319ae15cc0bf805081075a9404b4075ab620c5466b405f803e08d4050825114de1ffc4a88983049e1c0c4b8862b0c7600ac533909f0fd10166183825100b2128c02f4059803e0c1c1288047004207843a187c30f0a22c445a969f0f2e0a943328059086d01ae00f81ba80b3007c33b800b0d9225dc0d784e12d421c644ec827707f211f424784872b8a14ac1028fb8808f007c01081e10e5e011c91b8059060e09444a5801d2b8a017c3e181af116222d4b4f87972812010c00f8665001614ac01a80e70499017e05081d512a2260c381802b0c5618ec84f897110721fa202cc01f008e48dc39780210fb208d4050805900d61584421805f266e452c2bf85890ff61fdc28295e72d6618243ca85d112a24fcc4c382270652503c00c856d06564c9a02fc01f0042011c02c82350fb248dc397805f0b121fec3fb88852d66182435a943680bf0284035872f12e248d491b968500be1414af387950ba2175c4a88227045a01d4039858f07de057ca9185ba80eb335c08c83ee80bf1cbc050806b2d0a0f2c1e68561246a48dc2be858b0b0611dc23c8075271e089c35a87950f6e140c02f875a80d71cbc12991a70dbe5acc281858908f2223c3d58795044e08b41b995ec80b3007c11a80a1246e1cbc021865b00b2094c8d386df2d6615f42c4858308f21eac43d8095079204f202cc01f046a1f64397805904421e7c03583cb06524cdc1f785890ba2579a035c01f02ee1cbc4b8923726ba020c442803300d6021caf385d7081a2a8a041c025012a0464aa74059848a210c2b0872f12e20e2c91b89870c5e28cc44b83cb069e0d3494e86352d4e1e54282940908f2044404a4047803e1cbc04e8047060e1f6411a8059010615c4af040838ac2029c18395e90106089a053c843289a105c33c4083848a210c04e872f0d521ad4408862f0c121e5476988972eca0f341e5805f8ba24b3c8ab4059803e011c1838235013a1cbca6e91a700b2579443b9765044e1e54682898e80b3007c0238307046a5aa431991a729ba076c39780d1259207e400f872f01a22ba43638307046a100c3ec84db004207843a1800b016205c41c5846f08ca427c2ab95b109de21ec1d28095044e01640418795000e436475e805f1f89020e00f8eb321863eec02f903080b3007c02c80a701e6020c2508008814f007c0a78f708107007c079805f1175016600f8eb91d0639e474b8eb1099a0322023c01f013a1cbc26d802103c21d0c005804708160a9411a87c30d921e6c3cb8665086e19dc38c89d904ee0fe424780590a55011e04e84e3274a05ea017c01f005d008613985b3007a007c45c80211c7238ec71b85f7250a271c2d982732c4e002c023809f072a423c0348b5b169e2d445a686f30a1611b48638083014e149c738869307262d22053c01f169603745a38f11080242c421083731f8a0a64159903b0f0e) (q (ReplayFast.packedGroup 6 0x1a660d982428d2b090c66181ab036221145f4469183662ed233ac1b1048517fe30388390ce617fc64f46738356090a332c1ab193918761c78c42848718746948aeb0cca090c64c461d8c3a199464c461d95d618740c383468c3b19d46ac83ad0ce60474b83861d1aad19ce3398bae8d1f0f84a7882f52c4919d65d796c90ce706b4620418782824c3408d81868ccb069c5d7465981622aca329cb4d0ca606cc64c46538b661cea2ffc6190bfe193e3238c988c9b06c45f4464783662d3230cc5ff0c3204741df82830c3a191c0d98b888c8f187c311c1b31731187e3f6839109265e1a30ecd291a3a5b1c6a846198bfe186490f8d1d0362307230cc17107221fb43038619092610346a881b1187d186669481b11859181e19382428bff571c2ff82fd0c03064c083804b0bee487c3008d1b158e472435d88c70ff2345a300c193020e0e5444f93c9273117fe2d99363113e30fc5f487bf0326041c8e486a3243e27dcb038c1c8bcf1bcc00545e585ea4d1a2e3c78f0d110dce0d48373091e158401a45c582ee575a2e1c7670c8916fe4488a9a8b7b550c5ec45bb82e221022d5c2d31535168e0ef85b9104916860258846889b06b423442958ba6178448c40bd889a55e202dc05b012b168404a80bd0529025604a85bc8b430cf404a90648ae73ba41348f1881e7002c079874505350e7e2b9839e803f007c4a24035803e00d22cdc01f0d85166600f88e28b23007c2df4577803e22b21c2c01f070915d600f89108987007c261439f803e0e7a2b9c01f0b550a9600f82a48267007c0994571803e19d2242c01f090915b600f87d88757007c1d54367803e0d9a2b3c01f1515158600f85e68ab3007c5374419803e10620d1c01f03450d4600f83508a9f007c34a4543803e24fa29ec01f29bd14de00f8a6c8a63007c53f452b803e24d2293c01f0a55145e00f85fe8a27007c2894511803e26ea285c01f0aed140e00f8a5689df007c33244e1803e29c226fc01f132d113600f844c89b7007c3d944a1803e164224fc01f114d120e00f899c88f3007c4504467803e23f222cc01f1b7d0c9e00f832681c3007c0704349803e0d22220c01f0c0d10de00f87c28867007c3e0442d803e1dd2215c01f0f39102e00f95c08813007c2e14405803e1bd2201c01f20790fee00f93a087d7007c47043d9803e45221e8c01f190106a600f81a8879f007c7a043cd803e44ca1e4c01f1fc106be00f81ae8727007c8154389803e41f21bec01f28750dce00f8fd886bf007c7b9435d803e25ea19cc01f26b90cde00f891c865b007c7154329803e3ef2192c01f1f0d0c7e00f8fc2863b007c85d431b803e3c1a18ac01f21050c4e00f8eb08623007c7f9430f803e40ba186c01f21690c2e00f8fb88603007c85942eb803e389a170c01f1e110b2600f90b88567007c71942af803e430a156c01f206d0a8600f8eb8853f007c86b429d803e432a14dc01f21b10a6600f8f0e852f007c7e04295803e3e3a148c01f1f150a1e00f8f5e8503007c7c14279803e3d1a13bc01f1e6d09ae00f906a84cf007c6ff4265803e40b212ec01f1c51096600f90a6849b007c771424b803e3d42122c01f1cdd08e600f8ea4846b007c6cf4233803e407a115c01f1d5d089600f90be8433007c75a4217803e40ca106c01f219907fe00f908683fb007c81c41eb803e3aea0f3c01f1f61079600f8f7083c3007c81841dd803e3eea0edc01f1f09072e00f8eb28377007c7a54195803e3bba0c8c01f1f69063600f8e828303007c796417f803e42120bec01f1d2d05e600f8f0a82df007c7734167803e0f620afc01f1fe9053e00f8ef2827b007c7fe412f803e3f52096c01f1d15044600f8e5e8217007c8104101803e3aa207ec01f1ded03ee00f90c681e7007c86740ed803e3f12075c01f1d79032600f8f10817f007c81d40bd84ca002a05cc0b904b23a7a05cc26104ce3a1a053c75512a50256133831a81073bec1308ef080eb007c85f900b04ba3e6a032c179038225d4358405f8fbe0b240bc405b803e3de48da937927650146415804b242500f645c80750dca016c2fb920b0b66027c13986052c4e245ca11800908c216640418e7126f21cc40968051012a00f45e08bb516b62f7c02f8496807b002448b85f7241609cc01e889f16b22efc5d98441174900f600489170bee482c1398605007a1efc0324095ab261ebc3d6963a8107007c00489170dca027c1398605037a0e54149889f010657c442183270b8a29541f296010dfa104c18f862f0fd21f72041c9170bee482c13981bd00120a4c3df889f08c2181403295930f5e1eb42fb8c7c80cb007c86d90fd07c201946464075a84601d2032c065173501d62d9809f04e6127c004854f0042245cb13805b0bee482c2d9809f04e618142f6806916b22d445a68b5b113e1804260846d0a16171c1f08575169657c42e24065831606f202dc01f0bee016c348405f8a161304236854f0bda114c125405b84e6589c41c805b09be05bc1828cda80b720e413987310a6d01463028bc914722edc13984df16a2062c5e54047803e28f47d84007803e09e2000c01f0042001c398830500ea1f6411a80a100020b4416a8993008e09444389291112e15fc2c6805b0d6a1fa42fd933900a1016e00f82350cb6089a023c01f060a08d416a82d10fb21cc4120805b044e) (ReplayFast.packedGroup 6 0xc9ca968a2c815316cc04f8001072a00f45ab889b143a00240548159039a08ba0acc09f072a00f45ab889b143a2d2c0ac8b470802131a03bc06905ba01dc14986ed169e0bc6054861a80ef0f8403b8b4a8527169c2a888490bee00f4005856b05262d2c0b88ce885270a4c16ec07714390a4e000889f0b66027c1ca803d0152186c0ac8b472e5a1004a8c955a826302a42b3861b0b660a4a054c5b3013e051c05482dd0002051c054813107fa0bc4208841b08d5131e5a5972d07c25894a96446b800222a42d9809f072a06945a58b470d1e2d3a178c13105e210842fb85b3013e11ac00485a7024e53aca1195c70e26153c35884a7095207bc18181d3044d11ae1ca81a508d50bc6a9180090b6622a404f8395034a08be5a49681279104c62d9809f007a0da2054c5b3013e00041ca8147007a107420b8125001202a45c98ba32dae2f72054c1250012064c083841f082e10742d9809f00020e540a383fd0bee22a417880a92516009c47c8bc08153064c00083fd0b66027c1ca841d082e107c083812500120bc40a388a9174e2e145cb811502621fb401e95310096221c44088850152161cb2f917108de2f2c38b8e090566385c4e683b7021902a60c98115009605c42fb9125108e207c23780a91796163c11784578b5e009a092c1930bee15442d3942311022214892812485e322a48e493c9133627f45c3895b07c2110a117c5c90a2a11b40049629092106f619887f309d9051e2d98bb9007a115c2d9809f00020e5401786e506621ee45dc88b30bee00f445481a509da4a2c89393950e2a14249254001800216cc1178147083a06f20a3c0010b66027c523861b028d08be0008a4705e208bc1a4c4170c3505662b3815885e32e545d2822f07fe00042d9809f071e00f42b08a470c362ee420f8bdf17062efc451868e845f00042d981bc800344c45eb81b1000208bc2f38bdb013e0e2c14185ff17bd000611785e717b600041c58bde8003181c5d2883517ae24a411785e717b6291c0d8809f023a04e40048bbf0b260004005966708261bf4508862f136a4b84acc84d9179216dc67289d6800308bc2f38bdb0dca074c000422f8bce2f6c5eb82f10e4e131c3008ba50362027c8989255261a41143e28b83069208bc44288810ac600041088c888c03180404f8283226118660d8809e8c0306c45eb45e78e86179a2ffc3e11749179e5eb8bdb225e06c40b8809f066e0a0c0048ba50b260bc45ef83e10c4a2efa178cbd7225e06c4b64809e8047070400c802300de2102117c3df045e0bc40974567805e0cc433388b323fa1dfc8b04561922e2f6a2a2c3ad06b9095e2b385610706095c09645359252119a28dc3e500150dce1b98481896e009a235cb492dae2d2a21ec631037e10f21f4d20719ad0efe0498026867f074c11642438c8220fa059c3952e45009e013824304e602cc50d8027048609cc33a4243867e194a059c33f0b66090c323802719860cfc05996c9077e34bc30c8d2c877f009cb6483e9077e04742d98243198606cc5d9861f17110fa62d986910485009e19f80b3004e34ac64d846b1ab60fa45c987ed07221204234811d1aa6124cb648d5c8903009c29a446b922e090c01389f9004e0cfcb838c9a87d30cfc013921f19350cfe013833f0ce616cc235433f8ce6069c01e40b381660cfa1a2c68905fb0f942f340b385fa009c2d9846901661f3445b42fd81661f3401e81a70ca502ce05982fd0166009c19f86050b6611a448b838b1886311444f86e2867f02cc01382431be6090c05985ff0d2a1992059c417108602ca0dac0af0ad102ce1fb861b24aa009c05984690bfe280462140b387ee186c33a4027836a19d40da80270166105c17e40b3836a02cc30d82fc836b009c05981b5082e186c0da8027082e495450d41b58c9a2d345f485b30d31009e01381b5185a06b45cc41b5804e16cc31182428167009c1938ad2804f193c3a183ad090202cc12185b3122e064c02581b5068a0fa474480270d460c244c183df067e042a1f4c4810166090c5dc89170b662bd452f8af12b8e1802013c64f0166090c2d98917068a12045dc802707c21a9a1a2c3910c39009e0da800b090202cc121819300963a2435180af0bee16cc0138171075a0d1413e85450a36040432b8057807229a402b8ac3035a0fa22a2c19300961d0c05788470c36087453480d10a8a449c44383cc868b099c0858701067f0cfc54d41b5890202cc1218bb90b66009c0c9804b122e0d143a195bb0d1256e414282890aea3a240da82268167120405982ff0d464114510469b815e1442059c69b0c9e0ffc05981b3176a2ecc1c887ed128d02ce24096c9036606c4059469b890206c40d99707166912063268b4d0d3219342d984808c9f0d145c48699068a16cc35a8c1c8c9b06ac12185b3122e1934454869a8c9b090c48b85b3031e069437140878a563224b2c8086868b0d1432696dd243e193c24046b78dda002a327d21f0b66193a326c6b70d72487c64e82430746193235cc917243e327235bc673122e16cc34d46a385fe0bd45bb43458d461adc93c8d090b6612040d285b3034e0d12351c6a3188a16cc35b4087810e189a35bd21f048606cc0d58b4c8d6b06b45c446b18dde0f942e3800a8d4f3114351c1ad17691a6e0d28c4285fb069417e4255907a05dc2fe82551231))) (q (ReplayFast.packedGroup 6 0xa840e587d70221008645c96270b6617dc05a920b004e00f4010848b08c100f618280dd000206143a1803508ce00f43c98787001601a40c7807b070205e4246831a831f08644b18110830b06143c68020830b1e5c49480eb0f2e24a43cc80fb02ff03c4000415382a631220bac6410a0d05a633e93ea82b3230c0abc83709e9052e0078ce8828f051c0dd40ad82363fba055c0ab0159051e186855d041905160d6846914c61bb453a41358e264c12098c7450542042e071829881eb086407181788167123418740ad83c203c40be40ab81ea03bc0e5409f87ca00ee09a81a5007501f63a58745042d01a615082c9091a0a7201ec18d061612341944035896e00d4013403b98ca06ac5fb40178b5e185a007ca9b0a2221842f14001807600041cb8146800300ec00081770bfa246402581f3240e04540078cd68013123401340018002027c08d803b0bfa24642ed88372cb20614043962d038a073a000c0092cd20002004c03d02b200ec0ab88b10002002400b88370bfa58aa00bc201021a597c3b5854b1c220edc12e40098002052c0b8803b02b2055c458803d106e17f420e814525aa4b2491189f500fa08043b581688003056401d81571162068400b83090012000413f814a802f02b40a58171007620dc2fe80170aa602bc0a58009000200ec0258174802f480401d400982b204c2000c0ad029605c401d815902ae22c401e88370bfa113c2a38001153606a437f9331021a09740b483b7083a597c7084001807605640ab88b10a8e113c0d080ad029605c40c7810b00020e5441b85fd061200240af81db02fe087410d8203044a072c0ee87ef0cfa115447f82e10f460abc12e84fa801300ec0ac8157116206842a3844f015a052c0858001072a00f441b8243002e221c20e8069036202ac5dd8b91178a1c5c1f1900f00120edc1dc83bb103224f4059406982b201a200bd141002d090e01d815902ae22c42a3844f034202b408580011132169401e840107660ed41d88b7916fe2dec6f7932a802f0c247c890911ffe087410d8203076e438400b8fc720e2194433e950106460d5c5e841a1815a052c0b881590076055c458803d106e17f4a7c841f089e151c0b485e3034209641ef83030d35068601d814b007a02b420f815902ae22c4a7c844f0a8e06840af83bd04d607140d141a187be0ec421183031fad05a60868e3d07620972056c14b02e200ec0ac81571162042c41b85fd02d253e420f80ad0342178c2c282d882d3052c0b8803b106e17f48d385e302d2090c49c8558848700ec41b814b02e217f48d385e30386042c000815902ae22c41ca91b509ea02bc058891902ea0d0c22785471c3d05a601d815902ae22c4184826e8297052c66b81598216051c01d4157807617f429e883724ea199c0a587f5003646ec66b803b0bfa20dc93a87d30a7a199c0988243007617f40b88a07106e49441c587670a7a1bfc01e844f0a8e4f2c726832324920e22098c1b1147d00f6098809f02ae000448b803c82af04c404f803b1002051c01e41318b662e8401d81ab2d922d2a085cd230075026eab1802680d306c45bf403d83622e8201dc03b034a00f4098803b0296335c48b809b000100f601d813103622d5448b803c8077027c01d8157000100ee085813100765b74034809b169501a6034813100765b745a487ed072220d41f0849307e627ca0abccc303be16cc098803b2e0a044c09d8659068a5b12085c5b3021600043f885b91986046c97981130086055a085c1310b662d54b6e803a8117022c013406980d204c41d1810b19ad055e51f803b02d224642e7806717760d1432c410b922e01a2054cd850b5901de0ab810a80d304c401d8001113e0564302834724c6002483987bf004e2c34b62403d807a00ec098836900d201dc05442f1ae0a044c09d8658826300ec098891705e104c601d8131066e181c1a48ba107860f8449483ff147e041c08d8123013e0e3c9e480010f4e2dfc1fa80ab0d1e2eea1a4c19317420d2404f811d22b20024b63800086930ffc0b8814b071e0d2400087ed09262a321a4c19307c20d241fac8b5074e04ca1a4c3e1125228fc05583491426256c2219517155e02c43d3434992524f3c5dd4337866e1862193c1711232174c20b832709c6102444a4337826200ec141811d0012046c4f885d122b200041c887ed0f7e187c5ce8b9b0a3e1494301802713ae2e8a178c171031e10340544131a43e28a4098809f03622e4448b82f0826304c45c381710b661d9c5c585b317220cdc004859300760f843128b93198600043df8b0d20e6009a098c13103620a0c04f4131881e28a41a48b90807704c43b3803b07f6027c0988bd90b7a04740048bc108224c3408d886f008616dc4d780272b1a0fd2208c03b07f6027c09885bd0272058499f403b80760fee09881b117b104c648b8130839b11c4013415982b22f64b6e921f16a905662d9809f034a487c50e81588137026c04f81b103990b760bb83fa839b0c9c0ac8bd92dba181c5aa4159900204c417881592dba02a204dc177100216cc14183370e4e002429581cd0ba21a1caca87ed072206ac2de8acb169e1efc229942b0d1a026c01389d716ad04c6525813085274a2c013422f8dde146a0acc03d02b22d5ca91807682b35b7400040a9800200240548193020e47244638a0d05e2) (q (ReplayFast.packedGroup 6 0x7b416182c5020208ac1eb81110646026411c845906b2005209ec12f002e00f4072813102a6038433381eb124e1a2418980410cba0634114813d028f524c088413d803a0034424803d062611fc4d783d7009609144678803047104c601e8313008219740a9800d043a081c080818d292623c408888ff08fe466c894822a825f005c01e812f006a03940a9800d026219740008309040e0a34078803902aa0772098c17f060104be00b815301ca00f4006830901f20004070828d0cce04bc186813104f2012c4d780e3063504c618e81072daa23fc8cd911f0616080c1aa412f81ca005c00680f902a60384333864906120a34344812f007204c408395a1027a018c10686772da623fc484919b1352447c34e869f063e1d34400820305f210ea09ec15301c21a2409795a10cce000407c803d08fa01ec246854b028e16cc0c981a717dd04c600080f90262009c24681bb009626bc07a4131801a03e401e8153019206ec070864906120a3401c80ed049a0b141e2818081db038c00040c9803a269449280f9009600cc4d780a327f216bc94684b90b0604c2031c0632da9005e072803d001a002c29382a504be005c09e80c900022554082828d0072002c32b82c502aa01aa064c00b04be003401e8527002e04f4188803502be1e5c2668207061201ac146836e802f226449480c9029e005c01340c980161d1c4948899000203b4013853f0192041400040ed800201ec07687990b6611a2072c3830522058c0008105007a0a040b18179001a0e0c072821d0a2611fc21484da81cb002c3cc879703b610dc299892901ca05ba0bcc03d0502058c00582870706003401a83870a12123433b8745004e0fe44e189a702f214fc20c41798d9a0c24146871a82c700f41408383001a054c0b18035064a1a242468001124a009c9f680e3134a05bc23f89af0096285c0d194750a72335a0b1c17f01f2076a0aad4af2921054e01e800d0f261e3401a410f83f6083c10980b5021d04ce07880e305c100f6027894b134a189c3b1803c821f0084099403d809e26bc4158001007a0426293810581c606ba03bc83702a9016e2b788c2807b19a4006803d01c21e4c3c68a84807b235c334800d0936126401e80e0801b003403b94b90aa219a446b804f01c204141c2810900b61b04542405b801a01dc02d88d6821319a454784750c4e2812082c00d00ee235cab194b8815712e40134077800201dc05540e5813a589c13989a501b101de000800d00ee03e407280b3061e009c02d800d01f2085c0f2817d0d12006c8dd866703fa04140bd804b0c4209da082c001013a101207cc65f0f1603868dd801b0d1101de006804d0cd605ec03b878b237610fcb394077801a01340bd866b000203940598267004e59cc02dc78f0a7e016a006c1050002140c0778559153603e403b827701c2140c0f280390002043c48288f3021208ccb61807b001904260008da7080a19e4b80871080ef02840008189080a0b440b6400d83ca00e413b810f120a23cc105800b03ca195c01c842b00ee21b40068108821f002cb2681e481c3002c54d80f904da0ab445581e50cae140c01c80b30d56038207cca9b1156054c01380b30a06079c050895f0002009c03d827700ba079401c8a9b0016593c47f8905233623cc08796c30212100c11980f90cc21ec40fb82ad0cfe52440f4828d05620d5c4ed835e82a7140c0f3805d0016079401c8a9b014211f40bd804b04ee593c48388df286504860a981b10241053e188848902bd04be2fa8869007d03ae11a82eb091a0cb2072c0eb01de08d40728689003609548dd91b50cd6095a075c0eb2c4e09cc4d29475080903ae494803501de03ac3c780e58016140c12d804d105604b2064c9a5135e17dc2d9804b08d2064c03d94752c2a009a02dc00112520cf4075805b01ca16740644059851a0c243c98058808f011c07a40fd800602d407e827d00260134098800b0dde083c0bd814f106e09f402680130262002c184827d0dde1bc400080f5034e04bc5118ca6829f23dcb1685f70bfa058c1e341318b8e2a7c430962c825f04c400040fd8006167413e40478e8a0a8414b946d0591000e05a814f044e09d4144800b00fa05e40be821703ce04bc02e867d0d96446407e8887008e099488f890d12260d8446f949712ba000c1de8233066609dc6fc847d286505e60a782270512002c000875d01de08620a7c227020b00042ce840480fb01f4156875d053902d605a879b044e000405a879b009a1f1c20240b382fa02cc10b40ed8896123418840b5807a00d4000850b009e027405a870b037e19c43d0805511ea50342d484bb2d46162c23a8173022e5ac408288170f621ca205ac227007b00d4183803d009e01549a6929504a100f601a8307007a23d4a5c95a904a100f62d489ed006a117422d8551060e252c0bd8a8f0c524492010c3050e860e340c28021000203b401a814f0f0a1e440058307045223d402a93970b5211f4359817912ee00f405a80e7053105e60e581dd055e08941fc864b13865d5c8cd815f28fe411c170414f800224a407580f101f503b60108929030a0e343cd87930f0e15c407580ed00160a6c02e867d0452053c1fc89c31396466c46f948b2eb20d6c12583330881053e23e80550a6902d600080e7032a05e43258237009e56ac0a7403d831a) (ReplayFast.packedGroup 6 0x2075c495000103960d6800081ab22e489340c998ca0f8461a40c5834e20b2060c0c101de038c77e40c19cd203a475040b581de038c77f40a592be484a03dc30703a60d72038c305084e074c3548097104100562db8026802301c431f8a9b002a0d4400880e50da6526432c85570daa006c2f185f7213e21ec05880af00f60b6c2b4820919ae5c840fa407b80f601c4319863f0c762a6c00a882706a2004407286d3293219642ab86d50bc617dc315887b015e0294a348cd70c2a54a42a540a580f601c4319863f0c762a6c00a882706a2004407286d3293219642ab86d50bc617dc3b380b10c562a3c06a844f0a8e404488490f71f3e3f2c51281b680f701c431f83510022039454d86d3002a526432c85570daa006c319863b104e178c2fb88c327360b6c03d80a480e318cc31f863b1536005441383510022039436994990cb2155c36a801b0bc617dc3b3887b000202c405782e7108e4fe454b820900e2230cb908cd680e33c740749058802301c454d86d50da600440c4801503060004058835110f6155c0868975016a030411a40b581de376c6e7812b1c1101c6008863f1536005436986d506a20b9c43d855703de1962008c015000218fc319863b1536209c36a835100e217dc00893f9152e001403ecc9701de3be2008c6330c7e18ec54d8015104e01c4058862b015e006c008807d0b464ca446894be802318cc31f863b1536005441385f70baa000405880af103e03540cd844f0a8e0b6c008407d80e217dc66b4071802a02c4057863f0c6618ec54d8827003602d436a8351123205cc0b885c50c4e01c406288c30b46335a038c0150c7e18cc31d8a9b104e006c315807d00e2245c93983532b761fa42d78135227e4c3a03ec35103de0b9a00aca9b00361b4c36a83510c7e18cc315854110f603240c985b30bee24640728015155a01f2072c0432932189a064ca9b0da618ac31985410daa21ec2f780b506a218ec31f801d064603240b582e704120d32064ca9b0036095c00080f10352171c2e140c58ece02c432c80cd2932151c2278ed50ece00042a3844f01de4162060c4350d0902d631d86330c5618fc42d401195361b4c36a8351000a03bc70190571fae3dd47d9887b0072234c3d18a591e7600444774097953600ac120407b903a208c356402b8ab22a6c0508099018200ac2fe807b018a05c404b407b953602842ac802b0bfa05b41ec856d04924a84410402b819202d408d80c10132156454d80a12a464bcc994807b07820d44ad8802b04a20f2c2e540c9816a030404c8a9b0b7e4bcc45594412b6209440ac8767012902d6060800901320f941e34099934a2a6c050856d14d2064c2fb85b300022464abc86270086002428180ef0aee05441ef837880fb0f94a8a407b953602842df83c1049d00ae4a8802b13061c0c127840d14ce21ecad8835280d712dc0138a9100d609a4452406b9d9e43d2030c4b7004e3c5c24784871cc1011e1908480807b215c013402180fa002a00bc2cf09c90036825848d20a50026023800d002e00f4109803503f6083c08780210a7e040418a800903fd011e00b800d041e01846448469079e005c1a5804680c301ac030800d002e00f4109803503f603f40794047802e0ccc023806b001601840068017007a084c0fd820f06260a84080818d043207ac11c84470caa0fac3648745037220340ad4047802e003401e821306120a34035800b03f6083c023807b08fe10a423c407b801a00f400b82130002038c035800b03f6032407a946d063501ae00b866b02a60382030c03d001a005c10980350f0e0184335896e80c3003401e8017042600d43c3830905960a3426b84a303f6083c00584c300d60c4c0968101031a0864365809900c251cc486836112c208ec22c8335066607ac122880d23a61bc4675406b801a005c01e8213006a07ec26b878706120a34251800b01da130a02cc0a309e1011e0ff831528da064200bc03d001a005c02382c7040e00d43c38308808f011c006801709461e0402c85270002255c08240598cbe25ba023c00d002e00f401a87870612011c344896f0cce1cfc1988546808f00f401a800d00b2005c251800b0a4e0e1c035946d0502097c1884017807a003400a8017006a01ec02c8047016a0afc184407b801a005415d820303aa260c319882b134a012c0fc83170699011e006803d002e00d400a805901ca02d418482bd008e46d41238688808f003401e8035016a0c2415e80a1008e21c49cd94310afe4bda023c0b5001a00f401a8309057a002c07580010c1616cc306804708d201ec01384b909be16242f08896808f00f4023800081d7000401f80eb01e70e7c07940eb8bee16cc234807b052502d6006803d006a02841828153016a12142fb853f02da03ac01340e5807a0c4c1c182a1031a4b940884017802a00f4006821d040e005c1898383054204040c680410cba008418482bf028d005e0068001002a061418482bf02160c2415f8001002e038c0b74017840e0c2414682bf002e03e40058001019252440e8890c8193038c0ca40178266000200ac01702a60054034c65f01c1005601e80150592005c0a980e5006a01a401380e10192199c2c88063053d005600b815301ca00f4006812f062604b432e86cd0262086434483090cee007449380e1051a199c0f5813d0406)))) (q (q (ReplayFast.packedGroup 6 0x6a0c8d1e901b1029e053879f0121063e1fe83b10816037a0c6c0f3012106162fb84570c2106062bc87a1012105fe1ed80de8027047c009802681bf00040d680de802f18bc00b40df82fe037c0c080910c0a09cc5f38c2f122e1fd461c818b1875060652d8743185e037c0c08c3b11461bb41a2818517ce00040c980b1022a02bc32c80cf108e30340688c30830b037c0c08c3b114618146178497122e30e20c0c605122e2ee461c8be72e7230ba0bfc5b301bd05f63fa809081bf024c0be8d1900021d9c06f8d3d07221fb40d38c9301ca30d41d2811b2d9221bc08e8d3f002a34dca778d3081bf037c000417da43e03b464940df834e06b406f8c9282f3043c0e6811e82df0c1c048416d839a14120b5c0272462044a092c1250c35058e44c8457121d008ea64841d004501c6006807082bf1004347415d8bd2139a0adc00d04fd027e006809e82ab17ec2a741538ece19ea0a7c00d0fd5051e006842c827b04bc28c4135801a0fc2099c00d0d1104c600680ae825f0034213412d801a13e2095c47d08c5009e25d8026823f12cc0134113896a009a088c45d004d043e29d80268217129c01341098952009a082c49d004d040624c802681e71b0401340e78d5e009a071c45b004d038622f802681ab12b401340d38956009a063c4b1004d030e2528026817312bc01340898112009a047c08f004d02962d48026814711d401340a188e6009a04bc5b5004d02563b385cc802f070400b409383660002048c001035a11a42d989ce811b004436b8096810711dc39e407f801a20fc29e401b80363b5203bc743118501d6237819880d714fc0134069801a0d92024c7b9066100962cd800a803b426c51a874b0eba4272009c0130236004c2fe89190bc23aac147401382120124006801308ca4a549538433107a049c965802507a9004e2fe80130092558c8e287e300ed004e17b95632e910036009865b0019004e00e80130a62003402185fd106e58b200ec00d02ba252c0068043134a189c00e807501aa024c1f4401d9296003402189a50c4e17f448c817b0026154c43086450ece16cc9468aa0801b0034459806b002617f400e92e9153602842a6401d801a1fd42f5400d80d61fd400985fd0ece00343228483012a20f493a866701c1003603587f50026007403480e10cbe19a403f93a7001a151c97b857f289d01fe07086690cbe0dcc2a592f70b6e0db466b4069803a01ac0098559153601a43708a6680d301ac0098a9b0142156400e85fd07da20f43fa898d00d2299c4ac800d09e2030c97b40698ab22a6c4c692a1082a1afc19c401d80d6004c00e883b10c216fa00ec06b0fea004c015806900d61fd400985fd10ca46d424f85532c5a0074493804f06e6152c97b85b719ae05c466692c9148101ae3fa80090002004cb34859d00ea02e4077806a80eb19ac070406b81c6020a030c6350fa6128202ace8f090e123c7464051a016401c2448e90801b12dc0138009001a014402a84891d3a098c73f405594a24132006c4b7004e002402a8061091e29240064061949a002202ac487091a0012028cf9b04c6414a026ca090356069462c40138026028402683ab0cb60024048800102f659a4027805100d61e5c18482bf000a038c2b940518026028402683ab00a21c1c01780f280a30144009404d8026028405291b48027004c03f92928037440c24690f68027004c3b3894b134a01344d7817b0c4e028c3b3800100fe024403a801b09de040408281c70422039c73e805501c6018203ac00101a63c740e3821101c639f200dc01b00fe02442fe879110c2038433584bf08724cc2026c9a5000201fc04885fd009a013c025804301a613bc48c87910036031ca84830900ea325c03040138ece01fc04885fd003a252c009808d01a613bc432879110c20c240858643023e335a085c1710e3a012c48c408d92960074026859d2811004e2fe894b010e252c03f80910bfa0234009804d0b3a05ecb1680a30a0211dc0ec8636811b1d9c06984ef0eee335c511830880ff01fc3c98309011a012c0bd80a30236042c2a38a991446335a085c07f0f2617aa046c07f0f260384333866b124e17f41aa83530732171448c407f811a01fc084c9dd0ce223d43f2974e80ff02344d284dd00fe0424000408d805e043c0f1810b061243cc27084710a6e17f441b94f92c5a335c89b821d0119043e0858309037e0844026802f19121e9a085c5fd0f3614f2082d00b21fe09841124101842613ba07ec5872af9024604880270002148c29680fd034e024c65140fd8122009c000852f01f316cc00080d5089903d61ef80088123024400040e7842612dcab188f481230244049c1710bfa246402586dc8123024418492410a12335c36080932346162cb8440918a1217f4182809125ae113a048c5090122142407c80f508e20c142fe80e7135e01fc4ab847f0086378c4f793db28610246182892508e20074070865f0cd212dc048816b298605ea073c5370a1214040d785dd01ce58b4021852681f30afc160914e81eb11c407a82110426183c2c0890a81eb084410984b681e71e6c4aa8547057e0b04ab840458272044cb979703008a11ba078c539004d03ae120801081ab0354075802f0ef213b2075d2872b8e4a1c0138b6904e616ccb1380e501d603b45fb8bed17ea4eac5f740ed834e) (q (ReplayFast.packedGroup 6 0xde02a801700d6000406180af00b20244078810b020204240e98037007600fc02681ad14f1013606e82ff035a069c5f68be32aae1c5c4c58f1f1cce3bb414c892b293a109402e82b8807f17dc30980af012218e4a2d84f1110e128c8f982dd110621fc06f858f0bc61c842e2803f079100ee0d68494806f17dc309819302e2014c0098881110a4cc431f8854802f01cc02d8055018604240008017007600dc02685fb2452309ca9192cf0732037c0b88421080e04841558075021e0c1c06e83e1080901d63b3809111861bb487740738ade00da036c81f00d9016e02a80370212074c085822d060e151c8a882290222038c2a881010186016c2ef81730306189c4ba974f00e6163c3d6817480b7103401b404d874a1f9c09b91a8806f0164ad4803b02ae000401b805b260256a400b80550212030c28484510242013415585ed00ea13544bc88c70106157c2b2859f020e12f2041c2ab0f7e44ac3f8868280eb1bb4048810f0f36037420288510181016e98086310c5a18acad480370076000402a810906fa1d9c090804d05561b1428b912b01de1efc88e90690dda05ba02cc0550212322201fc6ed055500de0e98055002e00ec98080e10c6218ac01b835d082e06d201bc3070a8e4c040b880550c62038401b85870aae01d201bc05906fa0154070866d0c6204240b8803b002e000408581010186074c01b803f015e21544468840807f074c02a80c3021204040858001002e00ec02c866d01c20df401b863102e249943b040378c6200fc04884f309ee11bc065813f10aa00dc041822906fe0dec02d408386e20ddc02dc013233900de318862b29b2094c2b494d901be28ac88781710ece22240c48949006e016c0d98d0e80b70d8c02d8fd113a23f3202dc05b222a3b7c7d5805d02a2527202dc9d1054e405201bd3930a2e214401b8fa91f9e446c80d805d046205a202cc0550076040406193010c6219b4070815900b202bc3f8885480b318c42ab85d708de03f44438506807719a4980812700b200ec334930100aa043cba7886500b500ee01d94b880df1b44b59403b850a0154088855100b2043c33480010216042406181d30bf600ec279822712ea05cc08b8ce9213e218c8cf4059802e00040e980550212042c2a387930f1e00ec04e80db00de089a01dc76700a1005e0e9830300aa042c02c801702120b44113401783a60c0c02c823f0482070c02a810b0202042406189e324e6089c16982cf002e19b407080330b7600ec0eb813702064efc1a9403b80b2070c11f80550212074c181810b24e60904113801701c2000433482cf0b760b4c053866d018621f427a8405018218f401d40178386005a02cc05903a6050c1828082828b52e454d40838ef22a6a02cc30300b2507417381d3153652e433480eb00aa042c08480c3015e49cc0f881290c121f548cf405983a62a6ca5c866900b2015408581090186020c16d82268107027454d80eb0ece0b9467a806f0252467c92e904921d643c4a428f9480b3074c02a80c307fa0164041830301d62a6c17482e519ea02bc33494b900de04a48cf925d007d020e02c81d300020154084817915363214202405987fa074c02a80c3028e063c0758a9b0cd21de464294b9028a01642a395f30bf2020c31b87d12566060c768418f828e05e61828142828f063c1fe87670606074c02a810b018603ac54d82e905ca33d405786692972013c0378a8f02523b4492e8fdd1eda4074a429014828b19a421741438e7e151a05ec1a717e1015603285fb2a42050c02a8445017a074c05780a90c5618c4209835d009e1ccc20680cd8bbe05cc0664143860e02f2074c5e102ee05c468240bd80aa275205ac1470e7201fa054c04f0d410196027812a80ab013c09586a10cda5442023c047003e1da43ab829c80a302d4340403b8076014407480ef10a23992028c6a510a20aaa001c0031d9a101201ac41701bd00be05e80de805b120402a8050802706bc016912d0b0e16040b882b501be004cb13890f0552186c0ce84f30c6218fc43d802f10c21c22017c61b038a037c92a8001079200bc0a240138ece0194016912d028616342c585870b0249540b88001024e048c3de8189033a071431881bf02f215b41e4889d028a4ef4009821d043e0d3c054885f09f650c2009c0130156275401a401384365d0c1a780130fb613dca1841798f7a18fc3188123024e1d9c032802d225a050c2c09255297206a438487910f125054ba1817883531ef40b8819d03121d9c032912d0b1a161c097886110ca13ec2d683a7286101960d487bc805b00b4896814302e21ef40ce894b06064fea016c1af225a050c2c3817100961ef40c4819d00ca00b406d82e50e6218fc01684c92ec215d20d7d12d02862914b4741ab835605fa023c01f044a1d4415740358902011c01a83b1075e01547ef400581ae151c002401b803612020d5c1ab0cdd06a60e281c307ee037c1e881a903570ec41d78fe2835307140e183f701be19bc1e840d78122143428e847a80db01b406b41a18842101c1e9869680e30e94038413d811e0682038c3bf067d01862fa88bf025e04f403083dd00e21dca0d2c457039a05aa0d1c28301bd06860448032833708f406f41999026037a09ac13501bd04de09d81370cb102860508026803714bc00d41958ece0244055852f13aa) (ReplayFast.packedGroup 6 0x1cfc0664025832600940d2c3e1007d06862fb92ce833f002c84083af21dd00ee01d80c2833b199c041855101dd02460488a9a80770e6419583410bee064c2d983a7002e56c4041843d0d9e0674137830300aa0f2401f80e7007506769398544802f005c2f9417f83560f440bf403d82da00f20cbc66701c5065607881a4831f41647cf8ed5040e2afc7e5403d82ce000c0e6803c831b07340b340958bfa078c03f86e50e2a02520c4cc1329f2107c0b38303207d053668f85b3183d003e0a6800e809b013400741838e92003a048c091001d06069c3800e82db05b4007416982d2003a023c047001d059e0b3800e82b305640074025804a003a00dc01b001d055e0ab800e82ab0554007417d8bca003a0afc15f001d007e00f800e82f7124400741438286003a0bcc9a1001d04be097800e825304a4007410f821e003a086c10d001d0406080800e81ff03fc0074177856e003a077c0ef001d0386070800e82eb0f34007417392e6003a0b7c815001d0306060800e815302a400740838106003a0b0c33b001d01f603e800e82a72b340074085810a003a0a8d299001d0526a78800e828b51dc007411785fe003a088c2fb001d0426375800e81f31bc400740f38e8a003a073c6ed001d038e464800e81bf143c00740d98a42003a064c525001d02f6294800e80cf019c00740958ede003a03dc8a3001d01de03b800e80eb1c5c00740738ee2003a035c2f5001d01a6454800e80b7003c086822e80430294a67400f81ca024c00780f90042000402d8a6b189201a40a88c6501ce03cc0358c1301920bcc05f806b0fe205440b783a1028a0bf2034c069243e003a034c0f900b601a40be8c6480d3003c034803501f2016c6318c250fda33dc00781710926103462c406981f2016c6318c250fda33dc535800f002601a424986bd18b101a609f800e80b7003c02d806902364cec986809d13e217f42e882950afe15f492a811d00420584021817b02de0e4c90f80df208a221cb6584ff01b2038a034c11b2682003a030c01523b5016eb83800f80d2024c0a4805b01f200040078001034e03e4543807b00c203e465c87bf0b2e008484b8a11141a26644d58fc92c0e00548ec8c8a80c303e465c87bf0b2e008403a8c8b2c0e0e443f689f729de240c46a806080b703e40be814902a6363202bc00d02360164039811700ae09d402d407b800e0252038d4990cb101a600080f9012602f2030c16f031a01c2010c1730ece22640ba8111021201a4010856d1076018403d417582de05ce00681118ece22648ea811100021d9c2d9819f113e00fa00cc0192d31047e22b811e8147028c05540e383a601ec31d95b101c502461d681a080c30184048416d8e8627520b4c7430f51059e3a1854682b31d0c18441578e8650f20aac74303290546b1e809080f70eb403d809081bf0c9c06f414ba6e2037a064c3ad019105266618090828f0eb43804145832e02420a1c7430ae904fe30380de82670eb41b3412f8e860b62094c7430291049e2a180de822f1b6c06f411184e60242087c74311a104363a1813282170fbc06f4109825e0242034c069012104163e680de8207138c06f41018e860daa07fc743286103f61d68aba81e7037c422809081df1d0c67440e795060242071c3ad089103863a1970e81b3577404840d7aaf2037a061d3ad01bd03063a195bc8153037c3a195c281071d0cad3407d8e8646ca018c03101bd01d619780de80e720f406f406b916a0242033c7430e81016e0b380de80b305dc06f4057862e037a02ac3ad0841014e20f861a807f03142d982aa803b019cba1401780061c4a007c1a719450016181801d000a0b94001800f04f60602007c1d301d6000c007800519ea02a40738016800b0014014803e800b001401fc003001e4c02002c01d0006003c057800501525114082818104f60b9ca4c80d9276e177c2064005803a17ec001800f03a603ac1138005153602a405280f324522f4a002c003001e0b5400080a902da03cc389800501ae01f200ec04f015e0704001800f238a00740f78128803b000c00791c5015202940e081ef02a9005e3178a2e801f19a433181808007074c02a80c302120404085801700d603c40488003001e0074305803f00a615b43f0869b009e49cc3138659123203fc4c440538606000a01fc0030606074c001800f004601540858109044d00de16582d71535008e16385aa80435a2c06f401d80aa005c061890e801f015400b85f70cd2000c078806b0186074ca5c827b050a02bca118011001e49740c1919e801f1544007960a8007015406180170bee184c0578059000203c4035810903a6000ca038021050a0072010c17729721544533960a803b19a406f95df028a15440a58171030603748cf840510ca0f84155400380aa030c00b85f70c2602bc0358091000203c408581010212074c01185111536000c01087e10862109400e869706ea4d9c0d081710e0100861b3814902ee21fc84f93008007000c010402380aa030c00b85f7015e01640358091000203c4085810903a600dc2c285570aa217642ed891904de4c04ad4828f021a18c432481490d06196401f8ed30046037cb2f805300ae0edc19687450565015e6cd80571ba1014e00583b71c2901361f086b6807f02c4057809101ba00ec51b804d0406131451d86ed0a91))) (q (ReplayFast.packedGroup 6 0xcc00b80f1006a0122027c015003d01368ed8049802e03c4023c01f000100ce00b800101e2031c06a8031015a007a018c011007e000200bc031002e000402180128063005c0e6800101da00540188113011e02240198017039a005408d9255027227c42e785d11e2a163a019c02f001a17f405785b303662a1c3138119123100c600b81cd0062013c1df806c80630044000811d007e026c00bc001002e00c4b6485fd0b6603b40d98a87010d00c600880070002005c2d98767017a00bc08e81392e0a06cc08780652aea3602017c011007d007e00881b309d1007600380bd022e043407c815920a9005e00080ed002e007494f88bd003e06b40038bef17ea01a40248172803f005c5dc801d8022000400b801b0326088c0d68123022a03440658a750065006e00882de802f0004009c011036606b400f8a6b02b63192008c0071092039c02d801d002201ac0188001017a17dc00b80590026000c82a8e030151004e003801d000216cc03d801102a6004c0468007002e00742fb805b01ce042c04e801d000216cc00994eb0105005e003801d000216cc03d801102a602f4018806b051a004c1f081a7080205dc05f826703c209940d686930c1a00bc07e8bed002e006c05940318002001c00e85f70b6601ec008815301ce016c142804d005e004c0d381ad02162fb404e94eb17dd00be00e805b00061c4c032818480230144003801100b60134018401180b6014400883e1006100460288011005e016c424816100fa011c07580e0805f00bc028401180a201bc00e85f708ae00bc02d8003109202bc04b819b0216058403e828b0022038404c801d0bee016c085811500e1025e003801d000216cc07880130be20524508897d03021304046c1a705c501c600e85f700b6212403e827b051601c2037c169000e016c0018001022e01bc0468453012e0f84142830e812f001c00e800100b6000c037808d01ce027400e85f700b6042a046c01d0b66004c041c1a705d901bea75801c805f001c38a807b00b6000408b8151006200bc4f04051800200742d98013035a069c5f1401d803a000201ecc8300ea32a200ec00700f60074009803d0752007a01ec00700f60074009805b0079007e0d9801e807b06cc0d381ad00a22fc201ac08d02da020a00fc1a7035a2fc2009c00700f6004c00e8001017a045c02d8849027e0f840268149006a05dc508869311da007c046816d02ce00f404b807923ea065c345806e803f001c00080bd022e0a140f04013800e028c00080bd022e05c403d805b109217dc0c980af002602c40a583e1009a05dc03e8693028602fc00f82670ec222046738c6d2661028e0038001022e01ec38a815113c2240c0a4813e80a3046c028409f83260276003810702f2010a02ac01500aa554a033c6d900cd02660518a68805b001c0c98013083e052c90f804b000202f40b885f70af616042d3845722e205a409596cb013a045489381471102221c998862b0c6618ec67381572ea605d401683b720f241ec07990768123001c23684c101b217b42ca845327a2134a046c16d0319020e00a83bf004d0156057813c804f009c00180aa808703c40c24007800e010c02a8001036606b46b696c9189101b600a816a80ab000402180070b661702021c0ed0126328c2d99778800f039400380931892245c04980071892298c626804300aa049462340558326041c8e488c70ff2052a003c0930b662bfc0038c4700aa35acb6e8ca300da061c0a6406d87221fb424981a280ab16cc57f805b05e101460ef81371329010e5f596dd189900ee05180da803b0074073884900ee134403e90a30862002a017c903029100ae2bf8589004e000c0aa401d812600ec424801d00d600d40178059001201dc073818b081a20cc015403b909200d40179130806b0e340af801c805f00840738077000205c4206802f0366000401a87bf0346289a01ac0010346214a017c0090057447403e90688043045c000401d8126000402d801d0062069c09f8c82803b045c1c683e10292283c50989e512b6054422181a70e2a0ff41ff801d0b1a1ff48968c8a803b0e9c07f401b8086007200bc1cd01e2047a004c009043a002433083a706860d0419580170ece01dc00d87d50bf6008408680e104f605140ce808d007500863b3802b153600840fb81828037005c1a0832b068600040048661074e56c404183190fd208841d28555073a1ebc01580af0162198403b87670286014400d8199024e01b4080802f0305006e54d812f0a89005e1a083430002002433083a70bee064c00b808306321fa40158157044215541ce80b1015e115c0ca819101ae06942024017801217cc89f8712801300041a183a7002e1d9c03b834106560e94004801b006a199c04180e30da61b5413d8145011a427c01dc0e902fd00d60578077014e050c3b38295005e2254093803f0242039c0cf402f80ee1d9c01b8133006a00fc09080e7022e419200dc017074e01dc1a0832b001202bc05883990ece09bc10d830302fe00bc02a8171233a103421e95a9101e059c00d40259e3a3e7c808855b1f9500261d28767021a00ac21b821b02b2002450f809e804305b40018020802f0d0400b810d0132086c07a80c2802f0e9c01280170105009601d821b0186050c05780b107320d040c980910342189c045802502d2) (q (ReplayFast.packedGroup 5 0x5b2454385fd029d002e0b680548013000c00280150bfa046c367813b01120592002c00d000700c400180090bee00140b48611248a00b2002c031000a00040d6806d0012064c0258029007e027c02d80af105d002602380058002000c08e85b302da005c0d9804d01220112001c001005e003c0018005000216cc00580090022064c05796cb0b41000e00280010b66003c00181ad004d000e00081ad001e00640028001022e115c2d9800b001200d4036801b017601d40c98083030a02bc2d08693000600ea00cc1630009003e000800f003200ba00dc005000216cc0d380328033002c00280010b66017c05780b1019e00460d6806c801f050c002800100a600ba002c00500ee0e9c000801100c2007a002c0190082002c3b3801b0012059c13e801d00560294011800f000a00dc2cc400f9f96441c0318f9f05de4d7c48388df004a442400780d3043a063c76a9099071e00e402e8080804b09bc07d8f9f220e4d7c482894d00d6393401285b1015e036c44691e88047010405285fb0032002c3b3801b001200040b3827d003a39341518f1d0046081c0478205001e05c405080668047008c002402b82ce1d9c01580b12606471400782c7025100ae0b3876704de02c498191c5001e04a4166802480330104004800102ce1d9c00e800b003609f47268271018219a40a280e3000a18fc3698859111e03a4077909f151e0bdc00c802b040e0092020c00b00360a14004800102ce1d9c00e800b003609f47cf90f7008203ec7278e4b05de441c038806504de40440db88ff120a466c8d6894d00d60eec1dc89a311d6277c0248079040a03dcb6d8fca80930bbc2408693040e01ccb688fca80370024000801d0ece045c0b381e120b210c400f80770752408a005c01b00160044000401d80a20164026401b801616cc00d400b821a016c00583df00120414000804f021a044402d816720aa012400e400782ba001a008c0110189023e00884c4811b13f4003408bac22001a043c173000d02160b7800681070214003407d89d6001a03dc453000d01c6265800680df17a4003406d802229d2035c01107cd0196267800680c70424003405b81f2001a02cc0df000d01460648006809f02f4003404d802235e2022c0111b0100fe0088c5e806b004462b403380222fda013c011183100260088001007e005c0288003015e00d40a180330002045c0788767039a011403b9051004e02e4026800920d208547bd808b14d2018c79f4027809e009a022c0350286005c00080f1003e01149864051800e000408680f900160f7c081802e806b0044000803f002e0004078803502b201261cd801e806b) (ReplayFast.packedGroup 4 0xe50006000445980050012335a000c00f000603b4004800517da016452785fd00fe1c540038bf10016277c4c0807d000206f453c400b800600240768005149e00340108094800f000c2fe883724ea1ee400480ed000a293c03f871503c61b9402c800b17ea003403792b1000e26cc5f289e5039205f45f1400f800603b4002800900162fd40068a4f0bfa20dc0f19275025a1ee405a8bef010e010ca81400d800a002407680690ece245c5fa4005800600145dc8766800b000c5dc80050017348c00140058006487c00081b30012318c67b81710bfa24640838c25000a304c41b800b07c63162005c0030fda06cc004808b0f72004c27a8c530dca0212002c0010366000c0028001026a0a3490f8117009e002461283ff0311002607680010006024c2d98eab2d9232bc00480171952002c03c808d0019002e0018005009e5b2404985b31d5632bc0058c8b0012005c654800f150e046c098816501621c32007c0930b661d9c2dc8015197201ec23683910fda05ea004c0030b66024cb648a8702da0022006c0030b66024cb648a870011002e00180050b66024cb648a8702360504005800300ae16ccb648093001a320c200804f0ece005c05b80dd007a3c7478988871e35003600185b30126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39581 : (runProg 6 (evenMask 217) (s39581,get4 s39581 0) p39581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h72 h78 h84 h90 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3052,Z7608,(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),Z3864,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u32 Z1574 32),(R Z4958 u102 102),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6462,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z165 u20 20),(R u127 Z3241 127),Z7729,(R Z165 u20 20)⟩,⟨(R u70 Z1135 70),(R Z4224 u102 102),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1841,Z5224,Z1841,Z1841⟩,⟨(R u49 Z2590 49),Z6789,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3489,Z7834,(R u65 Z440 65)⟩,⟨(R Z1224 u20 20),(R Z4632 u102 102),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2044 u111 111),Z5567,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2771,Z7128,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z664 109),Z3680,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1407,(R Z4822 u72 72),Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z5855,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2873,Z7453,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3093,Z7643,(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),(R Z3990 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1619 u96 96),Z4995,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2496 49),Z6550,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3278,Z7763,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1158,Z4358,Z1158,Z1158⟩,⟨Z1870,(R Z5285 u102 102),Z1870,Z1870⟩,⟨(R Z2653 u20 20),Z6827,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u90 Z501 90),Z3525,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1293,Z4704,Z1293,Z1293⟩,⟨Z2061,Z5693,Z2061,Z2061⟩,⟨(R Z2812 u63 63),Z7165,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z776 u111 111),Z3719,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u84 Z1448 84),(R Z4854 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2250 43),Z6002,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2889,Z7479,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u109 Z3145 109) 127),Z7662,(R u1 Z45 1)⟩,⟨Z1072,(R Z4032 u72 72),Z1072,Z1072⟩,⟨(R u32 (R u16 Z1645 16) 32),Z5024,(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u113 Z2518 113),Z6634,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z323,Z3307,Z7783,Z323⟩,⟨Z1178,Z4414,Z1178,Z1178⟩,⟨(R u45 Z1892 45),Z5419,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2673 84),Z6857,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u107 Z554 107),Z3582,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1348 90),(R Z4748 u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2096 u102 102),Z5750,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2836,Z7248,Z2836,Z2836⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3774,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1488,(R (R Z4881 u72 72) u102 102),Z1488,Z1488⟩,⟨(R u45 Z2303 45),Z6194,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2960,Z7536,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3186,Z7682,(R u1 Z100 1)⟩,⟨Z1104,Z4088,Z1104,Z1104⟩,⟨(R Z1778 u102 102),Z5047,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),Z6741,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z352,Z3359,Z7803,Z352⟩,⟨Z1194,Z4544,Z1194,Z1194⟩,⟨Z2006,(R Z5485 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2726 113),Z6883,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z611,Z3633,Z611,Z611⟩,⟨Z1369,(R Z4802 u72 72),Z1369,Z1369⟩,⟨Z2177,(R Z5818 u102 102),Z2177,Z2177⟩,⟨Z2855,Z7415,Z2855,Z2855⟩⟩,⟨⟨Z954,Z3827,Z954,Z954⟩,⟨(R u32 Z1523 32),Z4922,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2327 109),Z6394,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2989,Z7584,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3063,Z7617,(R u1 Z7 1)⟩,⟨(R u84 Z1023 84),Z3874,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u32 Z1580 32),Z4963,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2456,Z6482,Z2456,Z2456⟩⟩,⟨⟨Z176,(R u127 Z3250 127),Z7737,Z176⟩,⟨(R u70 Z1140 70),Z4236,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1850,Z5247,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6808,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3496,Z7841,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4652,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2049,Z5574,Z2049,Z2049⟩,⟨(R Z2781 u102 102),Z7139,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3686,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1411,(R Z4840 u72 72),Z1411,Z1411⟩,⟨(R u107 Z2238 107),Z5863,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2877,Z7457,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3100,Z7649,(R u65 Z27 65)⟩,⟨(R u84 Z1039 84),(R Z4002 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u32 (R u16 Z1631 16) 32),Z4999,(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2506 113),Z6578,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z3282 32),Z7771,(R u65 Z233 65)⟩,⟨Z1162,Z4388,Z1162,Z1162⟩,⟨Z1876,Z5293,Z1876,Z1876⟩,⟨(R u84 Z2661 84),Z6839,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u90 Z505 90),Z3538,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1336 90),Z4724,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2065,Z5720,Z2065,Z2065⟩,⟨Z2817,Z7193,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z786 16),Z3739,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u90 Z1455 90),(R (R Z4868 u72 72) u102 102),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),Z6010,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2893,Z7485,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3158,Z7666,(R u65 Z65 65)⟩,⟨Z1083,(R Z4040 u72 72),Z1083,Z1083⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5031 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z6658,Z2522,Z2522⟩⟩,⟨⟨Z340,Z3320,Z7787,Z340⟩,⟨Z1182,Z4480,Z1182,Z1182⟩,⟨(R Z1939 u102 102),Z5425,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2682 49),Z6866,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z3598,Z559,Z559⟩,⟨(R u90 Z1352 90),(R Z4772 u72 72),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2100 u72 72),(R Z5793 u102 102),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2843,Z7259,Z2843,Z2843⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z3797,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1497,(R Z4886 u72 72),Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z6218,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2971 u26 26),Z7554,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3198,Z7687,(R u65 Z117 65)⟩,⟨Z1113,Z4100,Z1113,Z1113⟩,⟨(R Z1782 u102 102),Z5052,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z6746,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3388,Z7809,(R u16 Z361 16)⟩,⟨Z1198,Z4600,Z1198,Z1198⟩,⟨Z2018,Z5497,Z2018,Z2018⟩,⟨Z2744,Z7076,Z2744,Z2744⟩⟩,⟨⟨Z615,Z3641,Z615,Z615⟩,⟨Z1383,(R Z4807 u72 72),Z1383,Z1383⟩,⟨Z2201,(R Z5828 u102 102),Z2201,Z2201⟩,⟨Z2859,Z7420,Z2859,Z2859⟩⟩,⟨⟨(R Z960 u20 20),Z3831,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u90 Z1550 90),Z4928,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2993,Z7592,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3073,Z7622,(R u1 Z12 1)⟩,⟨(R u84 Z1027 84),Z3878,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u127 Z1611 127),Z4973,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6510,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z183 84),(R u127 (R Z3260 u111 111) 127),Z7742,(R u84 Z183 84)⟩,⟨Z1150,Z4336,Z1150,Z1150⟩,⟨Z1858,Z5262,Z1858,Z1858⟩,⟨Z2626,Z6813,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z486 78),Z3503,Z7845,(R u78 Z486 78)⟩,⟨(R Z1278 u26 26),Z4676,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2053,Z5581,Z2053,Z2053⟩,⟨(R Z2785 u102 102),Z7144,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u16 Z732 16),Z3707,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1420 32),(R Z4844 u72 72),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z5903,Z2242,Z2242⟩,⟨Z2881,Z7462,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3104,Z7654,(R u65 Z32 65)⟩,⟨Z1056,(R Z4014 u72 72),Z1056,Z1056⟩,⟨(R u32 (R u16 Z1637 16) 32),Z5005,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2510 113),Z6587,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R u127 Z3292 127),Z7775,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1166,Z4401,Z1166,Z1166⟩,⟨Z1882,Z5299,Z1882,Z1882⟩,⟨Z2665,Z6849,Z2665,Z2665⟩⟩,⟨⟨(R u43 Z522 43),Z3547,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1340 90),(R Z4739 u72 72),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2069,(R Z5727 u102 102),Z2069,Z2069⟩,⟨(R u127 Z2822 127),Z7217,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z3760,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1468,(R Z4872 u72 72),Z1468,Z1468⟩,⟨(R u107 Z2274 107),Z6110,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u113 Z2928 113),Z7503,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3176,Z7672,(R u65 Z69 65)⟩,⟨Z1093,Z4056,Z1093,Z1093⟩,⟨Z1731,Z5036,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3328,Z7791,Z344⟩,⟨Z1186,Z4496,Z1186,Z1186⟩,⟨Z1964,Z5429,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3614,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1356 90),(R Z4777 u72 72),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5802,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7264,Z2847,Z2847⟩⟩,⟨⟨(R Z908 u26 26),Z3811,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1513,(R Z4891 u72 72),Z1513,Z1513⟩,⟨(R u109 Z2315 109),Z6306,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,Z7565,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3205,Z7706,(R u65 Z127 65)⟩,⟨Z1125,Z4108,Z1125,Z1125⟩,⟨(R u107 Z1815 107),Z5211,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6758,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3413,Z7816,(R u16 Z371 16)⟩,⟨(R u32 Z1203 32),Z4610,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5503,Z2025,Z2025⟩,⟨Z2750,Z7095,Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3654,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1390,(R Z4811 u72 72),Z1390,Z1390⟩,⟨Z2205,(R Z5833 u102 102),Z2205,Z2205⟩,⟨Z2865,Z7425,Z2865,Z2865⟩⟩,⟨⟨(R u84 Z969 84),Z3848,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1554,Z4932,Z1554,Z1554⟩,⟨(R u45 Z2337 45),Z6426,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7597,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3078,Z7628,(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),(R Z3974 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1615,Z4977,Z1615,Z1615⟩,⟨(R u49 Z2490 49),Z6526,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3264,Z7758,(R u1 Z206 1)⟩,⟨Z1154,Z4352,Z1154,Z1154⟩,⟨Z1864,Z5280,Z1864,Z1864⟩,⟨Z2649,Z6822,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z496 78),Z3519,Z7849,(R u78 Z496 78)⟩,⟨(R u90 Z1283 90),Z4694,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2057,Z5658,Z2057,Z2057⟩,⟨(R Z2808 u63 63),Z7159,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3713,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z4850 u72 72),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2246 43),Z5982,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2885,Z7469,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3137 109),Z7658,(R u1 Z38 1)⟩,⟨Z1067,(R Z4022 u72 72),Z1067,Z1067⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5009,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2514 113),Z6598,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,(R u127 Z3298 127),Z7779,Z309⟩,⟨Z1173,Z4406,Z1173,Z1173⟩,⟨Z1887,Z5304,Z1887,Z1887⟩,⟨(R u84 Z2669 84),Z6853,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u107 Z545 107),Z3559,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1344 90),(R Z4744 u72 72),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2080,Z5741,Z2080,Z2080⟩,⟨(R u127 Z2830 127),Z7230,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3765,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1474,(R (R Z4877 u72 72) u102 102),Z1474,Z1474⟩,⟨(R u107 Z2278 107),Z6158,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3182,Z7677,(R u1 Z89 1)⟩,⟨Z1097,Z4076,Z1097,Z1097⟩,⟨Z1756,Z5042,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6694,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3351,Z7795,(R Z348 u72 72)⟩,⟨Z1190,Z4528,Z1190,Z1190⟩,⟨(R Z1969 u6 6),Z5459,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2718 113),Z6877,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z589,Z3618,Z589,Z589⟩,⟨Z1361,(R Z4781 u72 72),Z1361,Z1361⟩,⟨Z2155,Z5809,Z2155,Z2155⟩,⟨Z2851,Z7402,Z2851,Z2851⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z3821,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1517,(R Z4896 u72 72),Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,Z7573,Z2984,Z2984⟩⟩⟩,⟨⟨⟨Z141,Z3209,Z7719,Z141⟩,⟨(R u70 Z1129 70),Z4206,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u107 Z1828 107),Z5218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2577 49),Z6784,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3437,Z7826,Z406⟩,⟨(R u32 Z1215 32),(R Z4624 u102 102),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2035,Z5527,Z2035,Z2035⟩,⟨Z2760,Z7112,Z2760,Z2760⟩⟩,⟨⟨(R u109 Z657 109),Z3674,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1397,(R (R Z4818 u72 72) u102 102),Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z5845,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2869,Z7430,Z2869,Z2869⟩⟩,⟨⟨Z988,Z3860,Z988,Z988⟩,⟨(R u90 (R u78 Z1564 78) 90),Z4952,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2361 109),Z6442,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3041 107),Z7601,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3054,Z7611,(R u1 Z4 1)⟩,⟨(R u84 Z1020 84),Z3866,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u32 Z1575 32),Z4960,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6470,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z166 u20 20),(R u127 Z3242 127),Z7734,(R Z166 u20 20)⟩,⟨Z1136,Z4228,Z1136,Z1136⟩,⟨Z1843,Z5230,Z1843,Z1843⟩,⟨(R u49 Z2591 49),Z6797,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3491,Z7836,(R u65 Z446 65)⟩,⟨(R u84 Z1228 84),(R Z4636 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2046 u111 111),Z5569,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2773,Z7133,Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3682,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1408,(R Z4823 u72 72),Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z5857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2874,Z7454,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3096,Z7646,(R u65 Z24 65)⟩,⟨(R u84 Z1036 84),(R Z3992 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u32 Z1627 32),Z4996,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2499 49),Z6554,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R u32 Z3279 32),Z7765,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1159,Z4360,Z1159,Z1159⟩,⟨Z1873,(R Z5287 u102 102),Z1873,Z1873⟩,⟨(R Z2654 u20 20),Z6828,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3528,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1306,Z4712,Z1306,Z1306⟩,⟨Z2062,Z5698,Z2062,Z2062⟩,⟨(R Z2813 u63 63),Z7166,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u16 Z782 16),Z3722,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1449,(R Z4855 u72 72),Z1449,Z1449⟩,⟨(R u43 Z2251 43),Z6005,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2890,Z7482,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u127 (R u109 Z3147 109) 127),Z7663,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1076,(R Z4034 u72 72),Z1076,Z1076⟩,⟨(R u32 Z1647 32),Z5026,(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u113 Z2519 113),Z6638,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z324,(R Z3316 u96 96),Z7784,Z324⟩,⟨Z1179,Z4416,Z1179,Z1179⟩,⟨(R u45 Z1899 45),Z5420,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2674 84),Z6858,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u107 Z556 107),Z3585,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1349 90),(R Z4749 u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5789 u102 102),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2840,Z7253,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3793,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1490,(R Z4883 u72 72),Z1490,Z1490⟩,⟨(R u45 Z2305 45),Z6198,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2963,Z7537,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3189,Z7683,(R u1 Z102 1)⟩,⟨Z1106,(R Z4090 u102 102),Z1106,Z1106⟩,⟨(R Z1779 u102 102),Z5048,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3382,Z7805,(R u16 Z358 16)⟩,⟨Z1195,Z4548,Z1195,Z1195⟩,⟨Z2012,Z5494,Z2012,Z2012⟩,⟨Z2731,Z7044,Z2731,Z2731⟩⟩,⟨⟨(R Z612 u80 80),Z3635,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1371,(R Z4804 u72 72),Z1371,Z1371⟩,⟨Z2178,(R Z5819 u102 102),Z2178,Z2178⟩,⟨Z2856,Z7417,Z2856,Z2856⟩⟩,⟨⟨(R Z957 u20 20),Z3828,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1528,Z4923,Z1528,Z1528⟩,⟨(R (R u109 Z2328 109) u111 111),Z6402,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u90 Z2990 90),Z7587,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3065,Z7618,(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),Z3875,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1584,Z4964,Z1584,Z1584⟩,⟨Z2475,Z6490,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z177 84),(R u127 Z3252 127),Z7738,(R u84 Z177 84)⟩,⟨Z1143,Z4240,Z1143,Z1143⟩,⟨Z1851,Z5253,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3498,Z7842,(R Z483 u26 26)⟩,⟨Z1254,Z4656,Z1254,Z1254⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,⟨Z2782,Z7140,Z2782,Z2782⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3688,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1412,(R (R Z4841 u72 72) u102 102),Z1412,Z1412⟩,⟨(R u107 Z2239 107),Z5864,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3101,Z7651,(R u65 Z28 65)⟩,⟨(R u84 Z1040 84),(R Z4004 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u32 (R u16 Z1633 16) 32),Z5000,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z3283 32),Z7772,(R u65 Z237 65)⟩,⟨Z1163,(R Z4392 u102 102),Z1163,Z1163⟩,⟨Z1879,Z5295,Z1879,Z1879⟩,⟨Z2662,Z6842,Z2662,Z2662⟩⟩,⟨⟨Z512,Z3543,Z512,Z512⟩,⟨(R u90 Z1337 90),(R Z4734 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2066,Z5721,Z2066,Z2066⟩,⟨(R u127 Z2818 127),Z7199,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z3756,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u84 Z1459 84),(R Z4869 u72 72),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2271 107),Z6014,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u49 Z2902 49),Z7487,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3169,Z7667,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1089,(R Z4042 u72 72),Z1089,Z1089⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5032 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z6669,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z341,Z3322,Z7788,Z341⟩,⟨Z1183,(R Z4484 u102 102),Z1183,Z1183⟩,⟨Z1949,Z5426,Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6868,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,Z3601,Z565,Z565⟩,⟨(R u90 Z1353 90),(R Z4773 u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5794 u102 102),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2844,Z7260,Z2844,Z2844⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z3799,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1503,(R Z4887 u72 72),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z6230,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2972 u26 26),Z7556,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3199,Z7699,(R u65 Z118 65)⟩,⟨(R Z1119 u6 6),Z4102,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1784,Z5054,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6747,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3392,Z7811,(R u16 Z362 16)⟩,⟨Z1199,Z4602,Z1199,Z1199⟩,⟨Z2020,Z5499,Z2020,Z2020⟩,⟨Z2746,Z7078,Z2746,Z2746⟩⟩,⟨⟨(R Z616 u80 80),Z3649,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1385,(R Z4808 u72 72),Z1385,Z1385⟩,⟨Z2202,(R Z5829 u102 102),Z2202,Z2202⟩,⟨Z2860,Z7421,Z2860,Z2860⟩⟩,⟨⟨Z962,Z3842,Z962,Z962⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z4929 u102 102),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2332 45),Z6418,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,Z7593,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3074,Z7623,(R u1 Z14 1)⟩,⟨(R u84 Z1028 84),Z3879,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1612,Z4974,Z1612,Z1612⟩,⟨(R (R Z2484 u80 80) u111 111),Z6514,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z187 84),(R u127 (R Z3261 u111 111) 127),Z7748,(R u84 Z187 84)⟩,⟨Z1151,(R Z4340 u102 102),Z1151,Z1151⟩,⟨Z1859,Z5263,Z1859,Z1859⟩,⟨Z2628,Z6814,Z2628,Z2628⟩⟩,⟨⟨(R u90 Z488 90),Z3505,Z7846,(R u90 Z488 90)⟩,⟨(R Z1279 u26 26),Z4680,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,Z5582,Z2054,Z2054⟩,⟨(R Z2786 u102 102),Z7146,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z750,Z3708,Z750,Z750⟩,⟨Z1423,(R Z4845 u72 72),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z5962,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2882,Z7464,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3105,Z7655,(R u65 Z34 65)⟩,⟨Z1063,(R Z4016 u72 72),Z1063,Z1063⟩,⟨(R u32 Z1638 32),Z5006,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2511 113),Z6590,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R u127 Z3293 127),Z7776,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1167,Z4402,Z1167,Z1167⟩,⟨Z1884,Z5300,Z1884,Z1884⟩,⟨Z2666,Z6850,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z531 43),Z3553,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1341 90),(R Z4740 u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2072,(R Z5730 u102 102),Z2072,Z2072⟩,⟨Z2823,Z7218,Z2823,Z2823⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z3761,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1469,(R Z4873 u72 72),Z1469,Z1469⟩,⟨(R u107 Z2275 107),Z6118,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u113 Z2934 113),Z7506,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3179,Z7673,(R u65 Z70 65)⟩,⟨Z1094,Z4062,Z1094,Z1094⟩,⟨Z1742,Z5037,Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z6678,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z345,Z3333,Z7792,Z345⟩,⟨Z1187,Z4518,Z1187,Z1187⟩,⟨(R Z1965 u6 6),Z5443,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3615,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 Z1358 90),(R Z4778 u72 72),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5803,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2848,Z7286,Z2848,Z2848⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z3813,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1514,(R Z4892 u72 72),Z1514,Z1514⟩,⟨(R u109 Z2316 109),Z6314,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2979 90),Z7568,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3206,Z7708,(R u65 Z128 65)⟩,⟨Z1126,Z4112,Z1126,Z1126⟩,⟨(R u107 Z1818 107),(R Z5214 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z6760,Z2574,Z2574⟩⟩,⟨⟨Z372,Z3417,Z7818,Z372⟩,⟨(R u32 Z1209 32),Z4612,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z5504,Z2026,Z2026⟩,⟨Z2754,Z7098,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3656,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1391,(R Z4814 u72 72),Z1391,Z1391⟩,⟨Z2206,(R Z5835 u102 102),Z2206,Z2206⟩,⟨Z2866,Z7426,Z2866,Z2866⟩⟩,⟨⟨(R u84 Z971 84),Z3854,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u78 Z1555 78),Z4933,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3033 107),Z7598,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3080,Z7629,(R u65 Z20 65)⟩,⟨(R u84 Z1032 84),(R Z3976 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u127 Z1616 127),Z4991,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2491 49),Z6534,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3275,Z7759,(R u1 Z211 1)⟩,⟨Z1155,Z4354,Z1155,Z1155⟩,⟨Z1866,Z5281,Z1866,Z1866⟩,⟨(R Z2650 u20 20),Z6823,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3521,Z7850,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1284 90),Z4696,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2058,Z5674,Z2058,Z2058⟩,⟨(R Z2809 u63 63),Z7160,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3715,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u90 Z1442 90),(R (R Z4851 u72 72) u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2247 43),Z5986,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2886,Z7474,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3139 109),Z7659,(R u1 Z39 1)⟩,⟨Z1068,(R Z4026 u72 72),Z1068,Z1068⟩,⟨(R u32 (R u16 Z1642 16) 32),Z5010,(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u113 Z2515 113),Z6599,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z310,Z3301,Z7780,Z310⟩,⟨Z1175,Z4408,Z1175,Z1175⟩,⟨Z1888,Z5305,Z1888,Z1888⟩,⟨(R u84 Z2670 84),Z6854,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u107 Z547 107),Z3572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1345 90),(R Z4745 u72 72),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2081,Z5743,Z2081,Z2081⟩,⟨(R u127 Z2831 127),Z7232,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3767,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1475,(R (R Z4878 u72 72) u102 102),Z1475,Z1475⟩,⟨Z2294,Z6166,Z2294,Z2294⟩,⟨Z2949,Z7533,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3183,Z7678,(R u1 Z90 1)⟩,⟨Z1099,Z4078,Z1099,Z1099⟩,⟨Z1771,Z5043,Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z6710,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3352,Z7796,(R Z349 u72 72)⟩,⟨Z1191,Z4532,Z1191,Z1191⟩,⟨Z1996,(R Z5473 u102 102),Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6879,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,⟨Z1362,(R Z4782 u72 72),Z1362,Z1362⟩,⟨Z2174,Z5811,Z2174,Z2174⟩,⟨Z2852,Z7411,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z927 90),Z3823,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1518,(R Z4898 u72 72),Z1518,Z1518⟩,⟨(R u109 Z2324 109),Z6354,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2985 90),Z7574,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨Z159,Z3210,Z7720,Z159⟩,⟨(R u70 Z1131 70),Z4208,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1833,Z5219,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6786,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3460,Z7829,(R u1 Z408 1)⟩,⟨(R u32 Z1216 32),(R Z4626 u102 102),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2038,Z5537,Z2038,Z2038⟩,⟨Z2762,Z7114,Z2762,Z2762⟩⟩,⟨⟨(R u109 Z659 109),Z3675,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1401,(R Z4819 u72 72),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z5850,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,Z7433,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z1016 84),Z3861,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u78 Z1565 78),Z4954,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6446,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7602,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3057,Z7612,(R u1 Z5 1)⟩,⟨(R u84 Z1021 84),Z3868,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u32 Z1577 32),Z4961,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2435,Z6474,Z2435,Z2435⟩⟩,⟨⟨(R Z167 u20 20),(R u127 Z3244 127),Z7735,(R Z167 u20 20)⟩,⟨(R u70 Z1137 70),Z4232,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1847,Z5232,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3493,Z7837,Z455⟩,⟨(R u84 Z1234 84),(R Z4640 u102 102),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2047 u111 111),Z5570,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2775,Z7137,Z2775,Z2775⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3683,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1409,(R Z4824 u72 72),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2875,Z7455,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3098,Z7647,(R u65 Z25 65)⟩,⟨(R u84 Z1037 84),(R Z3994 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z4997,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2500 49),Z6562,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z3280 32),Z7769,(R u65 Z231 65)⟩,⟨Z1160,Z4362,Z1160,Z1160⟩,⟨Z1874,(R Z5289 u102 102),Z1874,Z1874⟩,⟨Z2659,Z6830,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z503 78),Z3531,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1334 90),Z4714,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2063,Z5699,Z2063,Z2063⟩,⟨(R u127 Z2815 127),Z7189,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z3733,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z4856 u72 72),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2252 43),Z6006,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2891,Z7483,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3150 109),Z7664,(R u65 Z63 65)⟩,⟨Z1077,(R Z4036 u72 72),Z1077,Z1077⟩,⟨Z1678,Z5027,Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z6646,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z325,Z3318,Z7785,Z325⟩,⟨Z1180,Z4472,Z1180,Z1180⟩,⟨(R u109 Z1930 109),Z5422,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z6863,Z2675,Z2675⟩⟩,⟨⟨(R u107 Z557 107),Z3589,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1350 90),(R Z4769 u72 72),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5791 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2841,Z7257,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3794,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1493,(R Z4884 u72 72),Z1493,Z1493⟩,⟨(R u45 Z2308 45),Z6206,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2968 u26 26),Z7538,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3195,Z7684,(R u65 Z115 65)⟩,⟨Z1108,(R Z4092 u102 102),Z1108,Z1108⟩,⟨(R Z1780 u102 102),Z5049,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),Z6744,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z359,Z3384,Z7807,Z359⟩,⟨Z1196,(R Z4592 u102 102),Z1196,Z1196⟩,⟨Z2015,Z5495,Z2015,Z2015⟩,⟨Z2734,Z7069,Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),Z3637,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1374,(R (R Z4805 u72 72) u102 102),Z1374,Z1374⟩,⟨Z2180,(R Z5820 u102 102),Z2180,Z2180⟩,⟨Z2857,Z7418,Z2857,Z2857⟩⟩,⟨⟨(R Z958 u20 20),Z3829,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u32 Z1534 32),Z4925,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨(R u90 Z2991 90),Z7588,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3067,Z7619,(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),Z3876,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1609,Z4968,Z1609,Z1609⟩,⟨Z2478,Z6494,Z2478,Z2478⟩⟩,⟨⟨(R u84 Z181 84),(R u127 Z3255 127),Z7739,(R u84 Z181 84)⟩,⟨Z1148,Z4244,Z1148,Z1148⟩,⟨Z1853,Z5259,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3500,Z7843,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1275 u26 26),Z4664,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,Z5578,Z2051,Z2051⟩,⟨(R Z2783 u102 102),Z7141,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3691,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1413,(R Z4842 u72 72),Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z5866,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2879,Z7459,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3102,Z7652,(R u65 Z29 65)⟩,⟨(R u84 Z1041 84),(R Z4006 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u32 Z1634 32),Z5003,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2508 113),Z6585,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z3284 32),Z7773,(R u65 Z239 65)⟩,⟨Z1164,Z4394,Z1164,Z1164⟩,⟨Z1880,Z5296,Z1880,Z1880⟩,⟨(R u84 Z2663 84),Z6844,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u43 Z519 43),Z3545,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1338 90),(R Z4736 u72 72),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2067,Z5722,Z2067,Z2067⟩,⟨Z2820,Z7206,Z2820,Z2820⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z3758,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1466,(R Z4870 u72 72),Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z6022,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2921 113),Z7491,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3171,Z7668,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1090,(R Z4044 u72 72),Z1090,Z1090⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5033 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),Z6670,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z342,Z3324,Z7789,Z342⟩,⟨Z1184,Z4488,Z1184,Z1184⟩,⟨Z1955,Z5427,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,⟨(R u90 Z1354 90),(R Z4775 u72 72),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2102,Z5797,Z2102,Z2102⟩,⟨Z2845,Z7261,Z2845,Z2845⟩⟩,⟨⟨(R Z906 u20 20),Z3800,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1506,(R Z4889 u72 72),Z1506,Z1506⟩,⟨(R u45 Z2312 45),Z6298,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2973,Z7560,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3201,Z7701,(R u65 Z125 65)⟩,⟨Z1123,Z4104,Z1123,Z1123⟩,⟨(R u43 Z1789 43),Z5208,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6751,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,Z3397,Z7812,Z363⟩,⟨Z1200,Z4604,Z1200,Z1200⟩,⟨Z2021,Z5500,Z2021,Z2021⟩,⟨Z2748,Z7079,Z2748,Z2748⟩⟩,⟨⟨(R Z617 u80 80),Z3652,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1387,(R Z4809 u72 72),Z1387,Z1387⟩,⟨Z2203,(R Z5830 u102 102),Z2203,Z2203⟩,⟨Z2861,Z7422,Z2861,Z2861⟩⟩,⟨⟨(R u84 Z967 84),Z3843,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u90 Z1552 90),Z4930,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2334 45),Z6422,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u43 Z3009 43),Z7595,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3075,Z7626,(R u1 Z16 1)⟩,⟨(R u84 Z1029 84),Z3881,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u127 Z1613 127),Z4975,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6518,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R Z189 u72 72),(R u127 (R Z3262 u111 111) 127),Z7753,(R Z189 u72 72)⟩,⟨Z1152,Z4348,Z1152,Z1152⟩,⟨Z1862,Z5265,Z1862,Z1862⟩,⟨Z2634,Z6817,Z2634,Z2634⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3506,Z7847,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1280,Z4684,Z1280,Z1280⟩,⟨Z2055,Z5584,Z2055,Z2055⟩,⟨Z2787,Z7152,Z2787,Z2787⟩⟩,⟨⟨Z764,Z3710,Z764,Z764⟩,⟨(R u32 Z1432 32),(R Z4846 u72 72),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u43 Z2244 43),Z5974,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2883,Z7467,Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3115 45),Z7656,Z35⟩,⟨Z1064,(R (R Z4018 u72 72) u102 102),Z1064,Z1064⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5007,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2512 113),Z6594,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,(R u127 Z3295 127),Z7777,Z300⟩,⟨Z1169,Z4403,Z1169,Z1169⟩,⟨Z1885,Z5301,Z1885,Z1885⟩,⟨(R u84 Z2667 84),Z6851,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u43 Z532 43),Z3555,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u90 Z1342 90),(R Z4742 u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2074,Z5733,Z2074,Z2074⟩,⟨(R u127 Z2827 127),Z7224,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z3762,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1470,(R Z4874 u72 72),Z1470,Z1470⟩,⟨(R u107 Z2276 107),Z6134,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u113 Z2937 113),Z7522,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3180,Z7674,(R u65 Z71 65)⟩,⟨Z1095,Z4064,Z1095,Z1095⟩,⟨Z1754,Z5039,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6682,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z346,Z3337,Z7793,Z346⟩,⟨Z1188,Z4520,Z1188,Z1188⟩,⟨(R Z1966 u6 6),Z5449,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2713 113),Z6873,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z579,Z3616,Z579,Z579⟩,⟨(R u90 Z1359 90),(R Z4779 u72 72),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5807,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2849,Z7289,Z2849,Z2849⟩⟩,⟨⟨(R u84 Z922 84),Z3817,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1515,(R Z4894 u72 72),Z1515,Z1515⟩,⟨(R u109 Z2317 109),Z6326,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2982 90),Z7569,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3207,Z7711,(R u65 Z130 65)⟩,⟨(R u70 Z1127 70),Z4114,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1819 107),Z5216,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6780,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z373 16),Z3418,Z7819,(R u16 Z373 16)⟩,⟨(R u32 Z1210 32),Z4614,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,Z5506,Z2029,Z2029⟩,⟨Z2756,Z7103,Z2756,Z2756⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3671,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1392,(R Z4815 u72 72),Z1392,Z1392⟩,⟨(R u43 Z2213 43),Z5843,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z7428,Z2867,Z2867⟩⟩,⟨⟨(R u84 Z972 84),Z3858,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z4934,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2358 109),Z6434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3035 107),Z7599,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3089,Z7631,(R u65 Z21 65)⟩,⟨(R u84 Z1033 84),(R Z3982 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u127 Z1617 127),Z4993,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2492 49),Z6542,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3276,Z7760,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1156,Z4355,Z1156,Z1156⟩,⟨Z1867,Z5282,Z1867,Z1867⟩,⟨(R Z2651 u20 20),Z6824,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u78 Z498 78),Z3522,Z7851,(R u78 Z498 78)⟩,⟨(R u90 Z1286 90),Z4700,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2059,Z5675,Z2059,Z2059⟩,⟨Z2810,Z7162,Z2810,Z2810⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3716,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u90 Z1443 90),(R Z4852 u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),Z5990,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2887,Z7475,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3141 109),Z7660,(R u1 Z43 1)⟩,⟨Z1070,(R Z4028 u72 72),Z1070,Z1070⟩,⟨(R u32 Z1643 32),(R Z5021 u102 102),(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u113 Z2516 113),Z6606,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3302,Z7781,Z320⟩,⟨Z1176,Z4410,Z1176,Z1176⟩,⟨Z1889,Z5308,Z1889,Z1889⟩,⟨Z2671,Z6855,Z2671,Z2671⟩⟩,⟨⟨(R u107 Z548 107),Z3574,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1346 90),(R Z4746 u72 72),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨Z2832,Z7234,Z2832,Z2832⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3769,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1477,(R (R Z4879 u72 72) u102 102),Z1477,Z1477⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2952,Z7534,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3184,Z7679,(R u1 Z91 1)⟩,⟨Z1100,Z4080,Z1100,Z1100⟩,⟨Z1772,Z5044,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z6735,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3353,Z7797,(R Z350 u72 72)⟩,⟨Z1192,Z4536,Z1192,Z1192⟩,⟨Z2000,(R Z5483 u102 102),Z2000,Z2000⟩,⟨(R u113 Z2720 113),Z6880,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z605,Z3620,Z605,Z605⟩,⟨Z1365,(R Z4799 u72 72),Z1365,Z1365⟩,⟨Z2175,Z5812,Z2175,Z2175⟩,⟨Z2853,Z7413,Z2853,Z2853⟩⟩,⟨⟨Z936,Z3825,Z936,Z936⟩,⟨Z1519,(R Z4899 u72 72),Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2987 90),Z7577,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u127 Z3238 127),Z7722,(R Z162 u20 20)⟩,⟨(R u70 Z1133 70),Z4212,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1837,Z5220,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6787,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3471,Z7832,(R u1 Z414 1)⟩,⟨Z1217,(R Z4628 u102 102),Z1217,Z1217⟩,⟨Z2041,Z5554,Z2041,Z2041⟩,⟨Z2764,Z7116,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z660 109),Z3677,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1403,(R Z4820 u72 72),Z1403,Z1403⟩,⟨(R u107 Z2228 107),Z5853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2871,Z7444,Z2871,Z2871⟩⟩,⟨⟨(R u84 Z1017 84),Z3862,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1572,Z4955,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6454,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7604,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3061,Z7613,(R u1 Z6 1)⟩,⟨(R u84 Z1022 84),Z3873,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u32 Z1578 32),Z4962,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u16 Z2455 16),Z6478,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u84 Z175 84),(R u127 Z3246 127),Z7736,(R u84 Z175 84)⟩,⟨(R u70 Z1138 70),Z4234,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1849,Z5233,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6806,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3495,Z7839,Z459⟩,⟨(R u84 Z1240 84),(R Z4644 u102 102),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2048 u111 111),Z5572,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2778,Z7138,Z2778,Z2778⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3684,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1410,(R Z4838 u72 72),Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z5860,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2876,Z7456,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3099,Z7648,(R u65 Z26 65)⟩,⟨(R u84 Z1038 84),(R Z3996 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u32 Z1630 32),Z4998,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2505 49),Z6574,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3281,Z7770,(R u65 Z232 65)⟩,⟨Z1161,Z4364,Z1161,Z1161⟩,⟨Z1875,(R Z5290 u102 102),Z1875,Z1875⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3536,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1335 90),Z4716,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2064,Z5700,Z2064,Z2064⟩,⟨Z2816,Z7190,Z2816,Z2816⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z3735,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z4857 u72 72),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2269 107),Z6007,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2892,Z7484,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3151 109),Z7665,(R u65 Z64 65)⟩,⟨Z1082,(R Z4038 u72 72),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5030 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6650,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z326,Z3319,Z7786,Z326⟩,⟨Z1181,Z4478,Z1181,Z1181⟩,⟨(R u109 Z1931 109),(R Z5423 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6864,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z558 107),Z3596,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1351 90),(R Z4770 u72 72),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z5792 u102 102),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2842,Z7258,Z2842,Z2842⟩⟩,⟨⟨Z883,Z3795,Z883,Z883⟩,⟨Z1494,(R Z4885 u72 72),Z1494,Z1494⟩,⟨(R u45 Z2309 45),Z6214,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2970 u26 26),Z7540,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3196,Z7686,(R u65 Z116 65)⟩,⟨Z1110,Z4096,Z1110,Z1110⟩,⟨Z1781,Z5051,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6745,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z3385,Z7808,Z360⟩,⟨Z1197,Z4596,Z1197,Z1197⟩,⟨Z2017,Z5496,Z2017,Z2017⟩,⟨Z2736,Z7073,Z2736,Z2736⟩⟩,⟨⟨(R Z614 u80 80),Z3639,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1375,(R Z4806 u72 72),Z1375,Z1375⟩,⟨Z2195,(R Z5823 u102 102),Z2195,Z2195⟩,⟨Z2858,Z7419,Z2858,Z2858⟩⟩,⟨⟨(R Z959 u20 20),Z3830,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1544 u14 14) u26 26),Z4926,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),Z6410,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u90 Z2992 90),Z7590,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3070,Z7620,(R u1 Z11 1)⟩,⟨(R u84 Z1026 84),Z3877,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1610,Z4972,Z1610,Z1610⟩,⟨(R Z2482 u111 111),Z6498,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z182,(R u127 (R Z3258 u111 111) 127),Z7740,Z182⟩,⟨Z1149,Z4248,Z1149,Z1149⟩,⟨Z1856,(R Z5260 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3501,Z7844,(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),Z4668,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2052,Z5579,Z2052,Z2052⟩,⟨(R Z2784 u102 102),Z7142,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z724,Z3694,Z724,Z724⟩,⟨(R u32 Z1419 32),(R Z4843 u72 72),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5869,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2880,Z7460,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3103,Z7653,(R u65 Z30 65)⟩,⟨Z1044,(R Z4008 u72 72),Z1044,Z1044⟩,⟨(R u32 Z1636 32),(R Z5004 u102 102),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R u127 Z3291 127),Z7774,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1165,Z4400,Z1165,Z1165⟩,⟨Z1881,Z5298,Z1881,Z1881⟩,⟨(R u84 Z2664 84),Z6848,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u43 Z521 43),Z3546,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1339 90),(R Z4737 u72 72),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2068,Z5723,Z2068,Z2068⟩,⟨(R u127 Z2821 127),Z7215,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u16 Z795 16),Z3759,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1467,(R Z4871 u72 72),Z1467,Z1467⟩,⟨(R u107 Z2273 107),Z6102,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2924 113),Z7492,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3173,Z7671,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1091,Z4054,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5034 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z6671,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3326,Z7790,Z343⟩,⟨Z1185,Z4492,Z1185,Z1185⟩,⟨Z1960,Z5428,Z1960,Z1960⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,⟨(R u90 Z1355 90),(R (R Z4776 u72 72) u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5798,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z7262,Z2846,Z2846⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z3810,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1507,(R Z4890 u72 72),Z1507,Z1507⟩,⟨(R u109 Z2314 109),Z6302,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2976 90),Z7563,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3202,Z7704,(R u65 Z126 65)⟩,⟨(R u70 Z1124 70),Z4106,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1807,Z5210,Z1807,Z1807⟩,⟨(R u113 Z2557 113),Z6755,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3412,Z7814,(R u16 Z370 16)⟩,⟨Z1201,Z4608,Z1201,Z1201⟩,⟨Z2022,Z5501,Z2022,Z2022⟩,⟨Z2749,Z7086,Z2749,Z2749⟩⟩,⟨⟨(R u45 Z634 45),Z3653,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1388,(R Z4810 u72 72),Z1388,Z1388⟩,⟨Z2204,(R Z5832 u102 102),Z2204,Z2204⟩,⟨Z2864,Z7424,Z2864,Z2864⟩⟩,⟨⟨(R u84 Z968 84),Z3847,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u78 Z1553 78),Z4931,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2335 45),Z6425,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3028 107),Z7596,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3077,Z7627,(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),Z3962,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u127 Z1614 127),Z4976,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6522,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z194,(R u127 (R Z3263 u111 111) 127),Z7754,Z194⟩,⟨Z1153,Z4350,Z1153,Z1153⟩,⟨Z1863,Z5266,Z1863,Z1863⟩,⟨Z2645,Z6820,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z492 78),Z3517,Z7848,(R u78 Z492 78)⟩,⟨(R u90 Z1281 90),Z4688,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2056,Z5654,Z2056,Z2056⟩,⟨Z2797,Z7158,Z2797,Z2797⟩⟩,⟨⟨Z767,Z3712,Z767,Z767⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z4847 u72 72),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2245 43),Z5978,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2884,Z7468,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R u109 Z3134 109) 127),Z7657,(R u1 Z37 1)⟩,⟨Z1065,(R (R Z4020 u72 72) u102 102),Z1065,Z1065⟩,⟨(R u32 Z1640 32),Z5008,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2513 113),Z6597,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,(R u127 Z3296 127),Z7778,Z308⟩,⟨Z1172,Z4404,Z1172,Z1172⟩,⟨Z1886,Z5303,Z1886,Z1886⟩,⟨Z2668,Z6852,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z542 107),Z3557,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1343 90),(R (R Z4743 u72 72) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2075,Z5738,Z2075,Z2075⟩,⟨(R u127 Z2828 127),Z7229,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3763,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R (R Z4876 u72 72) u102 102),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z6154,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2942,Z7531,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z88,Z3181,Z7675,Z88⟩,⟨Z1096,Z4068,Z1096,Z1096⟩,⟨Z1755,Z5040,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6690,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3341,Z7794,(R Z347 u72 72)⟩,⟨Z1189,(R Z4524 u102 102),Z1189,Z1189⟩,⟨(R Z1967 u6 6),Z5451,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2714 113),Z6876,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3617,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1360,(R Z4780 u72 72),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5808,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z7291,Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z3818,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1516,(R Z4895 u72 72),Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z6334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,Z7572,Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z139,Z3208,Z7718,Z139⟩,⟨Z1128,Z4116,Z1128,Z1128⟩,⟨(R u107 Z1827 107),Z5217,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z6781,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z376 u6 6),Z3434,Z7822,(R Z376 u6 6)⟩,⟨Z1211,Z4616,Z1211,Z1211⟩,⟨Z2032,Z5521,Z2032,Z2032⟩,⟨Z2757,Z7109,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3672,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1393,(R Z4817 u72 72),Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z5844,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2868,Z7429,Z2868,Z2868⟩⟩,⟨⟨Z980,Z3859,Z980,Z980⟩,⟨(R u90 Z1563 90),Z4935,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6438,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7600,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3092,Z7634,(R u65 Z22 65)⟩,⟨(R u84 Z1034 84),(R Z3984 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u127 Z1618 127),(R Z4994 u102 102),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2495 49),Z6546,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R u32 Z3277 32),Z7762,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1157,Z4356,Z1157,Z1157⟩,⟨Z1869,Z5283,Z1869,Z1869⟩,⟨(R Z2652 u20 20),Z6825,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 Z499 90),Z3524,Z7852,(R u90 Z499 90)⟩,⟨(R u90 Z1287 90),Z4702,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2060,(R Z5682 u102 102),Z2060,Z2060⟩,⟨(R Z2811 u63 63),Z7164,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3718,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u84 Z1447 84),(R Z4853 u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2249 43),Z5994,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2888,Z7478,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u109 Z3143 109) 127),Z7661,(R u1 Z44 1)⟩,⟨Z1071,(R Z4030 u72 72),Z1071,Z1071⟩,⟨(R u32 (R u16 Z1644 16) 32),Z5023,(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 Z2517 113),Z6630,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z321,Z3304,Z7782,Z321⟩,⟨Z1177,Z4412,Z1177,Z1177⟩,⟨Z1890,Z5310,Z1890,Z1890⟩,⟨(R u84 Z2672 84),Z6856,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u107 Z551 107),Z3581,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1347 90),(R Z4747 u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2092,Z5745,Z2092,Z2092⟩,⟨(R u127 Z2833 127),Z7237,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1487,(R (R Z4880 u72 72) u102 102),Z1487,Z1487⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2958,Z7535,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3185,Z7681,(R u1 Z92 1)⟩,⟨Z1102,Z4086,Z1102,Z1102⟩,⟨Z1773,Z5045,Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z6739,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3357,Z7798,(R Z351 u72 72)⟩,⟨Z1193,Z4540,Z1193,Z1193⟩,⟨Z2002,(R Z5484 u102 102),Z2002,Z2002⟩,⟨(R u113 Z2725 113),Z6882,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z607,Z3632,Z607,Z607⟩,⟨Z1368,(R Z4801 u72 72),Z1368,Z1368⟩,⟨Z2176,Z5814,Z2176,Z2176⟩,⟨Z2854,Z7414,Z2854,Z2854⟩⟩,⟨⟨Z953,Z3826,Z953,Z953⟩,⟨(R u32 Z1521 32),(R Z4901 u72 72),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u90 Z2988 90),Z7583,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u127 Z3239 127),Z7726,(R Z164 u20 20)⟩,⟨Z1134,Z4220,Z1134,Z1134⟩,⟨Z1840,Z5223,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3488,Z7833,(R u65 Z434 65)⟩,⟨(R u32 Z1221 32),(R Z4630 u102 102),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2043 u111 111),(R Z5561 u102 102),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2769,Z7117,Z2769,Z2769⟩⟩,⟨⟨(R u109 Z663 109),Z3679,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1404,(R Z4821 u72 72),Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z5854,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,Z7449,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z1018 84),Z3863,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u32 Z1573 32),Z4957,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6458,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3045 107),Z7606,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39581 ok39581)
