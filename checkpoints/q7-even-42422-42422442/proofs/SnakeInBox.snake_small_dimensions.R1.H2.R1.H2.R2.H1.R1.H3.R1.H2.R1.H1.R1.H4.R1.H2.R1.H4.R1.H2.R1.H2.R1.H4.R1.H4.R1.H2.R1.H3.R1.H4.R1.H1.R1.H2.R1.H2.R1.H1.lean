import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808625) (lf 8707601874500905631764) (lf 57349)) (node (lf 128654538793122) (lf 1144021519413788718) (lf 1098986069003108412) (lf 128654538793122)) (node (lf 140200551768223) (lf 7379535391378320605224) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 12885884992) (lf 843877) (lf 843877))) (node (node (lf 13892968591) (lf 3326247) (lf 6789203550022498926628) (lf 13892968591)) (node (lf 35737416622121) (lf 16107724912) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535120453701) (lf 14227767340) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 950356287525617672) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 119309428007061) (lf 3375445) (lf 9445795906519405789222) (lf 119309428007061)) (node (lf 34638441930791) (lf 9371846792941266337816) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 837769590141796404) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 127550328922172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96218610196615) (lf 878294296514854936) (lf 8560226095687728234544) (lf 96218610196615)) (node (lf 67624059232299) (lf 837756397210255390) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 12214435894) (lf 1777753) (lf 1777753)) (node (lf 66528306159669) (lf 1098953083654209544) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 2617319431) (lf 141304291655872) (lf 9445534687845413175316) (lf 2617319431)) (node (lf 34637904994347) (lf 1144021519950659638) (lf 7674728344649111994430) (lf 34637904994347)) (node (lf 8657575999) (lf 109962437656616) (lf 8657575999) (lf 8657575999)) (node (lf 1990851) (lf 123158724870216) (lf 1990851) (lf 1990851))) (node (node (lf 3422724115) (lf 3522869) (lf 1062939679261163556) (lf 3422724115)) (node (lf 132504104607919) (lf 756688303771942936) (lf 132504104607919) (lf 132504104607919)) (node (lf 128106595147973) (lf 6863008546213539004462) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 122606552842276) (lf 7449976939) (lf 7449976939))) (node (node (lf 1810581) (lf 3440993) (lf 882798990016872490) (lf 1810581)) (node (lf 105015642841255) (lf 9371954879332323426328) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027448521) (lf 900825483422728244) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 639585917903945736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57727112241189) (lf 864780749256523806) (lf 9002839868166017318962) (lf 57727112241189)) (node (lf 35738222026797) (lf 8855337962174994251806) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564270233) (lf 8855301948771138011194) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 6493920524759159963662) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40134926082057) (lf 3260681) (lf 9445831925420820168724) (lf 40134926082057)) (node (lf 61027123585063) (lf 107215269593152) (lf 9445777908613570691140) (lf 61027123585063)) (node (lf 106115624272048) (lf 1144006672785539112) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241445) (lf 16107044940) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 3350935) (lf 9003056033251550101540) (lf 117108257235091)) (node (lf 837769598262853778) (lf 95667712540696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 950360687853895722) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 158333969612824) (lf 3162479) (lf 8781713122063677227050) (lf 158333969612824)) (node (lf 31339772715033) (lf 756691606870229022) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632900) (lf 113257751363636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 6494001586253917896712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 57728185999369) (lf 878301994170105896) (lf 9445831941913494585394) (lf 57728185999369)) (node (lf 34638576148527) (lf 1080950780041494558) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 9371954898024021098554) (lf 2056415) (lf 2056415)) (node (lf 113643749955257345633878072) (lf 8707628892800135020558) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110512261243017) (lf 3490079) (lf 8560054952304818077732) (lf 110512261243017)) (node (lf 131404458746027) (lf 13826023502) (lf 9445831973799331790956) (lf 131404458746027)) (node (lf 116561655931074) (lf 1008908577555300396) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040927463) (lf 131955623329876) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3424585) (lf 801731997163995174) (lf 12282159239)) (node (lf 33538930286613) (lf 819738703118647320) (lf 33538930286613) (lf 33538930286613)) (node (lf 61028197556239) (lf 8265069182209072152622) (lf 61028197556239) (lf 61028197556239)) (node (lf 110621361578709332567638062) (lf 116010288382000) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88255274378863047984037892) (lf 3424633) (lf 9445561724836340236336) (lf 88255274378863047984037892)) (node (lf 106115288719529) (lf 9371729702649489375262) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038938879508502) (lf 7822257256844736544822) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419117745) (lf 8707655911099364409352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 128104447385737) (lf 1597484) (lf 9003056044246666379320) (lf 128104447385737)) (node (lf 140200686117051) (lf 837761893560385576) (lf 140200686117051) (lf 140200686117051)) (node (lf 778319) (lf 8265069192104676802624) (lf 778319) (lf 778319)) (node (lf 115457138711701987074490430) (lf 1071934784022216718) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1204359) (lf 70927023743041) (lf 9002758786880050085908) (lf 1204359)) (node (lf 33538393350187) (lf 107215269134388) (lf 1071971067906097212) (lf 33538393350187)) (node (lf 9371810785588751483038) (lf 7379562412976084877352) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892581) (lf 1008916274136842312) (lf 1892581) (lf 1892581))) (node (node (lf 1171593) (lf 3457325) (lf 9002812838871671652388) (lf 1171593)) (node (lf 62125695672361) (lf 139651063988344) (lf 62125695672361) (lf 62125695672361)) (node (lf 57729259986953) (lf 131949449314348) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 950352989393338382) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 972878684850667668) (lf 3359063) (lf 7231916403891613597738) (lf 972878684850667668)) (node (lf 93696104730989123407855654) (lf 83570937397272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412361) (lf 1008906378532012084) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 129757338239036) (lf 1974385) (lf 1974385))) (node (node (lf 100617059360903) (lf 107212584878104) (lf 8781695110963702595632) (lf 100617059360903)) (node (lf 94905178124558541550665754) (lf 102265185058846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 8855446061760190873654) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316468) (lf 8560145008904202862600) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 855765297222090772) (lf 4765048839)) (node (lf 26941189316623) (lf 1008913531397734458) (lf 8707908142365311565886) (lf 26941189316623)) (node (lf 4362575921) (lf 11274911784) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 13422755912) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3473719) (lf 8560145024297365651492) (lf 12013707411)) (node (lf 16174686377) (lf 7600815246673852039192) (lf 16174686377) (lf 16174686377)) (node (lf 128107132035269) (lf 7600878309163263246382) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 1062939679261450276) (lf 16846266603) (lf 16846266603))) (node (node (lf 4228112399) (lf 3539297) (lf 1071950177185005610) (lf 4228112399)) (node (lf 9076653869361651925142) (lf 1143997876692516888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353737) (lf 109956263641140) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 8707529810309797806088) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31338833174537) (lf 954870333990141982) (lf 1062947375842558002) (lf 31338833174537)) (node (lf 1423172670715281452) (lf 1080950779504328734) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007709) (lf 900822185156345914) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365750) (lf 738668408241160206) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 79791760605869319544422404) (lf 3244303) (lf 747687702123823140) (lf 79791760605869319544422404)) (node (lf 97318524510375) (lf 109964249628744) (lf 8707908152260916215888) (lf 97318524510375)) (node (lf 1153027620231119024) (lf 11677319212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547845) (lf 116562057658446) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3547567) (lf 9445795905419894161444) (lf 1237015)) (node (lf 8929061901273685835922) (lf 83567984410648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15772278987) (lf 900815588086579246) (lf 15772278987) (lf 15772278987)) (node (lf 15906717924) (lf 950367284923760682) (lf 15906717924) (lf 15906717924))) (node (node (lf 303139) (lf 3342703) (lf 6789203556619568693296) (lf 303139)) (node (lf 35737953542169) (lf 900806791724892190) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704738771093) (lf 1144030862041055284) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363537) (lf 8560036922513145774088) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 128104447402149) (lf 900827139132686376) (lf 1044936275599523896) (lf 128104447402149)) (node (lf 69823216705583) (lf 139648580960286) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 139650460008506) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 7010555459613533536270) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 25840603750411) (lf 3293473) (lf 9445498667844487168036) (lf 25840603750411)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 131403384938639) (lf 131403384938639)) (node (lf 1630279) (lf 927851479636181036) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1080987063925211232) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 3440973) (lf 8707691956389057855526) (lf 31337759301641)) (node (lf 64325255864341) (lf 7600896311467144855576) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465358) (lf 9371873826633658515502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 1062946276331118640) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 125355601207458) (lf 3539321) (lf 1044931877553012784) (lf 125355601207458)) (node (lf 864792845495894168) (lf 927828389891833886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023641) (lf 9371783759039157452854) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 7674647250169005228040) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6789194545579406164104) (lf 837765199141748782) (lf 9445795916415010439224) (lf 6789194545579406164104)) (node (lf 106115691307167) (lf 927833887449972776) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827023) (lf 9371873836529263165504) (lf 1827023) (lf 1827023)) (node (lf 141304358985919) (lf 8781532962685419290638) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 106663500726406) (lf 70926620958785) (lf 9002776801278559600660) (lf 106663500726406)) (node (lf 59927477723179) (lf 837769597188259894) (lf 1099005860212703292) (lf 59927477723179)) (node (lf 35738356260921) (lf 864783495485456424) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 8265069196502723313736) (lf 1876131) (lf 1876131))) (node (node (lf 14026924169) (lf 3244337) (lf 8707691955289546227748) (lf 14026924169)) (node (lf 91882494649641645491191848) (lf 7084261376612771282968) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 57729259970569) (lf 17046683692) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1004393987374891044) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3959676955) (lf 3490135) (lf 9002803834970951778346) (lf 3959676955)) (node (lf 101717107957927) (lf 113259898847256) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418185) (lf 1144014369366392884) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 140752454680636) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8486322024707362447522) (lf 10200834072) (lf 9003074054247129382960) (lf 8486322024707362447522)) (node (lf 138001528610987) (lf 7600923336363444011038) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 131953610063926) (lf 8120901705) (lf 8120901705)) (node (lf 134706416615636) (lf 9002893888271801679880) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 1098959680723976212) (lf 13355786375)) (node (lf 61026184060943) (lf 105564055633984) (lf 9003083069142965534782) (lf 61026184060943)) (node (lf 70922862534705) (lf 116559507521576) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258149) (lf 1080977167783411788) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074131) (lf 3359035) (lf 8560172045895129923620) (lf 46730922074131)) (node (lf 32439284441139) (lf 92369177608216) (lf 32439284441139) (lf 32439284441139)) (node (lf 128107668971721) (lf 9371765740242601426990) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 1153044111160246308) (lf 16040943819) (lf 16040943819))) (node (node (lf 999903581552459926) (lf 3342691) (lf 9002866885365735079978) (lf 999903581552459926)) (node (lf 1515577) (lf 6862945487022662680606) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 1080973869248479284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926083956785) (lf 6789140484234552836104) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 26940786647049) (lf 1080971123556745246) (lf 8560145031993947045938) (lf 26940786647049)) (node (lf 35738356244511) (lf 8855364983772758523934) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 1080966172667117626) (lf 1007691) (lf 1007691)) (node (lf 70926621122617) (lf 9002749776382260445198) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11342520455) (lf 3178773) (lf 9002758795676143108132) (lf 11342520455)) (node (lf 97318524477583) (lf 13423370312) (lf 9445804936808404729936) (lf 97318524477583)) (node (lf 1614019) (lf 109955995041836) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1080977168320561230) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3293509) (lf 8707628905994274553894) (lf 10268893331)) (node (lf 64325255864371) (lf 1080947480969248792) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939109294114947140) (lf 8855337970971087274030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929839) (lf 1062965521945559082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1351843) (lf 3457393) (lf 9002812845468741419056) (lf 1351843)) (node (lf 66524279119897) (lf 6862972508620426952734) (lf 66524279119897) (lf 66524279119897)) (node (lf 9003002018649834406036) (lf 1144037459110920244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 765686707470549000) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101716168335497) (lf 1080956280485314600) (lf 1153022668267028536) (lf 101716168335497)) (node (lf 69823216672799) (lf 6862972514117985091624) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 900825486644019264) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 9002803819577788989454) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9961593105863866925062) (lf 3260709) (lf 7010555471708161441828) (lf 9961593105863866925062)) (node (lf 8781442908838841073806) (lf 15033720928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 98531217785703672605851654) (lf 13422362668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1144037459111116896) (lf 1908841) (lf 1908841))) (node (node (lf 3825410057) (lf 3440975) (lf 936839987327369254) (lf 3825410057)) (node (lf 64324987297813) (lf 864774699392434200) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405666967755) (lf 1008901982096457774) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 1153044111965552688) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1368103) (lf 3359103) (lf 1153018270220517424) (lf 1368103)) (node (lf 864792845495894168) (lf 1144001175226843166) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728663) (lf 8855301946572114755638) (lf 1728663) (lf 1728663)) (node (lf 111830139851395719213236274) (lf 8707691939896383438856) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8560118009301034107016) (lf 900827139535339566) (lf 1044939574134423612) (lf 8560118009301034107016)) (node (lf 105015911309471) (lf 92367030222888) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510288977) (lf 116561118134336) (lf 6510288977) (lf 6510288977)) (node (lf 140204578824383) (lf 8781713106670514438158) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 2483200005) (lf 141304358772929) (lf 9445525680646158417940) (lf 2483200005)) (node (lf 59927477723173) (lf 1080963977066709046) (lf 1153051255569743932) (lf 59927477723173)) (node (lf 4362592313) (lf 7600959370658021179432) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 8855392028460266979400) (lf 1892515) (lf 1892515))) (node (node (lf 1712305) (lf 3162419) (lf 855774093315112996) (lf 1712305)) (node (lf 106114751783081) (lf 711652312061558808) (lf 106114751783081) (lf 106114751783081)) (node (lf 99135164195684672269221896) (lf 1008901980485484590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 1004399484933111844) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671579283) (lf 3440987) (lf 828755793951522858) (lf 10671579283)) (node (lf 105015777091735) (lf 116558433779736) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716473473078771784) (lf 1008908577555300404) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926084202577) (lf 6051171642093026263048) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1384489) (lf 1144021517937393688) (lf 9445831940813982957616) (lf 1384489)) (node (lf 1126004372998078618) (lf 864777997927317534) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 139650191573046) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 9002947931467330224136) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 9002893894868871446548) (lf 11208417415)) (node (lf 34637770743823) (lf 1008913531800387648) (lf 9002947964452679057476) (lf 34637770743823)) (node (lf 106115691389105) (lf 1080956277599633448) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 123153356161100) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801122309) (lf 3277117) (lf 8707800041680603316260) (lf 46732801122309)) (node (lf 92487031301390908245950482) (lf 7084333434206809341976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560226109437932765320) (lf 9371783754641110941742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 1044957720237375526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 4362330137) (lf 3309929) (lf 8707746001783609655338) (lf 4362330137)) (node (lf 66524279136309) (lf 7600815249972386922526) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990867) (lf 123151745384500) (lf 1990867) (lf 1990867)) (node (lf 111225898279994892218925104) (lf 8560027915313891016712) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 57727112224777) (lf 13087522846) (lf 9002893911361545863218) (lf 57727112224777)) (node (lf 69823350956087) (lf 116558836432926) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 8855392020763685584954) (lf 1810643) (lf 1810643)) (node (lf 113643749955258445950943288) (lf 8707610878401625505806) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 110512261111943) (lf 3490073) (lf 765702100633337892) (lf 110512261111943)) (node (lf 105015105904807) (lf 131954482479180) (lf 9003083092232709718120) (lf 105015105904807)) (node (lf 46734412161093) (lf 426028) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 139651802185806) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671546515) (lf 3293511) (lf 7674638259462424887334) (lf 10671546515)) (node (lf 29140480991253) (lf 7379517368183718068248) (lf 29140480991253) (lf 29140480991253)) (node (lf 12249124504285802504260) (lf 1008901980485681198) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 61029808201775) (lf 1153037514493132842) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1351717) (lf 3277173) (lf 7231952435987167510576) (lf 1351717)) (node (lf 66524279021593) (lf 8264925058224903012382) (lf 66524279021593) (lf 66524279021593)) (node (lf 974937) (lf 983092) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 6789194527430081380360) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97318121808009) (lf 109962102112300) (lf 8707746009480191049784) (lf 97318121808009)) (node (lf 96114251527134608856825886) (lf 8264925063722461151272) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305045) (lf 1080969471202000960) (lf 15101305045) (lf 15101305045)) (node (lf 70927023726655) (lf 882783596854083598) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11745222791) (lf 3211559) (lf 8707655926492527198244) (lf 11745222791)) (node (lf 1450033) (lf 131954482544752) (lf 1450033) (lf 1450033)) (node (lf 15503843527) (lf 622636) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 139654083887216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 101715094462613) (lf 3211601) (lf 1098969576328626214) (lf 101715094462613)) (node (lf 93091568025198314593222676) (lf 8265042148516679974936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 131953073193006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 1153019369732333618) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88859811084653856798556166) (lf 3473791) (lf 9002866888664269963312) (lf 88859811084653856798556166)) (node (lf 34638710399019) (lf 819742001653530654) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023623) (lf 8855337975369133785142) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243))) (node (node (lf 90068884532267569981440010) (lf 1080959579020197934) (lf 936856480001851452) (lf 90068884532267569981440010)) (node (lf 140200551866527) (lf 819747499211669544) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764496) (lf 9371954901322555981888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9445881521099197104318) (lf 6567779561946705330196) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90119) (lf 70927023808609) (lf 9002749779680795328532) (lf 90119)) (node (lf 128655344099490) (lf 107214597963828) (lf 1153029265336860732) (lf 128655344099490)) (node (lf 7084410014100092207262) (lf 8264979106917989695528) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876647) (lf 1144019866925072448) (lf 876647) (lf 876647))) (node (node (lf 96217938911367) (lf 3162411) (lf 801730897652367396) (lf 96217938911367)) (node (lf 62125695688745) (lf 1144046259834699888) (lf 62125695688745) (lf 62125695688745)) (node (lf 57729259987013) (lf 1080987063388209196) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 1004399483054063624) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 119309428007049) (lf 3391829) (lf 6789194546121779052586) (lf 119309428007049)) (node (lf 65424767508519) (lf 927825091357147160) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535523156041) (lf 864791188308672564) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762365821102) (lf 129749620514876) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 100616656707719) (lf 783709901133471768) (lf 8707800048277673082928) (lf 100616656707719)) (node (lf 34638576115755) (lf 7600896314765679738910) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 113261912113206) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 1152996279987961864) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4764803079) (lf 1157564758318907584) (lf 828743699323617300) (lf 4764803079)) (node (lf 26941189349391) (lf 878307492936286266) (lf 8560172060188781084734) (lf 26941189349391)) (node (lf 35738222010417) (lf 9371846801737359360040) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1080973869785677896) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3359031) (lf 1071946878650122276) (lf 82814444134824463330082835)) (node (lf 16174686383) (lf 6715371531134182948888) (lf 16174686383) (lf 16174686383)) (node (lf 128107132035271) (lf 7084369475098456277038) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 1044957720103157796) (lf 7315742763) (lf 7315742763))) (node (node (lf 14765211796) (lf 3473761) (lf 936842186350624810) (lf 14765211796)) (node (lf 135801968418983) (lf 1080947481506611224) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353743) (lf 1080969471201902644) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 7674485120582419595272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 31339370061863) (lf 878307491057238046) (lf 855781789896507442) (lf 31339370061863)) (node (lf 33539064504365) (lf 900806794946347038) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627771322520) (lf 864793391090106426) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114783975) (lf 6272631653468280750094) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9740061028098481635332) (lf 3293449) (lf 6272640672762163413028) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 12886237248) (lf 9003074065242245660740) (lf 61026049777679)) (node (lf 1153027620231119024) (lf 139649252048936) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 983116) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295408787) (lf 3440961) (lf 9445777891021384646692) (lf 14295408787)) (node (lf 1089973376620322978) (lf 819738698689445912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5302231115) (lf 864786794020339758) (lf 5302231115) (lf 5302231115)) (node (lf 131957302051044) (lf 116009885728810) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 158336117096472) (lf 3244399) (lf 9003074050948594499626) (lf 158336117096472)) (node (lf 66524279136297) (lf 92369580261406) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762089264516544363790356) (lf 13825065012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 6789149491433807593480) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 97318121824421) (lf 837761900606865448) (lf 855785088431390776) (lf 97318121824421)) (node (lf 34638576148511) (lf 131951999451166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 1080966173204283450) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 6567833601843698991118) (lf 2056315) (lf 2056315)))) (node (node (node (lf 900812294652502150) (lf 3522847) (lf 8707628904894762926116) (lf 900812294652502150)) (node (lf 131403384971407) (lf 1080980471888609364) (lf 9445831974898843418734) (lf 131403384971407)) (node (lf 125357748953282) (lf 12482723884) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577798375) (lf 9372026969911710318676) (lf 16577798375) (lf 16577798375))) (node (node (lf 6715326495144419672198) (lf 3457353) (lf 828753594928267302) (lf 6715326495144419672198)) (node (lf 64325524332597) (lf 100065759117336) (lf 64325524332597) (lf 64325524332597)) (node (lf 61028197523471) (lf 8855364992568851546158) (lf 61028197523471) (lf 61028197523471)) (node (lf 110621361578709332299202606) (lf 122607358148656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88255274414891845003001860) (lf 3449251) (lf 855780690384879664) (lf 88255274414891845003001860)) (node (lf 106115288719513) (lf 819741997224329246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777875) (lf 8264979114614571089974) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014928) (lf 9002803816279254106120) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101716705222793) (lf 95668450787374) (lf 9445777902016500924472) (lf 101716705222793)) (node (lf 106115691372719) (lf 864783491727261736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1040479) (lf 8855365002464456196160) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 1098956382189092878) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597575) (lf 70927023611969) (lf 6494019607249497178132) (lf 1597575)) (node (lf 59926672416811) (lf 131954482479156) (lf 1153035862406725692) (lf 59926672416811)) (node (lf 9371810785588483047582) (lf 7600923341861002149928) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 1080973869248512072) (lf 1925349) (lf 1925349))) (node (node (lf 1450127) (lf 3457327) (lf 9445534696641506197540) (lf 1450127)) (node (lf 62126769446957) (lf 17047249022) (lf 62126769446957) (lf 62126769446957)) (node (lf 57729796874309) (lf 16107044908) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 950356287928270862) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7674638261661448142890) (lf 7969822186296669536392)) (node (lf 93696104730989123407855638) (lf 10201169944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434569) (lf 1080963973643681844) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 134154579509308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 127005875364007) (lf 1080971123154092056) (lf 9003056039848619868208) (lf 127005875364007)) (node (lf 94905178124557991190806554) (lf 9371783745845017919518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 1008906380142968886) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615636) (lf 9445588724443871952904) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 936830091722719252) (lf 9597689991)) (node (lf 61026184060967) (lf 12483584058) (lf 9003056047545201262654) (lf 61026184060967)) (node (lf 70922862567473) (lf 8855364989270316662824) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315726437) (lf 1144024264971583560) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3506487) (lf 8707718976887310499876) (lf 12013723795)) (node (lf 16174817457) (lf 8264898033328603856920) (lf 16174817457) (lf 16174817457)) (node (lf 114912455598217) (lf 8264961095818015064110) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 1062972118612672548) (lf 15906726091) (lf 15906726091))) (node (node (lf 86441664369572064459407374) (lf 3162467) (lf 1098971775351881770) (lf 86441664369572064459407374)) (node (lf 9076626847213796245654) (lf 139648178307096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206729) (lf 927851479636181044) (lf 15101206729) (lf 15101206729)) (node (lf 70926084153425) (lf 6125057697579801018376) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 57728185999399) (lf 1008895937332641822) (lf 1071954575231516722) (lf 57728185999399)) (node (lf 1564735) (lf 86869472280606) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 8855337977568157040698) (lf 761883) (lf 761883)) (node (lf 66528440393833) (lf 7674584203072756809742) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9740205152083657170950) (lf 3260687) (lf 7674593222366639472676) (lf 9740205152083657170950)) (node (lf 105015240155307) (lf 927851487487967304) (lf 8781695128555888640080) (lf 105015240155307)) (node (lf 140750441873584) (lf 100059182432300) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443547813) (lf 8855446074954330406990) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080579607) (lf 3178821) (lf 9445831934216913190948) (lf 2080579607)) (node (lf 33538930286643) (lf 927825091356950552) (lf 33538930286643) (lf 33538930286643)) (node (lf 128656686538946) (lf 7600959373956556062766) (lf 128656686538946) (lf 128656686538946)) (node (lf 16108069092) (lf 950373881993625642) (lf 16108069092) (lf 16108069092))) (node (node (lf 319523) (lf 3375473) (lf 801737494722134064) (lf 319523)) (node (lf 66524816023605) (lf 1008893184392396830) (lf 66524816023605) (lf 66524816023605)) (node (lf 134704470204565) (lf 1080987063388209204) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363505) (lf 8707610875103090622472) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101716705222823) (lf 927833893154439208) (lf 1062950674377441336) (lf 101716705222823)) (node (lf 69823216705567) (lf 92367030157352) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 7600959383852160712768) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 8560081961807954444302) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 43432789794827) (lf 3178789) (lf 6567833613938326896676) (lf 43432789794827)) (node (lf 131404458745999) (lf 123156242038880) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302198343) (lf 1008916274136809516) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 131956428636256) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677893641) (lf 3457357) (lf 9445561719338782097446) (lf 1677893641)) (node (lf 33538661720085) (lf 837753101628162072) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929432590) (lf 8265096203806836424750) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 1062965522348212272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 125355601207458) (lf 3187075) (lf 1062946276330930224) (lf 125355601207458)) (node (lf 105565532897448) (lf 1008893184392462366) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777815) (lf 7379562420672666271798) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 828737102253850632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8560118009301034123428) (lf 878304193596047406) (lf 9445804923614265196600) (lf 8560118009301034123428)) (node (lf 140200686117039) (lf 954855485616848936) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 8265096213702441074752) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 8560226076996030562318) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1409359877) (lf 70926084087873) (lf 792714902304587796) (lf 1409359877)) (node (lf 33538393350181) (lf 878307492667850806) (lf 1153049056546455612) (lf 33538393350181)) (node (lf 35738356260913) (lf 105564391079976) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 8855365006862502707272) (lf 1925351) (lf 1925351))) (node (node (lf 14027202703) (lf 3260721) (lf 8781478931584518651940) (lf 14027202703)) (node (lf 11216124826914795126824) (lf 7379409281792660979736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 57729796874249) (lf 837765192095268910) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 950352990869733412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1302683) (lf 3539287) (lf 9445525692740786323498) (lf 1302683)) (node (lf 101717107957911) (lf 8265096191712208519192) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192781) (lf 900822184887795764) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202601) (lf 1099008065611399276) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8486285992611741450374) (lf 10939990040) (lf 9445795912016963928112) (lf 8486285992611741450374)) (node (lf 138001260109995) (lf 7822284265248361283614) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 9372026953419035902006) (lf 5973286937) (lf 5973286937)) (node (lf 134706416615636) (lf 8560226073697495678984) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1153002877057728532) (lf 10134610055)) (node (lf 34637770743847) (lf 927847081589628992) (lf 9445831948510564352062) (lf 34637770743847)) (node (lf 8657575993) (lf 8855446054063609479208) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 13825065036) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122323) (lf 3391803) (lf 8707745998485074772004) (lf 46732801122323)) (node (lf 63225878454323) (lf 83570937135128) (lf 63225878454323) (lf 63225878454323)) (node (lf 128107668906121) (lf 7084387489496965791790) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 950352991003951142) (lf 16040943787) (lf 16040943787))) (node (node (lf 999903581552459918) (lf 3178857) (lf 9445588743135569625130) (lf 999903581552459918)) (node (lf 35737953558581) (lf 7084306415907579953182) (lf 35737953558581) (lf 35737953558581)) (node (lf 696403) (lf 109959216431156) (lf 696403) (lf 696403)) (node (lf 111225898279995991999184976) (lf 738665109706276872) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 57727649128485) (lf 89620801847326) (lf 8707718984583891894322) (lf 57727649128485)) (node (lf 69823350956091) (lf 113260301500446) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 102262635069498) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 9445471634152094990350) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13490004103) (lf 3277077) (lf 9445480653445977653284) (lf 13490004103)) (node (lf 131403519221927) (lf 113262784528460) (lf 8781713156148537688168) (lf 131403519221927)) (node (lf 1630403) (lf 5100699692) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 131955220676686) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671562903) (lf 3342661) (lf 6789194543922755797030) (lf 10671562903)) (node (lf 33538661834789) (lf 83570937200664) (lf 33538661834789) (lf 33538661834789)) (node (lf 12249052440094493458500) (lf 900815591039369262) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574799) (lf 1062942977796333610) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1368227) (lf 3482023) (lf 9445534703238575964208) (lf 1368227)) (node (lf 35737953443865) (lf 7084333437505344225310) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 131949449314356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 7674611221371986198536) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 128105521160359) (lf 1080971124227833896) (lf 8707718987882426777656) (lf 128105521160359)) (node (lf 69823216607263) (lf 7084333443002902364200) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 109964048269376) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 9445525677347623534606) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9961593105864873598986) (lf 3309861) (lf 7231916400593078714404) (lf 9961593105864873598986)) (node (lf 8781505959783715651726) (lf 15033172035) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893181639) (lf 113254932774956) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 139653010145376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972893705) (lf 3457359) (lf 1044926379994873894) (lf 5972893705)) (node (lf 93089501971846011145191444) (lf 105563317338136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967751) (lf 123156980039726) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 122607492366386) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30239724216359) (lf 3383707) (lf 8560145030894435418160) (lf 30239724216359)) (node (lf 105565532782744) (lf 6863008537417445982238) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827015) (lf 864791192066850870) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 9445561702846107680776) (lf 16577896691) (lf 16577896691))) (node (node (lf 32438747504683) (lf 927837191689322542) (lf 1062953972912341052) (lf 32438747504683)) (node (lf 140200551866551) (lf 11274715176) (lf 140200551866551) (lf 140200551866551)) (node (lf 8657838161) (lf 8855446067257749012544) (lf 8657838161) (lf 8657838161)) (node (lf 140204310388927) (lf 9445795893325266255886) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 4630814725) (lf 141303419248833) (lf 6789203541226405904404) (lf 4630814725)) (node (lf 11068532865974057410596) (lf 1080971125167358006) (lf 1099009158747635772) (lf 11068532865974057410596)) (node (lf 70922862583865) (lf 7822320299542938452008) (lf 70922862583865) (lf 70922862583865)) (node (lf 1990891) (lf 116561655005256) (lf 1990891) (lf 1990891))) (node (node (lf 14027202697) (lf 3195187) (lf 882795691481989156) (lf 14027202697)) (node (lf 11879702697) (lf 86871619387416) (lf 11879702697) (lf 11879702697)) (node (lf 99135754527527676485877768) (lf 1080959575597154350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110232232) (lf 1004400584444756004) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12550660251) (lf 3318163) (lf 8560118005998136262698) (lf 12550660251)) (node (lf 135802505339063) (lf 8855446045267516456984) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716473473078755400) (lf 1080966172666970164) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202545) (lf 6272532570977943535624) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 26940786663461) (lf 89620801290270) (lf 828760191998033970) (lf 26940786663461)) (node (lf 1126004372998013082) (lf 105563719991326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 7379562422871689527354) (lf 14564368537) (lf 14564368537)) (node (lf 8121147447) (lf 8707908112678497615880) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 9445615752638705991700) (lf 13356032135)) (node (lf 61027123585067) (lf 1080969474624847936) (lf 9445669822222513602628) (lf 61027123585067)) (node (lf 141300197744825) (lf 131952670539816) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 15033172044) (lf 15906709733) (lf 15906709733))) (node (node (lf 10182836929063844724740) (lf 3162431) (lf 8781587017975575740452) (lf 10182836929063844724740)) (node (lf 102816619585683) (lf 7379481339386699038744) (lf 102816619585683) (lf 102816619585683)) (node (lf 8560262138234951729288) (lf 864786791067549742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930162339885) (lf 950356289807319082) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 6509813785) (lf 3342697) (lf 8707800044979138199594) (lf 6509813785)) (node (lf 35737953558569) (lf 7822176178857304195102) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728659) (lf 8053686324) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 8707601867903835865096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31339370061833) (lf 1144021518340046878) (lf 9002947954557074407474) (lf 31339370061833)) (node (lf 35738356146207) (lf 1008893186003435550) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 116560715481146) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445950812216) (lf 6494019603950962294798) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11342651529) (lf 3522841) (lf 7010528450110397169700) (lf 11342651529)) (node (lf 96218744414351) (lf 13087211596) (lf 9445831971600308535400) (lf 96218744414351)) (node (lf 97926681079912863791333380) (lf 1008906378532012076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 8855446078252865290324) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159251) (lf 3342663) (lf 8560081975002093977638) (lf 12282159251)) (node (lf 64324987412517) (lf 819738700165857304) (lf 64324987412517) (lf 64324987412517)) (node (lf 1695823) (lf 1080959575597350958) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 950357389721616432) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29140078370853) (lf 3252619) (lf 8560118009296671146032) (lf 29140078370853)) (node (lf 94298575369917379513745432) (lf 8855220868584682405918) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974919) (lf 139646433427508) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 792708305234821128) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 128104984289445) (lf 109964249595948) (lf 9002893914660080746552) (lf 128104984289445)) (node (lf 106115691405495) (lf 8855220874082240544808) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 105561169952832) (lf 1843421) (lf 1843421)) (node (lf 115457138711704186634747998) (lf 936826793187835918) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13892706439) (lf 3227943) (lf 8781442902787499622436) (lf 13892706439)) (node (lf 26941189365801) (lf 16107044899) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165191) (lf 1008919572671741996) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 17046683768) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 101715094462601) (lf 3244369) (lf 1153012772662378534) (lf 101715094462601)) (node (lf 1499191) (lf 8855337958876459368472) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 11677925422) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 936849883133509688) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88859811120682653817520134) (lf 3506559) (lf 9445588746434104508464) (lf 88859811120682653817520134)) (node (lf 33539064487979) (lf 100066161770526) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 900819989085880374) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 129205167055019) (lf 1080971124630487086) (lf 1044942872669356092) (lf 129205167055019)) (node (lf 105015642808479) (lf 100066832859176) (lf 105015642808479) (lf 105015642808479)) (node (lf 1153045214564942040) (lf 1080969471739166784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881518900173848766) (lf 6789140490831622602772) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 155655) (lf 70927023808577) (lf 9445471637450629873684) (lf 155655)) (node (lf 1053944579064422562) (lf 102265520603188) (lf 1044949469739221052) (lf 1053944579064422562)) (node (lf 9371810785588751548590) (lf 102265856147496) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 942183) (lf 139650862661696) (lf 942183) (lf 942183))) (node (node (lf 113811198828687) (lf 3195179) (lf 8707664933691781955620) (lf 113811198828687)) (node (lf 62126769446959) (lf 1335416) (lf 62126769446959) (lf 62126769446959)) (node (lf 40136939708425) (lf 123153356161068) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1004403881100640264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 828746454143238280) (lf 3473749) (lf 792726996932493354) (lf 828746454143238280)) (node (lf 34638307680295) (lf 1008889885857775640) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412365) (lf 900819985864507444) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 129756532932668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 127005875314855) (lf 89620398637080) (lf 8781587024572645507120) (lf 127005875314855)) (node (lf 94902964506261946789871642) (lf 8264979101420431556638) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 8855392018564662329398) (lf 5973385289) (lf 5973385289)) (node (lf 66528306044981) (lf 7231979435594699227144) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 2617368583) (lf 1157564758318907584) (lf 8707691946493453205524) (lf 2617368583)) (node (lf 61026184060971) (lf 900827140340645946) (lf 8560226103384309628990) (lf 61026184060971)) (node (lf 4362575929) (lf 1008898681950797864) (lf 4362575929) (lf 4362575929)) (node (lf 1597603) (lf 131954818023496) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3408183) (lf 1098968476816998436) (lf 10134659219)) (node (lf 12953460905) (lf 7084306412609045069848) (lf 12953460905) (lf 12953460905)) (node (lf 114912455614601) (lf 7379517380278345973806) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 1062939679261351972) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302559) (lf 3490145) (lf 1044928579018129450) (lf 1302559)) (node (lf 7010591510958326464662) (lf 131951596797976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206735) (lf 105561169854516) (lf 15101206735) (lf 15101206735)) (node (lf 70926084186193) (lf 8781289765007005958152) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 26940786663433) (lf 900827138461597726) (lf 882803388063383602) (lf 26940786663433)) (node (lf 35738221977645) (lf 109961766567966) (lf 35738221977645) (lf 35738221977645)) (node (lf 778333) (lf 105565599039546) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 6493992582353198022670) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740205143286557491204) (lf 3326217) (lf 6494001601647080685604) (lf 9740205143286557491204)) (node (lf 61027123585039) (lf 13087801408) (lf 9445795923012080205892) (lf 61027123585039)) (node (lf 140750441922744) (lf 95661001654316) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 17046683724) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295441557) (lf 3473729) (lf 8781713118765142343716) (lf 14295441557)) (node (lf 1089971177395601554) (lf 864774695634239512) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7181279307) (lf 105564793733166) (lf 7181279307) (lf 7181279307)) (node (lf 131957302051044) (lf 122606955495466) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 158336117375006) (lf 3285391) (lf 9445795908718429044778) (lf 158336117375006)) (node (lf 66524279136281) (lf 9371702681051725103134) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974726248130400632852) (lf 1008922871206674484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 747672308961034248) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101716168335525) (lf 878307491728326696) (lf 882806686598266936) (lf 101716168335525)) (node (lf 69823216705591) (lf 9372026940224896368670) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 131953878499386) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 6789194530728616263694) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2885804043) (lf 3244321) (lf 8781415881189735350308) (lf 2885804043)) (node (lf 105015105872015) (lf 14228414548) (lf 105015105872015) (lf 105015105872015)) (node (lf 1026937276696404162) (lf 12885426220) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 14228062292) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253401) (lf 3375437) (lf 7674674288259443916838) (lf 1253401)) (node (lf 31339638464533) (lf 9371765728147973521432) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 927837188803641390) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 1044951123838697520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88255274414894044026257412) (lf 3473785) (lf 882802288551755824) (lf 88255274414894044026257412)) (node (lf 101717107875993) (lf 900806791724957726) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827033) (lf 8855274924974350483510) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 9445525674049088651272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 128105521225897) (lf 107214061076526) (lf 8781713129760258621496) (lf 128105521225897)) (node (lf 106115691372703) (lf 900812289283096616) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 927847084408291392) (lf 778271) (lf 778271)) (node (lf 141304358985975) (lf 1152999578522845198) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1335443) (lf 70926621089889) (lf 765693304540315668) (lf 1335443)) (node (lf 33538124898341) (lf 1335348) (lf 1062977062656868412) (lf 33538124898341)) (node (lf 9371806279240076607646) (lf 8265006128515753967656) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990885) (lf 109959216463944) (lf 1990885) (lf 1990885))) (node (node (lf 1712271) (lf 3178801) (lf 828752495416639524) (lf 1712271)) (node (lf 62126769446953) (lf 6198817661073102192664) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535120437257) (lf 983084) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 116008006680590) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 972878684850667656) (lf 3424599) (lf 8560081977201117233194) (lf 972878684850667656)) (node (lf 93696104730989123407757334) (lf 1143997876692156440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192783) (lf 100063611633716) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202605) (lf 134155384815676) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 127005875298439) (lf 89620399194136) (lf 9445777897618454413360) (lf 127005875298439)) (node (lf 105015911276715) (lf 7379562407478526738462) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 123157516910646) (lf 8120967257) (lf 8120967257)) (node (lf 16443654372) (lf 7674728314962298044424) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1044916484390223892) (lf 10134560903)) (node (lf 34637904994319) (lf 13087752250) (lf 9445777905315035807806) (lf 34637904994319)) (node (lf 8657575997) (lf 113260972589096) (lf 8657575997) (lf 8657575997)) (node (lf 7852597349) (lf 139651399532616) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 9445588739837034741796) (lf 7748434236364146507923)) (node (lf 1080969475564880040) (lf 8855193843688383250456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 128107668906181) (lf 819750797746552878) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 1099000915631702052) (lf 15906726059) (lf 15906726059))) (node (node (lf 105014032031887) (lf 3195235) (lf 1153014971685634090) (lf 105014032031887)) (node (lf 9076653869361651826838) (lf 6420223629252828135454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16174948553) (lf 954873077803057204) (lf 16174948553) (lf 16174948553)) (node (lf 70926084153393) (lf 6272631650169745866760) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 57727112241161) (lf 1008913529518686238) (lf 1098976173398392882) (lf 57727112241161)) (node (lf 35738356244535) (lf 10603823134) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 900822188109135930) (lf 1007699) (lf 1007699)) (node (lf 70926621139049) (lf 8560027918612425900046) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 8560036937906308562980) (lf 9740205152083657170948)) (node (lf 131403519221931) (lf 1080973874818842696) (lf 8781713142954398154832) (lf 131403519221931)) (node (lf 565315) (lf 102258474123308) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1008919574282502222) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691192343) (lf 3195205) (lf 6494019617145101828134) (lf 3691192343)) (node (lf 31339638579237) (lf 954846689523826712) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388921925) (lf 7822320302841473335342) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1044951123436044330) (lf 1957999) (lf 1957999))) (node (node (lf 352291) (lf 3408241) (lf 7010564485504485965872) (lf 352291)) (node (lf 31339638497305) (lf 10603560990) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406084) (lf 123153356161076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507191877809) (lf 9445480638052814864392) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97318121824393) (lf 954855490918711336) (lf 1071957873766400056) (lf 97318121824393)) (node (lf 34638307647519) (lf 11274649640) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 8707655914397899292686) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 43433863667727) (lf 3195173) (lf 6789194542823244169252) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 123158389522528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6912811079) (lf 1080973869248479276) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 9372026976508780085344) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410069) (lf 3359055) (lf 855775192826740774) (lf 3825410069)) (node (lf 64325524299813) (lf 102264782405656) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644899552838074382) (lf 116559910174766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 1062972119417978928) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 125355601207458) (lf 3219847) (lf 1071953475719888944) (lf 125355601207458)) (node (lf 105565532897432) (lf 86869472083998) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728711) (lf 7600923349557583544374) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 7674674271766769500168) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8560081976655523119240) (lf 864786790463569966) (lf 9445831945212029468728) (lf 8560081976655523119240)) (node (lf 140200686117023) (lf 1008898681950601256) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 8855392024062220468288) (lf 1826975) (lf 1826975)) (node (lf 141304358953151) (lf 8781695092272004923406) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 2483101701) (lf 141304358904033) (lf 8707655917696434176020) (lf 2483101701)) (node (lf 59926672416805) (lf 900827140072210486) (lf 1071986461069115452) (lf 59926672416805)) (node (lf 4362592317) (lf 9371810772940340330536) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 113263120072776) (lf 1990887) (lf 1990887))) (node (node (lf 1450121) (lf 3309873) (lf 9002839860469435924516) (lf 1450121)) (node (lf 11216124835161333678120) (lf 711652309108768792) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 57730333745161) (lf 900815587817979950) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461608) (lf 1004396186398179364) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1269907) (lf 3359067) (lf 801734196187250730) (lf 1269907)) (node (lf 135802102669491) (lf 8855392002071987912728) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 927843783054671924) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1153051261139943532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8486322021408760414342) (lf 10201096216) (lf 9003083061446384140336) (lf 8486322021408760414342)) (node (lf 855786745484361882) (lf 8265006123018195828766) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901657) (lf 12214796342) (lf 8120901657) (lf 8120901657)) (node (lf 16443539668) (lf 8707800026287440527368) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 9002866873271107174420) (lf 11208351879)) (node (lf 25841409253391) (lf 954868685058244672) (lf 8560226106682844512324) (lf 25841409253391)) (node (lf 8657575985) (lf 123156577386536) (lf 8657575985) (lf 8657575985)) (node (lf 7315693605) (lf 14227767372) (lf 7315693605) (lf 7315693605))) (node (node (lf 46730922074117) (lf 3178813) (lf 9445615761434799013924) (lf 46730922074117)) (node (lf 63225878470707) (lf 10200907800) (lf 63225878470707) (lf 63225878470707)) (node (lf 8560262142083443769540) (lf 8264979110216524578862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 1004399485067329574) (lf 16846250155) (lf 16846250155))) (node (node (lf 999903581552427150) (lf 3211625) (lf 7674728333653995716650) (lf 999903581552427150)) (node (lf 31339772813353) (lf 7379454321087469649950) (lf 31339772813353) (lf 31339772813353)) (node (lf 1745107) (lf 13422362676) (lf 1745107) (lf 1745107)) (node (lf 111225898279995991998988336) (lf 7231862342004387381256) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31338833158153) (lf 107212987891742) (lf 9002866889763781591090) (lf 31338833158153)) (node (lf 35738356211759) (lf 9371873817837565493278) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608356753915930) (lf 12482871354) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926621024313) (lf 6494001589552452780046) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 92919001325703) (lf 3375385) (lf 6494019616045590200356) (lf 92919001325703)) (node (lf 105015240155279) (lf 116561319460940) (lf 9003074085033454960744) (lf 105015240155279)) (node (lf 1663171) (lf 131948911951916) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 13825409102) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268893319) (lf 3162439) (lf 792724797909237798) (lf 10268893319)) (node (lf 33538661834773) (lf 10200973336) (lf 33538661834773) (lf 33538661834773)) (node (lf 12249124497688531386436) (lf 109962840309806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574767) (lf 1071972721200316458) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1400995) (lf 3506545) (lf 828759092486406192) (lf 1400995)) (node (lf 66524816023593) (lf 7379481342685233922078) (lf 66524816023593) (lf 66524816023593)) (node (lf 778329) (lf 16107044916) (lf 778329) (lf 778329)) (node (lf 141303419347153) (lf 8560054936911655288840) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 128104447402121) (lf 13087604776) (lf 7674728341350577111096) (lf 128104447402121)) (node (lf 96111964126363120197550110) (lf 7379481348182792060968) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 927847081589702720) (lf 6510321741) (lf 6510321741)) (node (lf 1144052310303654074) (lf 828740400788733966) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9961593105864873598982) (lf 3326245) (lf 7674638258362913259556) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 15033983072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15503794375) (lf 123151745384492) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 16107110512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84628054252196339615170568) (lf 3490127) (lf 1062940778772791334) (lf 84628054252196339615170568)) (node (lf 93091568025198314593337364) (lf 900803493458673688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405532717199) (lf 9371954891426951331886) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 1098976173398679602) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88858040197222780681601030) (lf 3408255) (lf 8707718983484380266544) (lf 88858040197222780681601030)) (node (lf 1531963) (lf 7084369466302363254814) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 105565330604086) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 855758700152324104) (lf 16846332147) (lf 16846332147))) (node (node (lf 90068884532267570048622626) (lf 927848737299611694) (lf 1098982770468175932) (lf 90068884532267570048622626)) (node (lf 105015911243935) (lf 1144006672784982056) (lf 105015911243935) (lf 105015911243935)) (node (lf 106390194929471084095537232) (lf 1008911877701107776) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099734106334) (lf 6272631656766815633428) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1105927) (lf 141304291786976) (lf 801722101559345172) (lf 1105927)) (node (lf 1433647) (lf 12215148598) (lf 1153052355081388092) (lf 1433647)) (node (lf 4362592305) (lf 8265042157312772997160) (lf 4362592305) (lf 4362592305)) (node (lf 1925315) (lf 8855446071655795523656) (lf 1925315) (lf 1925315))) (node (node (lf 114361021612168) (lf 3375413) (lf 936838887815741476) (lf 114361021612168)) (node (lf 132503030849705) (lf 9371657641756916432920) (lf 132503030849705) (lf 132503030849705)) (node (lf 99135754527527676485861384) (lf 95665565106222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 1004403882979688484) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12550627475) (lf 3375457) (lf 8707691958588081111082) (lf 12550627475)) (node (lf 101717107859607) (lf 1008889887468552216) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573321) (lf 102262634922036) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 6493893499862860808200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31338833174565) (lf 107212987334686) (lf 7674674294856513683506) (lf 31338833174565)) (node (lf 1126002723126591642) (lf 9371810767442782191646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 7600923351756606799930) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 9445777875628221857800) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 9002947938064399990804) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1080971125838446656) (lf 8707908145663846449220) (lf 61026049810447)) (node (lf 141300197744817) (lf 9372026945722454507560) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 1144037459110920268) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182981044251920580612) (lf 3277119) (lf 8707908128071660404772) (lf 10182981044251920580612)) (node (lf 133603213631667) (lf 783709903146827800) (lf 133603213631667) (lf 133603213631667)) (node (lf 8560262142083443769480) (lf 7600923345159537033262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 1004399485335765034) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6510092319) (lf 3195245) (lf 8707908131370195288106) (lf 6510092319)) (node (lf 35737953558553) (lf 8264898036627138740254) (lf 35737953558553) (lf 35737953558553)) (node (lf 1744981) (lf 622644) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 9002749773083725561864) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 57728186064937) (lf 783718705078321192) (lf 9003056040948131495986) (lf 57728186064937)) (node (lf 69823350956079) (lf 123155906297886) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 1008908579166224442) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 6789167509130851991566) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13490135177) (lf 3359007) (lf 7231889378995314442276) (lf 13490135177)) (node (lf 131403384971431) (lf 1597516) (lf 9003083094431732973676) (lf 131403384971431)) (node (lf 97926681115941660810297348) (lf 100063611633708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1008922872817385556) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671546503) (lf 3375433) (lf 8707655927592038826022) (lf 10671546503)) (node (lf 64324987412501) (lf 8264961083723387158552) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523106831) (lf 11677564974) (lf 44535523106831) (lf 44535523106831)) (node (lf 110621361578709332567834670) (lf 950360688256548912) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88253503491431971867082756) (lf 3375481) (lf 8707691961886615994416) (lf 88253503491431971867082756)) (node (lf 94300641436780481776877608) (lf 783713204634501150) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 581655) (lf 17046683700) (lf 581655) (lf 581655)) (node (lf 141303419314353) (lf 7674638242969750470664) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101716168319113) (lf 123156241842220) (lf 8707800052675719594040) (lf 101716168319113)) (node (lf 106115691405487) (lf 95668786282536) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 12885524544) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186634616894) (lf 1044913185855340558) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11745353871) (lf 3260711) (lf 9002803831672416895012) (lf 11745353871)) (node (lf 35737416622125) (lf 16107462768) (lf 35737416622125) (lf 35737416622125)) (node (lf 8486430125394151096454) (lf 1080977167783411756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 1004392885984198664) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 101715094446217) (lf 3293521) (lf 8560226090190170095654) (lf 101715094446217)) (node (lf 34638441930803) (lf 900803496411463704) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125265038) (lf 1144009971320422446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 1044957721445335096) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88859811120685952352403462) (lf 3539327) (lf 8707746005082144538672) (lf 88859811120685952352403462)) (node (lf 33539064487963) (lf 9371765731446508404766) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023575) (lf 109963377180726) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1062924286098374664) (lf 2007157) (lf 2007157))) (node (node (lf 102266259726498) (lf 11678277678) (lf 1062957271447273532) (lf 102266259726498)) (node (lf 140200551833775) (lf 9371765736944066543656) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214564942032) (lf 131954281152576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9408965512754617893054) (lf 738671706776043540) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 70927023743073) (lf 747678906030800916) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 105564055535668) (lf 1062963868517138492) (lf 26941055131685)) (node (lf 9371810785588751548574) (lf 9371783751342576058408) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 106994141370981130044981282) (lf 927851479636213832) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927837191354310790) (lf 3309867) (lf 8781451909986754379812) (lf 927837191354310790)) (node (lf 35737416605737) (lf 1597560) (lf 35737416605737) (lf 35737416605737)) (node (lf 57729796874311) (lf 15033172012) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 1044957718224109576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 972861642219094152) (lf 3539285) (lf 7010555475006696325162) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 1080947480969445400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843434573) (lf 954863182198259764) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372022478413690945710) (lf 129749620613180) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 127004935774343) (lf 878301993096364056) (lf 8707908134668730171440) (lf 127004935774343)) (node (lf 94905178124558541550665770) (lf 8855274911780210950174) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 116560447045686) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 7674701293364533772296) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4764852231) (lf 141303352131776) (lf 9002839851673342902292) (lf 4764852231)) (node (lf 34637904994343) (lf 954870335869190202) (lf 9445669818923978719294) (lf 34637904994343)) (node (lf 70922862567481) (lf 1080956277062467624) (lf 70922862567481) (lf 70922862567481)) (node (lf 8929278100447367282850) (lf 9372026963314640552008) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3424567) (lf 1153011673150750756) (lf 10403094675)) (node (lf 132504104607913) (lf 756688305382555672) (lf 132504104607913) (lf 132504104607913)) (node (lf 128106595147913) (lf 819750794793762862) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1062965521542905892) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563215) (lf 3514795) (lf 1062942977796046890) (lf 2080563215)) (node (lf 9076653869361651925158) (lf 10201530392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948559) (lf 12885426228) (lf 16174948559) (lf 16174948559)) (node (lf 70926084186161) (lf 7674512142180183867400) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 57727649128487) (lf 107212987531294) (lf 1044932977064640562) (lf 57727649128487)) (node (lf 11658630518499585720364) (lf 1008893184392658974) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761931) (lf 9371810782835944980538) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 6789140487533087719438) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205152082650513412) (lf 3162383) (lf 6789149506826970382372) (lf 9740205152082650513412)) (node (lf 91277957943850287122169894) (lf 1144021520621748288) (lf 9445831951809099235396) (lf 91277957943850287122169894)) (node (lf 140750441922736) (lf 1008901980485435436) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906676901) (lf 8855392031758801862734) (lf 15906676901) (lf 15906676901))) (node (node (lf 116558434312338) (lf 3522881) (lf 9003074047650059616292) (lf 116558434312338)) (node (lf 1089973376418857106) (lf 900803493190074392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5167996939) (lf 9371810776238875213870) (lf 5167996939) (lf 5167996939)) (node (lf 16108069098) (lf 950363986388828202) (lf 16108069098) (lf 16108069098))) (node (node (lf 158336117375000) (lf 3309935) (lf 9003083058147849257002) (lf 158336117375000)) (node (lf 35737953542185) (lf 783713199668428830) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974708232082422267924) (lf 14227767348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 7674593206973476683784) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 92919941079177) (lf 900812295390167080) (lf 936849882932019256) (lf 92919941079177)) (node (lf 34638576082975) (lf 10604183582) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 12483231802) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 792711603769704462) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1171471) (lf 3277089) (lf 9002776810074652622884) (lf 1171471)) (node (lf 131404458746023) (lf 14228676692) (lf 131404458746023) (lf 131404458746023)) (node (lf 125358554259650) (lf 109956263641132) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577847527) (lf 139652204838996) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677910025) (lf 3391821) (lf 8560118003799113007142) (lf 1677910025)) (node (lf 64325255864357) (lf 7379535382582227583000) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 113261375242286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 1044957720908464176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11275640994) (lf 3506553) (lf 936845484885508144) (lf 11275640994)) (node (lf 106115288604825) (lf 86866519293982) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 102266795671606) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 801715504489578504) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 128105521160329) (lf 878301994572759086) (lf 9003074058645175894072) (lf 128105521160329)) (node (lf 140200686117047) (lf 92364077432872) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843423) (lf 113262583201856) (lf 1843423) (lf 1843423)) (node (lf 141304358985967) (lf 7674728318260832927758) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597587) (lf 70926621089857) (lf 7010528441314304147476) (lf 1597587)) (node (lf 59926403964965) (lf 1597492) (lf 1071984262045827132) (lf 59926403964965)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 13422395464) (lf 1876163) (lf 1876163))) (node (node (lf 11879440521) (lf 3211569) (lf 8560118002699601379364) (lf 11879440521)) (node (lf 11215908654132681343016) (lf 711652307498156056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48933166948361) (lf 139646433427500) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 950352989795991572) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972878684850651272) (lf 3473751) (lf 8707655929791062081578) (lf 972878684850651272)) (node (lf 105015777091763) (lf 8855364980474223640600) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395977) (lf 12214255668) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 140751649374268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6715398561535624495238) (lf 107212585238552) (lf 8781713125362212110384) (lf 6715398561535624495238)) (node (lf 105015911211163) (lf 864777994974527518) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 9371954895824997842998) (lf 6510288921) (lf 6510288921)) (node (lf 16443654356) (lf 8707745983091911983112) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1062930883168141332) (lf 11208302727)) (node (lf 61027123601455) (lf 900825489529700416) (lf 9445795919713545322558) (lf 61027123601455)) (node (lf 4362543153) (lf 9371873823335123632168) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 1008919572671742028) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3277113) (lf 7674728330355460833316) (lf 1220629)) (node (lf 1466419) (lf 756688308335345688) (lf 1466419) (lf 1466419)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 1153037514090479652) (lf 16846282987) (lf 16846282987))) (node (node (lf 999886538786652302) (lf 3309923) (lf 8707718980185845383210) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 756691602306826270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175079633) (lf 1008916274136809524) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 6493992579054663139336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31339370061861) (lf 1080953531370700830) (lf 1153019369732145202) (lf 31339370061861)) (node (lf 35738356244527) (lf 8265069173412979130398) (lf 35738356244527) (lf 35738356244527)) (node (lf 679963) (lf 109963645616186) (lf 679963) (lf 679963)) (node (lf 70926621122665) (lf 8707601871202370748430) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 10268778631) (lf 3391763) (lf 8707610890496253411364) (lf 10268778631)) (node (lf 105015240155303) (lf 109964249989192) (lf 9445795929609149972560) (lf 105015240155303)) (node (lf 581699) (lf 105557411659820) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 123159127523406) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691241495) (lf 3227973) (lf 765703200144965670) (lf 3691241495)) (node (lf 31339638579221) (lf 1008889885857579032) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162629) (lf 8265042160611307880494) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929871) (lf 1062942977796235306) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 417827) (lf 3441009) (lf 8707664940288851722288) (lf 417827)) (node (lf 66524279119913) (lf 6715398556030482104350) (lf 66524279119913) (lf 66524279119913)) (node (lf 8117540287063797563540) (lf 15033172020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 6494019600652427411464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 128104984289447) (lf 1008898686447255592) (lf 1098979471933276216) (lf 128104984289447)) (node (lf 69823216672815) (lf 783718697629237288) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 8855337980866691924032) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816699) (lf 8781442890692871716878) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9961448981879698046982) (lf 3227941) (lf 792723698397610020) (lf 9961448981879698046982)) (node (lf 8781505959783715651750) (lf 15033172003) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4899528711) (lf 109959216431148) (lf 4899528711) (lf 4899528711)) (node (lf 15503777959) (lf 15033368672) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 3408207) (lf 882796790993616934) (lf 31337759285257)) (node (lf 64325524299797) (lf 864774696439644184) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858300615) (lf 8855446057362144362542) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192058031) (lf 1098994319367241776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15302172834) (lf 3416479) (lf 1098975073886765104) (lf 15302172834)) (node (lf 101717040758936) (lf 10603626526) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023635) (lf 8265006136212335362102) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 8560118009301034123400) (lf 900815593925050414) (lf 882809985133166652) (lf 8560118009301034123400)) (node (lf 105015911309487) (lf 1080956277062271016) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 954868682172563520) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 9003056021156922195982) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 4630585349) (lf 141304358904001) (lf 9002803822876323872788) (lf 4630585349)) (node (lf 59927477755949) (lf 954870335600754742) (lf 1099008059235991612) (lf 59927477755949)) (node (lf 35738356228145) (lf 900812289551695912) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 8265096218100487585864) (lf 1892547) (lf 1892547))) (node (node (lf 1712265) (lf 3326257) (lf 9445561718239270469668) (lf 1712265)) (node (lf 11216124835161333661736) (lf 8264852997332330070040) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 99135754527527676485877828) (lf 927837185984856110) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 950356289404665892) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1532059) (lf 3391835) (lf 8707664936990316838954) (lf 1532059)) (node (lf 105015777091751) (lf 954846691940007960) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716465226540220488) (lf 954865381221548084) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913457) (lf 1153051261945249900) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8486322024707295297670) (lf 13087473688) (lf 9445804919216218685488) (lf 8486322024707295297670)) (node (lf 1126004372998078634) (lf 8855301933377975222302) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 1144014369366933558) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 8781587002582412951560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 9445588731040941719572) (lf 13355835527)) (node (lf 61026049810471) (lf 1008911880586788928) (lf 8707800059272789360708) (lf 61026049810471)) (node (lf 96718788228421268288241712) (lf 9371954888128416448552) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564517) (lf 1080987063388209228) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3195197) (lf 8560226089090658467876) (lf 46732801155093)) (node (lf 92484965266054652776169490) (lf 783709901536215064) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7969930299079227113608) (lf 102266258800686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 116009617293350) (lf 15772246187) (lf 15772246187))) (node (node (lf 8191210140077751713934) (lf 3228009) (lf 8560172049193664806954) (lf 8191210140077751713934)) (node (lf 31339772813337) (lf 756691603917439006) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728707) (lf 113254932774964) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991730552880) (lf 7674584199774221926408) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 57728185999397) (lf 10940039198) (lf 9445588747533616136242) (lf 57728185999397)) (node (lf 35738356211743) (lf 8265096195010743402526) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 113262180548666) (lf 1827037) (lf 1827037)) (node (lf 113643749955258445950943320) (lf 747675607495917582) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 6789167521225479897124) (lf 110511187370119)) (node (lf 131404458762415) (lf 123158389325900) (lf 9445795942803289505896) (lf 131404458762415)) (node (lf 1613893) (lf 8053489708) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1144027563506466894) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 3227975) (lf 7010555472807673069606) (lf 12282175639)) (node (lf 64325524299827) (lf 7084369463003828371480) (lf 64325524299827) (lf 64325524299827)) (node (lf 12249124504285802504266) (lf 9371846805035894243374) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856700463) (lf 1098994318964588586) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1466531) (lf 3391859) (lf 7010591507102250238000) (lf 1466531)) (node (lf 66524816023577) (lf 7600842271570151194654) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 1144046255204073524) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 8707628889501600137224) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101716705222821) (lf 1144021519011135528) (lf 8560172056890246201400) (lf 101716705222821)) (node (lf 96114251527134608856891422) (lf 7600842277067709333544) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6241820749) (lf 1008911876090331200) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 855761998687207438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10671480967) (lf 3162407) (lf 8560081973902582349860) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 131952335061104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13490512007) (lf 131948912148524) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1144046255204139120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84122774184073) (lf 3539279) (lf 1071947978161750054) (lf 84122774184073)) (node (lf 93091568007182266614972436) (lf 7600959361861928157208) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8781650092566125297862) (lf 1080959576134516782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 1099000916571226162) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88859811120685952419553314) (lf 3441023) (lf 8781505959779352690736) (lf 88859811120685952419553314)) (node (lf 34638710399027) (lf 8264961087021922041886) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826967) (lf 9371810780636921724982) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 90068884478223274941366282) (lf 1008901984982138926) (lf 1153025966801928252) (lf 90068884478223274941366282)) (node (lf 140200551866543) (lf 7084369471799921393704) (lf 140200551866543) (lf 140200551866543)) (node (lf 9445746397716005191888) (lf 123158187999296) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099733975230) (lf 6493992585651732906004) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1006706695) (lf 141304291786944) (lf 9002812830075578630164) (lf 1006706695)) (node (lf 26941189349415) (lf 13087719478) (lf 1153055653616320572) (lf 26941189349415)) (node (lf 70922862583857) (lf 8855337967672552390696) (lf 70922862583857) (lf 70922862583857)) (node (lf 1925283) (lf 1008916275747618888) (lf 1925283) (lf 1925283))) (node (node (lf 1204243) (lf 3391797) (lf 1044925280483246116) (lf 1204243)) (node (lf 12953460911) (lf 6420223625954293252120) (lf 12953460911) (lf 12953460911)) (node (lf 114912455614661) (lf 11677368366) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 116009483075620) (lf 1925227) (lf 1925227))) (node (node (lf 1269909) (lf 3408225) (lf 855777391849996330) (lf 1269909)) (node (lf 135802102669479) (lf 123155503644696) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595529) (lf 12482723892) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186217) (lf 6789041405042750504968) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 22542605918217) (lf 837759151492251678) (lf 8781478939281100046386) (lf 22542605918217)) (node (lf 35738222026805) (lf 8265042151815214858270) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272217) (lf 8265006138411358617658) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 9445795890026731372552) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1122313) (lf 3227913) (lf 9003074038853966594068) (lf 1122313)) (node (lf 34637770711055) (lf 105564055994432) (lf 8781695121958818873412) (lf 34637770711055)) (node (lf 141300197695665) (lf 11275272232) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241477) (lf 131949449314380) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876947) (lf 3309887) (lf 8781695104366632828964) (lf 10268876947)) (node (lf 133603213598867) (lf 7600842268271616311320) (lf 133603213598867) (lf 133603213598867)) (node (lf 8560262142083443753096) (lf 8265006131814288850990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 950357389318963242) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6510092313) (lf 3309933) (lf 9445777894319919530026) (lf 6510092313)) (node (lf 66524816023607) (lf 8855193846986918133790) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135043605) (lf 1008919572671742004) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 9445471630853560107016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 57727649128457) (lf 878297596123529256) (lf 9445795913116475555890) (lf 57727649128457)) (node (lf 69823350956063) (lf 9371954882630858309662) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 123157785346106) (lf 1810587) (lf 1810587)) (node (lf 113643749955258445145505848) (lf 765690006005432334) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13490266249) (lf 3440927) (lf 7674611236765148987428) (lf 13490266249)) (node (lf 105015105904783) (lf 1080977171206242382) (lf 9445804952201567518828) (lf 105015105904783)) (node (lf 125908377215173) (lf 12214255660) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 123159530176596) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282224791) (lf 3408201) (lf 9445525690541763067942) (lf 12282224791)) (node (lf 33538930286629) (lf 8855256894083166552088) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028331806735) (lf 7822347324439237607470) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 1004403883784994864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88255274414894044227608610) (lf 3408249) (lf 9002839867066505691184) (lf 88255274414894044227608610)) (node (lf 94300641436780481642561560) (lf 95668115193886) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 974871) (lf 7084387493895012302902) (lf 974871) (lf 974871)) (node (lf 132506789224625) (lf 8560081958509419560968) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 128105521160357) (lf 1335340) (lf 8707908139066776682552) (lf 128105521160357)) (node (lf 106115691405471) (lf 9371729708147047514152) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 1144019866924712000) (lf 794719) (lf 794719)) (node (lf 115457138711704186097745982) (lf 1062927584633257998) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13892837519) (lf 3309863) (lf 9445525689442251440164) (lf 13892837519)) (node (lf 62125695688749) (lf 16107044931) (lf 62125695688749) (lf 62125695688749)) (node (lf 1646665) (lf 13825065004) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 950352988990685192) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 119307280490633) (lf 3342673) (lf 8781713119864653971494) (lf 119307280490633)) (node (lf 31339772796967) (lf 109961363914776) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092016033906830) (lf 139649654702126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017710) (lf 127550328823868) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100617059377319) (lf 878288798956634136) (lf 9002893910262034235440) (lf 100617059377319)) (node (lf 67624059232307) (lf 7084387480700872769566) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002143725928598) (lf 1008906378532192310) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 1071931485487333384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1053944579064422562) (lf 13087653934) (lf 1071964470836232252) (lf 1053944579064422562)) (node (lf 140200551833759) (lf 7084387486198430908456) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909264) (lf 9372026958916594040896) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105473) (lf 8560027921910960783380) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p37770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c0b38f7890572244159c95b126d07d635386c2823b0474008416782ce3d749688f47038a3db4211889b1ea620b41598151189e07d47b4837b189a0e541ed83dd1f2631120fac1671eba4b447a381c51eda108c44d8f53029a20b41598f971f0e08841bc81f5110620ac45a83a69f2f3d1c44d8f53105a0acc0b38f5d02a24bf41908f93844a088c7cb8f230cd600d49404f4782ce3d747bc842925a24b0c0ef8f9302ce3d740cc882d11363d4c7a392af0cae4c0497f882b111a0a4438b8f970e463e5435386470e121b0a981c64725c54c0644d8f5302a24b1e35192c6a5fb4bf462752ff829a21dc4418179000607da97ecc4507c60f7495f52fb8c824b8a961c16702df4b440a8816f03dd3e664b9895c905320a40034c5584b600d41008613032d226e0a8889b02df19040b7489b91363db441682b31f264b947cc87b318ad226e96881df1f26059c7ae92c31f2e1c5c41682b302a2315444d8766a5874b440ef8f93038a3d1c32b814b105a06640b38f5d0d664bec7918025045205e443b882b111a4b0c1308f871ef2104c14887090e463e5432386c2a5f71acc0a8826304014b0e41682b302ce3d740a892c3188920b60b38f5d25c6191c4168f94a5f31c5c33d52f78d6a173a979d2f10529226697a86c890b725ac44c48399072216a964c7b317e13e3632381689e4f199434a446788a2119a4acc03b0afd24f63f786fe8d2f198434b492d928a256235ec6bd05220ea449e48b7806a064a1d4c96d111d08160c88613040905a60a8816885674b441d4837502a20acc7b688b71ed24b947cc82e91e4d0ace97283a902a23e641598f691ef24bcc97b8f528567077c7c9862d038a3d1c32b819925920ea40b3815105660ac40b786470c9a3e547c6844d25ee3d4c95786a302ee181c43c896d12594bde93483a906ea05441014f279e4e02a40b7860d058d4afe0a892bea5e70dd41bc8f87061e0b0c160877701523e641778f26a5df02a496b52cd92d621da964c14b1e8e4b440e28f6d02a205bc32592c887530ea4968416d82a2192c0b649318cc21a521d4c3a91ed205440b7864b1f320b5c7bc482f905e21ea419c607106624c245bc15105a24b32433c94510cd0ea60b38f5d02a24bbc793926902de1834320864724ce3e4c7ca872325ee20b41d4821d04024bca416c2171ef10ea60cc8291111e20b445b83a91ef14bde9778f2702a205bc30692670c963e640b38f5d1ef20b8c2098f6d061e3e1a97ac6a90d56173a979cf531eba4abc11083211f0d4bc643b896b111906363138011031a189c00887a701c20cb2977d2e30c963e641778f78a5db220c41592eb911a0a4a442c96d11094ba63ab86c2a5cf045c1cc52e58c964b8e0a8816ea5c311443268462a5bf1ab410152d382a219040b452cb92d6220a0b3c15102ce4b1e7ca889b8c8e05ba14ec87912da226a0b3d2d31eda05440b7864b1f32059c7a992c71ef2084462c416782a205bc3208f9324d2059c9698f6d25960804126824b053a0a647cb8f870e16106469152dd801211dc06385a109794b6e2cc92d98bba1542467c95b119d4b5e3bb82c6a5ab092c0fe52d383ae4b460a8816682d70544326816a90df256c43752cf8d6e080a966cf990c9605ba965c16702de075c3258f6d25933e64963c2e31ef14b1635686c8a58708ac7cb92c18d66080295fc2c30c1a05ba365c5d90b2e17e2363c6c70c161b2a95ec14d004a08d40bc485d92e6217295dc6610d2549661aa833f06ae2a8a92ad25524b149760ab8115022e0b1a92ad25d24aa1c3492d5259a4ba496295cc5110ce649227ffd2b91ffe0bbc84f52b985da0bc481652b58f5e4ad2637c0210cae05e25e5cbcb0cee31ba92ed25d0e3e1c2c931525da4ba1c4c93052b79ba22bf41a48d32a56b1c7c73a4b4183de07a43208692966b1ddc31e878a91c725844b188c2906f2d0459a8ba30cea2e8241ac96512ce20d441b88e310b2126c2ae80f4a5672594958c95311c54abe7a38f5d043e3d4a956c5e70b3a14ac2fc407780ee4a9a5a0d2ad168219cc59f52ad8cee19e45e0469d8eb61a6e34e86090d354aae2f385350b2e15fa954c1a703363ce2953c113025d4a2e2f4928aa54b41e42679074a54712b4250857ea5431acc380529f8d6a080294ed2970df94a6e1ce92838fa61f4431344bfa506004225cc4bf0ace12e22a5c4510a961924233529982a219340b752978d621abc2e7410b8b42042a94ac11500214a4e2d0810ca523247c341c96f12051a0634186010d014a3e26184d2a51b17ac2bf87e50b9d23d641b88f4a51711cc27e52898f9e1fe2943c7cf0ef60b1a47ccf411eb206ac7af47058d660812381c7050c261c0a28dc861124e25ea087c1fd0402045c35a86b70b9d0416087856b02090e5e246845b0a3623344b688f8872b0e5c2e68394a50b194c35286dea507036408c8136a50309a40cb527f8c7a1a4a93ec6130c121b1293dc11b026149e619983ad24ef0ac41855275819a02dc07a5273889a1454289845aa4e316541a287baa4df1c54387920ca4d7041c084805b06d516962d28b991bea04ec57845a5a4d62eec09c8b1c8aab14cc2aa85a50a8949b608981309ae749bc9368d73066e3492937caf115c20ccc569526d86920cf4686526b827e04f454c52698c3e182c0b7526781520b12932c14902c1) (ReplayFast.packedGroup 6 0x24bc30345b5923216d2488c9150b69243e48b85b48ac3243c2b0490d92261582485c90d0ac1236e488856091ab242c2b0447191aa11c246bc8d708e1236646c8470909f236c23840a3909e028aa09c65702f7052c0bd537f8bbe4dfaa08c38d03f94f7e089933381a604c23f0c5e30fc149c63cd9270a66316849ef466d8a6a4cca191c66d06454c1e0a99306a5ff053497f48b782a622da96bc155266101de2f68076a54f17b4953529f82ae4b5a944c155253d4a1e2f592889e6f055c943470582aa1c12232c45108c902b629d80ac832b054c0ca419782a6065a0fec15503f917f62f385fc8bf3179c2fc45f78bce17da0c9c153032506460a98190831f054c0c745538a6a154a2a7c5350a9d132e22a84ca88c31144230446388a2118a27cc5e909f117fe2f385fe88fb114c23e41ff82aa07fa100c155040113ee2f484fa89ef17a427b44fd8bd213f227fc5e909fd1ff62f587fc8feb17ac3fa47f98bd61fe20b3c1671e6d0b1e0ab82c68593055c16442c582ae0b12161c1570585499e0ab9266826b17b409a412f8bda04ba098c5ed02611fde2f587f68ff717ac3fd52df82aa4b7a97ec15325f94b3e0aa92cea81f00449a280d1020d4e2e2ed938aa81b176c2fdc5e70b3a17eaa05c5db0bce167429485f8826f17b409b526d8bda49b2a04c5ed00ee022400880d9254d501e23985210979501600480c6a80701f408d83f5026717b40995401a72a1eea9fdc5eb27f54ffe06c8010a7fb185434a53fb81be0ffc93653f98bba048c9fbc0c300214fd62be8108a7e717a4239857ea7e30ba4178908c8183042408680c127514fbe22b84b6a7db129c2bf533fa67e239a9f5c17321f5240e4818496a7d314b402e810727cf15ec25e53e586861e6c3dd48e391c610da9f1c5150e6d4f86463843691c3258c47053df81a601740834c758a0631d29eec7bf12ba25c64b985e312e21f729edc7c90bc60f143ce87dca717179c9c553638bda11cc2909362a7b30d0c9ebc79b0f7d4c9e2f683ff264d150e2998542a7ab179c2fd53d38cea19e4636524188b249029e8c46b09354f3e39c896112c6253a418c459092d001e003891b10614f3602e852d01394f2e296876aa65317ac99453c983823cfa9e3c105278b041c06b836aa6df11cc9b753bfa77e2592476c97311d94f0e2f1879927854c2e0aa930aa7871b5439b87e127834d344a553bf8e6e25464a98950a66b0fe42f59334a4f717b493d48f9a1b6070447c53bd82e60c329ddc51f2515222e4a9888aa7734eac3dd43278de6209a192c3250afa0c9a9dbc81708894dee9bd87b6a76b031406b859b02114ece2de85bf07314cf62f6933ca76301e404e532987e64ca29d7c05d25254eb62f3881b27154eae341895ea753013c00853a78556112a9d2c7870f754e8e2f68113025e01dc04893a1a68a041a96dc53525b54e7e45288b392de22ca9cec53308b215029cdcf990615228e4b988a2a6b3176c08985ed01a6167c93692a70bf610ec9ac8122a69317749a453998dee4e429cbc7bb1f333e644515395a69a25729c9c46b121325cc4848560a7231e7c3d18626a5b314d496c538f8bce14a42ce85f6918f2324463538d92f223ce4a988f2a4ef1e6c19c9276a71714bc2fe53898bda0fe493d53878b224e1633987bea7070f6c220538182264d5a9bfc58b0a2a17d29bec52709f94dee2ad849aa6f317b49bc45758aea15f49bcc3df24f54b0e29a92c290c723244315377812204329bac2ed21154dce18588a792c6229a42bc96310ad4dc64b988a306154dbe37884f6a6db17ac1f687f70b9a04c29b5c5eb07da49b29b4c7cd0f96189a9b3c23d22d94d962f587cf07f21ff29b1c07f09f1154629a85508a9b14d42a64925924e24929b0c6a70e763e4a9afc6f70df2189a9aec6e50dd6189a9adc33706154d66086802b26894d5e2f683e501be04c203bc0dd00ed4d562ed8122915b2324456535381a24d4606a8010a69f24749a6c97312e14d2e2f1879d07721f729a4c0c502454d1e2f1879d07a21f720c5c18b065d4d1605f8010a68711cc25e42f585620bd29a0c49d1207240c99fc96f11bd4cf61f880df24f54cee06b810890c3249c4305339924a249c4b3533781ae1e94194533581a649ea365c5e70d95058600d8160a66716642ee854ea6630974960532f808e21de43b896b10754cb6337866d0afd4cae35986fea6531f3c993c7a50fed4c9631687af0cf520b60a9866f10594c8e30f8613005e064a990c6ad263f18ec3644859924e216298ec63b0d294c6e31e8694a63309d498bc6b30407055410153158e821b0a4a1c6150f1921ee43d87d912b6250c36e53138c861b0c988c61b0f190ea61d4886ca60f1994983530f8e121b1a986c7b50e2619ea985c6ad040124de3a986c68647055c3bc8323126e0652984c61b0d854c1e01a8196a60b1d4c31d8665039e1a52977c15725dd4c063f7881ea5ff1a9411e806503ed4bf61288665039e22da45cc94511714b1e05482c182ae0b02961c5d90aa14abe0ab877705893e5e0ab877b0589234648d88d09f2718ec3604f6d8872072c12782ac9ed3183430d86c89ebb0a8c3634f478c861e32627c477002131160ab86130c36065c49bc009059122d60ab82c30c36080a44dc1490c6e0bb40af48838b3215fa416c03b0329059e44d8f5302a2)) (q (ReplayFast.packedGroup 6 0xb6c7794e9b9d5a3bdc1768e9a9d5b0b5c1698eaca9d3045c06380a90a76003c00694e929d60e7408785e729e339bca77cb2729db04ec5e354eba50639ec5938c8d178e33ec09d8e6f275a49f42fe8e751c86149436a86b904fe1c0c8c754e98c12182c73d8b27191a2f1c67d813b1cde4eb473a86ff0d8e390c36a86b904fe463aa73c2d32381539635b81fe92fb22b44be54e39ab24dcc59354e1a9a6351a9c7c587237236643cd944d0bae39128dcc5870f3251343dd85d712ba4d346c093db1b691dc606c80c68b571ffc58c8ad516562bb4571880310020ac458f8b2523724e3c57f845916150e2e06685330b2a1ffc1988803100253842a285470b56175c6da844d0bc61e6c19882b1078a537c45288ab1146229c44f88b30ee2236c4ae8977235a0bdc1c587bd0fc60e8c0a486390d4a19540b0883310e953862f1879b019a14cc2ca8901120e1a0c45189091072257c4a287bd0912537c6df8dc5271e36baa6fc3c524ed53763c38b18a9b35364a6dcd5d100620046a793ad1aa953663c38e671006200472f93ad1cc1535e7c281e724455356938939527b5533e5718b2716562bb43cd85870f0e533a9b9cd951cf6371c9ed83c5019a0ac43ce9372a9a72c646c38e671cca36ec066879b27b60f141589373a6e625daa68c885111d533ea0093daa99b11cc28f84bca99701841b280d72525532608b94aca98f1bcc3fd497192e22472a62c665032d530e2c29418a9831f241e487dca97f11542e754bd87c252ee3799286a973120c3de54b78de213daa5ac189002150de1e49436a967203464654b182fe07aaa57c6fb04e952b63e78398a9570d6433a87c0a9530f9c9b487f6a94f234c43a54a58ffe526aa51c59f293552863228462a93f1e6c19c87bca91319cc2c887990bc6130c23586d309ca23c4479948912f216b43ed549d88fa15faa4dc5db27a9505e2eb928f282e1502a4cc54127561edaa44c91111c2242c3df849b01920cc4a44549791b6259aa4ac63d128649faa49c7750f194dbe062859b26dd5246a2d8106a91f0ce43dd548d8f9e1ff2a45c5790979522601f810ca90f11cc27b548581ae0432a41c05501aa041aa40c675069e1f02a3fc05d020951f62b4857d020d51ee3248464a8f311ac4b153f18ba6160c287845927e1020e0418010a8ef00d415c547580fe0272a39c05b020951c603b9344a8df016c086546da5c607b2a35c64d08cd51a606992a6a8cf15f4086546591e6248aa31c0d3021951861b5810ca8bf115c3ca545d8b62135aa2dc0d5281d51662b785cea8af115c2a154558d9a1ff29d1c0d32745514e22b877d0a9951461ff8130a89f23cc4bc87e0a84f1824a13534188b2175c9a08542a89b4ee42a2544b819a0cdc07a54498ef6499aa23c8e709b15116272938d0fb5510e49088e1093951062be8130a87f1e941ff87fca86b1e64a1a543d87f250ee3e787f6a82b045c3e79414a873163c05b9280a86f1b543ef54358da61f6aa19c4e5286316c43ed49578b2e255aa17c4c90dce13da475d28f11d61582a16d347272a49c2a15c533097a12e4234845711aa1a0c2a054298c7a49fca13c6150f155096414886aa7df4fbc2a05423a7221fd227ad29709ea132a9ebc34527ad508623984f8a83f11ac273541d8bb64ab206dc0e101b54a469488540a8374e34272541988b2150c268941791d62412940c5d30f0e4a02a0ac7f509e2173a9f8c5430d06247c2fa53e980ee4fa2481c5d708b2240c2a1495589ca1ccc47ac8f512a94cfe24b933f09a14fa604693ff254d4f0e097811b08094e162b592a6a6fb242c4bb87e2a6df17742a78551258319242314795a75615023c7c7950c1a1e3a954c5db0bf10ea693283a9052d4a062fa92910a8949d606c80ac86ff0dfc4604913901a4e12003c007122531be3e487dc91b323644894c558f4a1fda4b9c63f08c525be0bf832c92d725ac3db496d8ce612724b5c55b092d258e26184e492c31b4c272495b806215fa4abc5d90bed036e06d80108183166c0604397889a0e5a4a9c801278520d62c98834897f17b425f410f82aa043a4a4c5a127d125162c4927492830bbc9f8493b8a3e4dba497c5e926f9058631c8160840b0554102492b82aa3152493c1552581246e0d292a8919306b46374175829605d215cc1532501053e0a782b8856f053c15b4179829605e20bec14b02f905de0a5817683ef05340fb41f9829a07e222dc44d08b51176226845c8a8f14cc2a3415f8292057a0b2c14902c9139e2f084e68a8b14cc2a245418a6615022fac5df0be91f762f187dc8257179409547df8bc61f7a3edc5e30fb51f8e2f187e289db178427644eb8bc213aa272c5e109c913a62f084e882c705240b1415d82920572450c8c91141236e49388da91af256c46b483f92b620fa466c96d119921b64b6886c91d7254c475488992a62222485c963121524464b189608ee325bc3b8490f92de243a051c96f0145239e4b788e6913f25bc44f48c192e62442458c9731161213e460884e923323044a44917918224ea47fc8c111fd234e46088d291b3246c46c48fd923623f2434c91b10d1213648d884c9087246c42148bd928a22f2457c945115d214e4a288528c0f25ac303447192d611c2414c96b105124564b58940917725ac45d484792d6211a3b8c9570ee1181e49586069227) (q (ReplayFast.packedGroup 6 0x2bb458c8aff29ba2c2c5928b11056216ac8e04d839b0e36446be8d811b064f2e339951c8aab032c2f280af0f3615546d78dbb0f0e54822aac79b019602bc08882b107860c2c45288ab113e1a0c430812b088e0fac2aa8e4900da33b22aac79b0f0e0bd42aa8c70a6fb0e2c40c85db27aa16042fd85fd1dea02bc6a38d35275a4df43398d54a6fb14042928d3d2a3a350a77bc1fd0406098c3e687fc8ee30e2c1b387709deb0e2c1b38b271dea39bc09d8bc70ee31dc49b54ef586ce2c9c73285891ab20d846ca89451b8e0ac41c592c7015e176c40c85fd0bf6140471482a5275a149473a8e431caa21542eb84c308d6454ca0c87231205215628085251c8639542d5c46b26f90e2e4a280af06ce0d84198838b1b8e538c73d8e651b2a2c9c6ac82b1078a1ffc2f185330b121e74066830b114a22ac341885911b603d42d58ef50bfa4ab49d685251c52215472a4ef5807e3994a758e6f0a86201c22b84851cea38a46b0c6910a5a12e22d5c38b06c20d9c4a28e7b1b2a1e746e387c9078a2c9c06683311ab20ac418588a712ee1f8c3668e650b1202bc455885901ea14cc2f188db114a1a0ca7187ff0ba2176c2a18e6f090a201c7148e750d220a9c9e5438b9ac20d9c2ed94570ffe4f542ce858106c2251405794d90f1e4b1c198938f29c20e2c7338b2b1b32357471680cd05623bd4a90438b9ac2176ca2b87ff0bfa14049ea859d0b020d84a6c88010716361c6c88d7d1d5a360477b8d8287170d841b389450f1e3584a2b85db015e536440085ab06621ffc9ea85810b3a53843e4938f258e06641c5938b1cc116ae2ed87ff27aa167496384610b550e2e2f18331019a0e2ca908d34a9c34e3c6b38dc915da36bc6dd80cd0bc65482a2bcd6106c225141b380af066253842c3938f2372347c3c3944d0bae36d28dcd38f0b0e14cc8dc8d5d1a1e2b542f193db019a25d44bb86831222215c48587bf01ea11a4338803f091234d42ce8d3d0976175ca2b538f8f361e646cc51b98f0e4e3a6b0c78f06c225149638367015e0cc40cc8f0d23722c4c6b0879b29c2347c6e4951f1b7d46e60cc836106ce02bc4a292c70f1e3c341988b1329c253ec6a78e730f0e46e2a7dc5330bbe174ca80879b29d253ec3c380cd1aba1f241e293db12e225d44bb85010d06244442b890b0a861efc07a848908ae19c401f84b91a6954b694c81ec9e1b54ac58983311e1a54b46c68b1f1ce6397c06687c929be1e1c452838b0d0617442a2552d9e1a2c4c2ef8803101a399c5958d991cf21e1c066879b056254842f98e2d0a5a46eaa95cdc9100636faa94cb8915da04ec6df5527a222444c3d7910caa4b081c10a8213224d548e106820f22d5038e05280e29ac335a43cc8d609627163458955218a66155448089070d06242441c895f01ea12243de4d619a02358c6b08d692a3f1e1ca73551d88d6240aa5cc08101394df62eb84c312061c7ca0c4db388d64df242ac5e30a0211ac4868561115a23cc18582b11b861b4c4b18db28aab14cc2aa85472a3a03d442a8839121225a4a5c551d890a1244484895d0f794d3e3f0934f0be92c4e2c385951625546e2eb8544aa3312c4251857eaa2f1bf413842f587460bd2a8ac64b0f21544e2eb950fa7561512a7bc13b1781539e40194e8829b05341038160a6eb08341099112a197432ca739375235d539e16b82db214d432e86594e7243d25c64b885f4a9e322b448354e98ba6513274dcd8717720f447334945a9ee0d9c09080c7014a4de44a2843b08720f74a748367128a53dc74d8361066253c2a84c5872a071e1c2eb944ca9e3045c06380a902420f7405293790a7602bca8185a90f8653c41ce85e7021d25161b380c7014a4de4054812129ee3a6c08b80af06c20cc41cc87c3128a540ea8787992a062ee4a8485d71759543e7338e451aba36642c3950d8bae1e1c3cd944caa07543c2c3950d1a7a343c2eb93472a0625d495686831a6a544622c8542aa1f2c646c3859502764d1c72f8977275a4ab44888e611c3619cc9eb550d8f32161c3c387bb289a25742eb934d268e36024a2ce7b1cca36545938bc71ab2390c2f185330b121e7406793470276175c4ba89771cde1a0c42b890b255a150c4a284851c51542e090810eaa13161ca26878716dd53c61ef94f12a06397ca83cb1902762ee2a00d4010fb9540ea8185872a021e6ca2694fb0f0e541609d8b6eaa07161ca7c944d0f0e353aa80c5871a1e36643c38799289953fe3dd94fda67217d2a7dd44d0f0e2b52572c7990f362b92a7cc7990f36363aa7bc36707c2532405480c6a9eb1de493354f38eee499aa75ce650ba639ba74dce9b0ffe0d9c08b84470532031c05494db87324a241ca4e9b82423a6a786cd4f1de7200c6ae4e9b87c20f7421c83df0ffe0d9c74d94db29d13a6e1b383e107ba10e41ef83ab0ffe02bc1b0833129d23a6c3e183910f1e536477987ff1e1a399c6cc8b2b1792391429985870f3603342f2813b0bae39cc2a285fd255a24042928e2d121211ac72c4f0d8ffe1e6440188011e1a397c58f8d8d1c76161c06685d70a8a2404451934d061a1f8c11b822b22213c369ea85fd275a4ab42c085010a4a39847128e411ca63bde22c94169de733fc401880119e64eb467c4e9b822e031c054853b073a1e3c74d4ead8a4617f274dc201021e49a474d8f0d1d42) (ReplayFast.packedGroup 6 0x11821ebc11b02650bde2b5857b09750ae623d807b09f101ae5b3850516d1008e15c8367014640ac58994d3202220a403580230f1e1e1c05b903506ea0cc409d85d30a8a1a0c4af89071142539c207819905ea40c49d982af05ee1bac1eb88bb111a1554a1c87c1208210fc80b872f04260a5a375d2710aab1ffc2aa42b9a056534c3c38829016e0cc4808813b06ce028c58985d30a8a1a0c4af806b0bbe008c1b081990f1e2b6c41c879b24e2548440685f3207a0ae45e1852d17490ae63ff903524da044ca71857d01ba04cc160901f1e1a0ac418287fb1b8a402437582b890732c4c3c385d3016e15144838839066204ec3418adb01ea00fc4af8b7b24da15ac2bd8ae528721f042808671092612f46be4ae58be6287450f93e920792b6e06480cd24da2dea414c82900d61552414d01129a6174c815878706ce028c589836106621ffc4148adb0f76257c34185411616115c289850f15fe02cc5924adb8f362b9456d88170a262b7a414c7ff0bea248448887bb0f362b8a035d01129a640ac3c3836701462c4c198806b07be0f8441480b70276539c5e4482980d60f8481594d30f0e0d9c0518b1320220d841988ae508e253a457183310f76257445183e107be10ec1d58829153a033c3c7830b13070b5490f482986621eec4ae934d10ba0f741ef843908760eac3f087dd0b661e3c54d8ac12332033c118812a80d74044a69902b06ce028c5898361066254cc03594cf08e3200c595406b86620d84051901120560d9c58994d32a660fb41f5806b15c502e630d879080d7174c3c38a9b00d6151448088a3237501ae198819900d62bb2059c05f1ac101ae06780b301721e6c2e987870a66177c6c19501114a22ac451868311b625742a0844f004e527c3dd862f09061954406867d126611c4036806b130620a2a99c3ab2a660fb409d8b7b0f0e174c05b85451202228c0669277171154ce3c380b729ce174c2a2868312be24044518d99019a49c493b952aa9cf1e64a7354d386ce40ac808836129a654caa83c2d50615534ea6983ed2a0d534e73383311006534c1ef9506aa6b033ca6fd3db12fa537aa99d01106ce2c645338a6502762ee4a76d4e329d701dc008502ba0563992a71c11901b204c2815c367164e40ac8088a85150e04eca978bc6a0574044011836706c22c9c19894ed1b8e2a1454380b700ee4fa40088c8d01b20e8c9b5902b0be6538a808c0a3202239ba9ffd3ff26d5404605190111cbd40fea53845aa0230d840518d8d29d602dc3c7878700460d9c051953316260cc43cd90311b7e0bd42e882a5289a405c3ff8c87088e085c10483dd207e4c2c80855338f1e02dc3c390312a630e8c643552fa6f253c4a8fc0dd002149d608c9274aa3b081c8a555018786033c6c181111156218409554eb814653aaa7dc3df026553c606c9378a9d70d9c58f54e19b7e360c6c654d9a9e2360aa6bcae305622bb2a4bc67d28af011ca25c84312712c863e785750fed13a626184e896372c844008b1aa8831b4c3f0542581ba4ffa4b0c511098611ac4b0541980fa04ca8ddd1bb15d94f2e29285fc9deb206477a539387ba09d29b9c3ab24ed46e61f4807d02693bd677a93d50ad215ac9b651b5a92e1efa81dc59d0a5612f277ac5bf0b7a0fb4a20889f87da1fda2d5c5e1272514a62ce85290bfd028e011836706c2176c17a8547014616ac77a903b113e34f48da87ff0876206440d91b9255a34d28dcc36706c20cc423f845908c22dbc56a91b91aaa0f0c075867329ad46d60118547014616ac77a889f1a7a2dbc2ed85fd0a0217ec3cd85e5019e149469a85d70b0e14cc22c8d4308d623aa44fc36106ce008c05185ab1dea40ec2ed82f50f0e0ac48da80b70f1e227a8dac7872076161c2a383311616175c8da84590a82240445191bb9536360e0678d82a36b176c17a91b50bf62bfa8dac7ff1032533a81dc5870bb60bd419892ad275a40ec2fe88191a3e1e1c57680b729c140ee28085251a3e161c6da8daf15da37146db8673016e547277ac0a30046176c17a83611b76351c2ed93ad05ea0ac4091811505821b1c6408e611c6a0e8c35c91a8928b045442ac4cb0b9d16ae732802306c20d9c6ac85db05ea0cc459380b70b1216ac2fe85fb1c524eb473a8e4310aa1164230903a8b5720642d5489fa03e1dc616081150245028e1b080a31b2916ae3ff937281470d8401185470146361a2aac2a5088d151e2ed838b8226048a051c3610146343a17ac1170245028e3c385870bb60d9c1b0833116f6179457180b701964ab49d68d7d1b225484339855b271e20642fe850112063602011c5550ee20d840118b7b06c20d9c0118d8d00d304ec571402386ce3bd4589877107161e3c1b08945258e02bc19885ab0046397c09d8b1880470d9c19881990a66033c2f2879b2376353c5378b1f14e636fc3c382b102220f0c93b91b5114a22ac1f5889f0d06028c42c886111b633cc17a82f70a8e512c095806902c2005c0119424a37746ec9bec13b15a946ee2e980cf0f0e151448088a302762bb46c1c3c324ed16ae5898bb90f362dbc5de8b8915361e1c2ef82b1019a5484a748ba50be646ec406852d178515569be838b10320d9c2ed93d50b0217f428085fb0ee23bd43c78361128a4b1c0578331054a4eb42928d830b5615545d68ba517862ee49e58bb28b57)))) (q (q (ReplayFast.packedGroup 6 0x1d3c98e4ee787c61102741ce991d0606e477355e58cca06525c9cb9308b22e32ae5d5cb1739578e1e58d5ea5ff21ac96592feabc31994aefc02f03291a8e35181f69cfb06fc73e55dd8cd60642aedc035031d369e1e98da68d7f1a8435f55d9abb207040da8ea2abb33a1c0db8e7cabaf00bc0c94eb9805e063a75ac66503253a4675a95d71d2206cc75c55d7834e066c7514eb59d323b9c0d08eb4abab30fc4018c3497af1b543698bd6aba72f6c36d8c2a86ff2cb45ec813b153d0df61be837e8f1318dc3b78788aba30efc1dc83b316e5573e1e883c516fd573601095b8ab970f0c6d355c98cd6064aae3c88f0525571640988091ce5570e4088e729e1b18c438b86531e1a057aae0c7172b7f194c33e55bd804a090cadc4bd197a22f7c1e58b2c97ff2ffc59883bf180d56ee0788042ab73196c0bc54d180ca5342adbc8031cd556d63ad844aab671d243815231907e22428cac179228f19f476fc9171101157e33588b6847708ec77e8edf03663a72184c2e105ca429211dc23b1dce06dc74c423b835e06f47514221844245e4888823b232908be84a91e10366457a110c221246208948984221844208bc8a343078612157c18355b1836606e47ac40e381ee038aad7c25b040156b610395ab802a4992a68c6a5044a0a4ca6881f6ab4f0094ad355a984c60802ad3c6572b4b08a414992f102f1568e02395a191a6211280dd5a120360bac84055a185aa0b4c7fd559f87d25062acec6db0fbd566e235850909cd56663cc88010fb5565e2cf81089c630a7c2204e139c26382c2848e30ab2b565471d85130a223882703c5131c0d3826283850b1c11381e28685151c0d384e282850f1c25565628985151c1d564e01680f700c5564625784658c7e1192ac7c467096d56362c585090be9029e0538010a86f1f24a1b558b81be0f9409a455792f225ec479892509ca155c2fa544f8da625843ce944ea92303142ee859b0a9e1544324846300ba5242ac4c63f095e118a551c34f06720d445515587ab0e2c7419b8d8aab0f0ce41a88adcaa671e64a99424d849a0802ac2c0c50a9d560eab5908f209a06a479c556baad606740da8f48aad73dbc0cf90e691d3143c4744bef97de19cc5f253d38916382a7a0cf410366069c0df8f2a9e834f4c0dc81a11e814f4eab58f2e99133224892909f040e45a2644cc890412084c8304c89a0ee08348864bcb979a4f4c5e58c88ab0313e4380557f825220daabec08b013213e2abdc58d0a2655baabcc2ab088d44fe89f820d218555de0d081a720dd262e09d898a955b2ab409d8b3eaaeb441c838820d22c555ceab995752156085c84c5575842608548f95573a0e245d410c9162aae306840d39070aadf2034a7f556980460dba450d37d06dd0be648388a105f145ee0f99568a0cf419c863820b20f944ce899917b040e082c8569303245d55b6a7e87beaad706b4822556984f64152ab3c1d925a155961588dc2914b04446c183c31149558eab1956521120ba47fc556585ce0b9480f5563a342406c1789080914b22944598384a8ef19aca3b55618bb2165c9ea46638cc61ea29bed37d16de2834507955900451e8e3fc87fb0f464da2637c79918dd557e2ea85f4aabb1844311878caab7175428985f4aab301dc9cc55578baa143c2fa555582a605440f655538c161c02aa8c1970f4619ac3fe554f8bba1532a19c6f10a4e1daa9bed4331a9e0d9c9be554d8baa34f2aa5cd3d0d723162565cacb0a0a2b22aa4c13b15a5551e2ee82f4a867008c2cb85d927aa206c6aa80230b2e17649ea88191aba356419883610046343c36585250b2e17649ea87ff0d961404a19852b1a6955160fd84caa8671e749c3895d11da4d346a186d308d650caaa1c5b109c9550629286caaa7f1ddc7a3553d85861dec3bc87f6aa771e34324854eaa7316f42df839aaa6f14b434884bcaa671eec9ca87daaa431bcc3fd87f90ad21e8c2de854f0aa219249b4551f8d56132aa69c5990979121e2438908a99f080435986ad0ed1527e3098692a8eb24443df541b8db611ac261941b0fc5402e7a780eb201551261cd944907294ffe981863b03d94e6694a93f8a06b538ca8f8134a0574e443fd501180f20042694d2f70405163e02880108147080c3e685ce8047028c0118d4f0046163c6ac4b698fee4e643fc458f96d2008c2c788031a523572804c51f0de21daa694ca0d141e04ec5b7891380ee4ffa2c7cb690b1e177c011836106624044a3a85330ba6343c5078a0d0f36033409d8d2916de2474490934d12122444815846927ae244c2b586711a6a4fa481a4d2996d204ec2c780230bea4dfc28085130a1a2d9c69b8d29054a4022a3ac0231a8d4a3e1f08446a023008c6a390111242244448e934d0a662da42c785df00460d846878d550f3603349eb82a7121251d4947856b20565412947c13b251e2dbaa3acd5528ea14b469a547588d6149c6a1528f88d219c45068a0f206a34d42358d43237701fc81ed409013940d602f84bca0574de49b58d1f27b63572808c5d316d2163c01185f50a0204ec5b782a51a7a14142878d431a6a402602f94749e1b19f46b0c91710e92da6011836715a92b961ef844691d3116423585d3282e4a3c47488e711c2247c24b87af0be92b6e3e489709073014494a4829856619f2375c3df02360e622aac09d0a5a) (ReplayFast.packedGroup 6 0x11dc01e563f80ba58fcb11565b8762596ab4bc4bd096e18fc233569587ee0e1c193948cad271684083810900c20daa9d2c58727495a464ba88b307114fbe29985d7121d049e3cc88ed024e5992026c5870f0e540c3dd80af12be041c341857b27dd012e025800100991ee63dc85590f815a3e288867326815a369a69654ad0b3894b428d90ad17175c2c3968aa77f1e1c2c3828d0cea4efca40568b8ce611643cac7950f814e5e3c385871afa36bc3cd93971b055a261d8839f23e15a1e7138d931cc65a163cd93b8ad07035c02d8365021925be1fe87a501ae0d944b75681936e26e4008567f81aa015c083567dab0a4b04b3b53b98b22175c22c8787277159ee2cf96798bb6025c2fc5677818a4b621fac3f524f559d66df8d8d29be353ab38c5112ce102e630580b8ace71e643e486d32889049e09384e6ace3175c22c966f8b2a4e1c339895f12ca1a0c958854301d61272b36c3a1051610dab35c7a50f3e0b12aa2c1172a8a0e6aa2ac595016e540aa23c5d7270e1164a23895e89cb11ac26185330bae116424b88dd11da230427287c328a959a61018272a567020437d84fc8aa315442a7877d08ae1f049598496accf037c1fd926caccb178c9a689090b5a594ab31c5250bf2159c2b584f92cc3172c097565f8bae5442b2ec0dd014a0042b2dc3ad07662df2a96c69100be54b40594f0d83663c32ad3c1a72b4d539e2c694e6914b0ac445254ab8b2a52aa940c58d25014d062c293409207161448155cf8772573a709ce071c2538262868e08ab6306dcad855ad81b204baa91c1b12b590c26174830896430fe459053d7840e548a427c59527ad113e227884e91af113c46b5655900a5952b2cc5db279555ae2e9956a81c700b4071424d8d660932a28c0df28a124ee2f5893a82c305240b052d582aa4b52b2bc0d326f1153e2cb854eacab1f241d99652ab2f0d8c06b9596aca71e643ee537f89fa11ec0084739a6fe145449189510e71220e29a8882a7734ee42a056518a1211ac272564f8a6a177427ac4f50b9d593608d812eac97034c9d4810cac5f1144310860f0bba58bab24c4c32b35591e5228811150d50660899418ac8b044cacf5641a276460c104920691d3590447482e305da4242474d1cb242e0b9c850422f845e23a4a39422f88a25614b1f8a870c1e4b8c30e86c90c421e4c91a822f0556283cb20964393c2297435c8a80ac83479c86382df242d48d691a8a0e845f275430792e3045e0d3c507563f8c2e183c34c8f410d2948d63c38a6691d3283c05784512b0a23a491a8a6691d3183c30e86210c4a185c3ff94a32c2229d4228958514ce58fc543880315022a2c7a0961714a229844748a5ca46b59042e9923514e95906b1f8a870f0e1514341891f246a29d4ab585012c3629449f88a5ca46b176ca518a5d275a4ab440c9235150158fe2c185870b0a29b4527940b247d52b608b83e1295958f6310860f0f2556162ee9584ac675854b19963b903258deb1b8a80ac73165c2ec854cac6f48fcb1a8a5d246a299ab1ac4510c42183c2cb85d92c5d48fe22884530c2e183c2ce852b096a12dc02f8694a46b2a2c54384510c3a185c307869314a2144422c8673246a149453086fd0da648fab19c4510c2e183cab0940d0d262a045438a6714ba29443398459247a1ae44f0563188a21884307859b2c5f1e342a6562d8faa173ab15c0612c45492e92491810e22492a531c58d14c62964505928127e21404b0d8a4c95b71e6456d562987a248aab13d563204e0b3480156258dfe13fab0ac61d0c1e1b122a4c5490afd28065008a830db627ea500c6d70da62802abdc5d52af53d06296961a92373d04b0a891b209a06c47a4562388a2114c2d084ba94d30bdc949498b931629a2b10c751012e3d04644438f871e173ab0fc36f07c6111aa8ed51d210558762f5853708a658363d2960c94a745947ec82232241292e52985050a1e292a529ca530a122922ac2c59b2b09586e228845300ba168425b56178a4e585ab0cd6191022202c54456199482200c523561788aa114ca5b56159e823d7c83b819f21b5584e0ed92d2ac23189cad48a86ac1f04ec4cb560d81ae15fa849c13b131d421e843960d21260b4c8e6560d859a0b2c8515087a10e467c16f91aaac170f74223560984fe443aad4c80d14e955ae2c185f49d8b3d04ab58ec5211e06ec79c4ec5aad641da75ec6cd0ce21d922a7c5d90a9d0e1e1fb943a870b0e1c2d983849d431accad44e99abe2110274ace991d423b141098e949d4308247504e999dc63a641068ebcabe34c2c1ee92de9ddb18f434c4eababe23aac10982191dd93aae74c82171d553bc632284669d633ac478882131de1581e0948b9cac0b37dc5cd960382762bcab00c6db1bc957fe0da95fd81e22a92afdcc910db631faaead5d518853c5e78b8f1104323ac2afcc26703dd56960ab815507393a0e01295a49193052c46445778ae615dc0c0803c9cfb39f474155f78c260802afac13915552a3609f8a8cabe70554101861d00213a861038ea0abe33c2477182151d410a76305816882fb0a740be55ef862e102aaf6c3172bc319940c855d98b2223a277ec64103c205a274ec1d52bc13a16aec8e9d1d0a06e477e55eb908621ca751ce79101639aa743c75b013939f673e8e8703623a8a73ec1b31cf957a63358194abcf)) (q (ReplayFast.packedGroup 6 0x1272574c77d25b6359224ec817093a4a3c5744d898f361eec9f287b706620ce455086710166017c94c81f09277551cab444c9927640242e484c90d16508a6bcc3e1250d352e5c493db17912c565d9849d902e1bc449d849d20112bee1e880cf0f3621749a69665268e1f842d986cd0256521c2718b1080d32bec54d8afb07e201a42c685d505562dec5b78351174a143c3d085f5123a2484476934d12222c546918bb917922e242ee879929821eec3df8b5f0efa19c433c855316864b841b094b09a47551c5dc4b1587ce205c3d287fb0d9a1bc4a3c8bb295f70fc4034858d0baa04ec5718b150bba0aac17a8aff0a1e17d448e934d15da2bec6918b2a95f72bb44c9899707ce205c57d95210c162b040ff8d5715692c5656a8aff16321e862c685d50f0e4a42034c069153601a45bd8d4b0a6a166496d866d08a2117c58a8b6f06a21df42c685d50f1a2f243d0879917661eec28294fc962b2c543c64d4b9a962dbc5dc835128aa1e645e44d4b87ce205c3d287fb16de2ee437894390a0a2eca2efc79928a901a6034813b0bbe14d42cc92db0cda551c228845f15f616342ea8aed0f1a2cac1e587c90f421e644b8850516212bee1f388170f4a1fec58a899326b91e863d086232a69177e6a58afb15aa2cac266c7990b1a17542ef8aed1632537408883cb0f921e0c4b889750d0613349f74afb8fae2bec6b2d4dd15a9355e1e391329a970aac17a83db2db24e0c9d9878f02ae0aec18892d115622c644cb8ad5156a056c008878720a241f402981a51e79348e1e58782962b1e843118615102e52a257dc78f16562bb41f388170f4a48cca6383c715811336266854094c7205c9944a5f8b7a205c1f087f92a72286e379892694335aec89e4783aca604ec3e48aec898f0f9c9db449d8d161da426486c888df0f84a1d43f1893a2bec2378a3b1be628f4a38858d0baa4f7c06984c70bea248448883f11ae21e6c691969306724e94b6f43f187e22c52263c50f2662373a237c0d32702595c9b58a190f36286c05780c508de352c2638e5a88df0314057879b27be0eac06992a70baa16343c1846f0a0a298c03f8a5f28e111be2c685f512e2247c3e4868308dd1e0e6ab83390f05286e7358a190f364cc49b7858d0baa38947308d5525224fc417493b89433034c9b5965727024f7c1d58d891432286c6b28d930baa16343cc87c912e2143c6bc8da1a8e24cc258acb151b412bee24e8afb1bf92c562c683ab07fe2b6c6ff4afb962a39ac5408a7d15f6556473056e38f32364a57dc58d0baa2bec9b1929095f74e046c8879b15f60d14a2a8d30962b39ac58a8e61150229f4aac4b15962a4d8e3c38d549c8f59749364b15a7025b8c58a93631c8d4dce03f92a6a6c701dc5408a7d27ee3982723d38115a2163417a8e470f361eec4ae88a3164a2a0453e8d551b8a03349b994ec9c8f4e046c84b158b1a16ec2ee8b151b0a49c44b389252abe14149b18e46adc74e045928d91068a1e6ca2a8d54adc30fb403f8132893b12746fe56c99b9e1e6cb648d22adbf4dbc6f656dda9964f12b6dc3391a4559fe1f383632cfe0412b3bd5850bba166cb3b96310c921e34b43c6232921523e3cd948eacff025422052918a1e116494885f4aa6b036c9f9550d8c961e32731c6fb099512767358bc30baa16347318b252a1a0d8c06b93b51cc24ebc712850f27e211642fa80af12420414a3988e1007e30ec33c849caa1b355453e8a812a1a5244730550d9b220ce43cd8a7d15025a14a8480af15bd398e09d8e6a9b73524c3c682bd0731346e97085529a171e643e4850f12e12b7e02e85a12cfe503a3c1cd931cc654346ab477fad0e355a2a1cd791b5654d469844c786725422237cd1b08de36e2262c59b2ced11be3c3854488db0f8c71840b588ee5a5a058c0530979001e2a180b501624fbc4858541098a131c237846d0f061dfc0034ad195a20d141a88d0a95a32b4419c8adeadb30d841529382adaf0cc41a5810d0212351c01f80af2d1d5b5614283af0dae10dc39b895111895b4e212842f22d6026490354478a2219cca23855b12055b461a58357158d596e3c3968a9ad30edc1d88d68aba35744b2d8b8aad9f1b5c274545d8b3a14749a153cfa79e1efa4a6c28d05162f323eec94b129a4d3447387dd0b525172b66c6b91b895b2e2ca83570f7d5b269dc96c7067219cc6b856c78b22175c22c878729315b16261846b2ce55b0e0aa80108d0f1a1c3469368ad83031c09156bfa0f24f5c88756bd9a4e1e1c6f855179fbe3ebc1068fc0a36718640aa861f2a2d445e88b912f23660dec8f95117ad7a449c1bb9116ad7b0e0c1bc91a8ad7744743d99142ad7349a410156b788a614dc2bf49458a762512b5ac6b90e695ace30886190d2655523cac5870f295ac63ad8755230d5abe5dc813d1cbd5ab6129824f0ff9516e2b5945aad5715a42be87a524d5419e83396ab042a081c8a156aba322083c88842f985f2546ab54c60b0c261a62b53c0d101595a968b29073043245f29fac56927e95a8e06a803ca78b168402e93c528fd5a863a7969fa60607c2916c2a30a4e52e27c5cf8b245a06e4856569b983a2fb461b8799277145868b08425085e45c28b0d161085247428abd69b22ad5a768b18f75037e47c2b4dc425083210bc8b15157ad36455c21491c2ad37107420a9154ad33) (q (ReplayFast.packedGroup 6 0x499a79ec1170f9e0e6a794c11f0b9d3be632286ab0d8119660619313255e48648df82d30cb1398e2e792971cc5385e101911698ab47a498991ec97fb1644339851126f52aae36585350eeb1dd45318a738bb6179c08f85cf14df14942654a638c164c423bac7750faa182ca494995a75652024c8c81907ce3152486c79b0f322ff246cc79b2dc5235e85e81b51f3522b68ef909103723dc242ec0ed01e23ca242bc1af230d177e2ef8acf069e2aaa2d9d5870b662b3a41ac289230d20a632484668f8f1e943fd47c58aca173a051c5eb259e028a3c2c6430c8a154a3c1c60d26111e0681280eb1ee11aee2cb92c30a9e50749604659a5ca432232ac345204a03ac7b88095012e11048ae91dd0fde1c748f245b3868a34222abc5db2759138e2c385911c2d134e26185050db6155c3f044cd88ee12f2241c6ad03fd0abe01f809c80d319e441a402780d20fc43c182af004e04ec155942316562b541e880af027626444c98995132e16342ea80cf0f360ce4a848b1927320074a588ab50bea25c448e891f124216cc2d887c70f8a2174451934d2cca239c48884d702560c343f084d30f7e1aec32b84e309062362013c3f100d21e0c01382ae86171414aaf402782762b5419c8027099a0c2a013c2fb02762b5496382ab102e112c1b7819915da0ce42c680cf0f3617946c19501056222ac45188ad235e3be48a9892512ba24341d182972abe1efc01388910a1e141432a88d6861704ec59542af963e0fc403487831052508c7398f3d0efa0f445388a750556045c1a28595019e1e6c0578d4f2a12397c2ee9399055e25dc4888857114e213c07a830b061a19c401f82d702e206b461a81ed25c619342a680b30ace15ac710803d0926124404691f8855f3cf43c2878107a229bc53983450b2a033c3cd85e5268e1f842d985ad0f861f1c157812b10be2444485884f0cb2181c499942c855f1b3403382af1156236c2348a62855f0c2c18682af04860e641ee8cf2a85b215c453890b01ea0c340d684890cf93cf61e88595019e1e6c938942d12ba16cc42e934d2cca04ac3f0846900ce1b34531c4e3125e393a414cd4f07e21e0c03482fb258e033c0578f3d05560d142ca80cf0f360bec2f2881708960dbc0cc8dbf1b060ac445588a3115a46bc77c915310b225741d1890d052e03d44279271112218b432a84891051229640b94bc8f07229409d8ae307e201a4452813b0f062b540578a630f3252a419883612a1216342ea82ab132e264c5588b19273252c42fa892112221efc338867915fe14b42cc8477016152c6280850f0a0a52c2531ca63165552a61ed8d568f0704eca5a94a9066213363cc858d0baa2bb44cb899315aa0f2c3e484cd0f0625c49cc89770a1e14144888aff16221efc2cc80530ce25332a54d4a9165552d6a548b2b0f3216342ea82ab1aae2bb44cb899315aa0eac3e484cd12e214042878505273252c657f8b1100f6014c04e54a9902e0f9cabc5439902e1122804c15517ba2754a5a48a5963e01a41f888a528460fc403488a5022e032c2ca80af055639cc3cc94a907ba4024abc83311b1a353c53a8a71190e5b64a2a8e5f0a6a17749fc92d100f20624a1c82750f861bd439e95451d56173aa54cd8d05560f6cb6c8d4f19e630d41e98c8725a209ec0ad9070a87301e40c482750d9a1d243ed809d12ee00fc42b80f4a267062413a48a5914a205c6c683e70f4a531c6df82ab102e363467983e70f4a0f1c3fd87052266321a452c8a51b7e0aac0658595015e04448048331287239cc3e4965312ee25ec42b886101ea04ac01f8067013a59d415583e306c255e496887552ae6321aa1cc3cb1ce540262368d8c914b36fc45282ab015e044406585951a9e39cc67983510f3253044bb897b10ae218407a812b007e019c036809d0a4e393a452c8a507960f4c65a48a59b820f1c67a45df86a20d645f6406980d22ef42ef806907e240244525423902e0f84abc535d8a4e13ea8dbc5dd1a374b6c68d5009963e0d143cd8d4f28aa551c72f44c98de2132272dd12d2226084c83448a59b7e353ca9880cf05f6396c6a796751b7e321c73988a507d607cc6794e5b819e0bec6a78dbf07860ac472d8f3dacea39ca72dc8172a7a46da2efc0690bbe2ef26c9c5dd0b9d177e03485df163d355e15584408bbf01a41f88d8d0556177c1f388170f4a298c3fd94c7190e36fc3828d5719e5177e1558d932706551c6a78e730662177c72f4d939a9e032c2ca83511ce61e64a2a8dbf07961f246c9965312ee24443dd877d25b6397a6c9c79902220f2c3e4965312ee25ec48888610f761efc095877d00ce29d45388e211cbe036c33c939925b230d402881830ace00f26c4c6f5010213ea6a5c3e7102e111a691c5dd2a764b62574c6790bae11643ca449d83060042034c3f100d2127454d879b0b1a17541a280cd15d22dbca2a8d23162a17d448e88a3269a26dc4dc8b891772352c93b881707560f04a908b5e962b143c5d24ae9868a1e6c5b794551a462ba4938877d25b62ee2574c52d055616344ae8967269a2494aaf8505162a352a24ec0690b1a0fc409d849d15aa2ba4aaf8afb8a1e2bfa574c3390f36247449088a31222360c9d28aed2a8e2c6224ec58d055614b45748d8912ba259c45189252abe141456a8d83093a2bb459582f50b762bea24ec52d0556) (ReplayFast.packedGroup 6 0x4eb4a0e8a7b1cc229fc71285330bae2c4c22c8e790f323ffc6e281110f920f2cb29897512ee1a0c0034fffa706364464586c708c20d148ac91d9042e4712589d41d0bb64eb440c844907ce2b44b428d54804f009c58f445f8f321f241e593dc804f049c22f80231626103c09280271cbe30d46a78ef98f0e02dca8994809d8b182c30986949b731484a5c4c5580be07ba53ec1f30d72582235dc6b904fe457222fc127081e049422f802689cf18ec0f8445f8e121b1c58f8e5f0f1e353c643878706a21ae48f34127824e1df422f963918aa1aec2738a7c8ef30b5c8b144e7aac210ec21f81170d9646fc40c85972c5e507404b84e71556118c1b7861103da4e6401d877894fb558421d843f2c72165c40d88192c5e39e453e85dd022e179c29a8ef90d965074292808d27322aac2318c8b2ae618241e883d3253a36448998cf88d771df4b1c859725b231546dc85dd022e1b2c8df80c32ac2206c40c85e70a6a507404c8525012e2aac2318441270607c4304860d07ba4a7416286ba9b731df4b1c86cb237e558440d941d0132025c555846308824e0c0f8860907ba30ec0c88ec498ab1df42cb930925b1310e305860d0fa91e1605482c68cab17742d9c55325b61e14231445f881e04940138127163e16cc22f843f08721c2414f86c7190e33cc35c922f07a60f341e38e731b1a4ca46df445f8efa17746a783510e120a943638c87186a1ae433a845e8b6716cc5388a75081e049401387090bba14d432a811727f21b1c64386b91886207421d85eb0f9e0e6c2e7810f0d6e132c04086fb291a09d43d2818106dd310e223919307ba09fc67946558b662c7c0658595081e049401381270caa39cc6a78c4318aa353c38486c725a20d8496394b098ab353c6df87090bba14d43638c870d720e8c850916b2a4a047c0514c438efa17742a992db236e118c710863f0ce63ffa32acdbf06621e643e483cb2ca625dc48887bf0cea30d41b096748b67103c09280270e124d1c58f840f024a009c6218709103a2c7c2d98709103a1b1c32a4c438e121b1c6438d4f09b31ae41a891e8824f049c26c47798072061c95587a90fa21de41cc4aaba5ca4b84b1c4aa38ee61e3430487a88cb3063c0c880392659177e8df94952c71049e2ee85df05ea045c36585012ac2206c40c85972c5e179c29a941d0a4a026404b808d0cb20cc421d812709ce0dbca2496b3021e4e640fd818104ea1bf4330860928d9139eab0843b0bba1b2c046809701321494a0e82f5103620642cb962f0bce14d41b0869b25a2139c5518155021e58e49cc81fb0312118c13a86090df92a8e08b86cb011a026429285972c5e14d45318db914e6182430886fd273244cc94444e7872a0c4448d8bcd184219cc64441279cf22c947128e530f32165423584c30f76257447681270252139a32cc5dd0bbe1b2c04b956110360bd436380990a4a507406185011032179c29a844127060eac1ee810f0cb22aacb1c91bf25c245240f8906715463162555c70314c64b949578a732756524c34d86090d7706447628bf318862f5c84346599cf22c947128e531b22165423584c3024e257493845dfaac2206c40c86bb087e19642ef485da42e2aac8c84659aac2206c40c86c70d961494a0e85010cb21ae442e9639242e46449708aab8426431a42ed41d1556153a3bac4ab08c51aeeab088191036177c36585010a6a50742928c550d761b1c42e83510a02196435c877523cd45268f3915f0e46478262acb2b15da2bfcb628b1090bb347c6a18d5d2d8a34d22a7c59725864b042a746599922318c63896c518fd177e73c8b251b8a1e643e485950796594c4bb89110f760d446aa44d990ba177c26c840f024a009c38486c7190e1ae432c843f0872022c91781291fe5196638486c714e229d49cc8d4f163e02bc62a836f229210ec32c9260a293177408b85352892111c40e85eb0f9e173c08786b7099601e40c094ae98ab1c241ed9149103a111a42ec5df081e04940138b1f10ba0f8408b87cf073614d42ee85eb1c62043a42ecd4f06a21c2440e8c550d72321a2efc4d9015e103c092802710ba177c53a8a71163e36fc6a79399229236346c18f9924e1452619885eb06c21e940708c35285a52ac710959526f5177e42e84d9081e049401385b3054a177c96887091a9e1b1c61a8c8702b61ae484845b3889611041f583e70fde36fc6a78cf30b664b1c6c682b12a024524118919e81eb165406580f4a85b11dc4414fef8426432270bd22b02523fba42ecb1f10ba0d446a744d98bba0bd4a16840f024a009c2ee84d9024604546df8d4f190e1ae41d192172432298c94f843b1c2d52c66df8c871b1a1ae41d182b1235113662078125261e009a26ac4d50b4e1362a54d4a907960f0c6c754a99b820f446b1485d963e36fc73985950f321f241e594008cab1c2464386b90f020254988844b0caa36323c0c85d0f0150b62078125004e4c3c2078125004e2c7c6df8d4f190e0d4435c83a323954eae0f881e90cca49fa9bdc04100d1306e33a8c1aa68f112c22083e110394c46225844107ce207277ccef90c8a173c3e986c0a61358e43659561103214d4a0e84630c16479630687d514e54776384867517dd46fe254897288bf477c34d85990a9a05ac22f84af21221a547b8819f0cca43a28a9c2a5089540961cd839d07b6))))) (q (q (q (ReplayFast.packedGroup 6 0x33d24a1c943002127460c081ec864f1fdc19387fc939b17743c749c787760edc6554995918e0e9421b4955800e37da4a9c5212515253e283806d2d9d250e06d818300a201ec23d803c91b31ccc4aa894f0ab651d246bc8f3120901a600380688eff1bc49ae46898ad658ba2a1c609128512a609c8ace8507473c17590948137406c846919b05b2408a034cb1f027237da003c00700d2528c40d88190bb6254c04d833106ce10fc21d967705060bd405792ad0952150c6a3954b288e34d22a1c4a90a86049436392d119023a6cab944a991b21dfc6aa869b0f1e1394a848c3b1c32361433c96288507528c04d9677087610fc1b3833112a6176c40d881905064b1c07e92ad0951150e2c385d70f0e54242a28995121912a63c7869b0a8612a44e386890b0e235a4e3c4a9138e30c4637969d23620b5c91549c7acb64e5a46bcd5d08be347a344cd491a5a345c2c8845e8a8723643bf85431aaa4ee47304283a946026cb3b843f06ce0cc44a9881b1032176c2cf85f9283a025c34d92d1020e58cca2d81532366246c5f7890d138e4ee44e6409b8bb6167c2fc80990136176ca51881b0b3e17e4a0e809720721a6c96881532366246c25489d08137026c4a982a500b60a0a272c7871cc10a0e2cf810d01aa59dc2ed85f92946206c22083dd09ca0a0c17b868f0d12065c42bd2e303d1139609390388137176c956809a81934cb40ca409ba33e03144a992c71ffe528c40d88190bb6167c2fc80c90d361b1c9688a7f013612a43c784e517e6552c85e885723bd0326a51881910363ffc8cf80c512a6167c08680c911ad139627291bd24220b4c86048d78d361e3c36392d114fe12a446b88e90d72317c63194df1921235e5f9954b11ae22b28d9c15302aa246c6448bcca33f167cb3c81049fff016c7ff518d8c2e18843d496b69fff51cc2ed92ad1ffd45260a991b2a10f188430e84552c593ffe2cf94a310363ffc81c86110c321a4a81cc10d01aa08bca074fff8b3e04342b894a31032176c2fc82a503e24b8c93491e49df311549a24c6f824a3a6a53fcd911cc2355419c968494bf07a498381f092a70d8c06b859f2cf204322fdc61708a6187422a962489cb1e1c70d85911b7630c41a7845f1ccd12a633986751841049e308861902a6054434981ea80d313940348007081e17ec1f881271cbe353c25485870f0e02bca8d868312be520461a836722a5049e03484e51cbe353c7398799024e02bca848331069e112c1528c348bf701a43c784e5000e17ec72f8d4f0b0e1e1c4a9833106ce0d8c61a8d8d27ca1e6c4ae9509114602bc6c18dbf14be0bd24a9d1ed098e0ce46c646bb8b0e51322fdc4e500d2397c6a78e730f32049c057950906620d3c22582a71869049e27280690f1e397c6a78787243e1e640039041024e0b8416a8363274a36344ae80cf07a24dc2272c0691cbe161c003840f1a9e1e1c27283f1103a12a4057951b12021a0c451895f290230d41b382a526224d1ca7044a980d229c453a80072cfe36343cd8adf095113960348e5f1a9e1e1c3c785d70b0e001c40b8e730f32139409380af289a546c1a78339120230d46c6934d054e4e0c2208dbf075631ba093c7991a9e01a43c78e5f000e049c25444e58f321e1c2c3833106c610ec9d295031b1a257406783d11146541c8fa41278b421e643c38587020a01840848c350192035c1a78d8d274a540c8e783d1024d12a672f8d4f0f0e1e3c2308e2108b24ee490082e12071049e16a939a80d359dc00340278bba58c4a484007824e009c03480070bb62c642c384a9103217f49ea85fb0a0215a457f846f0ce62bb408884e52cb22c42272c4590bca11ac272849707d6237456088ed0dae01b427544a9804e5074093802700d22cac3cc8b19000e2bfc33996c715a90a0e25584a928d607c2034c0070506176c03484d9813217f2034d41d054a118438486c70d36176c40c843f00d229fc6108c710cea0d6435c91de80d330c41ac80688507001ca0e87090bb6136434d84610d76112c22383310756254c77c8c210cea46341418cd507ba0fac6d78fff1c593be6339924092a71c2434d8c3100d219d41f5918d050633b235dd41d09b216542ed881912a60cc403486bb066229ecb3887991ab901a62ca8c311c36399c33a80410a221e6422f87bf00d236ec05782f492a75074230870909b21a6c2208953075629fc6108e2d0cea0d647ff915b1b5e0a0c1ee8cd494ff19cc22c80ed23ad254ea0e89531c351aee6108ef91a691366a0e87090046118435d86c714fe421c69a84d918e1421e22c8a7b2a96491253fcd4709b2320235dd41d00461c2440c8441075629fc70d8e2d1ffe36bc9c183dd1afa1b1c6388cd5068a1aea7ffc7990a66032c2ca85e502221f24b29897512ee25ec9f7890b10c21304261846902563854033852509f129fe011881912a629ec22c85d70a2235743cc966f01db03b4078968e92a7144433984410756399c53f8dbb07ba254a53fc5110ce611041d5859508be0d146c3846d12a733b44a9827f190129ee1a8965a800f001c53d82ab164929ee0038a7f0556507453d8e6118761a6c71283590cf21164589c46123ad29fe1528007800e176c9d68b24800f29ec00345b5921616d253dc0230bb64eb4a0e83311cc230ec71285d708b219e49b18794800f032c2ca85db0bca) (ReplayFast.packedGroup 6 0x19243ba84510b3e26540834007800e1a744828df08d3b241403482f70b3e176c2fc869d12d60cc419f834b1a0e561406288d926dd25ae17b80690b3e2ff4b3e8bfd0d3a241403482f70b3e176c2fc850112d6320414586b91c3629ec6c3496b92d624147304a7b8f3616446a449958f1a188ca2d48d98956041234ec2f700d2167c5fe936f120a1a74b4189948d3b0bdc034859f2d060bdc2ed80690b3e17e42928bfd00d20bdca51859f0bb617e434e800712d6207c9b789050a02236453d8e6095d319cc60d4a7b9c36351c7248dbb0ce60e7cb6a8ced07fa5a2246cc7a507e652343668e611c36164446c499586aa0d2c5f5498387a2578a4b5c06905ee25a62cf89078bb614bc2fc48d791ae241a482c90500d20bdc2cf85db0bf2528c0038ffe920b25a417b80692946205429e859f0bb617e428080072d7a260c482896b0f2a14ac6b583391a412416198853d2d7a175c2c380d71209260e003853d05ee01a4a5189692d7a20542cf85db0bf214044c1852b132a5b246b84983800e14f417b8069294625a4b5e88150b3e176c2fc85010a565a0c4c189958f2a374a4c1cdcf15d2303a4b4c2f700d2528c40a859f0bb617e44c189690f0e161c29985e51a1e29ec3cd833f019e14ac2928d351a8619cc23591b492d301a417b859f0bb617e42808d170f2a260c4b4833f069614ac682496980d20bdc2cf85db0bf2140468b87951306161c2958d351afa1e6c1db87bb18e225a414589949a2f0bdc034859f0bb617e4a518815130629ee6c88d55067e14acb42498385ee01a4a5188150b0e14f42cf85db0bf2140406b89830f0e13942958d352dae29ec057967b020d260e17b80690bb6260ca514bfda83a0bda4c1c53d0f1e20542cf85f90a02260c3ca92ad1a6a1494b418e150d3a30841468675277e462c36b809319aa0ff470b49838b3e35542959683069638945748c3a8f2b175c22c86730f2925aeb6d8d7092ab349c19c8d74920b042408680af007e151448286832562257c6938dfd069e2ff460994cb1ba5253e60086751b55241e2c385d70a81231e46386f10de63382463ce4b0df633ba459c90f1a9d1e5e3d283f329191e562c8896a85f3228c45942f7929e25546a78069000e04941a582f7015e031448787950b42017480d82f91306161c2eb85452a121a0c3cb879b12be5a543dc86711b1a4ca41f98827291a14b43a592dd010e027217cc90f0696397c2c385d70a8a542448386830f36231c4af87b91b1a532c6df8c3507620e7c21b81b305f1260e03482f7018a397a3cac06905ee031423084e30f1e243c057834b000e397c2eb85450d06257c3dc8e2108b2491c8ed882701fa3e4424992390ec245fc214920085ef0d2c03480072d561e542d0805d28fe59dc9e296dd129249ac487878f104e034482089832d2a345c72f8d8d2332161c2eb879b03ca1eeca2f82f693070b044c191c08f2b01a49b7890f1cbe0d2c8d98d8d1aca38842eb84590f2a30d28d9c79b2772388280dc4730a425a5a4a4d3c50d2225226b2c36528e5253e6a78d6500d2253c4aa834b1c42168402e96771ce6397c7358799077e175c9d2804d12ba14849a694411c9d35966a78069024a253c4aa834b1c42017429696770b425abc2eb804d0f3239ca539c04b107e21924a7c007104201a423f89550696253ca7c93b926de397a4a7c34b08fe4dbc3c7890f23da0d9472f847f0bae1164b4d87958cf21e52487c7871cbd22ce4ae93a48983130448745df8b0e52621c4c79902220f2c3e4845f2ca625d44bb88b312221edc17182d1071101a600385df00d1230e22c8acc90631444418451d8b3a14742fb45df94e62b54539941d15fe359459285110ce6177c3be8591118a176c1a594dd0b2e406caa096391622115c23584970f824ac446188f112ca253c4b1938715821b343cd8ae323c21f3c57683b125b135962ef8a731d36406c6b2496b8a82241434192b112be25aa2efca73283a2bfc9578b250a2219cc46285db15aa0d2cb4587b9163225744b485972036550436588ed118e46cc588894f08d62b044b186cd0bbe48a41d583b1076e2bb457187a5291948a696c8aed07ee2ad435c9228a5b359b455a52af94e6507457f8591118a3a6c595901b0f322c642eb84590a821a0c4af87bb06962b5294ec39b24e31adc265526191c2125a462ca7315e5222644488c4a48319cc42748d99902392470d86b90ce6144446c51e587ee52ea789c59725853c2e7858eef042e3c4a272c4e51aa9467e2ce84730a3a12da627c453189d29ce09c8a72a0730d441a28d0294f7175c339951112061a0c2ad895f270d29cea0e919f2072479453d87cf248229ccb5e52418f9e374cb458a731be1479681c8e9b1bf940e68cf90391a4d236626188d88f83244447087c128a6125a53dc13914f547863d283fd0ff9477e3d283fd298d154623585509d5b205475651bd8f4a1fd28d9d313294215328d8c207214d29ee53d919f86a2349a53dcc651b4a349c1d19039283a3a6c6e98dfd0d8e1ae453d86730a2237c490685df240d40e6702901b0f3251546f84a738d96153c2cb85350bb629cc3058a6308c6153280dd5610d963ffe297881e9d3720549c54d858f360cfc3dd4d498ce64f3a696c63b0d25345e68b82850516311a68bccef04fa320a637cbd904fa2f3253fc3bf0776)) (q (ReplayFast.packedGroup 6 0x53fe315865709261c8433e449b8c5e232422d88cd10f103a6074849aa9fb1ad410151a1a9fa42248d682df234153f6a7e90a5059a473aa7ec2cb05a64252a74c5ed02263922a70c1f307460ac488a54cd87460ac40ad9082a9972064ab054c786c64ed2a60c8031a9d52fe012822902f152f601781c700c552ee836908f034e411a7fdcffb05ba4252a5bc113026552d6996949ca9630f741f7836c85ef103c17b8d72861b1e7418654af8d6a07faa55c5350a721e4aa4cc79b06863ffa450c8a106d916fe03f96630b7616fc27c948f8af604ba9c6c363275d16be2d7812a89db1f849c684eca913034c09a54818f9e1fd2a3cc63d0a861a62a3ac61b058d409e248845aa047408c81382ed1ff551b635b8200a8cf37c44058e66a8bf55a41b654558ec25ac24afc95f2ba1138e2c684e2a8a71614b2f544d823256b2622c32104b20e3462281fea88f0264b1054158a0e52222f4c5e9282951062c6956ea837140ca0d542d8b0e53a21cbc017072d50ae6e9880b1c594fbe700880b1cf54f961fb948ca7c719ac38053dd801e031a9e7c53b0a720b1264ecd4100da3272403ce03100e37ea9e2cd5d100e35529dfcb2b100e2c929dece75100e39ea9d8cbd300da302a81cd039158a0ce456b53abad521d9a243c521090d199e33387a8a6f71a2c9bd496d88b225b29d2c56b065d4e6e3e781170bd60e6c08789270ade52329cbc77d098a5af29bdc6850c4d4dc63c38c9e9c9314dca5f406980d23922334c6690e014d8e90b912b041645ba6d2c3a31b494d760f0876ca6731e1ca474d879b0e1e1c6875311919a24d2984c3f716d14b763d283e70ff54b6e29394b688f311e449752d988e62412961c68509714ace3d08e2c92cb1e1cab5933912c94ac614d93b08e7319cc39c47958f0e1e52957c679069e1efa28dc51b0255496e282928089a717542695247a8ca17d291cc7c91ac948ae2b49466a45319d49ec418b87de062a8f6c3d3197d03b60769670a3b714444b086d3098611ac47894450b5a242a8e0c1172b4903d605780f497c72f8c552834f15892f8e1a8835917c546ce00a863502c532860c1803c876f0edc650503b8ace13e26c1c919110135a633993e2984b001c6124d658f324f721aac34b06aa0d5c5504beb81661a441548ef10ed92aa60ab8153065d0be63cd82f91b05257e1df8d6892ab001c57a4949834a5732462d3f725b5177e54f806d155115160c19698851b19d41468736890f11cc959448182ae05541ca44578d9a5ad2026c551207637c42408dfd009a374c2ef8ddc809b15440268d75207637c44628af3090e4ab42e896bd08ad121e2a884811bfa01346ba879b207637dcb5e89552af63772240c55122fe15440268d750f36033c81d8df10b0e14cc2f285d30a8a374c69396bd12aa523c2408beb090e2572482c0810dea24ba2a2c551009a35d43cd903b1be2161c4628af32d7a25544a480af29d101362a8903b1be2231457985451bba175c0268dfd12be374c2efd6bd0f2901362cf9683182637c46ee85d70a5e24147028799009a374c22c86792d7a177a026c5d701ae01749d78331009a349a2a2c8c50aa22bcc81d8df11bee174c2a28dfd104e257c6e986730a2a349c3c796bd2502496c0578d650d35257e06b8df10b0e01742d094cb275e041c60983312d7a02bc33a950f0f7115166f885451ba6349c3d08ddc8a8b37c42e980d70b0e290c522805d0b4214b49d7810706625af405785450d06257c3dc867125ba503a8bfc0071bb940ee462855115e6290c01347b7807e02bc08244818b0e14cc3db85df12ba259c4848925090217d222bc05d0a56161c299859f0bca033c3cd942b207619c422b503b80ba1eec3db83310ce24ebc2bd903a893311ac281849888af177c4ae8457121211a425b5041806a06527ffc0cf079a4ef27c8c6450c86153247ac06d0dae23d2462c551027637dc07288c51bb93ab61e38cc69c2f1b0c8334965869e25926d8cd57103a1112058cc4f016136a601580109ae3032c0678ae29ad708f40fc4d49802a058a690c94d18760a1c645429d853a0802193c7a507fa0c9a650c3bb1941235e22c88d712dd341675686f10a4616ec2de84f714f715e43fa496f8a0651e234ec17f0f4a0ff419645518d3a154409e8e3a92cb19e43dc4551881e154434e81391616167c2ed94a31ffe17e22a8c69d1a7a04f434e8e3b0d3a04e41a585510f1e04e42ed92ad1d360d2c2a885e51616390471a8e0f0b3e14cc2c386730bf21494719846b12ca36043cd8d0492cb0d2c09c85511c6a1e1c74d8e410bb64ab470786730f7225944a88b0b0b3e17e42928e330a025a0c61493bf0dae29ec4b78cdc8aa3558440a86cb0a0217642cb92ad0a4a2c2c7208e0f1c6603142c886730aa1345ea51836c92df167c1fe896f0d36345c9158d079a0e382c33c8c269a2f0ec420e8db11b52176c33985f91c2e024c8c54d078cea19cc60b4d05819e46d260dc52b0d952ff60ee92d097d71634a7f4ac38de6478247ac73711ea13aa53dc50107e61e94a4686cd2d061cdc1468c2889e717ac3d280d7291a13cc2bf49958a5a1db24b5c3f704e91f06339859112221f042ad93868d3b04f434e49058a5e20542ff47958a221e5217bc33f06960d5c56140698f0e350a003c06905ee001c46cc59f018a56142ed85f92586) (q (ReplayFast.packedGroup 6 0x45a420a91730fd20c5c1fe85cf12362aa42778b2f11ea2fa2252cbf1123600ec29294b4876f1a6c7778ee11d2e3a0477282ed17de06e45f843b18bd6583216ec0d512b503de6838c3f1c7e19dc70640bd800e341a05dc3b1076d01a62f591570fda15fc76e84251dc100660949106802701a4a5188190b3e17ac0098fcf0fde1be437d87eb1f92006405d962f018a02f408340bba94620640098fcf0fde3f243c78fd101760286b5e8e0080333a2cb14859f014215fc07d8fc5083203dc7d080190f1e3f4417496bd1a4902f606880d526a65b0c0a9826c81431294018847c803358a4ac284ab26dd004e034821d294620642cf962900323f443c7853d2b0a031469186490eee3f0c3ba8fa10142039478e93c7020a004c0cc80bd10a2214c96688712b9a3ed40e981c51f963e9431882d902c5006603486cd2946206440a859f0bb61df426284e50cd24e5c80f801907fa3f2405dc4151f8d006678e877d098a4e5c6d18fc50d9a03946c3801901f213cc05d951b0f0e3f0c1588dba80331b347d08107178a0064a8d82dd1f85407e2cf80690efa131433494a310324e5c6d18fc5246a1f9407e901f23c20daca41929526a9407e2e693549b470cfc20c8d8707fa3f2205dc21d06d6066405d8fb52b9a21e44368d1d1f4a077c9818fcb0e163f3268ec6371a9102ee0cc81d3038a3f2c7d28673002a561c439884300950066366821d01ca035c6c3833f1f8a03e407d836b1f422f1478e951b0332004c7e180bb10a2214c96688712b9a00647da81c51f4919a603487e50cd22a1c9a9466980d21f9454386688fcb054c0aa82708cd358a42cf94a30bb601a4a4484db1d1617ac33485c90b9a1f943f4928d04ea00eca5a84a5274119a62cf94a3103201a48f0926b00d247842cf85db2946206427992c71f863f1c16b8d5889e717ac1fb81170f9e1e5c13a8e49178a054c9a28241830200bca3040699d16528c40c88150b3e176cb1485eb0482045c3e784f30b9e3f1c9a481232b4a39243c78d1d017e4d449fa8fd11f9e139436b806926e20b5c7e192672cd6186c2bf84ef099501a67459397082a10947e48fc5203e15fc277806884833a2ca518819102a167c2ed96290bd6090406b87a52c3a15fc33487ef0fd23f3c6d1878f1a3a3f4494b84e50dae5224745806908f613bc94a85cea913149472a53718a4a3502272c4e51ce94a5e0a981551f6a08dc7dd4da3818a5a1c6914d1d8f1e3f445ccccfb15534dc4676466981ae4a9c7e48aa929221e3c7e8866917325af46614b99996e0ec45af46698cd20eec1d78b888cd35af45cc83c71b450906a5188190b3e176cb448fc929123f1c20a9297048202fc06282c10f1e3f0c7e8837705ae5af468e42419f923a2c09185cd0cd23ed411982411f761c147e7529799662d4c1e18ca28cd317acaa894830cb113ce2f580d70f4a0fcc3cb84f30afe4a5c3345689ad124a9c201568981ae034c2014e638bd61f9c73153f5a52e13c42654bc587ee09d4a4693f528fa07441b54bb5ad122ed436b8bc4ad131b6c36a8bb0ad0b4ca4a5787050fe949beb42926f240a1c2c9035685a412483c3909214acff022c09753d7acfe54949eb9104acff41bc850820b20b1408e1ef83e5059125060da81a920910a0e8118941050542061769080acf30b5c8d05675acea0b441739082aceb423416d919aace302a493383db058d59be1f387a5266e3cdc3fb566d83a65792b32c22b0dbd5936069964cacc7176c7238122acbf0d8c9c1565b87be1112b25c1cf1d694db62b493d480570fb40699333026a4db42b4802a91ef0ac4b4893da90c74c9c2e694508b5f179447888f71216218c2d7562d8076064ab14c59f2551589606f926c80af035402b9292ac434864853820f2259582606f8130a4730f2491c55eb84020f7410155e38e3e4c92ae8c25b0cca22daad6c4cf091a116aa98c59f0bfd145e38784df0a2d39b62b5831d2785201e4038e6d2a6220344008df8a7db12cc9f653c3905a065401c857ea63b1d4c98e51adac8e29d2844ccfb19e62044662501f863615f43f6843b2786102a175c71b0e621c9c92642d585aa0bac8d682ed05a6407a16ad5ad05aa429416e908285ab0b541779088ab5b3fe47fe82d7200546b6175901d05b640c2175c2f105d60b648d646bf8e1e1afaacac31f1d3912c6258869a803318dc178801902c5542600b9509008d221e038884d110d561e3188162aadf06740b1556d8b9a04daa27c3d1289d55a61b1846caa8b239426b553d8a5e206c2ff553b8dea1da2845c0d3021a592c0488119823204ba2dfc5250b7d40ce06295468177028405d5021833e06c486f5005a066408480282d52115408617582d3204140ce853903305b246baa9acf830922480a403c8072a6a20244098e70aa6b39a44058e76aa6339b46ff88031be539b6402880f102239b2403c8071be954863e7881caa370b0496380ab020d1de63bc9178aa2745bc16a9150aa2330fc4068c3aaa1f48c40255509abd60582a60c58d2ad931be0f881eb188f00bc0cb428198de0a041438c46a3bb0fe408d943b250e15f475081369a2318bc248804b2b42116a084c7990f363442053c0d326d500ae08681090056029a698d3df07da3bcc1f694c11aa12fbe8ee8bef0cf234c2a83c0d3025e027408c93a8aa07044406783c30255) (ReplayFast.packedGroup 6 0x4ec5a64d318046277c4f095589a2f1ffc68b83671a0e34c46a2cc8d190e200c6484d3187da321c5a6813b156934bea598c869a2f34543ff8d1718ca0d946468805156a319409c8c9107fe2d32691c5db0bf934566328c75990e20446464c6b98d6142463a4c6b98d614146334d07aac2008a681c01f0922011ca258680993b08d401292bd00de301e426887e97d31a9c98a48878e421ecc24981c10d0107e6032823d09be221c0fc4bc584a657225b9c6570cfa3b7c95e43b7803e005c319848d076e56b25a7c3750591126e0d6849a968b245c33f449b8cae124400b86330936232435c91469663068432b802523292ba612981929553195c2724a7794c61b22537d3110d0129069b78460947718e422e94a702c128be407804c92032404a294a13901e001a502c3630f4a0cb24fcc3eb28710e2e7798d58821304245068a0f28e10426069838b26d635744fd838b26624f7c1f489f90212284c517410981a60e2c50493df26d6595c9c089fb13f24a9c03383ab146a28142c58a411a82345469881090f9228ec4b84a41875616c46ac4a358ba6351a2d8c8030b1a14242d3959b11da23cc48e89790bea16a4b2945a78b1a1e642d885a712e128be4fc8a091a89284e29e8d3f1a9a326469c88b31a5e1b6c46b438b871628169988d348717284c2c589fb01a64a9c033838b0ba228145178a3b0bea24744768a351a82592469d4a3b8a12143c69b4a359a7a57646a14a2f8bba351a509c9f91a9d28262ee80c50715281669388111ab127ee069937293f358a42978a0d141e4d643f549afab1a1b6c48e88ed269a50c4b28494d8196242a480c90111da25ba46cc80b077a134a3f6c6b109951faea518013103d1f9e08983df2cc51f96a2d810c8ef31ffca5143c78ef20f1c1e48b448ef32cc41e98c068eeb15fc253810c864b055c0a983248df320044018c328d7718bc81344f382361f3c1fc839a89df13bc288850319c513be6688507199513960bc8edf0cf50ec61d88fea89573fb47f484911e49129640287990fc10ec679184911fcd0b0689a84911ea509060dc8127892242ba083d3cf24ce1dec2e740f99c0220346fe40698f0e0d4435d401380260264b14401981a604ba009c0132946206440a87ff0b3e176cb14941d003201a4a5187ff017738040268b9a8033281c5178a3f146228ec9b787951469004e00c89df0032528c40a8c8b0b3e176ca5188151032004c00c962901f227844a6968300b6503c00480d500f2090405d803d0ada1fac277827481f331241428c8a80d317ac08993df27461fa472440198026528c40a96290b3e09f4145801927be10044fc89fb27450066009828b04fa528c40c88150ffe167c2ed962900d233e4a0e85250d8e0064b3e878f09ca048c04680971e16398c07c810d09e6028c8338271038a4b4207cc5eb01f21fb42524019822a045c00c80bb822a004406a93a9023e041a034c9af009a29da00cc00b0c1e1874b18963d10a657cc9718e16802758a446c82c110a6049c47a8019011a004c265861f2689004e00c88f5024e047c2cf85eb11b20b0442994a3103202841d888150bb658a400980bb0b9e12ac2b6806901fa5074b59940e817702fc42980a10ffe1fa43e787e71e6e4f7c8ab86f906ca214405d87e5268902ee050878f01761de4502401991ea049c08f80bf0b3e17ac46c82c110a6528c40c80a1102a13943c783b10ffe176cb1480d500aa04341b28775011a004c953885114124a342e784ef00761f343e787e71e6e09d40ff86f90176006486b877922ee08dc5548c9c941303542b693cf1dc200f476d82d7048228160268c9c8eeb015406a810d06ca17ac2e185c927ea132c93884ef0d560e6c9ef87fd0af2023401e827303a602ec3ba48f58a4a58a23f6c7e922ad049e2cf83b1024e016c083466988024f7a093c3b111b20b0442994a3102a4d4ca0e812701f65aca160c3b1294620642cf85db0f1e23d43f68669023e4cec16046698b3e1e3c3f6915f2946176c40c916f084a0ec4b1485eb26aa02fc33484ab28dd19a68af87e91e6e45e499b86688fdb167ca51881907621e3c2ed88f506ca0b0477787ff2c5217bc8b79355017e03e4277926d22f21054700917f173513be2f587ef0fda1fa42bf85cf09de132c938860b0c26187c30d8011058a00ec01b929b04e25a22160c59f022e045408f82c12906405c8b791512a265b0c94a911106f6281247ac00f0c42587416288f522be282408f90172a26283a504c45508a63bbc94680f9024523d647a842522dd23d65048a410672284a429d235150d21465b78bc70f0e2ee205dc0bb10a22dcc1d78b4e90a30eb41da8b508fd717ac3f393f50b9d1dd68b991770e1645d237cd14b082a45321d8d67b294620642cf85db2c5217ac9e380bf018a1e3c1d8836b021a047c25587e91e6e455c050915f22de45e4334d15105960bf468144ab8ae239249a985cf0c3e29ba252c5711c924d4c2e7861f09950ede469884500890ec696894a3102a50742cf967b01ae043440c93c7018a1e3cb1483b7076220543c7869b0ffe17bc08f9451094a462c83e8f63106e06e405e8c3e894b205434d88190bb6139405084a5095641dc83783a5179512ae17691691eb606e461f878715d1129640c80a1102a1394a2884690f1e0edc34d87a50a021ffc2f584a517de)))) (q (q (ReplayFast.packedGroup 6 0xfa45048cec9067034c1f492a7045e20cc4fb947128e626f2419c59f26ee58a20a5c14b0cb620ca4f5c0d3275e0fa44fd8c5913d6333c67089f18a0633624f5c9fb01a64ebc1f489eb055627c4665850d19a127c628a850919c527ae06983e9275e27ec4f889f307da31644fa850107ca541c9d789f113e603040448105015e27ac4018c5d0a1232946668bcb192931766548cdf1796325a4f9c9ef0a1227ca62cc50101a64ebc1f49531103613bc66e49f599ae33a42848cf493e327c428489f493d7334c2848ce493c73ccc0d29048937b0f7c1f4832d13d631640ab8151137a27a4a6689e293d70fa4196860f137e05a41f483df13d6003c3109023299a279262cc2fb07d201dc0c7811307be316406994711b424b4400896a70586183430a8699281259fc48d8bdc98b30fa41ef8cb725a201dc08983e9065a4fe462c8ac1193e2f7467683a302b602dc7fe4c5982264b4417d83e907be0cb4963965d03fa327c1d182b121064454103967f2295315e9c58cf698a7536c100861b058909b62f6807d2806567c8dc829f04da171c2b5857d2786184c335966884db01f4a01829f263209b2624c6750a1a53025a6c1e9298a07c2589c19716812ad61e287958f3a1e549ed49e1879e134a4efc97911e625ba4bec46b0a161b4caa19598922706748ad469da3820042200d00518a50cb634e8c5f08022ad44898b4d065a321c09f938118c90cb6646832d0d3a317c4898b4d267a318c06f93812cce4fec6328c49192259544bc937311e631fcafd896f18f1244e2008ab50056244a34ec401156a00ac34e8b4d122704ec646800718f11e564be87948fcf2054682469d98b21a746438c8d0f360cb42c88401156a03344f089df00561f9c63285bf18fe1784235891312ba228c9a6890924f216b4631934b19220fe4a76491388022ad464683450f3616440159339270e3204645852f0d951f9e34e8c87191a100455a80cd13c2277c0158ef51922537c3f38c628d3b100455a89e113be04fc632869d1226324234ec1132b3e31242008ab500561e741e7869d18c64f6c4bb88a718b21e5606682b126b51a76089959f189200ac1ef83d718f201fc2698c7e8803323434e8c710802321c4ef8c590f2a009c640479580561e8463c469d98b21e54057869d18ca168402e8b1318be100464389df0056009c6408c8d17971e1c3cd833928592c4e1b194848f2b27844ef8ade880331e43ca8c65191a00ac009840119220cb462c879906964ee49b78c808f2b1e5462c4ab38b3e54f23cac59f0f2a54f4645479598f232342cf832d00561e5464086cb29961494648941518fd1a7620789910d3a321a4c8d6290a5e1faa34ec9df13c2009c640813d169a034c6d0937318e231fc63c95d919191006a0587ea868301f4202432da83a31c20c2c401283100ae0c28c91191a20043ff802b2716322a150c7ff27a9061601587ff030a31949c58e80830b00ac71f802b0ffe50346389561190231e422c818505420cb434d8bcb16250cb601587ff281a31c4ab08c8118f21164363818505420a942309159190647620c2c02b0ffe59640c2802b0d3a167c5598d1718ae0a843ff832d18ba0d04697432d8ad615a44c883e70f8e0cb43e6825327c51a76a52802a830b00ac3ff949b1a2a351468b802b054215a42b5859f156a0d141ac8c5f179a26441f3869d065a1f340c287009a2b00ac3ff8d1518be26442de93ca9a2b00ac3ff8d149a8b1ffc62b92dd18be0d0c697c2a51799345e1558c579a2e00ac15087ff08920f9c62f8c5729462aca62bc33718ad345e01582a10ffe11241f38c5f1a2b0d14a518ab499071c9c645495992b252d24fcc0d502191dfe1f195d6805735146438d15005652cc645402b80562ad415093b707da368a015cc8318be277c4f082a10ffe00ac5a68c8d05564edc4fc83e11892318c68b806700da1dfc63f4d17aa023162641c2a1098d31d647887af24c11aee00b86ba98ab0a9462a4c618556112262dd0e70366434a5a5c9411e8929ee86a8fc7046a441244fc53b0a6a171cb6047bd862e57723bec3e929d90a863de82a118c2385c68b8bcd0efa321433a8c8318ea316c3de87ff1892227c5a594991156218453d8d2e913f345c63a87bd113e34be70b8d4498c3385c6a28d170f7a31d4630889f1699318664687bd101a322ca118c6318c20a846244c618efa345c5e6867918e220346458c7518be1ef4a4c88ab0276218455a95030556019c9e647bd98ea345c1b5477d98ea345c1b582a11c2e31d468b8bcd0662351462f8c49190e32342c6879b113e2d34a4c88a312ba1ef43be813b156a131462c8787190129ee53d95032846318253dc06700da31ec3bfc6f10efe24bc2e48a7a913f044c1f6933306dd0a8670b87ff1a8a34bc1f58c8b0542111a2e6c135026615f42e6889e9d170a84b05451f8a3e521a70bc7ff18ea345ca51836e9a635aa498f4c7598ea31941b18ab51c2e34c43ff965918fd385e64687ff1a625034ab08d17179a31646408c7118f202dc02086790a064d02698cc7518ca0d8c3ff8d450f4a0f9c3fb85cd190e2ad4a288da298eb31d471f8e809a2f345c6988e172c4a2d3270bcd3106c20d946328139156934c670b87791a613a06645880f191938fe3ff938a9c2f34c43ff956128bd34c66438c7518ca0d9c55a8d311b47) (q (ReplayFast.packedGroup 6 0x291446c940313fd12d608d89990bde114422983f90f9e27ac2e89389026615ac2be8067287a4d9441386cd0e921d0c25a8a870b1a13ac5259246933b26749b244eb94c2292c27484eb08d629224ccca8702021ffc4088999144658644d1d43d133b15f49c44999820228b4543880315161ffc590497f92fe268a2acc5050baa15642ad85f528ca258a4c7c3dd1c61042e02e810a92ff04fc4bf498b837a06dc79747db8da61e743ed49878cee4f424c0c11b29f5243608b85db001e5b02080c101150d215e3e4943490a7034c8dc44c78016185c0cb860f06ce040c34c8169123627244eb89bf121a200c4d7437d86c6131a17cc2f907da4cca17cd357134904061be81010aae215c53a410190a60be4080898b2b52215c4b2c00714ad215e08082f92c1d1e2e30e86210c4a185c307878a90a758cc1be4497892e19cc33c89d2892f293433a89c885f30df424b963308a256141be822f06ce58fc1b18331092e0404530861d0c42189430b860f14ea214c53382f90f17584454042f98ba60be45058a030a1a1e6ca2042f985f236444e08a150a1a259224bc10106fa298442b878b0b1a1144ac28f41143e17843cd80cf14ba299c24b8a508f172acc53a450b86c659ba080c9b90a160df408082ab2702044c2f683750a6e260484385dd28be1e2a4c0d38126d60fb440b856b089258bca2f48d5a246442c109905e8a170df41ba85370a16179c2ed89b91dea263a42bc363045d142e4dc81010a151e2e310860f0f160dd400782c925c64f744f38a0e8a170df4285961507da0dd4007862127020b2430e964503fe590c88b46f98df22352285c37d0c2e260430788570c3a1bf4310962f0f16142a4c0c8572c5e0df4011881d22a5215e1be938106ea187430b860f001615ac9b5926d0dfa0fa40cb8981054a261c2d1802300be215a4c3c56b26d6044c2f68537130d260608985ed0a6e26044c3c5dd210d2606b1e850b8c1e185c34a93810c3a2074360964328be214c8f3925515a104061ba800f0c420df49c082c90bda1144307958527be034c1f6822f231a008c08081690f220b544c3437d8a160df44c0923f14e926064c08a87148a2044285804d18f2163440884512b0a017447596230ce2261c1a58989124224443dc87bf0f0e1e6c50b4989aabe55ac52a4987821226724c0ca450a1604fc4d3899686fb2a1c2858a4514c20df44c08f410b1a204409f813d131225fc18593fb123a5a344cc49819302142a1bec50b06fa2606a0e8a7486fb2a1c2858a4514c226a41be813f130d24a62cc954e86fb0eb419f879b0b1a20441ba800f0c420b242f084510c2e002c09f80b30a5a26240ca83711302130c2ea850506164674a6090e51df6247449481a706fa4f824d4cf410a15269e2d096832c7d142e28589a8934b034c8c6450b8bce0dd429b85db18ba142c4c7c113210d142e62e85ef131e291428589b114f22a0c402800714b1142e62e8a4514c2142c5278a89101227dc4bc88f312c2296a285cc5d148a29844078c7f134a26ec28596c5134d31fe5178a4498bb263c5228c5d15022a1c51789b898bb176ca748c5d18fe1fa404685fc98ff49b42b5808d2551317695394b70ad61fa4a4d498f948a26a474d852f0bce0dd429b85db271658a484387ff022631744c781391369317602689b89353294453a8a5d14c246b42c5830b123a23b4b248067148a26a462e9469027e263a4d4c58b06162474476964900ce26a4a348c79827e265a4d4c58b06162474476964900ce04fc09e897f13521e844ce49a988a25614a34804d135131c6896917104164862631c07d28d1317e74e827498bb04f44da4a3d809a1ffc400938b147931660f98c6498af0ffc99380df2ad931562c1929093cf279cab182d105b63fea1a0d26d06824a9a4fed1a113f64204b3a49fba3420b8cb3a49f787661f7a4fac13913711f7e3e486d30fbd27ce2f385db022e39224f5c5ed023639224f3d5632c4e0b3c16c909491d71404b0d8a4a91bb17142e0857e8dc71ab4ad746e199ea0ebc6e046038dc2180c37148c191824fbc73848d5987a203461b48c1ab863812453d15b0f62462a427c7b522bd20ce12888b68f2b0b9c68e45b1a52616849f3459583ba05b22c4c5e109862304aa245418bc2125a186c3e907da33fc41983e9061a33ca24bc50308d614cc2eb845911d50c3618687ff0bc616c41f283e90b7e5584a068caf19ce33b466a8cdd019a1e7429985890bae11ac22c850311aa24242b0868311ba23cc2a0849712c21ebc62b430d87be0fa465b85b110660f941f483ab061a32ac3ca8c98861b155c2df87c90b620f941f483ed07561c0c2ca830d1b221e5464d459587d233ea186c3ab0f321654b29897712f2244445388f313ce10ec65780cd068a48a4427830d270e2f74338817118aa33524f3d40d13d6279c6539241199127ae65492411995279e2ca86d312c232941a2922923d6341c5ea45b18b620fa456048338b620fa456083e9193e0fb41f48cff07d20f7c41989e707561e5465b49e787d20fb44deccfb100633fa419c3e507d232ba2d8c3e907be32dc4fa80d307ca0fa41f683ab106632c465689e7254e4dcc6d0935900ce32a465285b1195520ce1f48cfb07d20fb467f87c910660d9c4de48338f3627cc2c383ab13d620cc2e9880312e127d61f489fc93e7) (ReplayFast.packedGroup 6 0x10f49ea8ed919e6200c5ae41318d9a04dc76185c70b8a15c41d587d907363b64098824f0792289c5ab86d316b61d5c50a8b46944f170c2b6841189fe024c27b424f8d9a170c2b68b510db61b545c18b870ec213da09bc29f1d860014759824f1d8e10442e385c5073615c412881371d1215b42e1825309fe3b542b796ad0a7214ec51382c902fe04a45998b91173a06dc3ec86d31d9a3b643ae8b96944f3b1c20883310ade15c475f832906ee0bf46af4a238ae2158c04a810c944339fc00a8ebb035e053c198815903e2288c76891b3042a21cc5108843003a010a511c0051d66199400a814f0a6a3bc431d8ec90c72058c4398843009611fc24686930ea23b2a510c1af066205640ae887110da22bc447835b051e0bec10e8b4c90b711fc24884611d9118de00a814f035e05744398843000a3acc78686051daa157c7444605803e011a232cecd25923b5a002c005029f0b7c76140058a6a28a400282ff1d7e14e417d8a20800b18dc2328ec9003621cc421886b10b64b340ce80051cfe00840ba86051d1208a475d8099029d181673f8ec9011a053e023848d1d95001604a8ebb000a08a4511400582ee05d43028005004a053c7448ebf02ae287a49ec6a71279119643a891710e6210c0ce8535145e3b2c5138ecd2b22119473f847f002a00840788048945f14d48df8ecd1052118432b8ed708fe1ecc33f4a278a6a3bc476886570e4219f433d847f0f6651ec76b4637833a14d451386290c6e52ac76b4a298c7218d47648ef11da1289eab7815f00363b247788a25942a3b0a511c0891d11288629d82c4943f14dc29d8da8942f285475382111d25285610c820d1da11f162b187c4941f067c5054517899e145a505c65b2b7a28166c186de940721dc0214a0189be56f443f884d00e127f6970816d0a9927de1a98bf093e7182430586fe91bb14d46c948c191820c244018df6901316149ce431b901239d218cc319063623721c8c5790fe613da184c8c110162014737428385060e441848ffd05ce40c24f5cdd308b237c247dc8fb2cea468247dd67913f90e46141830905be0b8c801438f87220e3a3dcc1cd0f71145e4dc848d119e23ec28b445d89223e521d3c49108b90d761ae83a705f62d3a4f2c57d1cd9275e3e7930893a7005c688496d8a2225b24c4c80113111eee00d87ba90af200442b45cd87da17324e4c01b1475270606b8a04937f103c51745a79006169a4ddc7a52d0926e631995ac8f130b6c3c449b18baa3152351c20b0d451e560da87948f7b099c3de49af83a657b22a2c0e10a8917ee2fd80909353585c048432584b622dc30995ae831b0c940c649a78bc6476a4d2c801282925b62c3896c93332004b3949898a0e5b124c1c7572d4125f6154952c922716449574739901a1ce2146c80f051924362eb94c2920f161c99c48f980be54da3d3c0512561062e3d3818a86ab0d545f1454580b21512475c3bf13051dfe33281d50efe3a72429c36308811f6e2ee84668f7718e481f81608f7300bc5e2478ba4ae43240dc8f9e8e0b1014186840c8e033bc4a6994a08abf09a42af46a38446019435145d18ba21c0483a81a7216d1c060d0819b2301174687e90d90366412a2bac07d03f913ae275857511f206f40dd8f488aeb13ac7a190d3037e439a275c4eb0aea06940d38f6e8aeb13ac7ac81ad22b513ae0d181ab03523d7a263c4eb098e52ec0d181ab20ed13ae2758c5b035e06dc86d44eba08e41140de904c898f066c0d08912896b17b42e785710261129631a95aa892f5aa43b243f587ea43fc1188fb887eb08ac1148ff08523411483d82431f4908be131870484430a449788176823718349fe410194ea200c545409182360884048960f020229d2110c10114ea17448198a87020208bc011963f09c648d41b1833111d60884401878b28462a2a110c989124224443dd87b90f361e6424b9423144104062e889f30f9e0884a518ab3020108862e896351219046e2e88091150e046c1108a3913e61f3c51e8a468443046c53a85d101222a1c4f987cf07ea013208dca872c8e01340484101ac662072048c101145a088453a89b9267a26e408d8a61012215ac25285db293627cc2fc87ff0f861f3c280881f29f6019c50f8a8b15021b4c3ed897911e613a452e44a5812215ac4834419894a10642179174894b457420e91d287eb2014545409193724e244dc809126f22912048ca87137217b48c685970b3a16040488a6107ea49ec1d585e1132e299c50f89ff271e29445458533019a1b6c235890b12ee1292048c9b90bda034c04884b5098e167c27544c7844229d225ac9b9266a02464dc8221020228a400985db0c2e034c2f6859f2d6e18843d485f90226034c2f6859f2d6e04c4097831b0122518a17cc8f112ee25f2110c9b90bda040425a82212cae131c51285a102260be2263c1010442595c2ba847f01a617b45438a6108a2044c9c0958527be4dac11782f9144e10e42e984c68aeb214c110c101145a0f7c2ba933d023626642f78a870c3a188400786170c1e567c4d2963d058a517c91a93dd134e1c0415588170e0e4b8c10089e7044227924d3c11b2b3e0f7c530861d0c2e50f463087071402498a380c61d0c2e2074380948c934b1a249bc45d1820228b225ac101137212d451644eba67a463225ac4b515162a1c530879914ba))) (q (ReplayFast.packedGroup 6 0x1600280930b72158c04c85f8829f14d442d41498a6a14ec07e80c6800b024c0a48005029e1d5c413414f944a0cb2002c1491db2053c002813791820c249f78df4800b04dc0028ec10b8a15bc3fb87f50126095c76c814902ba0ab40f28ecd256a1b1c768415d800a3b0404981370b8a15bc3fb87f51db21d1c1548ecd0f7a1ebc61f81a11d65053e2dc856327a9052609b8093000a3b042e385c50b8615bc2dc8439087e3b1c3fb839b096a3b0c1768b6f1aba0f2c68f41379dae14d43c7409381263aea098c53f1a8d024e0498ecd03663b0c1098535000a3b045e6802308523192049cec3042600ac76c80051d8214e429a80931d66066c5e681e7004639fc632801508263b1c0988ed50456252443c886d24ca226c31487911dad04c63a1930081273b0c10980051d82171c2e281d3179a06c473f8e9d062e0c44763839b1d7e0b4c1bb8c4c800b0014759814f1d86024c75d8423042606bc09b813110e221b4457888f051e08740a48e89045a3b1c6328bcd0efe39fc0788a20829319947618ebb08464c1c45b82fb03aa0d6c0788e7e8263024c75d81af1d86084c0a7815d02be04c431a8ed0826f024c75d81af1d86084c211814f1d9a18c40af886d111e04dc7688723052d04de0498ebb035e053c76182131d9a18c40af886d111e108c0028eb302a604dc73f8a1f1d120a5c14787090e2e1cb410e822d1daa3b64763866b127904c629a801b026104de76680931d763b0c109833102b214d401f81f10c6e1244098cef11d91024e0a780051d66054c29c853701263b5433587b91cfe00540da8149081e04c435386270c5218ec32181631d9a3b5c43887b3115e03c41af41318292103c0028eb301263b543dc8e7f036a005409b8ec3029e28540ae8871115e07340e781312bc107360028eb301263b543dc8e7f002a06d40a48ec3142a053c0ae8871125a22e4457840f0a7214ec76681cd1d92093c76b87b30f120d7475f424f8a6a20a20e6c0051d66024c76a87b91cfe00540a781b51d8628540ae887311a23b4424889b91d960234744801f2a1105267618425000a3acc0498ed50f7239fc33581530a7214dc2b6856302921a9c313863b0c8619147668ed71d9212ec3d984911ba105267618a1518c904c617d86d48127001475981cd02624bf44198ecd0ca206dc0498ecb0e2a023c51d4131839a052409886cd026e3b0c0028eb30b8615b474484ff056a3b3433295d71cfe06d412742b58ada170c36684ff1d1207340a48131026e3b0c0db824f884a4ec20e6c14f000a3acc0cc81cd039e39fc76680150ca6561c51d88730e2a210c76580931d12007cadd4149829204c43668137029e001475985c70b8a15bc21e8ec70ffa0e6c0948e8925fa3b340db82a5024a0f1c5e7414982621b3409b80051d660cc42e1856d0ae2158c76c81490fb23b1c12782b5039e4bf43bf8e8909fe39fc08681b501e2177a15aced90292093c76681b70f6a0a9461f41499d863b6421386cd0b8a15bc3fa82b51d9a05243da8e02856b1b340028eb30b8615b40e792fd09fe181a0a4c6cd0b8a15bc3fa8ed91d9a06dc3da871318820a9c73b41318ada170c3668411026204dc16486070d9e39fc0da8149185e2f7c36c86d7187a28ec3ae8ecc82931b3c73f81b502620b2430386cd026e001475985c50ade1ff421e81491d9a1d74af0943f165a2ce436b8b3e82931b3c73f81b5002a04c41648607026e3b0c0a781490c62194c51d958710d621d448b842505691b3e09882c90c0e1b3409b8ec3000a3acc2e2856f2bae3ae43328ecd036e1b3c3fe943f087a109459946cf9d8630bc5ef86d7145230f2303c6cd026e001475985c50ade3b643fa86072bae199476681b70f6a3102303cec31db2109c36685c50ade1fd409b8e7f036a30546178bdf0dae0aac61e42c9829e00147598199039a073c73f8ecd002a18c4329958710ea245c164930d1db10b260028eb3039e3b340cc814f039a39fc00a958710ea245c43586530c6204c436681371d860cc40a485c70b8a170c2b785710b72158c51d810d084a03c415a843d0ffa12d454e42b58ca61b342e285390a7615bc51387fd0da232f44f68b530d9e181c1ff84f319460b2415a8cb28da31b342b785c50ffa14e429d86d10dae28cc5c8860707fe13cc6b682c91b3a0ad615a8ebe944f194c6638de90dae37fc33e876109263b2a36ac0f106b504c636685c30ada1044098824f1db204dc76180051d66289c76681b70ca61b5451786d3147a07342128bd2947b06dc51dc631029e14d451d4a2f826e3b0c2128cbc8dab289c7668653036e18c40a780051d6614d436d86d5145e073451dce7f002a561c43a89170cf619f43d9847f09223b5ca3d8ec8945f06dc7618c2b14531d5c50a8bcc944f04dc0028eb30cca073c3ae95d71cfe06d45eb95d2849f04dc76180051d66109c1278a270cca073caeb8e7f036a2f4c36d8c0a944f3b343da96011985093e3668a2682631b340a780051d66170c2b681311d8e10f476c824f09fe4bf47668631036e1ed432987130cf630fc49a81cd10da352473f424f82623b1c21e8ed9026e001475985c70ae2093c0979357061a00d497e818f0db61b5476682a70f6a3942127c1311d8e158c2dc843d27aa3b643eb81371d86093c36d8bb5175e17cc0158ecb0eb22852127c5630b72) (q (ReplayFast.packedGroup 6 0x17bc00386ed17910e2633985910a021ffc4c4838906a22c843e092390efa0be467344e98d96149428095610ffe532c60d85ef1c5a383c70a86d310ae130c4cc89790aba23cca6f84e91afa019cac580071749262633985910ffe0e245908b3f161626245884b478c22557436a4b3fa9da10ec8454b21975a26245d940e99b9236bc6e28db71b6a1e642c8867305f2269423589a711c21f040748aec95a7165c9898f910da91bb637683750bb659140899381024607f49638ad31b2e33f4a708c8e95a71bb4b229381065a0e8c1968d9919fe033415883c103e649dc9cf83848ddb16fc0488dc9090354bc1ef848088f31bb423c4ad182ae054416a4aaf8342438a373cf83214e06e49094347868e27da099cad30dce1bd4378807f1496149c568861102a205549b9857b01be22e42e485cb0266569420282ab0d922a96517832c900b30fc4028aa4868f0d541a48347155d2b4e03f852709f624bc2e5948e95a301fc00894252cc20ae2562c3551ae527de1aa8ad313ee3492552cc11181a200c60a48059022201461b4a9d93da066c0cf8a569513081c8954a8382b62854abb81a71fee0bbc83e4a4797da2fc44018bf4947b2fb45f2850f17cd235646a8a47041a28f2523ca4721391dce3b987a894f30d9ca3940b580ba1684a078027016929860d3824f84524bcc1274a5b802a29660108657292d295e7ad820d1e9d295680982072019293e89482311f7d25b61ce85cb12da0472526c0171a05292e22a896c949320ac14a4a4791aa082483a4a3da246081c8b34a3b9cb628ec8d8917094774dd4104907e9467114c22a84f7012128be9eb8a2f1466082410b9062946741e41089054945f4f5ca9282192d7d28a6a548b77170a0f145df4a2789ee3a8437a946d09f120262eb8808944b28948469119040e4552512ca252206084c82b4a25841a08248364a218ed219843b64a1f98d631ec639850f18d128568219045041241224f6c9ed219e081c86a49ed8426083486649c1804a07e635281f892db114c45c809080934bcc02449498eda1d94304860b0a4e1c1a49ec229219d24b6550890d97da230609d8b2e9173149c27c489b8a22116426a48778eca14b4b544871838e4b422a6d2e50a99216e0dd90909067182c1014829898624323f1d37d03e11f36ab094a3018d1be637c8c3e8f97184431187928f6f0e547cb839a85cf470c84c87b705ce0b948fa92ef20511ede8e19099059a468a1e3c3c717a11e26a888c348eff207c2fe451b89ee13e436680670a361f8a389d3c10e651b663db896c8da30a2c1438bda86a71b4492c835306762b8236bc827250d1b5623196388da31b445529259155d1b463688bf7068a3042368c33d24b22fe2367c04310ee5732360c6310372499233fccfb101e3312328c20b04464bb43514637a7ae00aa303c7cb0f9a4d7c81545df85061e1447d45c7a25a08cc87d45c3a3ee46bc1c1912c8827104c7a2444987ce112496e4595a7b20d767cc9498866f0cdc1ae4427a356452c11284268a1718fc31e854c88930d8c4e0850b266e112405487b9020914e62c685831cc9035e06b938c8a6f05fc19744e5804a195c11484e48827104c87944b5a8ee43ea232c235047a43da213c1ff2229108e7ad81ad22d1104e0dc904888231494a5c435d8562466a1adc25f03f90c6e12d81fc809308ac024429384620a4a17fc80506350b1e0d3824e844307143de41db8ca618b40de87b325f105ee18b814f84ca576a098c66b04ce065a077c1c72bad012632d8176800b3b0c2e385c50a7214ec098839b073a0b1417d8321061e0f6c75980491d763b0421181a3000a3a4c0a893031da2085c0778efd143e3b3474487230cae08a411040ef80923aec76084230a6a14ec73f8149018e3a3c07782e1158905262b88563021904c676180491d7614e429d856f0ae20b1c75f817b1d8e104c1bb813102923b0419482cb05fa34020a4ce7f000a3a4c0248ebb0a6a0b247668149037e053c60080231b3505ee29c853b058e076c75f8ec3000a3a4c2b78571026239fc17f8ec106560b2c0bd830983924b4a17fc0051d264c0c76882fb00923aec16483171d9a3acc0df87230c56053c0108657228e504a0edc5390a760b1c75f8ec3000a3a4c29a83090a7214ec1638ebf026200147498ec303b63b040bd82c983be4b4a0edc1311cfe001474980491d7606ec0ed92d30591076e76180491d7604c40028e9326063b4410b817b03923acc17f81da82f739fc0248ebb000a3a4c9818ed1042e3b340a78c51029314d42b6856328d612ea098c0491d763b0c0028e9326063b4410b81511dfa287c7668e890e4605ec0988ec1084606f40a481c71d66195c11482ff044105260248ebb1d9a06f40028e9302da1192098c0051d2614d40ee8595029205ac76b8e8f02623b220bdc0051d260b2c0bd81dd1d810c2616b95151dad0b26766803f000a3a4c2b6856302d63b2425d849117c9076e1658c4a82f7001474982d702da3b5a024c0051d264b9416480051d263b5c18481990386075c0ed8eb31d823b3431687b325323b3432b8e7f004215b42b18ec90976005c248867f126624e4966884302f6012419b8d32861300149688e9285930014ab38e92856b1d54360424f8cae52fa0e6c6310342195c33e415f8e2a19f20aec297027e012a049c22b1291) (ReplayFast.packedGroup 6 0xdb48e84c2f963a39c46de8d8b156a353225ac21f0446089425a4b17962e528c6014b17985e2c5c5de940d2ac211849018bad186f2e9422c8bb8962f30dc0268139162e169261bcc41186e2e52620cc37187b375c0038df4962f5034ab0846124062bf45848459162d30dea068b93aac2118461b9203009a2e4a61bd40d2ac211849018dd11bb611646f74c2f980603de26c9171089600c4011940d0bb6526c2fe84b1242620dc07b8007187e06fc0d981a71f06429ca5e90fa89b3176c26c4c038d8e300a605d4e525ed300e90c85d99cd6176471d4c018d6a1f52548c04d15212e4e5c98b8e97f306948294bf783e228bc4c18d2c97cb2c9435c8b0a97c753745934be1a1420b348d44bdf9bfa1ae46ee46d98db2514a1e7c3c9079e358a5ebc7871cf52f4677e8f82954710ec21e915494ff29fc5518bbe979f04ec5c444b5a43a12d47f24bc59eb6459c24691648bf7024403f8a4b0bf52ed60bc8d830db92ebe0f98b879ac605cc601496f8f6645a24aec80f1cd5235e46b8c7512dd0c1e183895c970b5464349414b82962202471c33f11c636124fdc65b2cc90f163e483c493cb28cc9bf49878552261a1a3c40f068d0d4e20783528a2f005c28b43a78c5e0e9a136c3e904d9227e19889fa8b7316e444f45718ae22792598c1ad29fd26e61ad8ef68d83005436048f7802e26e23bac5a10ee90f161e288f6934f035cb6e426dacce09b2370c9a70dc129de0328c9c86af18c459842418c8629da05bc493048101a605b806886970d2c1ab8a8e9417137c1218a0a96b71a6426345af8b5e2d6a5c1d3291cc61e5a5adc4c316b52da6229845509e9181e3038b68830703840c1832a86930d246844b5d8122149c5194b5b8a06507a5abd4671cbd277e36d89df2b39156636d855911b12d3e0ff8636968f13e40484b3f9a02324c0b98be096432db41a48a9895bb02448084ad388b2480a08cc11902652aae22c916495470ef41df8b5893fb0ee41df8b7693c31a04a25804a934f0ef41d98cb4934b01fcb26499984b207a24c4c0d5009e0432458c57f265a58b21fdc3fb2c11228eae28ea2860f228c4588306930f1a444ca490388d6140c48149818cc2554c49849799f8e4d9c882447d897211f24acc00901a25272489cacf06662b72479c6fb01224d7a478c1b520dd0e168cd90e3060a470a183c307043e0e1242bc6fb27c920d62de936c8fbf4b3446447c1833642723d4c5a100ba406a368c5271b11176635c832c8b27020496782728abb1e744f0454f8b92172c1cc451b82221f241e5851a8a17472c10a908c89ff09f436844f589fe0242274c3f90f9e044c2f685db24da2674a5b857109e903a613288b68063306c2cb85d901d227f4365809900610e2661d80cd8d7230a2018cc1b0a9e142c07484e929960e24066959300c600c455192aa819b0e2460d850b0bb24eb407480cd299615722c8d271071d157634d85970a6a179c2a18aa32786246c5f943899836153c28586cb0a4a179c1c48a63292615721c4c6cb012e142c3048c1b0a9e17649d680e90d36033436585252996165c29a85e70b220f6c1c48bf28a17142c2cb85d918361b543068609275a03a434d84e9019a532c29a85e70b2622843d493c309d62fca2c9c6cb0a4a532c2ec93ad18361b54304860b0dfa165c7c886111e2658dc29a85e7065a16441ed9399145e0234899810e8b23182c621855d8996047c46e40e98d96025c074450b812e1b2a074cc1b0bb203349be82a5275a03a455581f089d317649d680cd1aaa033469e80cd1ab2306ca6586cb0a4a03346ae8d430b2e269469a43898882246c4f28959063e1dca074c5d90b2e525428586d4819b1b2c29295610ffe17649d694cb183603a47148e7b1cea390c72a8389164e164c2748d950f3a0332274c5d9275a39d4a658e7b1c861b2c2928e55183638a44b088f312f255843ff84e9178e4cf4b338dc7286e33ea274c6cb0a02306c71485d9275a39d42928e55299639ec721896111e2238459384e9187e23cc4bc95610ffe1574b6c8dc68abb0f2c3ef44e98b2601044c343898bb24eb40748e75299639ec72186cb0a4a395460d8e29168e58dcab087ff0b2e2cfc5e3944f298e3652074c6cb0a4a1404ab087ff299617642cb8c1b09d203a47228e0f1c661e6417c89110f82244c1a8833918522c2cb418d8081d3306c2ec93ad0b2e532cab087ff0d961404292838901d213a42ae85910d362b4cb1b85ef065a120400388371686026427645918bb24eb4a6596370d961494ab087ff183617bc24096d9000e4e3c5e48ba517662dec54d8591019b03344d346ed98362aaa2aec5d9275a306c2cb94cb2ac21ffc36585010a4a0e2481980e889db1ae441a44e98bb24eb460d8597299655843ff86cb0a0214941c480e90bde39e4720879909d217649d68e410d96149472984c31836389423594cb1cf255843ff933d280626046c88cf900ce1b6c1e784ec871317649d694cb0d96149428095610ffe306c2f783891cf238947208e530f321f2423584c3288a1b6c67c855d156a3644b3384e88abb17649d683891c8255843ff85ef164a2824274c00717850e2660d8b470bb24eb4a6596370d961494ab087ff0b2e17bc27483891c8a15745958a09000e2f222aed4cb1836165c2ec95610d964eb42929637168e13a41c48e450ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b42878c76852745c4ac481e72406006c1e7401d803a0a4c1a984b583324b421a9d61302a23e0c90c8353013212e4228946b0b3213349cc43538132022c9058fe5003e12d2149c01d1f0601848b88293033206fc9699212852745c47c19219052631c497d92130e4618ac2a8847f132a0d4c2bad29909710d4e8b8808d1fca15d490e892704c247dc223841d06a515d6ae082311272245c4218897009604fc14a4551a432484c31591710e4631c47c192e1240654d400b8a5921f64b5c3b28e24896b4b8407b9203002e568c47b4293a2e23e0c90c92fb24261c8c149920b0eda12d425c946b0b324d0c2a0cc770a0a31f2149d219242618ac8b887230a8211fc0468fe52b4e194487d912d25ae4874ae0882b052515068b8921924261c8c9709535011a3f94ad3865121f644b496b876518d912d697080f72406133c63344a580424cbc049415d8126360c4fd401d9f06486403090a7003a45c40ae8015042a06c42528873108611fc31a84b524161ca4025813f075112d600a821503621294439884308fe12d20aecf83003a057225ac60509691016078804a82bb018485391710362486410a84a510e6210c436888f02ba21ac9658405225a1a8c25ac08d1fc910168b8821503621294436888f10e6210c31a801500c202347f2801f008604fc1d4828f0e220874493921c879f45841d4415da2e24864905872901ee057200ed0a71f0648647878f11003a083c89683cf03321b9c0cf81b521f647443328249135e07f4087819107f70c449d943cfa432429c00e820f225a3e0c1fd83cf08fe083c896824d243a18d400a850101163f94945801f09be011c41d8845259a245cade816521f6484c0e78c2c87f70f3c126921d02aa4864280870f01ee28cc1fd920308c611844b9860b0ec6080460f87a727310fee07b921d24321c3c2678c170552382a00ec01d079f026490541658e1656fa00ed0a71f063c3c788850102ca480c00e81990dce067c0da89730c7e12b425090fb23a25a5c332857111060c7c34a82a30cb1007631a8f83002a129443988751086245c1e786090c7e1924909921f09261c84598867d110e011c87d865323a2007490e8c6115d10f3e7c1846308fe011c00f808b1fc9059685386351f06005424684cf11ee1eec46881990dce067c0da893f10e643ec8e886bf02ca199490e874704a65784188931b219504be48b95c1243903de249848d242625cc901406180c23c3c788812f0bb6528c9c5941d293659642fe856b0132023495386c722e203dc5c9841d23ee1644638832c8783133c901435398ca1b1c5ef921886970d2c59043499a0e112a153d6d1256d050e3e787f9287613c42b485f682632554549412f825e018499e8c03025e0184098965b15ca0a9c0a141319bee04bc030811702624d24084878f243e0d064878e6e826304c46204143acae0dba097c0611806050c097413192260cf41a440298cbe00a40bc412f825e0a8c8b8813106820fbc20e91f6868304c409782a322c204bc15181310682479408b835318ba316c067879d189601349a4805b14da38e45358e5d245a31547268e1f076b16142a043538662479408b8bbf177627f4a7c91f729622e9c4d589ad269231545db8b6b27722e7a1a0c36b22c104c661e8b94825f04bc5de8c3d02620aa48b08365189504c66128c3d0aa232146a6815b25a2429a097cbbd187a15445de812f081604c41549171187a33c413e8c84826330f47878f110aa233c41a090fb2bba04c20a1c06118062ef4abc83db055645c42258e8b1e1e3c441a980230bba043c89684b502850d4e5e88c24868330fc0b98c5a828733640038cf0826319642b49480825f47dc0978131265229fc8f68df88263271c61e412f96b22e5453f83b526522dda030c12f2716018206ed2cd25d5018658b8113025e01dc03081850546591403e83fb0682292c06c80112be605444ee4061962e04bc06e806101be4dcc93692a7026245c48b08317050225f404681fd2416287c51d930318e104c606f813080c32c5c09780dd081e01840a1836d22c1050e20782a906a5018658b812f01ba044c09280e52692050c432886f078245c48b082810332018402d84611f06480c2028c69092209f4909816103be429a1e0c0d30263044cb3f40dd81ba037c9c0886326e64a9c65f8df91b3e378436d921d045e316489640dd82620f04155957922e21c1425a80dd0aea44b2098c077135204c447c83cf146e29cc296939917d523e61f69578826301dc95385cd0ad615ec65f83cf1ade23e45698c0c81bb3f9406e92a680c311fc0cc80e500c210147c140dd81ba08c4114921d026243ea634ccd9199e11646754ad3831e4faa539cd6f197e576c9f58c0c947354d4909412f962e044c601949b1a4615ac046812e8dc3382470885111c5d10165398142879f375c51b8a391b9a4e642308ad2878310148fb86e107820f3c65f4c61833207940f181d70396484c7c190a721f618c4ad58d6103990f066e08d8f078233d24aac95515f90d4e1a9837123a1317671e80071ce1316e6bf80071b15316662c8cbe98ab14b405a4c25984a30fa5e8d17117a243ec3de89af1d721d947c686e697a3069c0cd81a524262f448534b17962e4e2c6264c5187d6111a626cbbd1cde001c71d49dd94762772569cad31bd5312e02685a49883) (ReplayFast.packedGroup 6 0x3df2157c6530cb643ca0b8c45309e9057601f801d0c6e05740158171146649bc157916720de45ac8b691690926005431a81651272210c52c8047049e007c18d8fc6855f49bc519803f035e0abc850909f213a1a8431586530926570449992cd122a024c127831b1f5208c426f86de86370554192831b2b5e24ac01a81f1023a1ad4188831707310abe01f8015042a481c90684930c62570452c89351272093c43688432b0e181414983252b5e24ac0f883112352298c16d921682e31d94157906f22d645b48b480150c6a02347e3801f02e224e4421804708fe12448b292c1256a45ba0b8c65302ca578c23f849102e245ba157c02b0eca18dc1e081af055e428484f862b011a3ea411881f5213610d45ef8295088e2244af582b30c16059423f8462855f00ac10a920d0c62194c0468fdf046207d48fe8435052a224415995c1264a11fc960921683eb12440fa4171a58245920aec01d0c6e05c43b482af00563aac0ae916722d63b848b6870f0d42282c7e383f5021e176c1fdc5f30bb1057600e8171055e00ac0108769078206bc049887f1086106c10a86a102ba427450584db07f63ea220dd20721420054023840188fe12344b991fc87f7024c966888d11022464115865b003a00ac31b82150d42427436e83f50fae336c2778295283a228a157c01d02e21da431b802b049e0abc495831b265200d412d83252db24cf44039659010d06be90a8215214505c60d78021003a18dc0158eab02e241bc8b58ee122da005438686a10cb602347e395bd0486283c43f888109b6210c48c92710dba1f648b1804301d6404c08f8121071e34a21fac65b043a097cae6887b2ae50f3e32d8a052b990ea60aa928329f905c61e0808d02e20f3c7ef83f5242a0ea4ade43cf80560854851809304560ea6966888d06a710d414a415d842a428c350815c835f00740d78353075245ac8b6870d18750ea600e83c106a606bc61d4353803a00ac12791bf0c6e074c046835320de0f3c7e3435387820ea484d90a31f52423400b8352875300ac1d48292849f093c82443c18e4e1c6c90a41af803a18dc0aa802b035e41bc851904907820c947d4823107f60964ab9841f16ba111c09493e916650fee33295e10326002480443c1a37e426c00b90a320de1c2404681d31f5242341a9c01f06a506be00e802b1d561c2431b824f08021994192829308b645ac1e082592ae606bc2b88447026a04a42108b32835f45b43ec815522aa110c0d7841b182a182c943820287833b84af081fd0782455408789af07f5116e00e802b0c6e0c9414986651d560ea42b8845b04b255cc20f8447026a04a4599445ba51257844d781fd06224b9a200c01d00561c2431b81d3011a0a4c1d483cfa2d645541e0c01f002a03c42198043107a21044368867236605041668129229631148b143a9803e00540158215239648541a9c431046205360a6829485273f1c10a8fde849f435410a90f4835f110c8aa916d22c61f6420d89c50c0e30520a6c891107e56ea07bc0f11fa901860e18f8c800324cc49a92cd119a05e4000845a803b018400e814d012a03da0afc72f049d0536981917101ee429c04b920b01123f940a6847f00be057c9b092130e5e06cc1a98a3b1799057e02f80891fca482c8539171243a4a2c38e84df02be484c3b581b31855057e5198053214e45c47878f11094e12cc0af81af0336474487d95952cda054c06d857e829b03dc0448fe5012e482c85391712942480c149936124261cbc0d9848b06a644b451d822302990d4e98592d7043a0d5c87d429385261dac36342939466429c8b8815f033206bc0cd91d121f6054c0178e9d0022018c94a831101fa5a9a0afd20b22e2487438e80891fca4c848b8912d147653420a6c14d10da571a07bd30301ee3e0c85380150526482c1a992130dce124c318808b1fca007c023883d108a21b4466891702c60ea4901864517d24874329815e8753124c1d392730cfa1a043298787243a487c3218be886a724dc07b429381ee1d6436340f7a60603da0fac0170c5e04be302944b2b8103de8b88f831e1e3c448538015036204bc90581f524261cbc249863114b243ec0a980f70972114477886450e021f6c2bd847508ee313c94a93f7118a4bd405687770c4d03de0fa92131f06429c00a812f2416124c8b881b10c621cbc52c90fb2942480c1e780f71fca1b8c51d41f5825e429c8b88f830c760ea4149863b24160d4c36281f50d564874a43871d0a810ea631d812f214e3e0c4b99203052603de31c920b01ee45c40d880150bde276c3dd89d9143e144c8dd83a9027a2d22097cf8322e2429c0d88015011a3f941e092130c620f3c32294a108fe14b430281f5025e21121e7d0a70c623e0c00f91710362005490195350c0a542441d884514764b3448b82c72b8243ec96b921c8783429c8b8863b0ea246fc36281f524061ab490e8639225a28ec97f952286a706c43488bcc85274b1451d401d803a0254149431f863e15fa149c01d052612d48b89219012e482c3948efd24261db41a9805f02d60f046134353a5c2480c26793d2852745c400e92191e1e3c448538215052606640d781b30336474490990fb2b1200bc74e959524060c4418e80972416133c9f6806301fa1002149d21922e2429c10a8635003a018404b8bcd2416017c39482930eda)) (q (ReplayFast.packedGroup 6 0x4b4c4ca826722d21db486a92e1012e1a4a110c443086603e48b58135003a15dcabc844b25a6265411091690eda4b848b290d5012e197c015849b1eb5197e493808d14f5110e00e81350d1e10cc07c8135003a20ac22191690eda42241fa8927220a025c0468f5b1f8e29ec0e0823922aa08848b14443a5a620aa219c0f922d604d400e8433043a1a3c32f9169035e110c86a844b132a077497086939eb6459424d802a8887071c0e284428cbf1a3c342868f0dd2197c31b468f8de604da219c135003a10cc349868f10551a4e349876d1056149c43546938d0a15de31b86b30cbd10ce07c801d026a15dc41584330cff4b948b74433a2d21ebc7009169132a38a49709165086612448aa81dd1eb515de8b587450d22459c41581e11eb64b848b284cf091a383a20fc20b22310e1e1c3819b034e427a1c3d049036643ca0aed123043e43c207cc67f02ba04d400e857725a218dc35983870c6e15dc015892704c255cc20f844701f2303414485c48bd3204c07c45778bd215dc34983490d7d0e1e1c389268d2717a42bb85c50f121a3e0a885eb089607740e28023088e4b9494c92e30fe246dcaa7860f023e4fdc2b3856b2c9e00f22f4c6610bd219040ef8693281a112c2e28727239610c407c8df68bd318dc35987890d1e050e0a18387a93615a41c382028287176c31b86b30cc24a845a7811702861fcc69193d50ac617a20a1c7cf0bd6050ca2c943a8f13314436ec6370d664a3c5a7468f8d6605542e291ad0e4e1cc4903892704061bec4eb868f0a6119fe0ae8135003a19fc36e8789100e15dc17f88650aa1201e32089308f1318dc359825d04c21e242ed851d0aee111c17f451d8cc21a6c28e86fc8f13154439387892142066c87a46dd8cfe21d436e834905fe15dc3308641283a1a4a36ec551100e1b742bb48758c6e1acc130887506920bfc2bb86612cb21bf243ac447100d21cea0686928cff27cc4158169005621cc1a482ff04fe19fa439c55104fe15c2415c9270c6d15de393872d24190c6ea1292a6835f1ec431b415d826a05742bb85eb0de206bcabc87f1089604d43f692d10046177446e92e5023e346a0d7c1350aee1bcc0ae801d035e4e2c844802b04f60fd20d7c1af012e4d720d7c6f327164224015827d124e261c97081990e1221cc3dd8a53105607240e281af063612443da8dd090e7023497d876c8aef05742bb92d090cb528cb0f844a8f7721947df821f1f6d15de3dd815d02a204d4342876d0a5a149c22592e101220d9c01181dd273216e42ee87ed10d601e4745857725c64b946218f290aa521ae97192690c121c1a221d5f908852196111893c90573c841118f508f7700749c5813682bb04d400e86370d66197c0ae47b184c2111a32fd5eb2af118d60f5866b18dd116e248860482bb4e2c0ae433b8e8a348a0aec637143604da09ac33b02ba007409a865f22d2116c31a479fa56a45bca4d85970f1d18d68b5816da56a05b222dd16922d618d41a4916d0e1a116c17f4635a2d645b4386855108b74ad48b7864b08b654322e2c6350b8a39d2382d40d0d351b7e11b83ce87830f046ee433b867604d43b286dda5a61a160ef844a867704d43b2815d003a0b249c591550dba1d943208137235a0cec34c866521aa3bf47ad81a907eb0fd4609433b8c8205443429369237a0cec0b6c16d22dd0cee3d88e01187e0cec6ca46dd8eca1da48b581e11eb6072486a8021033245b4350870d026e1f5c36e8243011a3f1a36ec65b17691716408895c8adf15bc2e287f48d7b200c5e446a3aa2230ca213c3fd0f8d0bfe6fe82ff1cf10f0671d880b1c89057609a92d102ba109c3b2801d078204d40ee86a2884f057477e813482bb04d400e865f25a21af40f7802b0eca0f0436e834926fa008c1b084470aa24b8c97291b71b2235e41f5860b258e5ae49b18cf902ba109c3d795648dbb1d941e086bf886a37f235ec76507820714351c02b089610d45ef8dfb241a1ed48e5465fa5f604d2328c6a1141518d607c8df28c0706fc0d290f28ae326f467945519cea56dc73c445ba9261e7c3fa43f587ea30fa1fdc3fb1ef606ec8e443fb837e06f47b543f5902230d218dcfd52396194488c4225949e08941118fe0835f449490686511fb905768928225241d04d609a81af07ea007209ac01d035e18dc837815d1eb6067c86a81b922d206d48aa84ef03323b8c33285712ba23f1c8b1801d026a111c127c4210a8106be0ae801d08b60c6c14381af0782066431b80970ed2348c1fd819b0c06154412743fba1420fec84e4603836617de10a920c8aa3025c3b48e9d0cca575c12c9573088e1f1c3ec8dfe8637007422d863702ba0a4c27a831b036206ec84684ef03323aac3328571064a0a1cab98fa9026a111c2a0c129173513d627a8f33037e427a27ac1b303623dea277c259135d0a4e4f181b103363d120aec01d02ba0a4c7ad83f5a2d6025c3b484ef22cd0a4e1fa8769003a0f040ae845b035e0c6c044829321424274277c5f31a461762149c01d0c6e085414992070462137c2f98435052a22444468893112a20bc48a886711fa56f430181470a32093c3ec80e508fe00bcab9806304b207442258cc088b700ac00e441b845656e21fac15d07ea025c7bf43f5803a0f040ae808d012e3c847998f7d046210d410a86a10c6a1af218dcf33042a) (q (ReplayFast.packedGroup 6 0x1b8670386e08b6716cc0b8421f843e089c88f4161a13e05848fd45b381c64c0c11b80e30e761d041c387f3026e1a9c364860f0c22190caea81eb004617742d980c30b1d1fce0719303046e038c39d874103da108caea47f19eee47ec24991f88f8f081c890460388a611545a3423781c608dc30187c71af24b7a3e3c7c70b891a1e31d86868f8f038c11b86032616479496f47bb84ea4c2a301c171046e038c30186472589180e3e3860301c608dc35687bb0d91180e30187c7070e57523e3c2ab026d180e0b8813701c61d4c07182372be2111a211c42321aa108c3018f448f834c0c07146ff96362c7211bc0e3260608dc2e5c6c701c508de2e580e3046e1eec37f844b0d52008a3ddd3ff0c761e8e04b876a8d5300ac3648e950d561aa453188dd023e195237fc5c50b9608dc07181370dfe023404493ff07231dac3488b5d01c6528401586c90f76187c35586a90f460e443fa47bb91aa17cc71d871f086a2f143f8471f9b9a140c6f046ff8b9a09c48444687a7221a1a2e5c23708cb0aa42e54357801a031a11bc35708ca1bfc38f8bdd0b9a023411b85f318691c7e13783eb2ba90d5e23286ff053e2f74045835688cb1eec38f8293012e022423285cd04e21f042f9916d0e6233ba3e0c7190be633ba38fc7bb01c61c7c7c9861326391eee07187bb05260e1c3a884650112173413885f319e51eee15586ff87ea1eec37f8293211202242e647bb87ea1bfc1388089052511968b387c121e10e1e1c390d52aee45a2149c4650526435237fc08b0dfd1c7e04a84128dff0d5c8448f5d01c51b7601780fb06c6040c06446bb8c823c9a112c22512f10fee1fd916922aa07047ad44f589ea41bc7ad81b922d11ac630582008d5f08ac97980928d0f1a1c3fa45e98bd23cca351c1370de6422234bc49114de1aea349c847107517a60b08f76805b00b44ad45cd8f7629ea2bbcc5107e9108e21181a7034a3dea2a8d6a727511196149857720dd05c60b8855082db09346bc92d502d905c60b893bd1cdd05c6400880d1ce505b66bc846481f3188422a88f302e1038e0b680f9003a038c2e5c2a50b89038e968816d013217a407180f9003a05b414f85cb054a173434985508b9b00740b680f901c617a414f85cb054a02542e645cb90561c7c97e81cf0b961a4e335855f2bba064c1f387a500761fdc2e486af2b01173607c801d02da154435192dd0ade578421c86dc8b97198438186ff13e61ac4a108696847f44648e5820f2119038e0b680990bd205b4152801d0b9621942e6816d1056093438f85e901f21a6c498898113e6022c071823f005654441f383e1049e17645d791268b9b33ec4068cf28b9703e42f4816d10ca007467c85510116025415286a30e4a10e411f824d0d25038e23987c70b9a08fc27c843907ce1fcc2dd85cb0e4a048c25980e327e521962f4829f02d917a607c801d0b8b17142f48e6f101e37da11bd0f1224608dc90447258e4a2d2c87147258e4a067c4a0908c8e4b3ccc0ce8f6a8e3f1c94903871f24091c96392872b241920ae41592090e1a481a415c7190e4a4852409c3170db91fc671488111c411ee6851820f22511e2611e8bd4884310848fd84931eed08fe11f87888867141460c4421891612347bd40f981f20aa496880f90556007407c843305521082342c685241919fe2498a5a88430fd43f881370de657742af8c570f7209343a3874d0dba1ef4403802b0cfe18dc21081290be62e52403d205213a06e47bc47f1812a1d1c20983f48f8f001474682351d6d08fe11f8fb704663efa11fc23f0472433a3d8cf331efa083c7a842cf8f3e420c1678ffc8f3f0b34172901c8f133f5c8768235223d0cee19d92068dbb1b7484f8f330382423236ec6dd036a06dc7bd475f86aa0d1c1a68af08dbb47240dc8f6a8d1f483c892823d1fb918de88f9099041e47ca219c43301f2584c34744138c6e104a35fd5f703211a4e94394af0ff110ce00e80f908661a3e04c8762849f093c87a4685a13e083c89246378c6e06840d68f328cff3f7c32fcfa9041e3efa32ccf511efe08f47904637a13e3dec0cf90f28adf15bc2f587c70ff615a432c451d88b22d5a232d4fd0ff110ce01582a305560aa43af808b0866119490a91271fbe08f4844446594660cec2f98137211238ec2f5856f06ae133c0a995e10692036c3d292a312e510ce04a82a305560aa43af820128da07f4944860b0c26045c09b86990bd6520446e85690af2563a1abc35721ee433c11e8fb686af0d5c23282371fc10d5e89482431f7d0d2684d820f22410cee891820f2139093e824820f219d050e23f8356826b12441ab40f9867605b407c801d026a093c8b5851d0cc20d2431b86b30285093e0b6833b01f204d400e916b049e10cc28ec79f22d110ce33083498c8221ca127d16b0c6e0d24127916886931c7c95a82ff22de5584223942704c24caa127c6b30bb6198428e932b0692098413191631f8e52dc127433b82da0cec297876c867704d419d816c844329347ad41afa85638820b6c0f9003a04d40d7843322d60884403816d22d108868b5843304421a148b492b50cfd10ce11086370f6210ca2bbc19f1eb5110e336927f0aa510ce31b822122d61b7499585510cc21c7c8b44221a2d6171401585d910262f7a0d7c0f922d604d400e84330886088410e81af2af2) (ReplayFast.packedGroup 6 0x12069bc86890901204e16288fa901b2fbc5f88d530cee34ca07cc091010203e23fac679129d03e630780f88d7b1af45e347f38b421a6a3eccaa323a11f1e4808ebd12051f066e3880d1b891ed6a958dc68f4738a49f88e428cdf1c2c8c2450d9ab220346aa44719b32200c6ca41338266144c3374133960e1434581411988e22c9a06cc11901b204ca08cc07f02311e7e28a867329811d7e62987b684a30fe4128473fabba57843b2472b902e23e2128c99d04a213ca2c9c2a30b2515be2b2856e8e3f47740fe44e78a06139a36ec3670db91aee0e486ba8dc706643af42a7881e0a9a360c5851061180e4068d688797180c81e42f785ee0f2a354c6e110550b7e16f879e83eb06fc0fa41658c560592070c0e119411a8e04b80890c060c6a347c53b12b119fe0d68a58816b586c05a44e593da2852042c1a709c9020e0428091010519be2828b0e805700ac8b846598ffe00aa31ac13b16f513862c284e08b6b2414916847b00c51386067879d0a66178c2708db284ab09541358766874f0ecc1d345938dea164c36844e1819e14cc088858508d6242c2da885f09c2540a303c27f05122f4a2e5c3ff27bd16ce09f8a9a8aef5784869456f8ac6043a28ed49b0ad6348c04692a689cf11642c2846b11ad1346261846b0a06242447284d0893303ac24c423792be08da232ce531002396221ac525246d0f5e1eb8b26884f00bc031432b83ba52f419543fb800e39121ebca9b000e2c2a1e5d0391ae50f26608804d16650f062cf9484874f0f2c1e48b528723182ca4f431f8c16310c4a2429781324522132cddb009a2e3a11bc2372b9635da11bc8eb046d07e60fc8a9882f705ec04694b684a33a841eb4237ab9e2dd20fccb2907962baa0d7cbc3000e39020bdc5db24da15ac2fc41618bb64e142fc415d89fa13ec2b385bb0bf1038e91e90b1041e44da047c6cb08c1018600f81f8803b0074015c02b02c2023c0ae802b02c2094497e80e300c205ec0d7874104ca576c1fa8237026d09960b082a9035d08de409856e835f17140bdc16105560574015816104a205ec2af95db25ba05c20bdc2a502c101860ae816100c2038a0b0c161011200aa0b0c15d005605842af8035035e3ad4aed817b046e15bc18b83fb07e908de0bd8136835f05ec0ae802b02c2157c11b80e302c23e340ae802b04ca05ec01a815320825794304861709ea181c402417b82ba00ac0b0844b02f6111a0b0c02b011205843e0831f0056057407181af0dc6023409b82970ed618ec1c84297806a0e9ca3b41af811a112c0e9836128ee1daa0b0c5c50056023418f80e326161f040cc815d006a103c22581d306c2008c39581970a7a19bc38084b902c223540d785f31c3905860b08891052e41bc5e289c922c90e9e43186f1010d0d4e21087f2863f05740158269063e0d4c0e9808d0ed617121a9c15d00560224040809104ca054c07183530c0e191c273435382ba00ac09b831f84ca111a110c60904410c7618e831e8503191c36441af835e322424883a6846f109c09b41af8b663d6a015c15d01c600ac7c68237012a0a0498593050b961d041559089035e1a3c32c81b907e90b6e09f8c08850308dc151829f0b8908de071802b1f1a172c11b82db26160894140876b012e13d45ee428180560b6c0ae85cb01c61d44332828085b708dc2e580e300563e3416d876b012e13d42bb95d485b7172c0ae80e30ea20d4c8ef82da86a704dc071863b046e0d4c1f192c504e50d4e2e580e302ba1d4416dce9d013908de2e580e300560574335873f046e0a06aeb809c846f172c0ae821d04ce111c35142218c261b220d7d0a31f5208f482c402b88ca05740a980e30b961c2452582370c6a074c3b5852d05b65284015930b25be060412c91e528060f040d7828127321472015c02b03a207140e9819902a6089464483a704421ebc844818106a6190c364939901710d4e8b78a8921490a068ff8fd922ca47bc21a87d92c0d08861408917112e0d4c1108fc685b700ac2e5823702ba18d40e9876b0a5a07440e28a4b02a6038c9be80232942111caf8822519120e9c354860d0c864e6432a81812ce20b6c2488cd48c6b08dc2e5815d0c6a07543d1463581c65a7c2e580e30ea202722f4c71f0a1e14146e545b39ea2081c79944239756143c5d143a7a1361f1c8b242818c5e1a0433d84910ca63dfa11bc5cb02ba038c39f823705010b6e7998f8105b63d9a0b0c86f119e17a40b086c121360e1e00b83a68503038c2e5873b02ba0e1c379844b050218d40f88c5700b600ac96b8c89144a1ed42d24387889604da140c5cb01c6057439f81c7013908de0e8809c82bb16cc11b85cb0de6038c39d87410fea05747c6930b01120e1c2e68bdc82bb1fd42d982370b961bcc071873f0e761d0438484231f1a4c2c4328bdd02ba00ac64485f3181a0a0486a906f1eb618c433f486590ca16cc11b85cb0de6038c98587f51f1a1d0439d84230de21cfc22383ed010e00dc38084b90056235421085f31839219611b85cb01c61d0439f809c8feb16cc11b85cb0de6038c39f87410e124c2c3fa808900be17343e0802b11aa17cc46389f1199d1fd639d87410fe920ae7098e1d1c6e140c725415d82ba459a3fbc6a71f251fd698181ec8fe748147bc849123f11cc65568c328e571fcc398872b22d11fce8b3872d2409)))) (q (q (ReplayFast.packedGroup 6 0x356451a80f91aaa552c39c40f99a8e035c69a837d07164fc469e4055801628341528a7900b60a3405f8055093a03e202ac05b25320a94146830914d234d40058a79018a351c15280af141a01546a7844b1a7a1ffc9f840f980b60a940f8810101f2297cada809c81f3016c53c82a5065a04045a6898902421b1c0a48565021e28ba033c2fb141a009c6a3810916de03941ba812b1a9e28d42c180f900ce04f4693832d040a35541238101193e0a146ac835d17e60a9402d828d05c22d3402b818703fa2fda170c27f03e60dd494c81fd26060c248848f4f14fa274c886428d83de4bec0f44285941a009c6a3810916de04ac6a78067027a349c51a858301f20dd41028d55048e040464f844b054a2fcc1ae8d58848f0cc41b38d5917e61e6c3cf835d189234d464f84871a85081619682fb0556205c223844b07d60d9c64f8bf302e609ec1024067941a009c6a3812b1a9e04245b78067027a349a033c7ff02122dbc50680271a8e04ac6a780f90b060f0c06785330bca0cb46ac850d0f3655e49d383eb06620d9c64f8bf303e63ffc0b9827b115622a443088db1116540c234824700ce01b4366892f1a8503e61e18d5d071603e2095c10916de0f0c2ed962900264ab42928d3d1aba34d46a185d70f921382080d5691a1e28340138d4702122dbc14f8e310896263c1d583eb0ffe347c6ae93db12ea25dc34188e101f2353c559941d1ab2355469e86d91a6903e69ed897b12ee25d43ce87c9019e351c29985e5146a160c4b8890b0a0204ac23484c11a8502465068026801f00fc02e8d350cf234f44ce84590a1e510a005c00b020203e404884512b0a58bcb1a856b26e625fa005c00b020203e4b1a828512c9002e07c962f08a256144cb856b0122003c005937302765a02142c0f92c5e15ac2ee861d0c4212049b587d529d1040654387ff051a187431086250c2e183cb088a8101221154229810081f302441429659050a024407c85230b7e58a417089f5132d03e6307861d0d920cb4170840f050a024422a862508a6590c40f852501f228cc4ff87ef04fa55f42ed939b130245aa170c285148a0b8440d963a85c30a14146d65901210a161708a4514ea0b848d68a67050a209c22b4285850a27fc048845312090a1617091ad150e0a142fd8a4a850b1b0c3668a75150e163417091ad15022974aad8513050a248c4a8828d0e6e180c4ea867114a258ac63c46c3950e0b848d68b690bf70244007800b00fe0134b4042e1812226ac17089652c8a044cb7085fa8ba71ecc8c842e193560244007845300162a1c53385390ba60b8454587990d862d744828a5d0d9a27fc2fd968107a604ec9a789970a1e1ea452846c393560b84533881d08af2a0430e860f0d860244228964314ba49142898459249e148452842e194ce174c29c832d13522a04543862501f227fcb218a5d04fe1ce4aad851314a2248c170895108ad26ae310860f0122115430e862508a6185cb088a871502040696d810092ff25944d5804d12fd26ae84989b492cb29b44b289ac885326ac214842f239526ae8b5842522b926762c59556930f122c7c44981874228b24bec21920fd10ae215865892ab255463891130422464a216c42d0cb1238e214915e877704a453b433386662d4465c83bf19650cce19983bb1b4d0cce5c583bd16fd0c1e19982b1073e1e1c483830711c525e63e781170bd653241ce83f7021d146e97291b689bb163456d44c18f921e74260412b90c2033c088812b09ba236a260c0cf0222130428d4083a9c6020ca5b42978b7e01f40488161063614bc14b495f9e7a20724aecc4f11051d7e1ef94f12702044ca01875e92b70f9c79e87970df6249a49fc279127e25024acc2170416449489587b3223125566388209042e45124a7ca2f18c91c56b108715219208448344715841a08648a2466f8cde46048c3870f231119be33787210e2a463a337c66f23052506925871d0e52494a49fc7170e5e4932403c6e709ea1d84403493d855207a249ac2111f4524c60fe8c88923309ec83890550466411248ac1fd145d244ea3692890b9d142e28591548def28bc0fe820329fa1bdc8f0490f8c824aea2a6d2990a99240e06b8b5492031e1c61f48d79a9a235c5b546898d122c8a2d4c50f0b5123f67228e6727e238b2453c08115b90b86048852114650b7e04d82df05c20b2c7fc484f914e1ebc42740698ba601a22d4c7990b1a53042d48d6491f319dc71448f387f639ea02ac59f00aa4d12475c1170735235e0038d38919f43ac7a681b520a522ce61788b3119e34646848acf29aa3542468c50d1a9d233e6c68e5f1b7e39cc9ed9395120d231e73392b31c890d3e6dd8db50f4236ba19ac8c7069e0cd45bc48c796c60d0c5b641ff981607fa266c72122d1016602c84cc80ab01544fc48a3833a3cfa44bd0c323c606d47ce47758eea1a6a086c5670af60432449c5d50ba638d2447c3f11751117e400845e910f36046da8ab51c8921ee5a18c3502762ac23b8d2c70ee121d6aae8ad090d7196490947f583321fd2102d0df040a5774aed9113232e08f47e946ffa77e1bfa432c86b10ca40845fc48738b3a5a5a437c3e11032111a435c8651e7e066c7a648659eca408483f4863963a2a5c0038b0490bf5754418cc25167920ae1f88c268d7b04ec35e468987e22c1a1aec35d2451) (ReplayFast.packedGroup 6 0x66421d83dd2be2249c22b95ea88d3002c07e855088af21dca67434f8322088439f423b83324b4400580d7001a2acc1558199065a08ec223834f06f20fac165848308ae11a41108191288e027407e804f252a0044b538f69058511a60cc80892bb634c448d4457801a115629680b4869f0aac223832d14760d3c1ad93cc86f319641c583a30f690d3e1968a3b03fa57c41018261092d08ee00580d7001a2acc1558199065a1ffc40b843b047609b41bc8aa52ae628a410186b3004e3154b5487670a02025c403834f06f70e8c007434f9b8e0d3c0074379a5be1cf406b843b04760aac0cc826f04e709cc110904084770aac0cc832d029e08ec165874f0eaa120c39e85d1126213940d380892ae20684abb90551f4a41ec1bc89c085972454196423b8556246c0fe874f1549053eaed8eb90d7e02743aa8aa481af0aac0cc92d1274e035c22040ff80161f9206bc32d01fe0f6c06b846d03fa2a94512874f0eaa528464484c711aa06dc0de832120e64154837906b09160b2c1bd8d1281ff1ffc0a7805d01fe184430c815316b5053e3ff814f06ba57ac309823b0eb6131c12c8190847757ac35b86b3013a1d9c1ad825f2d52595c28f8057010d053e3a78755098e053c04e40ff80160174027809708aa14ec06880c101fe0d74af586b3275503fe044832d29421cf43a795f11912131c11d8a2511aa06dc0de882d032a063c064907320f63e9427e8615284e0f7407f848b09be0b0c4f38d2a88ab002c9d44453871a1102228c7ff0b8a11bc0b8435d954a0d7419643ff874e3ab45ce43e7874a304a1aac355068e30421e0c00b29d90ef646783bd0352228a1decf73033e425a1c5c38b1a9d0ee61dc881d07ce0a9442943b98046454a1d9c6fb10390e0e5b3813b15910d5e6c886b91b010b663e08dbe859f5b346da4299911e2f020c6cbc301bf1ae45d6400d801a0634521400d801a0b641ab80af05320b3c00685ef031a05440ab955d150a432c47d882101be28741b68bcb018a29921abc8750533003414c813d13350b6609e89b6859f00344088a8485330034084813f130900360068a7081bf1e940a9815707fe037c197400d85b2004caae800d0772184460d86d4801b0b64009800d02aa05444c281391336151c14c83570d96026455242b58f9e4702006c18d146e0b640aa8151001a268474d82fd056a253a006c18d140e28dc0068a310ffe0b3a006c00d2ac21f2c3e68ad085b329c41c182d90ffe528c0c68a072ac20ee216cc18d07060b6453882fd07650ee631186110f260d5c56843b39342013451f438385b229c41c189b7027229c41d9962913250ece04c82d8870700342a387cd07061b2c3b0818d103d0e0e00685470f9a044c2ed818d07065b0217ec1132cfe15ac17e4383ac521d8440f42fd81324aa2173c15502ae0eac1ca83bd077e0ee41d989e9133e599c50842d985b229c216fc82114750b660aa8151154a0a662ed86230c220a642cf85970f260d5c5688a0c859f001c51f42b58c3e184436242998c3e18442fc82b527a908ce16f82ce831b188c0a8800d0c22055c506818d046655843e6879305a908ce1be8a0d0c4605443088157087e1e3447d418d865a28340aa815705320e541c1861f02a2184432c837d031a0f0416c85c32106083c9749116831b002c0aa8157072a188c30f8151001a054c3088233053e27a4228843f05ce063450882fd0709114632c815502a6171c0484383874628aa14cc37d07062834196862302a218440ab843d08720a6447d83a30f2629c451590332cb6264c09d89b68707283431181510c22055c1be843911f61e4c21e956086fb0cb4166c61f02aa0544308834285330cb40aa815102ae196485391af225a28ec166820708721f62119c15502ae0e54196815102a6468c88a90e1210608cc1be815b13d20a644e142d98782283419683a302aa055c1ca8151001a0e0c1739099087e0b6404887cd20510f06506832d074605540a8800d02ae445482c82cd05b24464806843f0b861f3432c437d82a2055ca8e435d887a1c521a1c6c9145d0b860058197006a0c6a142c6092aa5091e084813f15a9081609f8a8e825711ec03d96a28203002c14f8a7900b64d140c0828c812319648fb400f801e349c0848b6f012235544df8d588123003c693805582122dbc4b4813d1a9d003e0058a0d001e0cc41b383631ab22fcc68780551a9e02440848b6f00ce347ca118d3d18aa35741c58d3507a219e42d44091801e01546a7850d1ab216346aa83631a1e0d9c5f9867527b2259c492955b1a790156007836717e635641968ab3283a34f43638d55101a1a6c69a86b909da026495c400f80aa2fcc506810902022dbc64f800f1a1e02446aa812b004e351c6ac858706b904ae04880f98ffe528c4684091801e01545f9832d0202327c13d82ab01f2024464f8bf31a1e05cc6ac878f068615dc42740f99566353c1558101193e01545f9800f1a1e05cc0848b6f065a09ec9688a0d004e351c2c18d590b2a0d0c83690d31d7256c2007c101193e04245b780d7276a34d46a38585001e2acc155837d1a9e597c6ae8d3d2a9a35641c58d1f07a6342a007d3b51a8e035c69a858500aa2fcc07c9597020a353c6ac850d001d03e600580f9141a4d1207cc0d71a6a4ed402a8bf3065a040464f827b009e04141e080af1a9e)) (q (ReplayFast.packedGroup 6 0x29ca88840f1055029e19c879b014e1e1cabd80d71851029e006802701ae30c2033c00b1566035cb3b800d18aa019caea800f186a30a46108c310f4230fa033d67701ae30c400580a72846015c0068c5506c6035c0078c29184230fc5fd8b43180a2404a6c880880af002c08380bf001a004408380c501a2035c19680571312013c2b185650b3e1e3c095844b00ce047c09080d526064b7c4c1875525ea23543648a3d0c1a177a06ac12b08961ffc22089890ace013c06a8107001a02fc068810105960d74453825900790406006806701a24b8c08092d080cf04ac220844b1312167c068832d103a0fac0fe86c700ce28ba095c107018a26242b485650ac6013c02b80d501a2035c072832d053e0a9415581fd25a21dd4363878f01160264230812b0472038c9068fdd240a0edc7bd4107801a009c3c78a7925a20a0c00740d18016035c196898f022e40cc0838a79020a0bd49aa947f009e025c04a85bd0882470400880d1015a4b443c79411050628f446a412b87120eca083c00b001a0b6408382ab0d8e0a9496880bf131e0cb40908011012a288c4c4922b0aca1144087871506ba257a083c00b20661e3c2259383001a02fc08b898f01ae0cb49a38c55024200449d4898902921594087818325a2053c552812b25ea1d5426588d5020e23ec51e41838016003405f934727520524090898f002226242b2810f206631540ce84e308820f841d5844b0ffe4e0c08b9657065a0a340c3803517ee027493485010a4e132c3e287c303050676005844b0ffe00340579033268e315473787a31cc9060e0078c4d271e224c4b888c68203002c306805b245651cc05f87850202060c0084101801651cca388101274e355c40b840c80cf002c971864b0c82191c0a8802705b20cb40ce82bf065204149a292d1054a0ee40f78181006a019c1128b9926c5019e9a3832d00ce0dec6e34067865a019c19a83d18412286219ad1870ba64572033c32d042e08441ab82cf22060ce4033432980b64b4216cc00b0b3e4aa44c48097281d0afe971860b2bd638c4100419d833a09ce15292d0833b110422587ef103a5074487819d0e06099c139860902d2016c0f742738dfa182c0b4805b1681067622588f51039046e79690430352415a07cc21901f23dc40ce8f4a81f306d40cf90e881af0afc08d87ff01ae09cc00e832d02e2112407c83a305b211bca5694f528f90afe3bc811a847308e485e820d227908e610c821120c1046e0058239001a09cc08d829f01ae0664072832d011602649688335087e10f49158105004e02d405f8a4128b64d143f2869b0ace0afc01e83d106521e1494f8783001e056c4748f33213a3ea41db909a87a30644aee86090c2a49f493787910bbe355219ad531003908e60cc92d10236026400680b50016046c04583350472003413980d703320cb4406815b07460c6c1e88837057e10e421f8f8b02523eca15fc11b013258a4139829f01ae041415f8121087a4e6c40e43d18fea36b433b8dc2866b035c0cc869b0236003404c80b48473046c14f8199065a08e419a92d121850cd60ac8219227e4c2c92b423984e6046c14f8199065a10fc9688239041a086419a81b5115a4c2c88d43359f364c2c7aa42398016003408d843d04e610fc08294ed03324b4474280990b62288c045829f1e72423c8548fad216e04a419a94850b361184090810f216241842468239120506de1e881b7155d0f4682481ab21190ece474880c857f225c15f81b703723dca15fd3c9212d09ce04a811b8016066406b82bf04e63b1434d805d283a046c96983d1001a0d8c1018adf24ce52b40b8881d088e13bc432427383324b4400583d1057e00341b180d7065a09cc7558457009e017407e809701124ea429d86dd0ba258a494a86a908d2048c45a85bb071a13ec22383b3124d11b6236909f0bee45a222bc273065a13d422b846d88da084c10c918688db42f410b907688af0cb413983d112360afc1b181990d7e0964ab9826d064a035c22b880d106e056c0948fa5037e3c6222bc00b057e003401383d112360d8c0cc86bf04b2111c416832d04e63aac06b85a1283a501c56f84bb24e2048408f8467020e20cca56881c87a3035c0cc92d10d8e2a921a7c2091e590afe0cc92d1057d0d068ae91870356437215fc44101ae06641398aa52bd6182c3098695098e09640c883db059509ce06b86c684770fac40e40d784760d8c06b423b8476508c15f823b0556066419684b501ae2a941a0834f147610ec39e8273029d0d3e15587ff1d160d3a1a0c4b5057e08ec1ba8ab305560cb427283411d1628ec2b8817308e236321a0caa5288e2354272874f0e7a322448d81a70342022482a8fa5138241ea15fc19925a20aac559823b01ae115c22388170ffe595c0cc832d057e1afc12d92d7279a11b4007815b098a1274280875b012e1d544039573090e214424b82ef07a223f41a0449d813a577c74e82210ecd11b60cc878f0a861dcc77685350b36577c73e93c2857f0aac11d80d708ae111c40b800d03320cb423682bf0e9e55cc05a94790476595c00682ab065a009c007815b090e214424b83d117ae399a24bcd871b29121e85290c7042e41f215fc00b12363a44081804f00ba02249d4811d08d20afc24387bb0ecd121e49386670dea1bbc347446d8eb6025c48d44578556) (q (ReplayFast.packedGroup 6 0x155c0be852724e2025c00785b91d560adc10c8ad5042e010479794fd01d60c947fb42b7865a28bc2ab817d0a4e49c404b800d05b2003c2dc8eab056e084c7b0835d15aa03ac078901522ba04849be810f121a3a2c0dc945486bb53f456a80eb202a0c960908f28856f0cb4517852724e214b404b800f0b723aac2ab80411e760d74a7e82030b9e182c30d811f08c61e3480090b3090e154c075853f159905f6196809d052205f41bd90b882fb0034196821902fa41d2148d207213a08548b3406b865a28bc2ab800f0a0201ac10186e90ed21ffc15b406b813a0cb400785b91d5600342ab83dd00d60d8c13a406b80820cb45178155001e3a84493826105b208744c79573088e4df41488219042a459c7e38325025203cc0358d5506fb4b642da4291865a0a44903837b8426460a148c7ff065a28bc493821d1d420a446aa86f5056f235c035813b15950a4619680f317da0c941448fcc81e7144c1c14041865a28bc0aa804120f20a4485c80f304fe0a2438e90c51d42249c16c8faf131e0c949be851317cd03ce020829121720cb400785b9145e05547558d5501e6022435182b725ae0d8e3b381d5005e0224007849d00c64e0c06d84b3094e56542bf42b79f5e355483c840f209e08a453090bd064a17cc86482b70e864e4c55b42b782760adc2878b66864b0cb45b58c9902520f74ab942b78be604ec8648b6500d61d0c9dd40f3865a28bc19c8041052242e475490791d4a003c79d809d1d4243143b487670ffe19c415b8325209e0694010865b01262f9c5508bed17ea30fc44085050a1e03c407380f30f32113c8da42b7adb24df449581e88523010483c832d001e16e451781551d56035c04680971f5e3cec1488d550a5a149c938835d021e0adc9be898e86bb3cec09085dd2002155407590b31592230c56342b7865a28bc755810f071e3a2cab9875b025211b40df8b2e8523003c196827f05120a449be892c8523003c848898f01e22ada020c32d145e05547558041042e1964853817d0522035c15b954b1aa90ade32c800f0eb62b5446b84f50fc62302148c32d042e05540be8f330cb2045c00785b9213a2b540758ffd02421d7c48988d7297204ec035417d865a085c32c800f0d46027e56a950511ad01061968a2f02aa0104797809701121a8c7d2809f02fa0f74ab9812916dd05f67d29075124e51b4100907b09f64c8c26f8291192d027e19680891f4a025c83a8a2f02aa4df4028805f131e0404230892728da5a9483d84fb254a137c69b4041865a003c2dc8a2f02aa3aac1ba835d0242043c1ee9573013e263c9be8040813f08740aa825b1d42229c822907b013e02a4010865b20d60c140be82b6808300fc007832d05b202747d28129151e2cbc5b380410d722d942968d5486bb3fdc0758ad48673205c19c435182322c7a19ccd79114a1b941004329a5ae074c3b2400b801653aa18dc00b0ef90be6005868685c7002c1d442d980160c6a15fc00b0b1d08960059424833b002c462418780161a720c1c00b26f505ee0058838829f002c4a1414980161322095c00b1c8d047600593f681b7002c06d410780160472080c00b273103d6005955881db002c81a40d780164fa206ac00b28e1030600580c081a3002c9a240c580164d6205fc00b252902f60059282814f002c25f40698016189a008c00b0021015e72280311c76029c02b80311c76200c0538799270234f40348887090238d2053c00f1615015e09d8bac806302fc72285e3017a00c405f8e350b0a14cc03380a7001e015c719846b175a390c5858799129a0be202bd6590ffe178c05e8031017e38d42c2853300ce029c2ed85ef001e2eb41eb8e43019619cc3cc80d108be1efc8da896710b2015c6da848501ea0bd202bc0bf0a4a59643ff80a70bde003c1eb8e4301a2019c05e8673006250742308557018a0354011843f00ae30a206ad1d523ae1ca434d82a522b103461a88d3c818b1b1c8fe923d0d3650a4011924323b20b8c69e40bf817a019c0538031283a11842ab85ef065a1ae428880bf08b2031446f80d10ce61b0423580d51002001c3638435176503560078b2b017a019c19686b9017e031446f80d10ce61b04235855701aa1ffcb2c846481ab0cb435c80c511be19cc360855b01d9034603380bd065a1ae405f80c511be11642888031283a11842ab800f01a22ca406a8e570a4a1b1c91b40d588b21614288832d0d72126441440d1865a1ae406288ef12c21164288832d0d7200c4a0e84610aae1b1c21a8e54818b239c44d40bf8062399403380311cce029c01885ef1002001c5dc40bda83a383c053941d174a019ca0e85ef017a001c4008e2c817b50747144067a83a155c71285571cea00c42ab80a71cc2019c0078e791c822f0c592879901960ed2053c17b07be0bf403b9645270250742ab8031001e1b1c1be82cb0d464b44971945f0c122c4a033c55700ce149472940678aae17bc69187ff1ca616fc0d78e7480af1b1c34d805700ce39d433c8e2480cf19d447c4057817e0cb2007c00f06ce015a007c00f01ae30fa007c00f01ae019c02b836317f5019e005800d00ce0cb405e80a70b3e5074a4d935900ae1a6c41b86c7087e02fe968846c814f035c0538c34817b035c0538c3500ce0cb42cf941d2936015c34d86c70ffe10fc96880bd08d9029e03380d70bde) (ReplayFast.packedGroup 6 0x5dc6a680552a91081602a82050966112425444b3848e1264259420580aa091c2078811009a0812259cb7102ee2daa123c247096510d613e83a103e610d2259c4991aba05dc6a7449989323a6c6a7446f8742347a232cd4b11411126207804d137e1ffc9c58d548887082422443d7900613720afc1a702bd0d2e2ee844285d70bac2764347802e1192113c22706590cae3bd858e863f21bc01842f7862a53d2027c04f017e0344091406982ae1ddc03442e78bc21342153c0311b610a5e22c84f082ef4e2c20787d7052e0c7c2ca87ff0bde14bc4b4941d065a4aa42b3817702aa0b9c8e083430f861724151957d054e26cc09c898c854f001c5d98ba513be2d7a0ecc035013905de2ed82970a5e4aa42c0811702461b2c4b4840f0fae0c7c2ca87ff0bde031c05481770ada0e541ce83ab0f860f5c09c834b08de2f1a0bbc5db052e045c091852f0d9625a406380a92552158c20787d7063e1ffc2f3817705460a9c1f7859105ee0762153c40f22ae12cc1b641d98f1e17bc1ca94b10b6a167c42841778bb60a5c08b81230a5e1b2c4b480c7015250149548563065a103c3eb831f0bce021c087896d0f8605dc1548757068e0dcc968823e82ef103c3eb8297063e176c08b8123065a179c29792a90ac6043c2d482fb0d9625a406380a929b65014043878f0b0215ac2b4941d0b2a1ffc384809d0b6200fc03186290d1a0cac64488d502ee0d2c153889f009a140c6a0417783320eac3eb840f0bde2894af784e50cae11bc33d8933259a504c0bb802504fa0762237c0070f322144a00431f822e176c2f385bf28064cf4196852f12d20bf4954856312260bdc1b685b1144a1824305870708dd0a5e2ed87d70bce168408985bf065a14bc17e8297255215bc2b1834300160c7c2d845a192d216543ff85a10b861e642f787ff0b2a001c29786cb283a11842ed965512ea25dc341891107ae26dc5d28bb9186e5b2ca2986710cf202bc5a18123065a05ec1d087f08b432f1c4b485a08b8717bc0038b888b6b238c8e7459592d216522d4c40b289116562ed87d7081e179c2d481130a5e0bf42df832d052e4aa42b189130686002c2d886090c16183438389450aa21f54517933d0c760db463785948b63179c9718899145d0d0e30881510c3e0d0a2d4cbad0b431ffc2f7859f82720f5a2cdca571e5d078e15d836c83b3166c0ec8f1d1f8a3eec0ee820d1f4907660f18fbd1e3e08340ec8fa683c7075c0f18f19041a3c6a2cdcfc71e42078c7ea459586e22b14512423f847e165482b82192239165610682112121163e1c98c008b0f161c74b8ea7042e3a7a2c3c5870426086477545879e0a08547704005942e0014782820f1d3d160e2dd903a87f70fec67e45538aa613da2b6c5e70a4602042ed946d021e15b4513457f8a4605721fdc3fb16c1020629186f5010205722bbc577230506deac181b70afe03e40d681c1208d15fe07c95831e6206ac795435586aa27da2b2c57f0b0615947974583842a085c799457f9ec23cec1098f7c8aef086483a456584323d6a2adc5230e9e348a2a9c56725511546971846fa60611ba2a3cbd3153e04fc09c8bd902c22cb22a1c6a500ca35aa29fc107073914de53182008a3f0fcc41045118ad24e92286c75b170913c6281923a89df13c43f643558dc60d521dbc0f1076d13b6276871d0e52497a276d24f0e224942178d00f22620bc482d44e183da246c40242f98e761d3c17c44c98a1e141457b42dda0fe4064178919881ff034416e80fe898f0c741b544c586220c3c13744c1a46642b41789036897f01f41e544bb9cd604ec59244b386e615a42b58536894f4bd432286c8815b02b4008449dad3214c224cc247027a2dba1dac499076a45d4104912e876b085c1da4499a3e6447c1059162892f0cb4113844a890319bc49f8723128111c6410876888df19043b344698cb23c3a232c62f092219fa22fcf910d91115ea9d94ce87e304f473542ff9bb20fc46fd406780ce0bfc0d7c0671cd6207c73a851d035d019e0338e6a88a30e8c00e444f8cb244b2224c20b040e47cc9819098886b07f488243b387463712062c3b3018a10363f58826818b034c9b5800d018a20721d9c3b3001e2e5a1d9c3b3081e004c41343b3881e1fac411438782722e821b3c00506ce08241038e9e86cf3b841068e96856343b47ba91ef23e2126c8f9422783ae077c0ee81c502a20d9c011937d06c24a6495f853d076610ec206822707821bb41c382b10c6a535a158c2b1179e2bb21c3cd8d056236fa113d14b234646947b390e1234e0e1c11387df119510360eb81dd03be0d9c011937d076610ec0a886ed07460f04a9443b38dda007420683b325ca4c0c934820306f62554a9387af042246421d9c6ed003a0e8c94c8209042e17742a685991b5e4c0c9348203076644e42488f56881b0e8c6e343df8aae1b1a176c20d05da44421dcd1cb0f6648321dac211220d0dee1d9837b230d0ece104821722790cd619a83b304224d8c4b791548767444488187b322190ea61088f4e87131a241c483f129ee39a21c4cba9027638da1c1cb3702762a9a1bdc21122190d8e80a902f065a084c968900086bb4b8c30595ea856f196490c426da99e1404046804082fb09b4968875f0595010600682d90aae003c0be8097008200743ad87e309ea24b2020c32d145e))))) (q (q (q (ReplayFast.packedGroup 6 0x480c87d849b1f050d6686190b520a63cfc24d90c8812342b40488219245d0d5e1d08a2a86a301041a7c3a51b490d0e10c820d02b211940dc8f56867306b4224431f8f7212a2186d0c320a606b479f42f5a09e42f40d68f3a85e318bc316862b24850bb60eb81e50c9d0ae65ef8be502720632119c2cf06ae0f0c0c6416d84660ae417882332ac2008c21c84d300a63bd4196816d02fa0bd4a06808b0d360bb217ac74d1a450bc674d831e85db1374abf846485731bb4153c02325a108ce26c84d0813708cc04d42998d661a9c5524221888a033422042078c5e2dca0dbc09f0152067647d804081fb34fc2838d3880a7014c15586c6815f12e4778870108ee0402029c6c700a60102016c02d0021014e196820700a64c0c05784472be228ec1ef8e950242047c1b392f5054e03f40ce8ae507da0de20cec32d0cb20e8caf8840f0112025c46a82211ed21b247a395290be618ec14c83dd07b639bc6448c470f5e0ae2057c20700a60a9c07e80af06621ffc21d82ed036e055498586ad25be156404486c7102e1cf436482750c860744213802f06fa06740208c4d05e204ec5938b0b1622496c58c42f190a22ee45e394e7179106de029843b040e4c0c19681b7068604aa153c6c700824c0c15383df05db206c36342a7801a081c090811f00a64c0c196800f0b720a9c223801d2be20e8c51d82ed061a0fa457283e501ea035c1e5802311aa576c2f98b8709c90bb60079529065a3a5497a8a3b0756003c1f083dd07b63da425390250f86172436486430d8e00341a8945f06de15c408e845f12524ffc2b3803511721af47398e3b1cde393c71094f928350a9e006820700a64c0c21d812b036e4c2c96f81b70d5a1ffc00680af0d8e1b2419c874f0eaa48b432284b9013a096c45381ed1236030c42f807b187e4a04618429984260bb2120c59b04260a62103c2070d5a4c0c7b486c70d92190c153824100a6081c96f86ad0d92190c32a80230d8e57c498581552766111c3aa800f013a229c15d836e8483014c10392df0d5a1b24321865500461b1c11095f12616022417a957927661cf413a83112bbd081e120800f0d8e010402982f10bba008c98182d5040e0dba178d3031ed20a9c36342b9a0fa4304828815f1f610a9e091925d05070b540204207a7020c3c0db844680c7081c141806301d60a661a78f2e840f0a6410380eb14a9081e52b82071ea10a667fe80eb1e650a0e109820d2015018e7fb82091fe9014e3638283019a3a641418f6904421d3c0668241001a355c031964507ca1a8c03b819703de3e34029809e80c70a0c120930300c50a0e9818f690482027c029844484db07044c541b7836e0904031409f85060102031c1b7013e0a9c03186c6843f20c439885130705018e19680cd036e1d3c644811f02420d9c74a84a706863da4110875511aa1cf440b843b25ea12cc00787ff0082018c1ca9025289202a417b85c9098a0d841888313018e004415c84e512ba01ec0ad81a7123241cc2458cd480f730fc418829900ad018e1968343023e048400783671d2a1f542e782050b2601ec044895313ca0024061802300c501ee007832d013a01ec0808023116e139448d83c706fe55d4136821e854f033404f81b708820a9c7b48053808259c447d402d80a6168c01642a78d8e06da04fc1b7013e0a0c02086c6813f03340db865508761b1c40b873d0e9e3da404f925d024654e41968c890046003c020945f098a0c4454183c72aea110c178409f85aa027a14cc50f086509ce09d8be2836f2a94066c0cd087a10fc15340cd89660a941558273053e10f421f8299019a3b1410040cd865a0d64a3682a50556160404a8099011609340fe930b0aba1e5c27d85690af21afc25e81b7001e0cb439880cd0d5249222c0c1fd0f9e51b42f582a50556045c46e809501320934100939b0aba02e409085690af20a0cb4b880c8adf06345f2813b0bb10d6612881fc8533026421e84b3054a0aac139843f0ffe022c007832d081e1b1ca5b823f02fa0cec26e812905320d642898c4c86b32cdc54a8359175515763fe948d295d1566112927a8aaf42dc10c9248807b159c2b5803c89e3045ca9085ce82fb05f431b44ddaa2e197c10c84dc823708fc39280f909da046c0d48211209d0cee19d84f10422086482f44f1a276083485c44ed9e5a084479d44dd926a545a269c7fb106a1fe218fc031063e111c1f586c705950f7e2238031063e0fac1ef82ca89a300c440c844a8967206401844a9a282485410690c4893303c47be4483a8da0e3c0fe446584721a12173d33f0f5a0b9a224c211208501ae0358a3a84db110c109905a82fb05f4108820d215505f682d8219225d015624182ca8083010402a8d2680d74c0c4aa404185560cb404f957908964df40be844900823a2c9688a3b2be209b2020d57905560cb49688a3b2be24b3c1ad81fd0da201ac02044498556027c225800f08ca155c1c5417d8556027c225937d2af2155c196800d2c8a1cac03b8ae527020c340be92d1031e120c2728a3b167e291c3518a9d22f5027e2ab800f001a1ffc40b8449013e591407a80d92702327c4508d57075622cc6ae84991a1a34ec2ae8d408933015c3cc84d31a85027e3ff8557001e027a224c7ff0aae003c3af809e848f202c2ac4205a4e2547c5524055893208146ad824716da) (ReplayFast.packedGroup 6 0x15e23f832d019a2a94153804b001e2c948878ee9081e590404685211f9a019400f8057040e0444181c3eb15810a9e0cc81c125a6461a088c06510762104965884710ce150c0378071028e04441c086d3161a17542c44207803e0eac3ff918f0e6a1fbc4a595b311da099c86e81a9009620ec966884702ea2324014807106060f744b18b0c80af087411e918f0fde1c0a022c1ab019a014c007822708820eac2598aa5065a1ffc9708057078a0a9c229910f1ec245f45928017040e2bd457c85132c8202342988fcd09b6019400f80451076211c038823d03e6463c39a8ae70fde4e0c5808ad90f3a1f72103caa525c245f400b910f092212348c3964125a607240468531033243747e684db0042019411a8206854f033455292e1001e0cb43ff82a704123b4c88e8ecf1eae0ea40dd8017164a09fc1af8491091a1214247913d2c824b4c0e4808d0a6243447e084db0042010c41d92cd108e05d420d8075019e0c0c39989510ac10d7e00783ab065a103c57a804b15f22aec42085d50a260fac4c788af16022b9c1d183d706bd0f16066800f07560cb420787ff06c245ac7be80f103762c9413f84991526012c57c8abb10820fac4c783e3115e2c045738ad902220f141af8af50baa144c1eb4499954a4b848fe8017224e1244246920d2c824b4c0e4808d0a6243d47ef84db00420194103c0430d2601c202bc1ab019a089c22084b300a60cb410380570752082424c8360875344740788f56854f47f4104913880af205c0d580cd00a6003c1138441075612cc19687ff10c6015c1538501164e17543ff858d0bea247c47384d70b4e2caa153cafb2c81081e40b8709019a2a94970800f065a1ffc229910f1ec245f44318057040e461ca2a92d30e860724b208199231e437428286a50dbd06ae0668053001e089c22083ab09662a9419687ff099a134440b81ab054e0ea4431831500ae2bfc2ea8b2715362cac2c5850f133a0f5c3cc84d3123a54a44b88527270616b45888d710b55015e007805716110c5629685750d224b4a153c0cd00a6003c1138441154a10e4196821704160d847a880f103760a9c23f852d0096448c41e88cd11ee4484a35816b020216643488058854f4b848908207224a1d6c891848d099e2bd2103c49115fd06ae00780cd09a2205c552832d081e3bf40448207297a06ac10b820b1f7e449453090ce835703340d58314840f0cb4066800f0ffe017c15394ef189906ae196809709a602245528efd001e4b84a5e850b0356084488484cf00ae38320d5d10521aa45947e391690356081a285c50b0a93459424591688a1708441bd848b2211134e885821122cd13462b7832c899b0cb4259800f0e1215ba24ec41f16110ea6066832d062a03c41d48f5a862b033419683610422440a189c3150625107e55292e525f60cd21b0c32d2396107c55142a7954a05a4969864b0669089e0668053154a0a9c08b822725a10a9e0668053154a10ec1b081230bba0a9a1b0c11f25a2008c1b0822701861eda243c2091ead114e7b080f122b911161e8837b042e0844390910a87a30f4439484cc87a34814391916686f345ac9068fdf02be43d21b1d16b241a1c5c90a4335866a0c544ac83d107710c4e9b1831323210c569b182170412450a189c21122210bde40b8056858700941bc41878e421cbc8b5402d858600b43bb80cd065a54fc755858724ba0c5405492ef29e60484b3883932cbe4e0c1898187086609cc17b847b0a910c56016877724ba273409142c3819a014c552402d80a600b2139d25d024602a4b6041f9890e21720abc7cf29f900b619682c3087603342c38eab154a055c259800f0782114c2688361062a127402081f92a8e0aec016856504e60d8c42e80eb17c509ce066800f09660cb43ff848710a209cc62641f9893a010440b82c3019a2a94007845309a20c441b0815708760f04259832d2ae61ffc02a9317088a09d408080890aca134c2438851189a04eca6e81f889db015c7214487890e086410a916e89a70cb41b180eb03f2537442e449d85860334552800f08a61344188831509660cb42c38eab093a1bdc40e449d82ae036c00784b3019a551c15d881d002200b43cb895b1d42127404e44d1927622d2262c1a7209d114e06684b3058610ec552832d0b0e3aac0ab80a905ee047c0908011021e11141c9843310ae11ec482881c858703345528453058512ee28581bb11e10b0e0668aa500aa080c30d8ee7058512a62d98bbc89373a843b3445fa4ea002a21bc42f14c1086e10d8889086d11260108491002e0d1c023827f0fbe20ea0b6c81902d9111600494750405110e8c9917120fe0864196443f8082355221ec5a5009a2cf454683c887ff026c6aa43af875e085410b90a287f7098449343afa42a084c86240a392f2028a1d3cb251cd612ec09f8b96865f036c197433386660ffc1d783a707f510e60a88155154910ce94e85ce87db176c2f38aa5023e49c419585ce87bf071caef4291852215dc10b821321710f7638987e087970fdc79e43c789520c7c108821920c90f0e04d804084ef0c3c1888276861b056c18643838f620dfe2768219041a3d5a1bcc1ab15510d9e1b58359836e204c020434388d23abc10c8f14867319641b342f586860bd419c84ec826b0d641b382191f3e3fcc8809257026a49121b3d21910d6)) (q (ReplayFast.packedGroup 6 0x65e293845683171074015418383ba05a20bdc22d025210745a9416f8bb6550413941478ad2522a0a1d209043242ea099c3a51bf9049e1d28de71bba1f1c6e9411d874a37c2018c16d00610446295846281ff049c0b340fd9b4a349a05ec3b3087d028e0518f872442124491240a381463e142499222814712344c3409b97fa01141b680950b0e080c08b8201012e01141f7809b02ae2e0c2ed832681370114410881f283a4aa42ed808102460fb428881d1084d01ee03d86b70d6a02542c38eab012e0224022809a80f701ec0fd86b3012a161c7558797021e176c039407b8d660254044804503fa01ec13a81d106e501ee0fe86b70d6a02542c38eab012e0224022807b07fa026e19283710d661adc0aa817b03ce048c3b380bc80f71acc35b86b5012a025c0aa80730bde507495485db0f8a05ecb5484810ece019a039c045104101560948b96808b003c259802301460114066805308720cb4044809700aa10ecaf5860b0d6a1adc359816909f600b475585870522015e351832501360f0c1ff80f301f901560668053008a028c21c83c100461104968832d019a55cc016816f012e0a441988089001e12cc3ff836f05f60154ac4805700e641e48b58fcd229e04a4169843f16ce144c46b4073801e12cc196840f0ffe01cc1098fdf025208b403d80ff0006141c26f83890e860eba07fc84b108e219c44681450a2610fc0ad829480e700b420790a11f5e4214094822d06ee0f5445f884d10d2051403d8505000701cc001807480f7003c259832d081e1ffc5d58b3705ee0a241c44057865a0334ab9800f0966103c3ff8057042a1ca410b909b07123ea426782f702522eaa02bc32d019a55cc2c38eab005a12ccb5284cf00ae41bc8358fa506ee04a45c08bab27660bdc278405784323f1c0948b3702b62d9a02ac32d005a05bc06695730522161c755800f0966103c3ff846d00aa1c2440b87670082051c366892725ae1bd43e1821d00ae03fc088821902b643547e3814300f504463ff906f20d63e9416b8129189a2f245e385f12a6503fe196840f042a085c824815f1f51015e236887b02b6131483c4055843e0e241448721090241e496b81a121b9008e05180cd00a610e402a802300a2040202ac04500ae033422080a3008a014c1968eab0b0e57ac309861b05321adc07f805509060f6c0448c6f02220d6405e41118d6e1ad4066832d0b0e3aac016811081ff0114066844100a657ac35b86b501460cb42c38eab005a09640f580ff0223184c19283c3017249fc257834a81ff0334022844107c6097c02995eb0d6e1ad414c861b01460cb42c38eab08720d6405e817b0b9d02f62ed809700be0a4427d86a8814701140668111017a060c07f818b030612cc05e832d00a603340888587005a011421c802326fa04cc16a81010242047c3d380a3023904ce0228111005a10ec0c5863d14c6524c099418b830602f402980cd022210e44e881f10202008a0c1c0bd008a0334088802d00aa4a240c181f108764b9a0c1c045019a04449448055005a4b9c196804500a6033408882010c36184c3058055017a161c755843b07c20f6c0f48663032e297c01c850d013904763ad881c81ff266422040bd808a014c0668111005a10e405e831b00aa4a2437540bd808a014c0668111005a03fc21d816f023a4a240ab84b3103a02f4007843906de524c3c7863d035602343a4820704e902f6196811100a603340fc800f008a00b407f843b02de0474a7e87d102ae4a2435a84390ffe0dbc259881d050648b406d818b017a089c327875b0306027414888a70186313442884ed02761322113c053019a011421c863f035602343a482750aaa081e0c481008357126c04e416f8a9e4b3a08ec00f0239051e973832502de080a08ec4b310f6014c08880cd065a1594259840f0ffe051c0d5811d071106ae0a380530222033419685871d5600b4192816f94c60a0a0a3c045022203fc21d802d02674b9c101411d85120a64762846d037241e4385907a81ff12cc06680530222011422095eb0d6a1adc07f887b00a603340888045088257ac309860b065a159425d811d0432085c836826d035211b4822869502663a1a07fc32d0b0e3aac21c81052456048408f87c501fd047608e81b110b504768ae81b520f104469688111008a033402984390046071494c92e325ca182c100851b2a9e047406188a7007904ce1ad83db125504460228057819a0d74220404580ae03341138441008a0f941f48053154a05bc552843905c218249714057808a014c06684390d45011611384b3019a014c552832d081e003c0d580450112025cb20805700be4b4202bcaa51dfa4b84a5e837906f604448878fcd21ba45f41a0862f0916015c7048b72822308243978fc114c2434202bd10f1f9a43740328235004a195c0388c07257901160d580cd00a6003c1138441154a0cb4022831500ae0d848b58f7d01e22c9413f800f019a089c22084b30606207202bc32d019a014c5528227008a0c5423f81ab001e1104259840f00ae082488e8f57075206ec592804b04fe21044338147022204cc11d87ff157a2afc2ea84c309ae239c48f830b0b1a2c9a088cdb90a422af4289964080af0cb40668053154a089c022831508fe06ac0078441081e114c8ae8f61164a0a9c025884110ce051c02b85130939) (q (ReplayFast.packedGroup 6 0x1d5c05786ad0d564e2c23184fb009e19642278fe5243a0d4c905823d09be332a04fc00d01160b6404c82a905560a8c196803d25c64e2c02080b706861c5478b808504020684a36928911ba1d8c30d83250172027c1b38373134e5aa205bc659074a0f9c6fb8ddd198a2e6c0ad8069049a51b427d8de700da14147d540698be60cea01ed38b00820cb4006860b007a0a8c15582010552026496880690e2a0cec2f9842d1bed01a604a808b01320aa4151860b04020aac9c5832d0e821d4c32280af009e19642278fe5243a0d4c3738788809f0e941f38df71bba374c0ad850f216e02dc0b3403d823218343058201040600f474580c2807b182c1968203022e08048f2803d27160104006864300a6013c29380d72a3e04dc75890cb06560e3446e8069074a062c8fb404f80a6182c101820123ca4e2c09b800d008200f4305832d040608048f281170c8618ec306876b1d421bd404e951f1d62432c19588dd024e04840278272824f182c1968203022e080431d876b0dea547c01e8eb123ca190c02090cb06562374006805304c212fc26082dd083a4e2c03440c381861db43b48057023b3a8404e40c3807a182c1968203040247949c58041001a14b404b808d01ae047406187450c7a0d9c09b90cb05760fbc8998010818708749c587090eca098496b957309c20c342218135083a290459980c31819047634681f1065207b201ec32d0c16080410e82032716010432386410c9a4b444ca81970eda1d947458501012e023496b803d067204741d281271bee37746e98de705de162c4f5941682334e2c020832d001a01ac32c83a507460534323864b0c820c4c3b6837b0f5e035c7008bc71b8e39bca11800f027604620a6c32d00822a94029834f029a04dc16f414d954a1f3c08b86c7073a3cf41e584f30c763224322861102b21ffc3aa81e311aa009c22a806902f205340268ba50cf210840eb805b1061075e28786790842016c59b4179954a1b1c3aa88d50c8a05e40eb813d0845075e6788e5d1c72387c13e8aaa80d32e6c02680691bdd056651d842d0cb213cc700814d87960564552861103ae009c22a814d009a28ec3aa88d5189a2c545d641d78f9e045c1ce8f3d07e62a94321860d03ae05620a6caa50c7632240ac86450c8642243d7814d20fa083488841e38c8618341f981d7858a078c0db417990421ffc0bc815900820e9405d417982b213cc1a84159904e171451d414d8cb209ec104821308560fd482e8ddd016627aa042c9270e2900a698192d125f64a6490691fb0052075cab391c9010a3dea0a5c01711ee5684add4085811602647ee83b7240900a697d916900024bec8b492e30c164bec981920d04164494100821d2d7218a4972921125324b44046809728063f7401487110e4e0a2c907921304c24b5c0228541056100a694c91fb1ef6005c00f821d241a082c892844d0332056421f807b23920714879802911220a5420e91f1071a09848d3920f0ede1a840a595bc805343cc8fd8f7b002e08747808eff105e20fcae6817502f200a40238043241e197424780e701d6098448482b1113a0c14179407b885e0532000d2e30c1a182c94c92fb25a24b94981815100024844906820b07a2449421f96b904021e9c0f3801117fa472416882e9234e01ec8164001a5324bec9689303000207e404292070e5e122c11a8f7d01122ff4438842906f108d694c81f90332112487a81c5083e472c07889e0810b4c0c94c81f925a2066497d92e5088a082c89184cf010a3d442248697219e071419a4085a5c618a4981808917fa21c47df841f010a433a0fcd1fd04164482000d2e30c52182c94c92fb25a24b9498181512d72080410e87a70022079c0448bfd10e2000490091f9238a3f64877872f0f660b0a0f3c21d013a06ac25c83531d4256bc12f8481056210746e780238046111a000d2e30c521834968819925f64b94981808917fa21c4000842906f2481a000c3d1087e079c0fc848b099e00020fccfdb086e471a0f3d0f921c60b4417490e1200e01ee15d92668003195c000867c807b05442ee81010a9a060401e40698a7a28fc6fa85a5014211546e889b11bb5015e04a84390d460cb404b8efd05223aac55280572716533c0cb8a210ed249c414c93170de6098474581172ae604dc221841d00d207e403d868b0bd2099203dd317022e0b8c46e80a080d318f417180690731015e0f38743008a025477e8aa50872022402b845500b65aa411a405783ce1d0c1968efd012a2a9404b808904761adc27d807b065a3bf404a8587154a1ad475586b7064a184c3058097052210e4ac48057013e09b434c866d017109b60288101166908ee0228efd012a079c3a18aa5011208d610082031042055c56183f718bd079e3a1832d1dfa02547558aa50b0e025c04485db12d25074365815d021e079c93882270406164413a81d5084d089e35a80b9064a027a0f3c1e72d52026a103c32d1dfa025421c86a3154a025c1138045046a2644a0e820705720e4404d8428846b025404b8efd044e08b60228826844f0cb41488aa51a4639ac2ec82b7044e249c13084472ae610546fb422785d6463c38c8442840f01144138095065a3bf410381f9008a025c36580a0840f0114413941d2929030e09e96028163040406180b083f723cc5e441d185ea11920d0c11703f9) (ReplayFast.packedGroup 6 0x2ccc02f8b8d0a2a081a01fc04b0cc200e47ef802500023c14784803f013a46fc8fe801700ea010c07880eb239640bc1648aa50532249c27780c10dfa104411682b68183055c1924075809600e43308fdf22d608a401280011076211c45d92fb154a0a64101892706ea09848f9841d02520f6403a87d709b61bf2025c0391fbe45ac1148025241a0b1c43f884d0182449c032807109b6069c32b8a77154a4b34446884310f2221400083bb23e6046404b8f7d02f21cb490c87ef024e0a3c0fb81390d3e012c37e86090299049e04b8f7d22d648340d3844902cd04668b580391fbe0004903802d02be1cbc3ff803b0fde06ba060d20d22d6030420e81a281831acc01c8fdf058e21f445e886704520004530872d124e080c90c826106ea01148f9812907b21f5c0a285ef104500e60468038814f0694010822b0d9d026e0d284a4807300e404d941d011d00e601c809b805a00041164039a40e022c01c8187241a45ac38e9215000250744878ea1154900e601680010072507402287ff1cd60bfc01dc13d027e03145924039a3fa481c0008e25091a02247be402d9a460ada00dd2150332481c906926f0926194c318867f0cfa43d449c81cb108610148e54001807645ac045809b000200b401d916b0546572490a81930c26006c0c080392c9612e47be91fd240e12347ef847909be332c11e8201224d00ee0c08f7d003647f401c9207091a00b400b809b000209e40538fdf02323ad4060876904ba00ea08ccf7d003e09e48fe9207091a005c384920d09721d9c0df95c90c0a0874133825d0de620ec8f991271846211c0328127077e01ba060c01f0e121d0c75a9215043a137c0cb860510762114421884711fe225403a8519027a0a52053c2790072026c000855f0ece574401dd2d3154900e600d91fd03023df4000852f0a5a062c15b920d0ec21d24248862f22d648540df8c1d2b8224e4421804505b6012a016c01b23fa06047be809b006a3f7c016852f03160adc90687610e9204d48b5402d813600d40c0809d03023df400d91fd240e123404d80351fbe00ec000827905560a8c19681590ffe1d743a5920d0972485449784df1832332c6e581b90382091410d401b83023df4000870900364834016816b011602648508fdf240e00540dc8631003e124c0238845122e19f432992150e96027a016c01b241a06047be809b02a600048b581bf005a00e4060876d0ece01142af95c92bd21ef412e86f3062247cc0538395222e2ffa060c0390136054c296810108c100e601681810036026c000803b00720304297852d056e4b840228aa50217118c3058201148206241b440c19efa3c24085402d83023df400d920d22d606fc04d80011e12472c016803b00720304085c0e92142046455240e9a5c251ac0a388828183472c0c08f7d0136054c00085010a5e14b423082b7008a0304b6995fc805b00b4af481950ece18242968462805b054c0b5801101b606dc2a592c10786042c4ca802d06a9006e0c08f7d013600047828f090cca062c4b9863f095a1284233801b0ffe1d748b581ad1d6a579418e91cb03760734074807d008a10641e441cd8302062c31f846700361d7404e41ad831618fc233801b0eba06040ec809a832f06ec0d891cb059242820c0c095012e060402b87668303026c01780012b9209749688aa48137000438490f501363df40cb91fd2b1248340c0916b012e1d9c0448fdf14c205ac20e8aa503470fec8f94181830243d20cbd0f501363df40cb8095241a026c7be916b034602247ef41a3834e18bc32b809b1efa1c241638881122e19f424581a1812e481a0cbd0f50136015c7be4181813602547be409b813606940cf81ad22d64284b09920c813700043848181013611fc0cb91fd25c225cc9068493240e14bc15b87610e9245ac552921508c64b04357860b0c1a011420e91f30406147c1b341978e120d1c246920d0316481a0c0c017002a060204dc02100021c240238845122e026c9068347039a06068fe816b2141026e0ac87430eba4854252916a8037255c15b40018552000404d920d0d221a3423191fd0316481c0c08f7d091a428400d8aa522d610e40cc8f051e1202747509215094a43d40e9825b006a56bca368101044d060604d80572419026e15480010ce2060404b805b0eda1d9c1968299154a4b5c04d81ea830319c40cb8fdf0552000455290a122d610e47be81ed02324b5c296921503ea47f423185550c1604040c08200832f0aa40008aa5011202340d5418b8a5e1d6c15b400180020cb2049c1dd08510006154916b0e12024c90680011efa02240e381dd1fbe43d42148a608003062c00091fc8317024c154843928d64b84296859900b20402000c093241a0aa48b580010a5e023415b8fdf0e9204d2000c2a9000245aa093c223024d05e6906834702cf4a648fe4093855245ac0cc86911dfa07240ef89731efa43d48e591fd0042005c0b3843124321d0c3ad9215240e024c246932e82cf072487a8efd1efa0aa48b581990e121abc90a874302b34e2c15b414d88fe124423191fc826b07d490a4127852a48c43024119802a481c384920d0ece124c318867f25ae43d2024c1a306020122061c045089502e609c8bb0816f13fc3038cc104f6303a027c32d17d2014c04a808b01324b8c00686c7126e1b2402082a30552)))) (q (q (ReplayFast.packedGroup 6 0x3f7c00f81b52b7620ec423821d004a449c032807100de137c094921504ae47ca012c0230036472c04a8f7d2142005401c8fdf003e06d4add883b259a093412492152b7a43d200dc0232142026490380391fbe006c01f821d0096015487a8025224e0934125921523e6137cade812910fe21340014025804602547be801b0096015487a821d004a00e47ef801f0132481c032804323e6095c50092148087019400a801f025201bc424882f107e05d402182fb01ca0da202ac02300723f7c04a8f7d0132481c000815304923db4129912723e6485409484df00c2445c13b882d09fa020c59c404b8046006c0128099240e02547be80391fbe00047828f09033e06e487a920d04923db41298665224e48540308375222e09dc19193c30fe60dc201fd0a1003600b6012802300020ab2012c023019a136415b401b804602547be801500723f7c00f8099240e066414d81e50036072c493920d21ea449c32b8493265e4af2011c00122d600fc90a80230096066402a90f5004a4284552802d1efa07b400a84a508fe0e44100402d809600fc90a916b00ce00b2012c04b0332015401290f480ab012c02a81c50186012c02a81c500ea008c01c8fdf22d600fc90a8231000210a4660405580be3df40258199004600e47ef916b007e48548508aa5002a015490681f50c6247f4097847f0d62118a02ac07500be012c01c805480eb00e47ef805f1efa012c011916b007e48541188f051e121c6c1b192190392074c55291cb008a10a40788ab92a1651ca02fc04b007e07541b1802c8097008c01c8fdf22d600fc90a82310002012c906836317b606cc0d381bf037a428487a8f7d239603bc3048182809745ac02590f500be3df4049819b00e9024e02f8f7d004600e47ef916b007e4854118800117b6019e38e81a080bf00e47ef802322d600fc90a8231000206945ed871b2432011405b832c8097008c0008f270d76182c1008aa4804700fc90a916b087200e47ef804b21422a94011871d0e36481c90c8097008a3df40d8805f00ce43d412c91f3083a04a40768b3280cf017c02590a1007e48548b580230e3a481c04b8f7d002a06c41b18001094a11fc34d405f8096428401f802306c648548b5871d240e46fc8fe8639012e3df400a81b100723f7c00f8aa50002017c87a827503d21294053847f01ca0e44a58820280bf428400a817f03a6472c0788043107a21b40b188e917c20b94a79902e8047012c01c805f005a008c02ac09d214200b47be801500723f7c00f8199154a45ac01f9215046200047828f0900f6472c0e990f50d5e029c09f80eb1cd6019c8178525040a0302011c04b00be00b4552916b087200e47ef800103da274412c91f3002251340118054805b00fc90a843900723f7c000805b012e0afc5929207005a513426f8045074e057405c8de280bf012c850803f242a45ac01c8fdf0002017c90681b30126481c26f8c2b12a613f427d8c1f0ace16ec613850f0bf239aa049d0a10c6245ac0d9803f242a00e47ef823100023c0c7838501012e3df400f801503ea47f461384d511ca04bc23f849509124b0490b80930086039c48487ab1871024e0d98843112a348414a405f8096428401c8fdf22d600fc90a823100023c14784805f01263df400f8015019201ec8e584b10d3611fc29584a301360adc87a8045098d032690a80391fbe000490384df1856254c2008c1e8127000404b802d008a303c01d820680bf012c55290a122d600e47ef8001033606c487a8f7d04b23a7404b91f32cce00b40228054809745ac02590f5004a06940d38f7d1dfa4832012c0391fbe00948b5803f242a56f443f884300be1c741b192d3240e077c0f091cb1efa46fc8fe80172b75017e01c8fdf007e4854ade92cd111a45ac118829525a2024c02f82c90851017e0bc8f7c809700fc90a916b00723f7c0008309241a0d8c0258199037e06f47be91cb012e481c01684df008a017ca5e89531bc60316143832c80bf00bc01c8fdf00023c1478480c5020603ec09480c9062e47ca025c03f06120d8c90680391fbe45ac90a804b00be3df40fa92e123f9017e0008097038e481c60f816b091647f2025c03f06120d8c906921522d600e47ef800112a6012c0b58c2b23fa137c0fa9207012e3df2025c47f007e0d8c90680391fbe45ac90a82310002017c0e2817f1efa472c6c8804b067e0d14a87829480972784340833d149100fe000803f21ea012c35d920d009600fc87a866b22d600e47ef80010222025c1ef80ef240e00b4b3382670e5e01148f98055883a0152088c04b007e43d496b80391fbe449c032916b044610e47be801f037e044413391f301da1074094806f1096211c433888d052a1cb490c8045166607148e580f1028104468b5804b000200fc87a92d7224e3df401c809d023210e47ef8703050a049c8fe8111056e01143f791f301da05ea093c00122d6012c01f90f525ae449c7be8039013a04643818285037e3f7c00f80650446005c24880471076211c0378169025207148f984290fde112c6624119837e00e47ef801f00ca088c26d852100e24b8442491fd107e005c22d404b807e43d496b8aa4807f012c8b5803f034a066c7be80759dfa428201fc04b22d600e47ef8001007e3df477e8aa50532080c493809728060984903802d23e6011420e8129172e) (q (ReplayFast.packedGroup 6 0x3c06180b1018203244c88139164902c606080d30161029e06c80bd014e030205ec0c3017a389c07082511741038606080b101b3030406980c3017a389c0098b2509d20e1a069ce9b0199030e06180d31749030e06682511b5e003c1ba80d901a6033406180c101ca038471080130bb62a4c5b2836d0ee20e7c19b40e58182039405c80cd030a0dd406080d519a90396066818506ea03040708e210026035455d40e18e1203042f7832d0742026a06cc0c31af9035617e84350659034e060813d01820334710801301a6203c09c8afc81a7033471080130182049409c8130819b02f471640c3817a030c71640c981620302061c0c11c5226fc9fd8ba4817b003c3eb80c3017a207c28e80bd0bde030c0608e291c4a2e945098e0e817b02f406040c3818205dc05e40c1801e374a05ece21027a02f45d28c6301a64dcc70a8cd5048e383a05bc13f15fd029e05380b707f24f7c05ecaff017304fc71040b7974a02c609e8e20814f003c21680a7016e036405840b79c42029c384842d1c2a02dc716933d2806383c2c68247061632944f7892101ea244421f8907199902de216800f016301345d240a79c42029c09e8ba2815b149c49784fb08f616ec77c8122814f38ac710813f267a2bf46bd8c63134a1e747068cd311b2385204dc00f104e0072049c74f0ea201c2048c02d21aa06cc824407591aa3224249824106a501c69018f83091a482a037c12110a901a605f80ac80c7003c9948351137619640354011801e01d41b4800f00d2004403a806316ea01bc6b74069802201d404180691b222dec4df807080d3003c74d938b02ee1ffc0348b7c8107003c6ba4063802201d4571813916f5004600686a300c62fec03b85ed02420cb4095801105b214ec03e95db01164b442418293144a13940d4824080c7003c03a8bfb07820cb4351845f05b201f4aed808b09d64b4c1499411144a018c2128ad680eb01d4a348083001a035404481048107003c1b54075801e26446c68b7b001e04f46ba407182722b82037c13b15ad01a60268d9680cb3d6c8b480010ece45b4296808d25c23f1c8b2801f002e124425a806480cf3d6c8b48ee11dc6000421c8aa520de13d400a81ab0a4e14b404687491f8e45b400f80612d4a1244032d45702c9018600784612582118c08085dd0c16043c10189d1022e1644219827500820e4c08588fa80a7137419d84df078d012e2cc80b08033014c26c80950132022c08f806105b200640a98155009624f408d871500d2273a030c00f00a6048426c809500c21c541a18f17021e0a6c1258249003a02441de84150791018626c809f0061014e04a8105013e012e025800f01161364018871502aa3c5c1a18095003a0b64090856f021e47a48648f9f05361094aff404b801e13642e2871502aa025400e808b05b215bc2d291e9084a1e045484045801e3802018c00f0b8900aeb02800f80ce0a949688067053e0a94037803100561964022804b00a6003c19680710442596c03083db0dfe1be404a80650d7e03e41c5834d0ade4242038c067054a0114018804b001e01c4994836e80e301bc01881710055019e03780310056019c030817080df0114018804b00a60cb415595791d1601bc55285871d5614dca369289071a0c94141406f808a00c40258e8b28464e9c155805325c60b244a4402b80560aac037802b8062014c022832d0056019c1ae895480df0114018804b00a6003c19682a5053e4b443af87150ade025404c8201249e3b143c5821e80cf01142234055807e00ae015805500de429a02ac0551fdd00ae01580552325019611f811b06fe57840e0823880c305b41f0804b865a0184032865900ce012c02290a7147600ac96f806f842a0002025c06700964b42033c0cd00c20cb400e80659a9e0e8c6df406180ca01840078aec80cb0184022832d001e114456a40618276018402292d1054a125a030c053065a019c030806516dd0186b22805300ce0b2c0229381065a01dc15582a5031e01841d180bd1a1e327c5f9954b03e605cc86891010e3e4f12033c32d1a3e2e249c08d672c8a01dc1658cb705560a941678c05031e056c0b9904e80cb0e8c030c0450039017e02f84871ec1017e10882171e9d015610b897c8097011424b404983a2104a01fca3b0d5a00fa021d321147500fe01e86c88073140c261846b0a66175c22c82e6805b55dc8b4819b213d009611584170091008e0909274803704b41c781fe8003008c01c8fdf012a02647be9207003e0004b09920d09264b9494c92e325a2485c17891fd05da06640e183b9002e472cadd90f5108a195c5a2400180723f7c01180951efa007c85080150036472c0da95bb107a21b43ca9217004a00b45f082e5001a00043bb902f021a499c05480e1002100b601280230036472c04a8f7d2142005401c8fdf003e06d4add883d10da20ec966958702c6483430081cf21ea56f495e9215049a449a000c001004602547be801b239603c459290a1002a026490380391fbe007c0da95bb107a21b4006802d2b0e483416c840101e62b1ca0e8ace805b00340008023012a3df400d91cb01e22c9401290a1002a026490380391fbe007c0da95bb107a21b43ca921717c20b943bb902f24ce048405480110a8a09cc0a786cb0dc1009601680230036472c04a8f7d2142005404c92070072) (ReplayFast.packedGroup 6 0x854246909a8083002c0154037801600b4297802b806e00aa016c00300020cb4005802d005d00fe59286b901f500be5f2818d02720502016c1650bb2063409e8140801f12448b240038d8e1ffc3a787550006022400794a1001a02ba007c05f0179000e3ff874f0eaa1d5c0078003013a002c016816500ba004ca50936f029e20c409e8b371676143c05b402d80160cb47c6803f029d003e0078f8d005a41ba007c09d0016053c1968f8d007e003c52080690025000e001802d865a056c020400384f21d3c7c684f5005a1cf4851909f209206f4017908d01123ea411880c50e7a3e348518755213a3ea426f874f213e000c035905880073ea438487ff250a251c4268003009a04a484c8317032a11e4092406b9f1a3ea40a9930b25be0964a018107213204a408880ad06f9003ea0e800b00ba003a034c54922cd00fe04b8095007e002c034940b006d00fe691842d007d01a621386c7012a022404b873d00d21ab498592df0d9209d4321838d07de039c0ce406984e21734644809102c5017e04980b0806f00dc09c84a8806f01d458f40359efe47fc248920e80673d14877849121e5008e8b78fe32402484490d81f51f0100260a8832d011a02240048079020251ac019826b25f6095425c84810046004a019c151001201e4080946b114e0454044808d00160cb4019856b0af615f406d80a501564aa425b8123276616f401a8037045e26e40a6815900621aa407a9226806f09bc1da80b90de61aa41199640806b09a412d87fd017100ce0a8800900f20404a3588a7022a0224046803302464b8c97d80350c1211f201ac5db0b7a16dc0a8800900f20404a358089011a0cb497d84b900d6004c00d80a311d6105413181ab0902055c06c812b023e03d4060403382a2002403c810128d6229c08a8089011a002c19681210152034497d84b900260d4c01980690f9e0e5413181ab090204fc0b340338732006a004c089011a002c1968087006e00cc00480350b824a2494c92fb097201ac009805f06f6124cb208211058101ae074804389720d4c0094035a5324b8c97d860b0972080400988eb008500260058087006a022403580f301ca045c00481230b7a4b4497192fb0c1607bc100830f07390026005806b01e6045c0728087006a00dc0048089011a048403780f30fa6048408b80e525a24b8c97d828d0c120c641b287072d821544240859702cd01be0379269099501be3e292d10a9a5a0c063406b8016021c004806b0f9e045c1f9806e80eb04f4254406fa5c6182c3068201058a0e72035c32d0112023494c92fb00d312e4009804386a6006e07e816908dd002e03b8069001a0f0416c807d0016022c03f86a301ae0404196801b26064c2c778807511aa0324021851d085a17cc084401b803651ac97192fb0c12182c25c870700261544240802386a604cc21f401b8a7617b41028aa5003607f41c6802280d3003419680690ffe147432c825102da00c2034c00b0a760b64045807f0d46035c11283c100ee04040c2825103fa044ca2885ed00d61fa406492e3257e182c037806881930cb455286c70e9e3bc403a406b85b2022c196818504a207f403540a18b3a004a040d121224612342458f51224a3bf43a780cc80a3148c06480510142033404092a9124e159ca3684f6819b025455240a18ada148c365852301421184239887281430cb48cf801300a203241c1805101922a94291833b0116124c246815d0e8e038a028c5db065a014497d85230192022c04486cb281611840d5801325ca0d4c1898041074a0282028d2d125f6032429180d50ece1bd406987e702a2249c04e85bf00b6014408385f90ace13e42e4853f019a05ba007c00f087905b600783508267003c09940fd801e03f20b4c00f069d02ee00780ba82cf003c1d34165801e26420b1c00f0a8d05860078ac482bf003c2064159801e11c20abc00f0dad053e00783c8829b003c11b4145801e17a20a0c00f17bd04fe007877e826f003c09b413b801e4222050c00f01410136007804c826b003c1564131801e377a097c00f1ba904b60078b8e8257003c6ec4127801e375a092c00f1bc9047e0078de28237003c6f44119801e32f2088c00f172104360078de68217003c6fe4109801e37da082c00f1be1040e0078ddc81f7003c57740f9801e2bca07ac00f104903ce007840881df003c65d40ed801e2d4a075c00f1735039e007837081cb003c20540e1801e100a06cc00f1bd90356291938b0e960572069c0d30a4615fc3a585fc81a74bec06485230ece1bd43b687ff0fce07f4196800f0bde05841998409076903262ad80c8819b003c1ce839b057a102a064c5231a461cf43ab80c928ba148ca50832d019a01d414086ab0aa50336040930a8193148c064873d01120572064c523011217fc2c185fc8187003c1ab8a42818300c4009853108c20a5a03ac075017b12e400940b9801e08dc20383b4816f11648fc40b194721d541a940a78cb2480a009c0c1019a02e474d8e21016e02c45d280a71b5e4f7c1d580cd0b9619a450480c1002610b471080c30a7238a470d8cd51afa0c1c21f40b98162033405380c3018236ac5d08e23017a36441d680b9164a004c5048669085a38642718cd1060e042205cc0c10186029c6d580b1174203340c28cd101aa02e205ec0cd0162030c9fd8ba08163))) (q (ReplayFast.packedGroup 6 0xcb4154808b0006005400c800502aa005c96a40058116003c3a5832d05461d5c3ae876105520254001801902d600740098953028e014c002801108ce166425e857b0ae611dc458804913960402008c00f0eae0cb415482a30e961d743b0808b000600640b58053012a00740098953002a1ffc00586090c22192400f8049029e2ce4a0e80b50021007e0c883170642067200ec47f08c6182c10083830676124c11c4019812a12e4009801d25a2006200ec09525a212e40098557003a086407f401d88ba48da00cc0190926122c79a82191f1d006600c8219216242fc79c85171f5900667cd848d2479005600782a90006022c196874b0eae002c151801500324b4400e4019802a003c1548003065a1d5c3a5875d0ec20254045801905460a7420a946d09f612e4009800b003e00840948245025a0444281814324990086151800b001e1d743b082a9012a022c00180190e9651b427d801f082a12e400983b109560084088812f07a6051474d811a80431b6c281850902623a6c093401f882a12e4009801f01de046428183b0803f105409480ec8033003c154800301161d843ae874b0eae002c151832d02d6006400ec4dd078e04a4122841501d90056154832d012a003c3b0875d0eae0a8c00a816b02fa00660aa81fd002f0804305811708c6119c3ed804b0245005605180bc801f027c01e804e801b520407087fa80130024006800f2c260092006c00f0012003400a802504a61d1c0e78134802b0024006824d005e1d1c3fb803500120034126802f0e8e1fdc1c1800f00020d2400b824f0042123447b88d3108a011c0cc801c801b003c014800d001e002404c808b00320a8c00a875d05520804000860b0c261a642948659014e3e0c9058fe50a2e487200cc00901160264006801d03320a6c0e7930b000200640138f7f0e1e3de200cc00d0012026400e829b04021a7c9858001039e06640458155001e007c00c91f91fb243bc3878a0a8033005c000808b013207940e78019004643c47ed8021048600b2011c633091a133c387851700260e5c07b803b016a00fa00fc0090116026400791ff24123f8400f801d03320a6c0f2930b239a052c000400d80460032016d0f1238e56e40788a02803b00b4382801c801b00cc004831f013200041078009001e0e0c891808b001900de0b28b248067003c0048f332136428c0118033006b026419d40338002145c0458fa8805f003c014c009004b026402140238d8e005600780090eb21d4c021400f801e002400a82a3055205ac01186590132000c2348f11010a1c543b1863f0fb6043a011c009002a14bc15480030a52023a00ac0150052118200ac00901321b2c04d400f8012003c36387590ea61c02007d4a1001211dc23a84a1093e1b1c1518757002a0aa40c940098012008c778853529421b1c1668025005e1c043a78691283a4b4c007402f8012008c29694a0804b19143ed857308ee02fc253402380121b1c00480230a5e4e2c3a780428047002432c805f002614b496180250166010caf38054801f196402a40098012008c00792e125f6010a004c009005300a4a0e822c8053507400e40098046002401487690ece1a44001402980522a94011811c805300240119299004b010c05992d28013008c009800f25c20024038938b0cb1003e00985650522003c249897308d9008e21c808d004614b429785270cb200942c38eab154a01543ad874900c20022012c0230a5a4b8497d80230a5e19642968013001228e2011c43901ae008c01780008047057c0b2801c801f1594000804d17890026009800300021c24007852f00a2010c5e28743042a008c014909b00120272011c19900023ccc0e48009004d003e384801300060664000800f0eb61d0c5e2821504160204011802923f247fc84d86a1059207248e290ef04560f3c0128a0b0a0614248f78fd904be3362014c199091a005c9048291059207248e390f1004208ac03d4023842a4bec799400f8e12004c00181990002010c0078033011a1d2410a8035008207140148f7b1e423dac118842f052a224415981db25ca008a014c013033200a42488fd9238a08c4217829511220acc97281db240100ce38480370ec21d24046852d0006004c0f692e1006600d4157805900ae3d6c7418f2080b31d8404687490a5a000c0f692e1002614bc3aa805d0002019410580591ea101760f696b925c601cc305896b0401003e7ad800f22d1016689284912241015e010805722d20d1c8b240578456037420d4037806e000c0f6804325c251ac2cc80592aaa040200ac01500264e2c32c886b1f06124c905401588fe010c38482a9271605ac32c886b214e3e0c87d8631002a19fa01bc2a90005009e7a28f7f1ef219447904011827a57d2006d1210a2e3efa001c02d0022000c04a87610eba010c520800d0169000e0018439002200b40008455065a0594013801308c200dc02b80970ece01a41058081124e1bcc03940378022000c21c8027005a11542308013006e1d6c968832d0002019c10a80418aca11b4248909a806f01740214011805a000c000832d006e01042f38e9b2816176c02892a90d96004c23085630ad201740218095084e10e43b3806904160204493931704c2045c219832b065e00440b080e707090176196802d000600043ae805725a62f142b2804d8522) (q (ReplayFast.packedGroup 4 0x26002813d065a00440028003001200041d28d4e800f04e45934005802201140098005003217bc00387ff2cb1001600b8045001603ac00880190bde0434050859702ca001c07c81050196139c0028014802f00642ed82a10022002c00c85ef00460112009c00b01d50046081800b175a004409c8e3b02ca2c2a008c13d1759000e9878002801f037c001400d9426000a004c6b900050016386800380061ffc010800c8007002c00980030bde007c691801d003607ea001c013065a000c002800880070cb400580130056000c002c3a5087d000e02d8003000a003c04b80108027002c009800b0bde007c69187ff002e0112011c00701d500660058012802300640084021a716004200fc52f0021003e0078010803b05dc008401b902a004200cc05b1dfa1db47c6800e800b0014008401781d6001c08140118016004408540158b0a00e2009c00d017500465e1801107e22f0a008c139006d003e02a800d826e00c43ff8005001a477c031832c801b0cb432c801b085a042402287ff026e268c0188659001e003408691e50276163404180eb0f36033c1e6806d0022005400984550055005623585ae801b479400286f12866149c0a4800d0ed234c42bc942f05f100460818e3b1022390a007c2b501860cb2002c00f0ec21d743a587570546) (ReplayFast.packedGroup 1 0xa002c003832d0006003c00083a516dd001e0088005001217bc0b2800d000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37770 : (runProg 6 (evenMask 217) (s37770,get4 s37770 0) p37770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6335 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h70 h72 h78 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3269,Z7198,(R u1 Z3 1)⟩,⟨(R (R Z1091 u69 69) u86 86),Z4420,(R Z7780 u94 94),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1618,Z5364,Z1618,Z1618⟩,⟨(R u49 Z2490 49),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z336 72),Z3506,Z7434,(R u72 Z336 72)⟩,⟨Z1206,(R (R Z4716 u62 62) u126 126),Z1206,Z1206⟩,⟨Z1838,(R (R (R Z5497 u62 62) u86 86) u126 126),Z1838,Z1838⟩,⟨Z2653,Z5982,Z2653,Z2653⟩⟩,⟨⟨Z607,Z3707,Z7563,Z607⟩,⟨Z1365,Z5028,Z1365,Z1365⟩,⟨Z2049,(R Z5587 u90 90),Z2049,Z2049⟩,⟨Z2836,(R Z6583 u94 94),Z2836,Z2836⟩⟩,⟨⟨Z968,Z4060,Z7673,Z968⟩,⟨Z1475,(R Z5260 u102 102),Z1475,Z1475⟩,⟨Z2242,(R (R (R Z5685 u62 62) u102 102) u126 126),Z2242,Z2242⟩,⟨Z2950,(R Z6854 u94 94),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3313 u124 124) u126 126),Z7247,(R u1 Z91 1)⟩,⟨Z1150,Z4512,Z7797,Z1150⟩,⟨(R u16 Z1635 16),(R (R Z5388 u62 62) u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2518 113),(R (R Z5809 u62 62) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3570,(R Z7457 u94 94),(R u1 Z414 1)⟩,⟨Z1236,(R Z4939 u90 90),Z1236,Z1236⟩,⟨Z1866,Z5521,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z6316 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3760,(R Z7598 u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1397,Z5050,Z1397,Z1397⟩,⟨(R u72 Z2082 72),(R Z5608 u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,(R Z6739 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z993,Z4214,Z7695,Z993⟩,⟨Z1521,Z5281,Z1521,Z1521⟩,⟨(R u107 Z2277 107),Z5713,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),Z7041,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z161,Z3355,Z7292,Z161⟩,⟨Z1166,(R Z4580 u124 124),Z7826,Z1166⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5416 u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),(R (R (R Z5833 u62 62) u102 102) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,Z3613,Z7481,Z489⟩,⟨(R Z1301 u90 90),(R (R Z4977 u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1890,Z5547,Z1890,Z1890⟩,⟨(R (R Z2781 u102 102) u126 126),Z6410,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z3818,Z7627,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1421,(R Z5205 u124 124),Z1421,Z1421⟩,⟨Z2176,(R (R Z5635 u90 90) u124 124),Z2176,Z2176⟩,⟨Z2870,Z6794,Z2870,Z2870⟩⟩,⟨⟨Z1009,Z4268,Z7732,Z1009⟩,⟨Z1583,(R Z5307 u124 124),Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3078,Z7103,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z187,Z3465,Z7418,Z187⟩,⟨Z1189,(R (R Z4668 u62 62) u126 126),Z7851,Z1189⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5459 u86 86),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z5858 u62 62) u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3654,(R Z7513 u94 94),(R u107 Z558 107)⟩,⟨Z1319,(R Z4999 u124 124),Z1319,Z1319⟩,⟨Z2012,Z5567,Z2012,Z2012⟩,⟨Z2811,(R Z6458 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z906,Z3860,Z7651,Z906⟩,⟨Z1444,Z5234,Z1444,Z1444⟩,⟨(R u43 Z2225 43),Z5657,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2886,Z6825,Z2886,Z2886⟩⟩,⟨⟨Z1031,(R (R (R Z4364 u62 62) u86 86) u126 126),Z7761,Z1031⟩,⟨Z1602,(R Z5341 u90 90),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5769,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3236,(R Z7142 u94 94),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3273,Z7213,(R u65 Z25 65)⟩,⟨Z1097,(R Z4432 u90 90),(R Z7784 u94 94),Z1097⟩,⟨Z1622,Z5373,Z1622,Z1622⟩,⟨(R u113 Z2506 113),(R Z5791 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3531,Z7442,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1214,(R Z4728 u124 124),Z1214,Z1214⟩,⟨Z1847,(R (R Z5503 u86 86) u124 124),Z1847,Z1847⟩,⟨Z2664,Z6118,Z2664,Z2664⟩⟩,⟨⟨(R Z614 u80 80),Z3716,Z7571,(R Z614 u80 80)⟩,⟨Z1382,(R (R Z5033 u102 102) u124 124),Z1382,Z1382⟩,⟨Z2054,(R Z5593 u90 90),Z2054,Z2054⟩,⟨Z2840,(R Z6588 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z979,(R Z4092 u102 102),Z7679,Z979⟩,⟨Z1489,(R (R Z5266 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z5698,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2968 u62 62),Z6858,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,(R Z7257 u94 94),(R u1 Z104 1)⟩,⟨Z1154,Z4536,Z7808,Z1154⟩,⟨(R u16 Z1639 16),(R (R (R Z5395 u62 62) u102 102) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2522,(R (R (R Z5814 u62 62) u124 124) u126 126),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3577,Z7463,(R u65 Z440 65)⟩,⟨(R u72 Z1246 72),Z4945,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z1875,Z5525,Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z6335,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3764,(R Z7602 u94 94),(R u16 Z732 16)⟩,⟨Z1409,(R Z5055 u124 124),Z1409,Z1409⟩,⟨Z2092,(R (R Z5617 u90 90) u102 102),Z2092,Z2092⟩,⟨Z2856,Z6760,Z2856,Z2856⟩⟩,⟨⟨Z997,Z4232,(R Z7701 u94 94),Z997⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5288 u102 102),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2300 45),(R Z5717 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3047 u124 124),(R Z7073 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z165,Z3385,(R Z7402 u94 94),Z165⟩,⟨Z1175,(R Z4592 u102 102),Z7833,Z1175⟩,⟨(R Z1676 u80 80),(R (R (R Z5429 u62 62) u86 86) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z5841 u62 62) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3620,Z7485,Z512⟩,⟨Z1306,(R (R Z4983 u90 90) u102 102),Z1306,Z1306⟩,⟨(R u109 Z1930 109),(R Z5551 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z6422,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3825,Z7633,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1425,(R Z5213 u86 86),Z1425,Z1425⟩,⟨Z2197,(R Z5642 u90 90),Z2197,Z2197⟩,⟨Z2874,Z6801,Z2874,Z2874⟩⟩,⟨⟨Z1019,Z4280,(R Z7736 u94 94),Z1019⟩,⟨Z1587,(R (R Z5312 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R (R Z5752 u62 62) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),Z7110,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z314,Z3473,Z7422,Z314⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨Z1784,(R Z5474 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z5863 u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z3674,Z7527,Z573⟩,⟨Z1323,Z5005,Z1323,Z1323⟩,⟨Z2020,Z5571,Z2020,Z2020⟩,⟨Z2817,Z6477,Z2817,Z2817⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z3864,(R Z7655 u94 94),(R (R Z931 u86 86) u90 90)⟩,⟨(R Z1460 u90 90),(R Z5240 u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2229 107),Z5662,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,Z6833,Z2890,Z2890⟩⟩,⟨⟨Z1036,Z4378,Z7765,Z1036⟩,⟨Z1606,(R Z5345 u90 90),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5773,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3241,Z7155,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3283,Z7225,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1104,Z4470,(R Z7789 u94 94),Z1104⟩,⟨Z1626,(R Z5379 u124 124),Z1626,Z1626⟩,⟨(R u113 Z2510 113),Z5797,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3547,Z7449,(R u72 Z386 72)⟩,⟨Z1223,Z4927,Z1223,Z1223⟩,⟨Z1853,(R (R (R Z5508 u62 62) u86 86) u126 126),Z1853,Z1853⟩,⟨Z2673,Z6296,Z2673,Z2673⟩⟩,⟨⟨(R u45 Z634 45),Z3722,Z7576,(R u45 Z634 45)⟩,⟨Z1388,(R (R Z5040 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2061,(R Z5597 u90 90),Z2061,Z2061⟩,⟨Z2844,(R Z6600 u94 94),Z2844,Z2844⟩⟩,⟨⟨Z984,(R (R Z4113 u62 62) u126 126),Z7683,Z984⟩,⟨Z1507,Z5270,Z1507,Z1507⟩,⟨(R u43 Z2250 43),(R (R Z5703 u62 62) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6867,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,(R Z7263 u94 94),(R u65 Z118 65)⟩,⟨Z1158,(R Z4558 u102 102),Z7815,Z1158⟩,⟨Z1643,(R (R Z5406 u62 62) u126 126),Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R Z5819 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z463,Z3589,Z7469,Z463⟩,⟨Z1255,(R (R Z4950 u62 62) u126 126),Z1255,Z1255⟩,⟨Z1880,Z5531,Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z6348,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z773 u80 80),Z3774,Z7610,(R Z773 u80 80)⟩,⟨Z1413,Z5197,Z1413,Z1413⟩,⟨(R Z2096 u102 102),(R Z5621 u90 90),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2860,Z6783,Z2860,Z2860⟩⟩,⟨⟨Z1001,Z4240,Z7707,Z1001⟩,⟨Z1575,Z5294,Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R Z5728 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3065,Z7080,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3412,Z7409,(R u72 Z173 72)⟩,⟨Z1180,(R (R Z4616 u62 62) u126 126),Z7841,Z1180⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5434 u86 86) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z5847 u124 124),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z542 107),Z3639,Z7497,(R u107 Z542 107)⟩,⟨Z1311,(R Z4987 u90 90),Z1311,Z1311⟩,⟨Z1964,Z5555,Z1964,Z1964⟩,⟨Z2791,Z6434,Z2791,Z2791⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3829,Z7641,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1429,Z5224,Z1429,Z1429⟩,⟨Z2204,(R Z5646 u90 90),Z2204,Z2204⟩,⟨Z2878,(R Z6809 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z1023,Z4298,(R Z7740 u94 94),Z1023⟩,⟨Z1591,Z5329,Z1591,Z1591⟩,⟨Z2329,(R Z5758 u124 124),Z2329,Z2329⟩,⟨(R u109 Z3150 109),Z7116,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3493,Z7426,(R Z323 u8 8)⟩,⟨Z1197,(R (R Z4702 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1807,(R (R (R Z5479 u62 62) u86 86) u126 126),Z1807,Z1807⟩,⟨Z2628,(R Z5867 u124 124),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z582 16),Z3683,(R Z7533 u94 94),(R u16 Z582 16)⟩,⟨Z1327,(R Z5018 u124 124),Z1327,Z1327⟩,⟨Z2025,(R Z5578 u124 124),Z2025,Z2025⟩,⟨Z2821,Z6492,Z2821,Z2821⟩⟩,⟨⟨Z936,Z3880,(R Z7659 u94 94),Z936⟩,⟨(R Z1464 u124 124),(R Z5246 u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2234 107),Z5668,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2916,Z6844,Z2916,Z2916⟩⟩,⟨⟨Z1041,Z4388,(R Z7771 u94 94),Z1041⟩,⟨Z1610,(R (R Z5349 u90 90) u124 124),Z1610,Z1610⟩,⟨(R u16 Z2453 16),(R (R Z5777 u62 62) u126 126),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3252,Z7167,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3300,Z7237,(R u1 Z43 1)⟩,⟨Z1113,Z4498,(R Z7793 u94 94),Z1113⟩,⟨(R u16 Z1631 16),Z5383,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2514 113),Z5803,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3553,(R Z7453 u94 94),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1232,(R Z4934 u124 124),Z1232,Z1232⟩,⟨Z1859,(R Z5516 u90 90),Z1859,Z1859⟩,⟨(R Z2678 u124 124),Z6304,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 Z657 109),Z3737,(R Z7588 u94 94),(R u109 Z657 109)⟩,⟨Z1392,(R (R Z5045 u62 62) u126 126),Z1392,Z1392⟩,⟨(R Z2074 u8 8),(R Z5603 u90 90),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2848,Z6733,Z2848,Z2848⟩⟩,⟨⟨Z989,Z4120,Z7687,Z989⟩,⟨(R Z1515 u94 94),(R Z5274 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z5707 u62 62) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),Z6872,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,Z7276,(R u65 Z128 65)⟩,⟨Z1162,Z4572,Z7821,Z1162⟩,⟨Z1656,(R Z5412 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2532 49),(R (R Z5829 u102 102) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z479,Z3602,Z7475,Z479⟩,⟨Z1278,Z4969,Z1278,Z1278⟩,⟨Z1886,Z5541,Z1886,Z1886⟩,⟨Z2750,Z6384,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z783 16),Z3799,Z7614,(R u16 Z783 16)⟩,⟨Z1417,Z5201,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5627 u90 90) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2866,Z6788,Z2866,Z2866⟩⟩,⟨⟨Z1005,(R (R Z4248 u62 62) u126 126),Z7716,Z1005⟩,⟨Z1579,(R (R Z5301 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z5739,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3074,Z7091,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z177,Z3437,(R Z7414 u94 94),Z177⟩,⟨Z1185,(R Z4636 u102 102),Z7846,Z1185⟩,⟨Z1742,(R (R (R (R Z5441 u62 62) u86 86) u90 90) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2587 49),(R (R Z5852 u62 62) u126 126),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3649,Z7506,(R u107 Z551 107)⟩,⟨Z1315,Z4993,Z1315,Z1315⟩,⟨(R Z1969 u6 6),(R Z5561 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨Z883,Z3847,Z7645,Z883⟩,⟨Z1433,Z5230,Z1433,Z1433⟩,⟨(R u43 Z2213 43),(R (R (R (R Z5650 u62 62) u90 90) u124 124) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,Z6819,Z2882,Z2882⟩⟩,⟨⟨Z1027,(R Z4334 u86 86),Z7750,Z1027⟩,⟨Z1596,Z5335,Z1596,Z1596⟩,⟨(R u109 Z2356 109),(R Z5764 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3220,(R Z7138 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3500,Z7430,(R u72 Z332 72)⟩,⟨Z1201,(R Z4712 u124 124),Z1201,Z1201⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5486 u62 62) u86 86) u102 102) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R (R Z5871 u62 62) u126 126),Z2648,Z2648⟩⟩,⟨⟨Z594,Z3690,(R Z7537 u94 94),Z594⟩,⟨Z1333,Z5024,Z1333,Z1333⟩,⟨Z2044,(R (R Z5582 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2831,Z6529,Z2831,Z2831⟩⟩,⟨⟨Z959,Z3884,Z7665,Z959⟩,⟨Z1468,(R Z5255 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2238 107),Z5676,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R Z6850 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1068,Z4406,(R Z7776 u94 94),Z1068⟩,⟨Z1614,(R Z5360 u124 124),Z1614,Z1614⟩,⟨(R Z2483 u80 80),Z5782,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3261,Z7191,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3270,Z7200,(R u1 Z8 1)⟩,⟨(R (R Z1093 u69 69) u86 86),(R Z4424 u90 90),(R Z7781 u94 94),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1619,Z5368,Z1619,Z1619⟩,⟨(R u49 Z2495 49),(R Z5787 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z343,Z3517,(R Z7435 u94 94),Z343⟩,⟨Z1208,Z4720,Z1208,Z1208⟩,⟨Z1840,(R Z5499 u86 86),Z1840,Z1840⟩,⟨Z2654,Z5984,Z2654,Z2654⟩⟩,⟨⟨Z611,Z3708,Z7568,Z611⟩,⟨Z1369,(R Z5029 u102 102),Z1369,Z1369⟩,⟨Z2050,(R Z5588 u90 90),Z2050,Z2050⟩,⟨Z2837,(R Z6585 u94 94),Z2837,Z2837⟩⟩,⟨⟨Z970,Z4065,Z7674,Z970⟩,⟨Z1477,Z5261,Z1477,Z1477⟩,⟨(R u43 Z2243 43),(R (R Z5691 u62 62) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,(R Z6855 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3314 u126 126),(R Z7248 u94 94),(R u1 Z92 1)⟩,⟨Z1151,Z4516,Z7798,Z1151⟩,⟨Z1636,Z5389,Z1636,Z1636⟩,⟨(R u113 Z2519 113),(R Z5811 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3572,(R Z7458 u94 94),Z429⟩,⟨(R u72 Z1237 72),Z4940,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z1869,Z5522,Z1869,Z1869⟩,⟨(R u49 Z2688 49),Z6332,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3761,(R Z7599 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1401,(R Z5051 u124 124),Z1401,Z1401⟩,⟨Z2083,(R Z5613 u90 90),Z2083,Z2083⟩,⟨Z2853,Z6742,Z2853,Z2853⟩⟩,⟨⟨Z994,Z4216,(R Z7697 u94 94),Z994⟩,⟨Z1524,(R Z5282 u124 124),Z1524,Z1524⟩,⟨(R Z2294 u124 124),(R Z5714 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u107 Z3042 107),Z7069,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3357,Z7398,(R Z162 u8 8)⟩,⟨Z1167,(R (R Z4582 u62 62) u126 126),Z7828,Z1167⟩,⟨(R Z1673 u94 94),(R (R Z5417 u62 62) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2553 113),(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3616,Z7482,(R u78 Z492 78)⟩,⟨(R Z1302 u90 90),(R Z4979 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z1892 45),(R Z5548 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6414 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z3821,Z7628,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1422,(R (R Z5206 u62 62) u126 126),Z1422,Z1422⟩,⟨Z2177,(R (R (R Z5636 u62 62) u90 90) u126 126),Z2177,Z2177⟩,⟨Z2871,Z6796,Z2871,Z2871⟩⟩,⟨⟨Z1016,Z4270,(R Z7733 u94 94),Z1016⟩,⟨Z1584,(R (R Z5308 u62 62) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z5747 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z7107,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3467,Z7419,(R Z191 u66 66)⟩,⟨Z1190,Z4680,Z7852,Z1190⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R (R Z5462 u62 62) u86 86) u126 126),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2603 113),Z5859,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z559,Z3656,(R Z7522 u94 94),Z559⟩,⟨Z1320,(R (R Z5000 u62 62) u126 126),Z1320,Z1320⟩,⟨Z2015,Z5568,Z2015,Z2015⟩,⟨Z2812,(R Z6460 u94 94),Z2812,Z2812⟩⟩,⟨⟨Z907,Z3861,(R Z7652 u94 94),Z907⟩,⟨Z1445,(R Z5235 u90 90),Z1445,Z1445⟩,⟨(R u107 Z2226 107),Z5658,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2887,Z6827,Z2887,Z2887⟩⟩,⟨⟨Z1032,(R Z4370 u90 90),Z7762,Z1032⟩,⟨Z1603,(R Z5342 u90 90),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R Z7143 u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3274,Z7215,(R u65 Z27 65)⟩,⟨Z1099,(R Z4456 u90 90),(R Z7786 u94 94),Z1099⟩,⟨Z1623,Z5375,Z1623,Z1623⟩,⟨(R u113 Z2507 113),(R Z5792 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3540,Z7443,(R u72 (R u70 Z382 70) 72)⟩,⟨Z1216,(R (R Z4732 u62 62) u126 126),Z1216,Z1216⟩,⟨Z1849,(R (R (R Z5504 u62 62) u86 86) u126 126),Z1849,Z1849⟩,⟨Z2666,Z6122,Z2666,Z2666⟩⟩,⟨⟨Z615,Z3718,Z7572,Z615⟩,⟨Z1383,(R (R (R Z5034 u62 62) u102 102) u126 126),Z1383,Z1383⟩,⟨Z2055,(R Z5594 u90 90),Z2055,Z2055⟩,⟨Z2841,(R Z6594 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z980,Z4108,Z7680,Z980⟩,⟨Z1492,Z5267,Z1492,Z1492⟩,⟨(R u43 Z2247 43),(R Z5699 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6862,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R Z7259 u94 94),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z4546 u62 62) u126 126),Z7810,Z1155⟩,⟨Z1640,Z5399,Z1640,Z1640⟩,⟨(R u49 Z2523 49),(R Z5815 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3578,Z7464,(R u65 Z446 65)⟩,⟨(R u72 Z1247 72),Z4947,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1876,Z5527,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z6336,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z750,Z3765,(R Z7603 u94 94),Z750⟩,⟨Z1410,(R (R Z5056 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u72 Z2093 72),(R Z5618 u90 90),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2857,Z6779,Z2857,Z2857⟩⟩,⟨⟨Z998,Z4234,(R Z7702 u94 94),Z998⟩,⟨Z1572,(R (R Z5289 u102 102) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z5721,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3054,Z7076,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3386,Z7405,(R Z166 u8 8)⟩,⟨Z1176,Z4596,Z7834,Z1176⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z5431 u86 86) u90 90),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2557 113),Z5843,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3632,Z7488,(R u43 Z519 43)⟩,⟨Z1308,(R Z4984 u90 90),Z1308,Z1308⟩,⟨(R (R Z1939 u69 69) u102 102),Z5552,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z6426,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3826,(R Z7634 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1426,(R Z5217 u86 86),Z1426,Z1426⟩,⟨Z2201,(R Z5643 u90 90),Z2201,Z2201⟩,⟨Z2875,Z6802,Z2875,Z2875⟩⟩,⟨⟨Z1020,Z4286,(R Z7737 u94 94),Z1020⟩,⟨Z1588,(R (R Z5324 u86 86) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),Z7113,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z315,Z3488,Z7423,Z315⟩,⟨Z1194,(R Z4698 u124 124),Z1194,Z1194⟩,⟨(R u43 Z1789 43),(R Z5476 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R Z5864 u62 62) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3675,Z7530,(R u16 Z576 16)⟩,⟨Z1324,(R Z5009 u124 124),Z1324,Z1324⟩,⟨Z2021,Z5572,Z2021,Z2021⟩,⟨Z2818,Z6478,Z2818,Z2818⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z3866,(R Z7656 u94 94),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5242 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),Z5663,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R Z6839 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z1037,Z4380,Z7767,Z1037⟩,⟨Z1607,(R Z5346 u90 90),Z1607,Z1607⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5774,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3242,Z7158,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3284,(R Z7229 u94 94),(R u1 Z37 1)⟩,⟨Z1106,Z4476,(R Z7790 u94 94),Z1106⟩,⟨Z1627,(R (R Z5380 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z5798,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3548,Z7450,(R u72 Z389 72)⟩,⟨(R Z1224 u8 8),Z4928,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1856,(R Z5510 u90 90),Z1856,Z1856⟩,⟨(R Z2675 u124 124),Z6298,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3724,Z7577,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1389,Z5042,Z1389,Z1389⟩,⟨Z2063,(R Z5599 u90 90),Z2063,Z2063⟩,⟨Z2845,Z6694,Z2845,Z2845⟩⟩,⟨⟨Z985,(R (R Z4114 u62 62) u126 126),Z7684,Z985⟩,⟨Z1510,Z5271,Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z5704,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6869,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R Z7264 u94 94),(R u65 Z125 65)⟩,⟨Z1159,Z4563,Z7817,Z1159⟩,⟨(R u16 Z1644 16),Z5408,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2528 49),(R (R (R Z5821 u62 62) u102 102) u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z469,Z3591,Z7470,Z469⟩,⟨Z1261,(R (R Z4963 u86 86) u124 124),Z1261,Z1261⟩,⟨Z1883,Z5532,Z1883,Z1883⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z774 u80 80),Z3793,Z7611,(R Z774 u80 80)⟩,⟨Z1414,Z5198,Z1414,Z1414⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5622 u90 90) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2861,(R Z6784 u94 94),Z2861,Z2861⟩⟩,⟨⟨Z1002,(R Z4242 u124 124),Z7708,Z1002⟩,⟨Z1576,(R (R Z5296 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R (R Z5729 u102 102) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,Z7081,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3417,Z7410,(R u72 Z174 72)⟩,⟨Z1181,(R Z4624 u102 102),Z7843,Z1181⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5435 u86 86) u90 90) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z5848 u62 62) u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3641,Z7502,(R u107 Z545 107)⟩,⟨Z1312,(R (R Z4988 u90 90) u124 124),Z1312,Z1312⟩,⟨(R Z1965 u6 6),(R Z5556 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2795,Z6435,Z2795,Z2795⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3830,Z7642,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,Z5225,Z1430,Z1430⟩,⟨Z2206,(R (R Z5647 u90 90) u124 124),Z2206,Z2206⟩,⟨Z2879,Z6812,Z2879,Z2879⟩⟩,⟨⟨Z1024,Z4300,Z7744,Z1024⟩,⟨Z1592,Z5330,Z1592,Z1592⟩,⟨(R u45 Z2330 45),(R (R Z5759 u62 62) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3151 109),Z7117,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3495,Z7427,(R Z324 u8 8)⟩,⟨Z1198,(R (R Z4703 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u107 Z1815 107),(R (R Z5481 u86 86) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R (R Z5868 u62 62) u126 126),Z2645,Z2645⟩⟩,⟨⟨(R u16 Z583 16),Z3684,(R Z7534 u94 94),(R u16 Z583 16)⟩,⟨Z1328,(R (R Z5019 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2028,(R (R Z5579 u62 62) u126 126),Z2028,Z2028⟩,⟨Z2822,(R Z6500 u94 94),Z2822,Z2822⟩⟩,⟨⟨Z941,Z3881,Z7662,Z941⟩,⟨(R (R Z1465 u90 90) u124 124),Z5247,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2235 107),(R Z5669 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),Z6847,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1044,Z4394,(R Z7772 u94 94),Z1044⟩,⟨Z1611,(R (R (R Z5350 u62 62) u90 90) u126 126),Z1611,Z1611⟩,⟨(R u16 Z2455 16),Z5779,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3255,Z7169,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3310,Z7238,(R u1 Z45 1)⟩,⟨(R Z1121 u6 6),Z4500,(R Z7794 u94 94),(R Z1121 u6 6)⟩,⟨Z1632,Z5384,Z1632,Z1632⟩,⟨(R u113 Z2515 113),(R (R Z5805 u62 62) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3555,(R Z7454 u94 94),(R u72 Z398 72)⟩,⟨(R u72 Z1233 72),(R (R Z4935 u62 62) u126 126),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1862,(R Z5517 u90 90),Z1862,Z1862⟩,⟨(R Z2679 u124 124),Z6308,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u109 Z660 109),Z3756,Z7592,(R u109 Z660 109)⟩,⟨Z1393,Z5047,Z1393,Z1393⟩,⟨(R Z2075 u8 8),(R Z5604 u90 90),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2849,Z6735,Z2849,Z2849⟩⟩,⟨⟨Z990,(R Z4202 u90 90),(R Z7688 u94 94),Z990⟩,⟨(R Z1516 u94 94),(R (R Z5275 u62 62) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),Z5708,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3009 43),Z6874,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7277,(R u65 Z130 65)⟩,⟨Z1163,Z4574,Z7822,Z1163⟩,⟨Z1658,(R (R Z5413 u62 62) u126 126),Z1658,Z1658⟩,⟨(R u113 Z2549 113),(R (R (R Z5830 u62 62) u102 102) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3606,Z7476,(R Z480 u14 14)⟩,⟨Z1292,Z4970,Z1292,Z1292⟩,⟨Z1887,(R Z5543 u102 102),Z1887,Z1887⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z784 16),Z3800,Z7619,(R u16 Z784 16)⟩,⟨Z1418,Z5202,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5629 u90 90) u102 102) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,Z6789,Z2867,Z2867⟩⟩,⟨⟨Z1006,Z4252,Z7721,Z1006⟩,⟨Z1580,(R Z5304 u124 124),Z1580,Z1580⟩,⟨(R u109 Z2315 109),(R (R Z5741 u62 62) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3075,Z7095,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3439,Z7415,(R u72 Z184 72)⟩,⟨Z1186,(R (R Z4640 u102 102) u124 124),Z7848,Z1186⟩,⟨Z1754,(R Z5449 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z5853,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3651,Z7507,(R u107 Z554 107)⟩,⟨Z1316,(R Z4994 u102 102),Z1316,Z1316⟩,⟨Z1996,(R Z5562 u102 102),Z1996,Z1996⟩,⟨Z2807,Z6450,Z2807,Z2807⟩⟩,⟨⟨Z894,Z3854,Z7647,Z894⟩,⟨Z1434,Z5231,Z1434,Z1434⟩,⟨(R u43 Z2222 43),(R (R Z5651 u90 90) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z6820 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z1028,(R Z4336 u86 86),Z7752,Z1028⟩,⟨Z1599,Z5336,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5765 u102 102) u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3232,(R Z7139 u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3501,Z7431,(R u72 Z333 72)⟩,⟨Z1202,(R (R Z4713 u62 62) u126 126),Z1202,Z1202⟩,⟨(R u107 Z1828 107),(R Z5489 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,(R (R (R Z5872 u62 62) u124 124) u126 126),Z2650,Z2650⟩⟩,⟨⟨Z599,Z3691,(R Z7538 u94 94),Z599⟩,⟨Z1360,Z5025,Z1360,Z1360⟩,⟨Z2046,(R (R (R Z5584 u62 62) u124 124) u126 126),Z2046,Z2046⟩,⟨Z2833,Z6545,Z2833,Z2833⟩⟩,⟨⟨Z960,Z3885,Z7666,Z960⟩,⟨Z1471,(R (R Z5256 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R Z5677 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R Z6851 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1083,Z4408,(R Z7777 u94 94),Z1083⟩,⟨Z1615,(R (R Z5361 u62 62) u126 126),Z1615,Z1615⟩,⟨(R Z2484 u80 80),(R Z5783 u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3262,Z7192,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3271,Z7201,(R u1 Z9 1)⟩,⟨(R Z1094 u69 69),(R Z4426 u90 90),(R Z7782 u94 94),(R Z1094 u69 69)⟩,⟨Z1620,(R (R Z5371 u62 62) u126 126),Z1620,Z1620⟩,⟨(R u49 Z2496 49),(R (R Z5788 u62 62) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z346,Z3519,Z7440,Z346⟩,⟨Z1210,(R (R (R Z4722 u62 62) u124 124) u126 126),Z1210,Z1210⟩,⟨Z1841,(R (R Z5500 u86 86) u124 124),Z1841,Z1841⟩,⟨Z2660,Z5992,Z2660,Z2660⟩⟩,⟨⟨(R Z612 u80 80),Z3712,(R Z7569 u94 94),(R Z612 u80 80)⟩,⟨Z1371,(R Z5031 u102 102),Z1371,Z1371⟩,⟨Z2051,(R Z5589 u90 90),Z2051,Z2051⟩,⟨Z2838,(R Z6586 u94 94),Z2838,Z2838⟩⟩,⟨⟨Z971,(R Z4070 u90 90),Z7675,Z971⟩,⟨Z1487,Z5263,Z1487,Z1487⟩,⟨(R u43 Z2244 43),Z5694,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2961,Z6856,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3315 u124 124),Z7253,(R u1 Z100 1)⟩,⟨Z1152,Z4520,Z7803,Z1152⟩,⟨(R u16 Z1637 16),(R Z5392 u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2520 113),(R (R Z5812 u62 62) u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3574,(R Z7459 u94 94),(R u65 Z434 65)⟩,⟨(R u72 Z1244 72),Z4942,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1870,Z5523,Z1870,Z1870⟩,⟨(R u49 Z2694 49),Z6333,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z724,Z3762,(R Z7600 u94 94),Z724⟩,⟨Z1407,(R (R Z5052 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u72 Z2084 72),(R (R Z5614 u90 90) u124 124),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2854,Z6745,Z2854,Z2854⟩⟩,⟨⟨Z995,Z4220,(R Z7698 u94 94),Z995⟩,⟨Z1530,(R (R Z5283 u62 62) u126 126),Z1530,Z1530⟩,⟨(R u45 Z2297 45),(R (R Z5715 u62 62) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3044 107),Z7070,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3359,Z7399,(R Z163 u8 8)⟩,⟨Z1168,(R (R Z4584 u62 62) u126 126),Z7829,Z1168⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5418 u86 86) u90 90),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R (R (R Z5837 u62 62) u102 102) u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3617,Z7483,(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),(R Z4981 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z1898 45),(R (R Z5549 u62 62) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6416 u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3823,Z7629,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1423,Z5207,Z1423,Z1423⟩,⟨Z2178,(R Z5638 u90 90),Z2178,Z2178⟩,⟨Z2872,(R Z6797 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z1017,Z4276,(R Z7734 u94 94),Z1017⟩,⟨Z1585,Z5309,Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R (R Z5748 u62 62) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),Z7108,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3471,Z7420,(R u1 Z206 1)⟩,⟨Z1191,(R (R Z4686 u62 62) u126 126),Z1191,Z1191⟩,⟨(R Z1781 u66 66),(R (R (R Z5471 u62 62) u86 86) u126 126),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2605 113),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z565,Z3671,Z7525,Z565⟩,⟨Z1321,Z5001,Z1321,Z1321⟩,⟨Z2017,(R Z5569 u124 124),Z2017,Z2017⟩,⟨Z2815,Z6474,Z2815,Z2815⟩⟩,⟨⟨Z908,Z3862,(R Z7653 u94 94),Z908⟩,⟨Z1447,(R Z5238 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2227 107),Z5659,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,Z6828,Z2888,Z2888⟩⟩,⟨⟨Z1033,(R Z4372 u90 90),Z7763,Z1033⟩,⟨Z1604,(R Z5343 u90 90),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5771 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3238,(R Z7144 u94 94),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3281,(R Z7218 u94 94),(R u65 Z31 65)⟩,⟨Z1100,(R (R (R Z4462 u62 62) u90 90) u126 126),(R Z7787 u94 94),Z1100⟩,⟨Z1624,Z5377,Z1624,Z1624⟩,⟨(R u113 Z2508 113),(R (R Z5793 u102 102) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3545,(R Z7444 u94 94),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1219,Z4921,Z1219,Z1219⟩,⟨Z1850,(R (R (R (R Z5506 u62 62) u86 86) u124 124) u126 126),Z1850,Z1850⟩,⟨Z2667,(R Z6134 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z616 u80 80),Z3719,Z7573,(R Z616 u80 80)⟩,⟨Z1385,(R Z5035 u102 102),Z1385,Z1385⟩,⟨Z2057,(R (R Z5595 u90 90) u124 124),Z2057,Z2057⟩,⟨Z2842,(R Z6596 u94 94),Z2842,Z2842⟩⟩,⟨⟨Z982,(R Z4110 u124 124),Z7681,Z982⟩,⟨Z1503,Z5268,Z1503,Z1503⟩,⟨(R u43 Z2248 43),(R (R Z5700 u62 62) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6863,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,(R Z7260 u94 94),(R u65 Z116 65)⟩,⟨Z1156,(R (R Z4548 u62 62) u126 126),Z7811,Z1156⟩,⟨(R u16 Z1641 16),(R (R Z5401 u62 62) u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2524 49),(R (R Z5816 u62 62) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3579,Z7467,Z455⟩,⟨(R Z1249 u86 86),Z4948,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z1877,(R Z5529 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2714 113),Z6344,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z764,Z3767,(R Z7604 u94 94),Z764⟩,⟨Z1411,Z5194,Z1411,Z1411⟩,⟨(R u72 Z2094 72),(R Z5619 u90 90),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2858,Z6780,Z2858,Z2858⟩⟩,⟨⟨Z999,Z4236,(R Z7703 u94 94),Z999⟩,⟨Z1573,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1573,Z1573⟩,⟨(R u45 Z2307 45),(R Z5722 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3057,Z7077,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3388,Z7406,(R Z167 u8 8)⟩,⟨Z1178,Z4608,Z7837,Z1178⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5432 u86 86) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5844 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3633,Z7489,(R u43 Z522 43)⟩,⟨Z1309,(R Z4985 u90 90),Z1309,Z1309⟩,⟨Z1944,Z5553,Z1944,Z1944⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3827,Z7635,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1427,(R (R (R Z5220 u62 62) u86 86) u126 126),Z1427,Z1427⟩,⟨Z2202,(R (R Z5644 u90 90) u124 124),Z2202,Z2202⟩,⟨Z2876,Z6805,Z2876,Z2876⟩⟩,⟨⟨Z1021,Z4290,(R Z7738 u94 94),Z1021⟩,⟨Z1589,(R (R (R Z5325 u62 62) u86 86) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z5756,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),Z7114,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z320,Z3489,Z7424,Z320⟩,⟨Z1195,(R Z4700 u124 124),Z1195,Z1195⟩,⟨(R u43 Z1792 43),(R Z5477 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2616 113),Z5865,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3680,(R Z7531 u94 94),(R u16 Z577 16)⟩,⟨Z1325,(R (R Z5010 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2022,(R (R Z5575 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2819,Z6480,Z2819,Z2819⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z3868,(R Z7657 u94 94),(R (R Z933 u66 66) u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5244 u90 90) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),Z5665,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,Z6842,Z2892,Z2892⟩⟩,⟨⟨Z1038,Z4383,Z7768,Z1038⟩,⟨Z1608,(R Z5347 u90 90),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5775,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3244,Z7164,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3298,Z7234,(R u1 Z38 1)⟩,⟨Z1108,Z4480,(R Z7791 u94 94),Z1108⟩,⟨(R u16 Z1628 16),Z5381,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2512 113),(R (R Z5800 u62 62) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3550,Z7451,(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1226 u8 8),(R Z4929 u102 102),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1857,(R Z5512 u90 90),Z1857,Z1857⟩,⟨(R Z2676 u124 124),Z6300,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3733,(R Z7579 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1390,Z5043,Z1390,Z1390⟩,⟨Z2066,(R Z5601 u90 90),Z2066,Z2066⟩,⟨Z2846,Z6698,Z2846,Z2846⟩⟩,⟨⟨Z986,(R (R Z4115 u62 62) u126 126),Z7685,Z986⟩,⟨(R Z1513 u94 94),Z5272,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2252 43),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6870,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,Z7270,(R u65 Z126 65)⟩,⟨Z1160,Z4566,Z7818,Z1160⟩,⟨(R u16 Z1645 16),(R (R Z5410 u62 62) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2529 49),(R (R (R Z5826 u62 62) u102 102) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z474,Z3598,Z7473,Z474⟩,⟨Z1267,(R (R (R Z4964 u62 62) u86 86) u126 126),Z1267,Z1267⟩,⟨Z1884,Z5537,Z1884,Z1884⟩,⟨(R u113 Z2725 113),Z6356,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z775 u80 80),Z3794,Z7612,(R Z775 u80 80)⟩,⟨Z1415,Z5199,Z1415,Z1415⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5623 u62 62) u90 90) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2864,Z6786,Z2864,Z2864⟩⟩,⟨⟨Z1003,(R Z4244 u124 124),Z7710,Z1003⟩,⟨Z1577,Z5297,Z1577,Z1577⟩,⟨(R u45 Z2312 45),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3070,Z7083,Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z175,Z3432,Z7411,Z175⟩,⟨Z1182,(R Z4628 u102 102),Z7844,Z1182⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5439 u86 86) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2578 49),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3642,(R Z7503 u94 94),(R u107 Z547 107)⟩,⟨Z1313,(R (R (R Z4989 u62 62) u90 90) u126 126),Z1313,Z1313⟩,⟨(R Z1966 u6 6),(R (R Z5557 u62 62) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2796,Z6438,Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3831,(R Z7643 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1431,Z5226,Z1431,Z1431⟩,⟨(R u43 Z2211 43),(R (R (R Z5648 u62 62) u90 90) u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2880,Z6813,Z2880,Z2880⟩⟩,⟨⟨Z1025,(R (R Z4308 u62 62) u126 126),Z7748,Z1025⟩,⟨Z1593,Z5331,Z1593,Z1593⟩,⟨(R u45 Z2331 45),(R Z5761 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3153 u126 126),(R Z7128 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3496,Z7428,(R Z325 u8 8)⟩,⟨Z1199,(R (R Z4704 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u107 Z1818 107),(R (R Z5483 u86 86) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R (R (R Z5869 u62 62) u124 124) u126 126),Z2646,Z2646⟩⟩,⟨⟨Z589,Z3686,(R Z7535 u94 94),Z589⟩,⟨Z1330,(R Z5021 u102 102),Z1330,Z1330⟩,⟨Z2038,Z5580,Z2038,Z2038⟩,⟨Z2823,Z6527,Z2823,Z2823⟩⟩,⟨⟨Z957,Z3882,Z7663,Z957⟩,⟨Z1466,Z5248,Z1466,Z1466⟩,⟨(R u107 Z2236 107),(R (R Z5670 u62 62) u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),(R Z6848 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1064,Z4396,(R Z7774 u94 94),Z1064⟩,⟨Z1612,(R Z5351 u90 90),Z1612,Z1612⟩,⟨Z2456,(R Z5780 u124 124),Z2456,Z2456⟩,⟨Z3258,Z7189,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3311 u124 124) u126 126),(R Z7239 u94 94),Z88⟩,⟨Z1148,(R (R Z4506 u62 62) u126 126),(R Z7795 u94 94),Z1148⟩,⟨(R u16 Z1633 16),Z5385,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2516 113),Z5807,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3563,(R Z7455 u94 94),(R (R u72 Z404 72) u80 80)⟩,⟨Z1234,Z4936,Z1234,Z1234⟩,⟨Z1863,(R (R Z5518 u90 90) u124 124),Z1863,Z1863⟩,⟨(R Z2680 u124 124),Z6312,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),Z3758,Z7593,(R u109 Z663 109)⟩,⟨Z1394,(R Z5048 u124 124),Z1394,Z1394⟩,⟨Z2080,(R (R Z5605 u90 90) u124 124),Z2080,Z2080⟩,⟨Z2850,Z6736,Z2850,Z2850⟩⟩,⟨⟨Z991,(R Z4204 u90 90),Z7691,Z991⟩,⟨(R Z1517 u94 94),Z5276,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z5710,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),Z6877,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z139,Z3352,Z7281,Z139⟩,⟨Z1164,Z4576,Z7823,Z1164⟩,⟨Z1660,Z5414,Z1660,Z1660⟩,⟨(R u113 Z2550 113),(R Z5831 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3610,Z7479,(R Z481 u14 14)⟩,⟨Z1293,(R Z4971 u102 102),Z1293,Z1293⟩,⟨Z1888,Z5544,Z1888,Z1888⟩,⟨(R Z2756 u62 62),Z6404,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u16 Z787 16),Z3811,Z7623,(R u16 Z787 16)⟩,⟨Z1419,Z5203,Z1419,Z1419⟩,⟨Z2155,(R (R (R (R Z5630 u62 62) u90 90) u102 102) u126 126),Z2155,Z2155⟩,⟨Z2868,Z6791,Z2868,Z2868⟩⟩,⟨⟨Z1007,Z4258,Z7725,Z1007⟩,⟨Z1581,(R (R Z5305 u62 62) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2316 109),(R Z5744 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,Z7097,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3460,Z7416,(R u72 Z185 72)⟩,⟨Z1187,(R (R (R Z4644 u62 62) u102 102) u126 126),Z7849,Z1187⟩,⟨Z1755,(R (R Z5451 u86 86) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z5854 u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3652,Z7508,(R u107 Z556 107)⟩,⟨Z1317,Z4997,Z1317,Z1317⟩,⟨Z2003,(R (R (R Z5564 u62 62) u102 102) u126 126),Z2003,Z2003⟩,⟨Z2809,Z6454,Z2809,Z2809⟩⟩,⟨⟨Z904,Z3858,Z7648,Z904⟩,⟨Z1435,(R Z5232 u124 124),Z1435,Z1435⟩,⟨(R u43 Z2223 43),(R (R (R Z5652 u62 62) u90 90) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2884,Z6823,Z2884,Z2884⟩⟩,⟨⟨Z1029,(R Z4350 u86 86),Z7755,Z1029⟩,⟨Z1600,(R (R Z5338 u62 62) u126 126),Z1600,Z1600⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z5766 u62 62) u102 102) u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3234,(R Z7140 u94 94),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3503,Z7432,(R u72 Z334 72)⟩,⟨Z1203,(R (R Z4714 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1833,(R Z5490 u86 86),Z1833,Z1833⟩,⟨Z2651,Z5972,Z2651,Z2651⟩⟩,⟨⟨Z605,Z3694,Z7552,Z605⟩,⟨Z1361,(R Z5026 u124 124),Z1361,Z1361⟩,⟨Z2047,(R Z5585 u124 124),Z2047,Z2047⟩,⟨Z2834,Z6552,Z2834,Z2834⟩⟩,⟨⟨Z962,Z3886,Z7669,Z962⟩,⟨Z1472,Z5257,Z1472,Z1472⟩,⟨(R u107 Z2240 107),(R (R Z5678 u62 62) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z6852 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (R Z4414 u62 62) u126 126),(R Z7778 u94 94),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1616,Z5362,Z1616,Z1616⟩,⟨(R Z2485 u80 80),(R (R Z5784 u62 62) u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3263,(R Z7193 u94 94),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3272,(R Z7206 u94 94),(R u1 Z18 1)⟩,⟨Z1096,(R Z4430 u90 90),(R Z7783 u94 94),Z1096⟩,⟨Z1621,Z5372,Z1621,Z1621⟩,⟨(R u49 Z2505 49),(R Z5789 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z352 u69 69),Z3524,Z7441,(R Z352 u69 69)⟩,⟨Z1212,(R (R (R Z4724 u62 62) u124 124) u126 126),Z1212,Z1212⟩,⟨Z1843,(R (R (R Z5501 u62 62) u86 86) u126 126),Z1843,Z1843⟩,⟨Z2661,Z6012,Z2661,Z2661⟩⟩,⟨⟨(R Z613 u80 80),Z3715,Z7570,(R Z613 u80 80)⟩,⟨Z1381,(R Z5032 u102 102),Z1381,Z1381⟩,⟨Z2052,(R Z5592 u90 90),Z2052,Z2052⟩,⟨Z2839,(R Z6587 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z972,Z4076,Z7678,Z972⟩,⟨Z1488,Z5264,Z1488,Z1488⟩,⟨(R u43 Z2245 43),(R (R Z5696 u62 62) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,Z6857,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3316 u124 124) u126 126),Z7255,(R u1 Z101 1)⟩,⟨Z1153,Z4532,Z7807,Z1153⟩,⟨Z1638,(R Z5393 u102 102),Z1638,Z1638⟩,⟨(R u113 Z2521 113),Z5813,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3575,(R Z7460 u94 94),(R u65 Z437 65)⟩,⟨Z1245,(R Z4944 u102 102),Z1245,Z1245⟩,⟨Z1873,(R Z5524 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2708 113),Z6334,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z729 16),Z3763,(R Z7601 u94 94),(R u16 Z729 16)⟩,⟨Z1408,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1408,Z1408⟩,⟨(R u72 Z2085 72),(R (R (R Z5615 u62 62) u90 90) u126 126),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2855,Z6758,Z2855,Z2855⟩⟩,⟨⟨Z996,(R Z4224 u102 102),(R Z7700 u94 94),Z996⟩,⟨(R Z1541 u62 62),(R Z5287 u102 102),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2299 45),Z5716,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3045 107),Z7072,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3382,Z7401,(R Z164 u8 8)⟩,⟨Z1170,Z4588,Z7832,Z1170⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5426 u86 86),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),Z5839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3619,Z7484,(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1305 u90 90),(R Z4982 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z1899 45),Z5550,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z6418,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3824,Z7630,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1424,(R Z5208 u86 86),Z1424,Z1424⟩,⟨Z2179,(R (R (R Z5641 u62 62) u90 90) u126 126),Z2179,Z2179⟩,⟨Z2873,Z6800,Z2873,Z2873⟩⟩,⟨⟨Z1018,Z4278,(R Z7735 u94 94),Z1018⟩,⟨Z1586,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R Z7109 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z300,Z3472,Z7421,Z300⟩,⟨Z1192,(R (R Z4688 u62 62) u126 126),Z1192,Z1192⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5473 u86 86) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z5862 u62 62) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3672,Z7526,(R u16 Z570 16)⟩,⟨Z1322,Z5003,Z1322,Z1322⟩,⟨Z2018,(R (R Z5570 u62 62) u126 126),Z2018,Z2018⟩,⟨Z2816,Z6476,Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z3863,(R Z7654 u94 94),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1456,(R (R Z5239 u90 90) u102 102),Z1456,Z1456⟩,⟨(R u107 Z2228 107),(R (R Z5661 u62 62) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R Z6830 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z1035,Z4376,Z7764,Z1035⟩,⟨Z1605,(R (R Z5344 u90 90) u102 102),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5772 u62 62) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3239,Z7152,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3282,Z7219,(R u65 Z32 65)⟩,⟨Z1102,(R (R (R Z4464 u62 62) u90 90) u126 126),(R Z7788 u94 94),Z1102⟩,⟨Z1625,Z5378,Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R (R (R Z5794 u62 62) u102 102) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3546,Z7448,(R u72 Z385 72)⟩,⟨(R Z1222 u8 8),(R Z4924 u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1852,(R (R Z5507 u86 86) u124 124),Z1852,Z1852⟩,⟨Z2670,Z6182,Z2670,Z2670⟩⟩,⟨⟨(R Z617 u80 80),Z3721,Z7574,(R Z617 u80 80)⟩,⟨Z1387,Z5038,Z1387,Z1387⟩,⟨Z2060,(R (R (R Z5596 u62 62) u90 90) u126 126),Z2060,Z2060⟩,⟨Z2843,(R Z6598 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z983,(R Z4112 u124 124),Z7682,Z983⟩,⟨Z1506,(R Z5269 u102 102),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z5701,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6865,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,(R Z7261 u94 94),(R u65 Z117 65)⟩,⟨Z1157,Z4554,Z7814,Z1157⟩,⟨(R u16 Z1642 16),Z5402,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2525 49),(R Z5818 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3585,Z7468,Z459⟩,⟨Z1254,(R Z4949 u124 124),Z1254,Z1254⟩,⟨Z1879,(R (R Z5530 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2718 113),Z6346,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3773,Z7608,(R Z772 u80 80)⟩,⟨Z1412,(R Z5195 u90 90),Z1412,Z1412⟩,⟨(R u72 Z2095 72),(R Z5620 u90 90),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2859,Z6781,Z2859,Z2859⟩⟩,⟨⟨Z1000,Z4238,(R Z7704 u94 94),Z1000⟩,⟨Z1574,Z5293,Z1574,Z1574⟩,⟨(R u45 Z2308 45),(R (R Z5723 u62 62) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3063,Z7078,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3403,Z7407,(R u72 Z172 72)⟩,⟨Z1179,(R Z4612 u124 124),Z7839,Z1179⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5433 u86 86) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2574,(R (R Z5845 u62 62) u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u43 Z531 43),Z3635,(R Z7492 u94 94),(R u43 Z531 43)⟩,⟨Z1310,(R Z4986 u90 90),Z1310,Z1310⟩,⟨Z1955,Z5554,Z1955,Z1955⟩,⟨Z2790,Z6433,Z2790,Z2790⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3828,Z7639,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1428,Z5223,Z1428,Z1428⟩,⟨Z2203,(R (R (R Z5645 u62 62) u90 90) u126 126),Z2203,Z2203⟩,⟨Z2877,Z6806,Z2877,Z2877⟩⟩,⟨⟨Z1022,Z4294,(R Z7739 u94 94),Z1022⟩,⟨Z1590,(R Z5327 u90 90),Z1590,Z1590⟩,⟨(R u109 Z2328 109),Z5757,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3147 109),Z7115,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3491,(R Z7425 u94 94),(R Z321 u8 8)⟩,⟨Z1196,(R (R Z4701 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u43 Z1793 43),(R (R Z5478 u86 86) u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2617 113),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z579,Z3682,(R Z7532 u94 94),Z579⟩,⟨Z1326,(R Z5013 u102 102),Z1326,Z1326⟩,⟨Z2023,Z5577,Z2023,Z2023⟩,⟨Z2820,Z6486,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),Z3875,(R Z7658 u94 94),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5245 u62 62) u90 90) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),Z5667,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),Z6843,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1040,Z4386,(R Z7769 u94 94),Z1040⟩,⟨Z1609,(R Z5348 u90 90),Z1609,Z1609⟩,⟨Z2435,(R Z5776 u124 124),Z2435,Z2435⟩,⟨Z3246,Z7165,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3299,Z7236,(R u1 Z39 1)⟩,⟨Z1110,Z4492,(R Z7792 u94 94),Z1110⟩,⟨Z1630,(R Z5382 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2513 113),Z5802,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3551,Z7452,(R u72 (R u70 Z392 70) 72)⟩,⟨(R Z1227 u8 8),Z4932,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z1858,(R Z5514 u90 90),Z1858,Z1858⟩,⟨Z2677,Z6302,Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3735,Z7584,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1391,(R Z5044 u124 124),Z1391,Z1391⟩,⟨(R Z2072 u8 8),(R Z5602 u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2847,Z6700,Z2847,Z2847⟩⟩,⟨⟨Z988,(R (R Z4116 u62 62) u126 126),Z7686,Z988⟩,⟨(R Z1514 u94 94),Z5273,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),(R Z5706 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,Z6871,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,Z7271,(R u65 Z127 65)⟩,⟨Z1161,Z4570,Z7819,Z1161⟩,⟨Z1647,Z5411,Z1647,Z1647⟩,⟨(R u49 Z2531 49),(R Z5828 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3599,Z7474,Z475⟩,⟨Z1275,(R Z4966 u90 90),Z1275,Z1275⟩,⟨Z1885,(R (R Z5540 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R Z6366 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z776,Z3795,Z7613,Z776⟩,⟨Z1416,(R Z5200 u102 102),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5625 u90 90) u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2865,Z6787,Z2865,Z2865⟩⟩,⟨⟨Z1004,(R (R Z4246 u62 62) u126 126),Z7711,Z1004⟩,⟨Z1578,Z5298,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R (R Z5736 u62 62) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3073,(R Z7086 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z176,Z3434,Z7413,Z176⟩,⟨Z1183,(R Z4632 u102 102),Z7845,Z1183⟩,⟨Z1731,(R (R (R Z5440 u86 86) u90 90) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z5851 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3645,Z7504,(R u107 Z548 107)⟩,⟨Z1314,Z4992,Z1314,Z1314⟩,⟨(R Z1967 u6 6),Z5558,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2797,Z6442,Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3835,Z7644,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1432,Z5228,Z1432,Z1432⟩,⟨(R u43 Z2212 43),(R Z5649 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,Z6814,Z2881,Z2881⟩⟩,⟨⟨Z1026,Z4312,Z7749,Z1026⟩,⟨Z1595,Z5333,Z1595,Z1595⟩,⟨(R u45 Z2334 45),(R Z5763 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7137 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3498,Z7429,(R u72 Z331 72)⟩,⟨Z1200,(R Z4710 u124 124),Z1200,Z1200⟩,⟨(R u107 Z1819 107),(R (R Z5484 u86 86) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z5870 u124 124),Z2647,Z2647⟩⟩,⟨⟨Z593,Z3688,(R Z7536 u94 94),Z593⟩,⟨Z1331,Z5022,Z1331,Z1331⟩,⟨Z2043,(R Z5581 u124 124),Z2043,Z2043⟩,⟨Z2828,Z6528,Z2828,Z2828⟩⟩,⟨⟨Z958,Z3883,Z7664,Z958⟩,⟨Z1467,Z5253,Z1467,Z1467⟩,⟨(R u107 Z2237 107),Z5671,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R Z6849 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1065,Z4402,(R Z7775 u94 94),Z1065⟩,⟨Z1613,Z5353,Z1613,Z1613⟩,⟨Z2482,(R (R Z5781 u62 62) u126 126),Z2482,Z2482⟩,⟨Z3260,Z7190,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z3312 u124 124) u126 126),Z7246,(R u1 Z89 1)⟩,⟨Z1149,(R (R Z4508 u62 62) u126 126),(R Z7796 u94 94),Z1149⟩,⟨Z1634,Z5386,Z1634,Z1634⟩,⟨(R u113 Z2517 113),(R Z5808 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z406,Z3564,(R Z7456 u94 94),Z406⟩,⟨(R u72 Z1235 72),Z4938,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1864,(R (R (R Z5519 u62 62) u90 90) u126 126),Z1864,Z1864⟩,⟨Z2681,(R Z6314 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3759,(R Z7597 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1395,(R (R Z5049 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2081,(R (R (R Z5606 u62 62) u90 90) u126 126),Z2081,Z2081⟩,⟨Z2851,Z6738,Z2851,Z2851⟩⟩,⟨⟨Z992,Z4210,Z7694,Z992⟩,⟨Z1520,Z5280,Z1520,Z1520⟩,⟨(R u107 Z2275 107),Z5712,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),Z6880,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z141,Z3353,Z7288,Z141⟩,⟨Z1165,(R Z4578 u124 124),Z7824,Z1165⟩,⟨Z1669,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1669,Z1669⟩,⟨(R u113 Z2551 113),(R (R Z5832 u102 102) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3611,Z7480,(R u78 Z486 78)⟩,⟨Z1299,Z4972,Z1299,Z1299⟩,⟨Z1889,Z5546,Z1889,Z1889⟩,⟨Z2757,Z6406,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z796 16),Z3816,Z7626,(R u16 Z796 16)⟩,⟨Z1420,Z5204,Z1420,Z1420⟩,⟨Z2175,(R Z5633 u90 90),Z2175,Z2175⟩,⟨Z2869,Z6792,Z2869,Z2869⟩⟩,⟨⟨Z1008,Z4260,Z7729,Z1008⟩,⟨Z1582,Z5306,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R (R Z5745 u62 62) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3077,(R Z7098 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3463,Z7417,(R u72 Z186 72)⟩,⟨Z1188,Z4658,Z7850,Z1188⟩,⟨Z1771,(R (R (R Z5452 u62 62) u86 86) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2591 49),(R (R Z5855 u62 62) u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3653,Z7511,(R u107 Z557 107)⟩,⟨Z1318,Z4998,Z1318,Z1318⟩,⟨Z2006,Z5566,Z2006,Z2006⟩,⟨Z2810,Z6456,Z2810,Z2810⟩⟩,⟨⟨Z905,Z3859,Z7650,Z905⟩,⟨Z1439,(R (R Z5233 u62 62) u126 126),Z1439,Z1439⟩,⟨(R u43 Z2224 43),Z5653,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2885,Z6824,Z2885,Z2885⟩⟩,⟨⟨Z1030,(R (R (R Z4362 u62 62) u86 86) u126 126),Z7759,Z1030⟩,⟨Z1601,Z5339,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5767 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3235,(R Z7141 u94 94),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3505,Z7433,(R u72 Z335 72)⟩,⟨Z1205,(R (R Z4715 u62 62) u126 126),Z1205,Z1205⟩,⟨Z1837,(R (R (R Z5492 u62 62) u86 86) u126 126),Z1837,Z1837⟩,⟨Z2652,Z5978,Z2652,Z2652⟩⟩,⟨⟨Z606,Z3696,Z7561,Z606⟩,⟨Z1362,(R (R Z5027 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2048,(R (R Z5586 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2835,(R Z6581 u94 94),Z2835,Z2835⟩⟩,⟨⟨Z967,Z4056,Z7671,Z967⟩,⟨Z1473,Z5258,Z1473,Z1473⟩,⟨(R u107 Z2241 107),(R Z5682 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R Z6853 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z1090 u86 86),(R (R Z4416 u62 62) u126 126),(R Z7779 u94 94),(R Z1090 u86 86)⟩,⟨Z1617,Z5363,Z1617,Z1617⟩,⟨(R Z2486 u80 80),Z5785,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3264,Z7197,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37770 ok37770)
