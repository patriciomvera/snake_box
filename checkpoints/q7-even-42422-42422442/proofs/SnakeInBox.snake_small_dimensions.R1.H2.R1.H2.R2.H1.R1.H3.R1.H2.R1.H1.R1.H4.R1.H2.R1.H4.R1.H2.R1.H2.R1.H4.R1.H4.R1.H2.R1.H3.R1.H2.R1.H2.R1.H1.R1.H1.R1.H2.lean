import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007157) (lf 855775192826740774) (lf 57349)) (node (lf 2080612379) (lf 3285391) (lf 2080612379) (lf 2080612379)) (node (lf 16443154581) (lf 927851479636181020) (lf 16443154581) (lf 16443154581)) (node (lf 1008921229187940496) (lf 1117015861212676192) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 40133315338245) (lf 8523735103) (lf 40133315338245) (lf 40133315338245)) (node (lf 15369281669) (lf 12080930868) (lf 15369281669) (lf 15369281669)) (node (lf 68723839311925) (lf 6715425585324827770924) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711885001) (lf 96762593771568) (lf 16711885001) (lf 16711885001))) (node (node (lf 43432789794823) (lf 3391773) (lf 43432789794823) (lf 43432789794823)) (node (lf 59927477723179) (lf 94567664025616) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 6051198665889813790732) (lf 942187) (lf 942187))) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 9150422813661565763608) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 123157785346106) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 6494019607249497178132) (lf 16712016101) (lf 16712016101)))) (node (node (node (lf 1335431) (lf 1117027414004498644) (lf 1098971775351881770) (lf 1335431)) (node (lf 10478164998020038606860) (lf 3506557) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16577454263) (lf 8264916051025648255006) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771093) (lf 1004417075240370184) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13490135177) (lf 8389599329) (lf 13490135177) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 109962102112320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211759) (lf 109962706092076) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 134154579509308) (lf 1810635) (lf 1810635))) (node (node (lf 96217938911367) (lf 3326245) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739125925) (lf 918813493921579024) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893165191) (lf 954862085371232308) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 765688906493804556) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 3359055) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1369129474381430828) (lf 9150593950447406153752) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898083468) (lf 1008922871206674496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 90170691387428) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630683653) (lf 17114783927) (lf 1071954575231516722) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 13087473688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399019) (lf 9371765731446508404766) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 116009618112550) (lf 581655) (lf 581655))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450121) (lf 1144030866671910996) (lf 1450121) (lf 1450121)) (node (lf 96114251527134608856825886) (lf 6863008546213539004462) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8389369941) (lf 87970057519112) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175837705) (lf 3244337) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637904994343) (lf 1143993478646038544) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 927841584031465526) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 9003074034455920082956) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080579607) (lf 3391835) (lf 2080579607) (lf 2080579607)) (node (lf 102816619602099) (lf 810742494416699420) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 113263120072776) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307833233580) (lf 127554087092284) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 2617368583) (lf 17114816755) (lf 1098992666072973372) (lf 2617368583)) (node (lf 417827) (lf 878304192522305566) (lf 417827) (lf 417827)) (node (lf 855786745484361882) (lf 116558836432926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 1062965521542905892) (lf 6510288981) (lf 6510288981))) (node (node (lf 95117487743109) (lf 3375377) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649227) (lf 684626310076760080) (lf 102816082649227) (lf 102816082649227)) (node (lf 9371806279240076607646) (lf 927837185984954414) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826975) (lf 1044909887320457224) (lf 1826975) (lf 1826975))) (node (node (lf 114909770817679) (lf 3359035) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318524510375) (lf 6862972505321892069400) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 1144014369366966326) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 882783596854083598) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253401) (lf 3260771) (lf 1253401) (lf 1253401)) (node (lf 64324987412517) (lf 1116991671687872540) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 1144026463994871884) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 801730897652367396) (lf 140203773452463) (lf 140203773452463))))) (node (node (node (node (lf 155655) (lf 68727597867093) (lf 1062940778772791334) (lf 155655)) (node (lf 3959676955) (lf 3178869) (lf 3959676955) (lf 3959676955)) (node (lf 34638307680295) (lf 954876376337989660) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 139654620758136) (lf 1745107) (lf 1745107))) (node (node (lf 9740205143286557491204) (lf 140204310388927) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 100066497396790) (lf 1368103) (lf 1368103)) (node (lf 33538661785629) (lf 8264952087519248678956) (lf 33538661785629) (lf 33538661785629)) (node (lf 761939) (lf 1062965522348212272) (lf 761939) (lf 761939))) (node (node (lf 81605370723245044522893318) (lf 3522845) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 95667175669776) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 9150422829054728552500) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 765699906978791436) (lf 1925349) (lf 1925349))) (node (node (lf 10403094675) (lf 3293509) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 954846689523925016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 12483264570) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 801722101559345172) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1597579) (lf 1117027413064843444) (lf 855780690384879664) (lf 1597579)) (node (lf 10551960982613777399830) (lf 3473791) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12282405017) (lf 783713200876404766) (lf 12282405017) (lf 12282405017)) (node (lf 8117540287063797563540) (lf 116007872462860) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 2885787659) (lf 1729451534465302624) (lf 2885787659) (lf 2885787659)) (node (lf 15637733541) (lf 123158389325888) (lf 15637733541) (lf 15637733541)) (node (lf 69823350956079) (lf 1008900882853265452) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 630578718649188360) (lf 1728715) (lf 1728715))) (node (node (lf 7600770206283894702214) (lf 3260711) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577741) (lf 79173159223312) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 136351522422836) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 8560081960708442816524) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283283) (lf 3539279) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 139648178307096) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 15033172032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 1062940782262845478) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11074084997) (lf 13872496543863466164312) (lf 1044939574134423612) (lf 11074084997)) (node (lf 88521357598865) (lf 112161125400604) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576115755) (lf 102265185058846) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 14161281084) (lf 1827033) (lf 1827033))) (node (node (lf 15944059559941) (lf 3211529) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881714614408) (lf 1144037463741677664) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 105015911243935) (lf 9150404811357684154414) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389369885) (lf 7674584199774221926408) (lf 8389369885) (lf 8389369885))) (node (node (lf 10035389073414974177288) (lf 3195187) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61027123601455) (lf 83567178907672) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560226109437932765320) (lf 109963377180726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 87970460172302) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563207) (lf 3539291) (lf 2080563207) (lf 2080563207)) (node (lf 133603213631667) (lf 11543085084) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 13422788680) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307430383788) (lf 1062963872007028816) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 10134560903) (lf 16846250171) (lf 1099008059235991612) (lf 10134560903)) (node (lf 1466531) (lf 10603487262) (lf 1466531) (lf 1466531)) (node (lf 1126002723126591642) (lf 9150593953745941037086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 116009617293350) (lf 6510288969) (lf 6510288969))) (node (node (lf 774698310208405636) (lf 3522833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 711647907975233552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362575921) (lf 95665833639982) (lf 4362575921) (lf 4362575921)) (node (lf 123709890896033) (lf 7674701293364533772296) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114908697043081) (lf 3506491) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015240155303) (lf 810731500105793560) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 12482773050) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1071934784022216718) (lf 16577781927) (lf 16577781927))) (node (node (lf 1261056275853262856) (lf 3211625) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 64325524299797) (lf 102258876825628) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573325) (lf 13825441870) (lf 123709085573325) (lf 123709085573325)) (node (lf 1076488969238724782) (lf 936838887815741476) (lf 1076488969238724782) (lf 1076488969238724782))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112434676557187077582389300) (lf 8707655929791062081578) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 3408249) (lf 12550627475) (lf 12550627475)) (node (lf 11437512784544503578646) (lf 15033171996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 116009215262728) (lf 1744981) (lf 1744981))) (node (node (lf 10268778631) (lf 1148553160883421374) (lf 10268778631) (lf 10268778631)) (node (lf 10847144907794593103878) (lf 12214362166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 95507501207548606221221916) (lf 8264961094718503436332) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 680011) (lf 127550328823868) (lf 680011) (lf 680011))) (node (node (lf 87420906365063) (lf 3473695) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124849165) (lf 9150395787665754980368) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670170696942895236) (lf 1116991671687970868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 109961363914776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 927851479636181056) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 936830091722719252) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1089541) (lf 8523800631) (lf 1062946276330930224) (lf 1089541)) (node (lf 88521357615247) (lf 774698305241579536) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711606425) (lf 810734798640676894) (lf 16711606425) (lf 16711606425)) (node (lf 729171) (lf 950352989393338382) (lf 729171) (lf 729171))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 1908903) (lf 13087244352) (lf 1908903) (lf 1908903)) (node (lf 69823216705591) (lf 139649520484396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 639585917903945736) (lf 1663131) (lf 1663131))) (node (node (lf 7600842271574514024582) (lf 3195179) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707655931444491223180) (lf 927820696397660176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 7527109351664846848054) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 882782497342455820) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283269) (lf 3424597) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318457409680) (lf 837756396002066460) (lf 97318457409680) (lf 97318457409680)) (node (lf 100949364644899552838074382) (lf 16643981376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590604) (lf 96767761154096) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 13221601413) (lf 16712114393) (lf 936856480001851452) (lf 13221601413)) (node (lf 88521290481808) (lf 286748) (lf 88521290481808) (lf 88521290481808)) (node (lf 94905178124558541550600218) (lf 900806791725056030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728711) (lf 127557510103144) (lf 1728711) (lf 1728711))) (node (node (lf 42333143932933) (lf 3326217) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884532267570048622626) (lf 1335420) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551833775) (lf 7822257252446690033710) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160135106764) (lf 7674611221371986198536) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 79724190736521) (lf 3391797) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049810471) (lf 6862900447727854010392) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 954863184882860086) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 7010510423617259749390) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893319) (lf 3440993) (lf 10268893319) (lf 10268893319)) (node (lf 8929043885775664726162) (lf 900815587817930780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 113263388508236) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182222) (lf 765702100633337892) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 11208351879) (lf 8389566573) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 1144021518340046878) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738222026781) (lf 1116979577328959518) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901657) (lf 116009885728810) (lf 8120901657) (lf 8120901657))) (node (node (lf 918828891447050372) (lf 3293461) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055131685) (lf 79169132396560) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 954858786836348974) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 8707800026287440527368) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 97317584773257) (lf 3162431) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458762415) (lf 7822239225953552613400) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344237589254090412032012) (lf 900822188377571386) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621361843598311524) (lf 801728704534691860) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 88520954912905) (lf 3342697) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170917) (lf 1116994970222805020) (lf 12148170917) (lf 12148170917)) (node (lf 123709085573265) (lf 1008922873085821012) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 1098968476816998436) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335429) (lf 136905641205973) (lf 936842186350624810) (lf 1335429)) (node (lf 33537050976269) (lf 3375485) (lf 33537050976269) (lf 33537050976269)) (node (lf 12282388631) (lf 1015836) (lf 12282388631) (lf 12282388631)) (node (lf 102762089264516544363790356) (lf 74773166522376) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9731907717) (lf 8523849793) (lf 9731907717) (lf 9731907717)) (node (lf 11745419399) (lf 12483584058) (lf 11745419399) (lf 11745419399)) (node (lf 35738356244535) (lf 102266124582956) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 129749620613180) (lf 614427) (lf 614427))) (node (node (lf 113810124972175) (lf 3195173) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390292645) (lf 819734305340571664) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893181639) (lf 900818889842688052) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 8707601870102859120652) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3391821) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365777) (lf 116558433779736) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 112158508154944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 1098959680723976212) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4630585349) (lf 16712130791) (lf 9003074054247129382960) (lf 4630585349)) (node (lf 105014166282383) (lf 837759151089598488) (lf 105014166282383) (lf 105014166282383)) (node (lf 2039961) (lf 6863008537417445982238) (lf 2039961) (lf 2039961)) (node (lf 680007) (lf 950352989795991572) (lf 680007) (lf 680007))) (node (node (lf 11476787339) (lf 3293443) (lf 11476787339) (lf 11476787339)) (node (lf 15637815461) (lf 13826023502) (lf 15637815461) (lf 15637815461)) (node (lf 69823216672815) (lf 7527082325669036064814) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 6567707497755597504520) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898509) (lf 3326251) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 136349106503696) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 837769594571014198) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1071933684510588940) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 63225878454323) (lf 1008893184392282140) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858267791) (lf 1144050653250650176) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944442740780) (lf 1098976176351641650) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 7231862348606289805445) (lf 8523849851) (lf 1098986069003108412) (lf 7231862348606289805445)) (node (lf 123156108083344) (lf 10939760668) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911211163) (lf 86869740617758) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 950356289404665892) (lf 1630359) (lf 1630359))) (node (node (lf 81000834017446539126980612) (lf 3260685) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 17046683715) (lf 102816082665643) (lf 102816082665643)) (node (lf 1144019321196298414) (lf 837765196524503086) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 778271) (lf 7674647250169005228040) (lf 778271) (lf 778271))) (node (node (lf 88520417992841) (lf 3359031) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637770711055) (lf 86871619387416) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 136351656640566) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 792711603769704462) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671546503) (lf 3539297) (lf 10671546503) (lf 10671546503)) (node (lf 33538661834789) (lf 11677319196) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412305) (lf 136353133035596) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584176538181550126) (lf 7010555471708161441828) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 7305658333200028598407) (lf 114852565098911132447113276) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611185285) (lf 13087653934) (lf 11611185285) (lf 11611185285)) (node (lf 33539064438813) (lf 783720897457799212) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564368537) (lf 1044951123436044330) (lf 14564368537) (lf 14564368537))) (node (node (lf 43431850270727) (lf 3473689) (lf 43431850270727) (lf 43431850270727)) (node (lf 33538124898341) (lf 6715326490739862650896) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336097181701) (lf 136351119769646) (lf 42336097181701) (lf 42336097181701)) (node (lf 876645) (lf 6272532573176966791180) (lf 876645) (lf 876645))) (node (node (lf 7674638247921714299016) (lf 3408193) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384971431) (lf 837753097870065688) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 8265096210403906191418) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361843598295112) (lf 738671706776043540) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10805780617) (lf 3342701) (lf 10805780617) (lf 10805780617)) (node (lf 134702322573477) (lf 123151745286172) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1117009264142909524) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 6494019617145101828134) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90117) (lf 66528306159701) (lf 882796790993616934) (lf 90117)) (node (lf 1946378259) (lf 3342703) (lf 1946378259) (lf 1946378259)) (node (lf 134702322458773) (lf 13422362652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595))) (node (node (lf 40133852274697) (lf 115457101795695841518534718) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221912093) (lf 810742495222071340) (lf 35738221912093) (lf 35738221912093)) (node (lf 14564270233) (lf 116010288382000) (lf 14564270233) (lf 14564270233))) (node (node (lf 43433863667727) (lf 3440925) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926403964941) (lf 6641611572038928285712) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 9150404814656219037748) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 6567707499954620760076) (lf 876611) (lf 876611))) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 131404458746023) (lf 837753101896597528) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 9150593969139103825978) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 765693304540315668) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1597575) (lf 1117027414004498612) (lf 8707908131370195288106) (lf 1597575)) (node (lf 10478164998020038557708) (lf 3539325) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015642841255) (lf 94568603549726) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206549) (lf 1004392886252634124) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 7379382255801213173892) (lf 8389599297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 112161125400640) (lf 11879637157) (lf 11879637157)) (node (lf 35738356211743) (lf 112161729380396) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 5239505895649074839560) (lf 2056413) (lf 2056413))) (node (node (lf 113811198697607) (lf 3162407) (lf 113811198697607) (lf 113811198697607)) (node (lf 130303739125901) (lf 927820693310537744) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486430125394151096454) (lf 123157382692916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 8707628891700623392780) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840616371454885892) (lf 3408207) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369121227842879504) (lf 1008889887736987672) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 14227767360) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1062939682751217700) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 4630814725) (lf 16577781943) (lf 1098976173398392882) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 89620801110044) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064487979) (lf 837756396404949022) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 116009886548010) (lf 974871) (lf 974871))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 1908913) (lf 15033720928) (lf 1908913) (lf 1908913)) (node (lf 105015911309487) (lf 819750793988456494) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820701) (lf 936836692550746120) (lf 6241820701) (lf 6241820701))) (node (node (lf 44531361882121) (lf 3309873) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189316623) (lf 711652306021744664) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 954863182198341686) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 6493920524759159963662) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677910023) (lf 3440987) (lf 1677910023) (lf 1677910023)) (node (lf 102816485367955) (lf 837764092583575580) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 116561655005256) (lf 131405532684431) (lf 131405532684431)) (node (lf 1067481769849749676) (lf 129753110380604) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2617434119) (lf 17114816747) (lf 1062977062656868412) (lf 2617434119)) (node (lf 1351843) (lf 89620801388574) (lf 1351843) (lf 1351843)) (node (lf 1126004372998078634) (lf 9150539910550412492830) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 1062972118612672548) (lf 5973385289) (lf 5973385289))) (node (node (lf 112709673787525) (lf 3408145) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167055019) (lf 684626312492679184) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356260913) (lf 1008901980485582894) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843297) (lf 1062924286098374664) (lf 1843297) (lf 1843297))) (node (node (lf 114910844559503) (lf 3391803) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015240155307) (lf 783709902341521432) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928551710789) (lf 900822184887844922) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 936826793187835918) (lf 16577847527) (lf 16577847527))) (node (node (lf 1261021641035644936) (lf 3309923) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 64324987412501) (lf 98964368424988) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396644407632502259728) (lf 116562057658446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773255855) (lf 9002812838871671652388) (lf 140203773255855) (lf 140203773255855))))) (node (node (node (node (lf 548871) (lf 68727597867061) (lf 1071947978161750054) (lf 548871)) (node (lf 10671579283) (lf 3277173) (lf 10671579283) (lf 10671579283)) (node (lf 65425170161703) (lf 13825064988) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728707) (lf 17046683772) (lf 1728707) (lf 1728707))) (node (node (lf 9740205143287027277830) (lf 1148555360443678942) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 1008913531129298998) (lf 30239724199943) (lf 30239724199943)) (node (lf 68723570810925) (lf 98967589650476) (lf 68723570810925) (lf 68723570810925)) (node (lf 761931) (lf 1062972119417978928) (lf 761931) (lf 761931))) (node (node (lf 87420906365067) (lf 3359007) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538393350157) (lf 783705508321542160) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167502018) (lf 837768495059386420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 792721504743063564) (lf 1990885) (lf 1990885))) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1008889885857677336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 139650460008506) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 9002812830075578630164) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1335443) (lf 2023543) (lf 882802288551755824) (lf 1335443)) (node (lf 10551960982613777399822) (lf 3506559) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16711606453) (lf 9150368773764572102686) (lf 16711606453) (lf 16711606453)) (node (lf 9003002018649834406036) (lf 122604942229516) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 2885804043) (lf 3162371) (lf 2885804043) (lf 2885804043)) (node (lf 1450151) (lf 1335360) (lf 1450151) (lf 1450151)) (node (lf 69823350956063) (lf 9371954890327439704108) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 7674476113383164837896) (lf 2056403) (lf 2056403))) (node (node (lf 7600842263877932630150) (lf 3309863) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 109960827043856) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 12080611380) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 8707655913298387664908) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516071190661) (lf 3293521) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526737) (lf 1116976278794076184) (lf 97318524526737) (lf 97318524526737)) (node (lf 100948774286038799349235726) (lf 1117015860944044096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478797) (lf 792727003643379754) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 13221568645) (lf 136905775554793) (lf 1062953972912341052) (lf 13221568645)) (node (lf 123705863954585) (lf 116559171977244) (lf 123705863954585) (lf 123705863954585)) (node (lf 94902964506261946789871642) (lf 9150422816960100646942) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777863) (lf 116011631378500) (lf 1777863) (lf 1777863))) (node (node (lf 24740957921293) (lf 3227913) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 16644333688) (lf 1400875) (lf 1400875)) (node (lf 140200551866543) (lf 819750798014988334) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 747672308961034248) (lf 15101305045) (lf 15101305045))) (node (node (lf 10035389090457605750796) (lf 3227955) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026184060943) (lf 1008889885857382424) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 112162400469046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1062937482520002574) (lf 15369543845) (lf 15369543845))) (node (node (lf 3691241495) (lf 3318163) (lf 3691241495) (lf 3691241495)) (node (lf 133603213598867) (lf 1144008871808172060) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 139651399532616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1062977066146562152) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11208302727) (lf 8389615725) (lf 1099009158747635772) (lf 11208302727)) (node (lf 1351717) (lf 10603749406) (lf 1351717) (lf 1351717)) (node (lf 9224227823600260169882) (lf 136350046027806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 91265840939046) (lf 6510288921) (lf 6510288921))) (node (node (lf 918813498284261508) (lf 3178773) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633913990596238000266) (lf 783705503086903312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1441187619047702576) (lf 900815591307804718) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709622460577) (lf 7674728314962298044424) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97317584773261) (lf 3522875) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524477583) (lf 98966247473176) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 102262903406650) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1098956382189092878) (lf 15503777959) (lf 15503777959))) (node (node (lf 1261056275853246472) (lf 3228009) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 64324987297813) (lf 954865381221548060) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 139651802185806) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712696787118) (lf 1044925280483246116) (lf 1144045712696787118) (lf 1144045712696787118))))) (node (node (node (node (lf 1106053) (lf 112434676543674628493180980) (lf 801734196187250730) (lf 1106053)) (node (lf 12550627467) (lf 3449251) (lf 12550627467) (lf 12550627467)) (node (lf 11437512784544503480342) (lf 1117015860944044060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 64327672045589) (lf 950352988990685192) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 110511187370119) (lf 9408965512754617893054) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144912192639614982) (lf 13087719478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 95509714830349899919687724) (lf 100067101294636) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1007699) (lf 127550328922172) (lf 1007699) (lf 1007699))) (node (node (lf 96216999387271) (lf 3490079) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723173) (lf 810727106085814288) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670172895966150788) (lf 98964368523316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 6493992581253686394892) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 112160387203096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 13422362688) (lf 130305886822541) (lf 130305886822541)) (node (lf 7181262891) (lf 1044916484390223892) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 872488965) (lf 7986798647) (lf 1071953475719888944) (lf 872488965)) (node (lf 105014166282395) (lf 89619861864464) (lf 105014166282395) (lf 105014166282395)) (node (lf 1482905) (lf 98966650126366) (lf 1482905) (lf 1482905)) (node (lf 729159) (lf 950356287928270862) (lf 729159) (lf 729159))) (node (node (lf 11476770955) (lf 3227907) (lf 11476770955) (lf 11476770955)) (node (lf 15637733513) (lf 139648916504640) (lf 15637733513) (lf 15637733513)) (node (lf 34638576082975) (lf 1144008871808827436) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 7674485120582419595272) (lf 2056347) (lf 2056347))) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 116557896908816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99135164195684672269221896) (lf 7822257256844736544822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 936825693676208140) (lf 7852564549) (lf 7852564549))) (node (node (lf 810731505810817156) (lf 3473749) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 900806791724777500) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 1015872) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590572) (lf 882802294725836848) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 11074183301) (lf 16712016089) (lf 1044942872669356092) (lf 11074183301)) (node (lf 123156108132504) (lf 1335324) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911276715) (lf 927828389891932190) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 129756533358700) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 3178765) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1015875) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551833759) (lf 8264979110216524578862) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 792708305234821128) (lf 794719) (lf 794719))) (node (node (lf 88520417992845) (lf 3424565) (lf 88520417992845) (lf 88520417992845)) (node (lf 34637770743823) (lf 711652308303462424) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 6494019603950962294798) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282175639) (lf 3473761) (lf 12282175639) (lf 12282175639)) (node (lf 8929061900174174208146) (lf 918829986595848220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 116561923440716) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584176538450182190) (lf 8560054952304818077732) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 13355835527) (lf 8389566525) (lf 13355835527) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 11543273516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 68723839311931) (lf 1144001175227432990) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272277) (lf 950363986388828202) (lf 15101272277) (lf 15101272277))) (node (node (lf 918828891648401540) (lf 3375385) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350187) (lf 1008885487810871312) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 8781587002582412951560) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 114909770817673) (lf 3277119) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403519221903) (lf 8264961083723387158552) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 112162668904506) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 87970862825492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10805780629) (lf 3178861) (lf 10805780629) (lf 10805780629)) (node (lf 12148170901) (lf 102262903357468) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556937) (lf 136353669906516) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 8707718976887310499876) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1597573) (lf 136905641205941) (lf 1044928579018129450) (lf 1597573)) (node (lf 10478020865789331144716) (lf 3391869) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16577388723) (lf 17046683676) (lf 16577388723) (lf 16577388723)) (node (lf 102762974726248130400632852) (lf 936823494854443016) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 10268844169) (lf 8523817057) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 13087752250) (lf 15503581351) (lf 15503581351)) (node (lf 35738356244527) (lf 9371783753541599313964) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 129757338239036) (lf 1007643) (lf 1007643))) (node (node (lf 113811198713999) (lf 3227941) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390292621) (lf 837748699823554576) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503794375) (lf 112162266251316) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 9002749775282748817420) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 3440973) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622097) (lf 9150539907251877609496) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 13825065024) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 765702107344224292) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1409392645) (lf 16712130743) (lf 855781789896507442) (lf 1409392645)) (node (lf 105014032031887) (lf 89620398735384) (lf 105014032031887) (lf 105014032031887)) (node (lf 136351657132184) (lf 819741997895434270) (lf 136351657132184) (lf 136351657132184)) (node (lf 974931) (lf 950356288330924052) (lf 974931) (lf 974931))) (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 1351817) (lf 1008922877850550356) (lf 1351817) (lf 1351817)) (node (lf 69823216672799) (lf 7822230230848925761582) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 666607515668217864) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175854089) (lf 3457327) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349415) (lf 9664692240) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 9371783759039157452854) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1098955282677465100) (lf 16443580645) (lf 16443580645))) (node (node (lf 954862087049461892) (lf 3424599) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92484965266054652776169490) (lf 10603446300) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 139646433460288) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 104464342564924) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1105927) (lf 8389615675) (lf 1044949469739221052) (lf 1105927)) (node (lf 303139) (lf 13087244316) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 109961766567966) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1004399484933111844) (lf 2023575) (lf 2023575))) (node (node (lf 81000834017453136196747268) (lf 3293453) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96218878664843) (lf 17047249022) (lf 96218878664843) (lf 96218878664843)) (node (lf 1144019321196298398) (lf 9371783754641110941742) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843423) (lf 855758700152324104) (lf 1843423) (lf 1843423))) (node (node (lf 97316511015049) (lf 3408183) (lf 97316511015049) (lf 97316511015049)) (node (lf 61027123585063) (lf 9150296712871999160344) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 12214829110) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 7674638246268285353998) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282224791) (lf 3162467) (lf 12282224791) (lf 12282224791)) (node (lf 33538661834773) (lf 837768490630152220) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750395977) (lf 13691224140) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 8560081973902582349860) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 98966985769012) (lf 15369347237) (lf 15369347237)) (node (lf 68723570860077) (lf 7527055302971760164908) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272265) (lf 1062965521945559082) (lf 15101272265) (lf 15101272265))) (node (node (lf 25840603766799) (lf 3490073) (lf 25840603766799) (lf 25840603766799)) (node (lf 24741897609229) (lf 711647910256951312) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 11677958190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 6493893502061884063756) (lf 942181) (lf 942181))) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 7822257240352062128152) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 116560715481146) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 9002749779680795328532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14563942553) (lf 3162479) (lf 14563942553) (lf 14563942553)) (node (lf 134702322573461) (lf 524316) (lf 134702322573461) (lf 134702322573461)) (node (lf 941365585509941392) (lf 136354475212896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 765703200144965670) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 548869) (lf 68727329415221) (lf 936839987327369254) (lf 548869)) (node (lf 1946378251) (lf 3482023) (lf 1946378251) (lf 1946378251)) (node (lf 1098977826827436180) (lf 927853678659469340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1144037459111149664) (lf 696403) (lf 696403))) (node (node (lf 9739988966106397196292) (lf 140204578889919) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311917) (lf 7379508371979579588652) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711884953) (lf 122607358148656) (lf 16711884953) (lf 16711884953))) (node (node (lf 81604190059559036492267526) (lf 3473693) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 6862972500923845558288) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 837768491032854580) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 666609714691473420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422773267) (lf 3178821) (lf 3422773267) (lf 3422773267)) (node (lf 131403384938639) (lf 900803493190172696) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1008908579434659898) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016073) (lf 792714902304587796) (lf 16712016073) (lf 16712016073)))) (node (node (node (lf 1204363) (lf 1117027414004367540) (lf 9003074050948594499626) (lf 1204363)) (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 6715398556030482104350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 950352989259120652) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1138699) (lf 8389402689) (lf 1138699) (lf 1138699)) (node (lf 1368229) (lf 116561319460928) (lf 1368229) (lf 1368229)) (node (lf 69823350956087) (lf 113261241024556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 720652915320127496) (lf 1810587) (lf 1810587))) (node (node (lf 113811198828687) (lf 3211559) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390243469) (lf 9664200720) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9150593965840568942644) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 792710504258076684) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3440975) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430800) (lf 136349643374616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 61028331806735) (lf 1117009263874179136) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 1098968479770247204) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 9463472261) (lf 2039929) (lf 882809985133166652) (lf 9463472261)) (node (lf 8191210140627843072142) (lf 107212987154460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064422427) (lf 7822257243650597011486) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038938879508502) (lf 116010289201200) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 15944059559947) (lf 3457287) (lf 15944059559947) (lf 15944059559947)) (node (lf 15637815433) (lf 15033983072) (lf 15637815433) (lf 15637815433)) (node (lf 105015911309471) (lf 8264961095818015064110) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 1062937482117349384) (lf 8389369933) (lf 8389369933))) (node (node (lf 44533509398541) (lf 3326257) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026184060967) (lf 810731499300290584) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 1008906378532094006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 666610814203101198) (lf 15906676901) (lf 15906676901))) (node (node (lf 3691192343) (lf 3473755) (lf 3691192343) (lf 3691192343)) (node (lf 133603213615283) (lf 94562295316508) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297862) (lf 1008916276016054344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307833036972) (lf 130852622024764) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 79187223900077411688054791) (lf 17114816699) (lf 1071984262045827132) (lf 79187223900077411688054791)) (node (lf 1368227) (lf 954870333990141982) (lf 1368227) (lf 1368227)) (node (lf 1126004372998078618) (lf 954849990743326750) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 950352991003951142) (lf 8120901717) (lf 8120901717))) (node (node (lf 112711552868493) (lf 3440913) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 83572547584016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592317) (lf 11677466670) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 1071931485487333384) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 88520417976457) (lf 3440955) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318524510351) (lf 95667712540696) (lf 97318524510351) (lf 97318524510351)) (node (lf 42336231399437) (lf 954865381221597242) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1044913185855340558) (lf 16040911047) (lf 16040911047))) (node (node (lf 10330573011789929414664) (lf 3342691) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33538661720085) (lf 1008906378532012060) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396644407632368042000) (lf 123159127523406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144045712696983758) (lf 855774093315112996) (lf 1144045712696983758) (lf 1144045712696983758))))) (node (node (node (node (lf 155659) (lf 66528305913909) (lf 1098969576328626214) (lf 155659)) (node (lf 10671579275) (lf 3309941) (lf 10671579275) (lf 10671579275)) (node (lf 11437260579116744491030) (lf 14227767324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990867) (lf 1144050653250683000) (lf 1990867) (lf 1990867))) (node (node (lf 9740205143287027277828) (lf 1148555360443547838) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 12214255651) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 68723570810909) (lf 810742499248603180) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007709) (lf 1098994319367241776) (lf 1007709) (lf 1007709))) (node (node (lf 96216999387275) (lf 3408159) (lf 96216999387275) (lf 96216999387275)) (node (lf 59927477755949) (lf 810727102059282448) (lf 59927477755949) (lf 59927477755949)) (node (lf 7822338331541218279556) (lf 954862082686713908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 87970325954572) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3375433) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 10201071640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 1116994970491748410) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 855765297222090772) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1597587) (lf 8121147447) (lf 936845484885508144) (lf 1597587)) (node (lf 10551960982613777367054) (lf 3277185) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1499289) (lf 783713204902936606) (lf 1499289) (lf 1499289)) (node (lf 9002984002601856041108) (lf 1062972117002059788) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 15637815463) (lf 1597504) (lf 15637815463) (lf 15637815463)) (node (lf 34638576148527) (lf 136350985551916) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 720654014831771656) (lf 1728667) (lf 1728667))) (node (node (lf 7600842271574581174410) (lf 3326247) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 792728653582860428) (lf 112159850332176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933166948361) (lf 139650057355316) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 9002803818478277361676) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235077) (lf 3375445) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702673) (lf 1143997876692549656) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 123153624596544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 93469226270762) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 10000375941) (lf 136905641238745) (lf 1071961172301299772) (lf 10000375941)) (node (lf 123705863954577) (lf 116561319460892) (lf 123705863954577) (lf 123705863954577)) (node (lf 94905178124558541550665770) (lf 837756400431480862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023641) (lf 116012436684880) (lf 2023641) (lf 2023641))) (node (node (lf 42333143965709) (lf 3260681) (lf 42333143965709) (lf 42333143965709)) (node (lf 32438747504683) (lf 16644595832) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551866527) (lf 9371765740242601426990) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037))) (node (node (lf 10035389090457605750792) (lf 3277107) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637770743847) (lf 10200776728) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 113261912113206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 738668408241160206) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3375457) (lf 10268893331) (lf 10268893331)) (node (lf 6863008549520194945170) (lf 819750793317302300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 1117002667073142856) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 747687702123823140) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13355786375) (lf 68727732084845) (lf 13355786375) (lf 13355786375)) (node (lf 10773132750418740527108) (lf 13087522846) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738222026805) (lf 10604216350) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901705) (lf 950356289807319082) (lf 8120901705) (lf 8120901705))) (node (node (lf 7527046280383705464964) (lf 3195157) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 819734300642738192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 565315) (lf 927837189072076846) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 9002893888271801679880) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114909770817677) (lf 3178813) (lf 114909770817677) (lf 114909770817677)) (node (lf 131403519221927) (lf 810731504132325400) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7822320309438543102010) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 8781505941087655018510) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893333) (lf 3260777) (lf 10268893333) (lf 10268893333)) (node (lf 11363716799950764785684) (lf 1008908577555300380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123709085573321) (lf 123159530176596) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712428351662) (lf 1062939679261163556) (lf 1144045712428351662) (lf 1144045712428351662))))) (node (node (node (node (lf 1138821) (lf 136905641320661) (lf 855777391849996330) (lf 1138821)) (node (lf 837756402512576650) (lf 3187075) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819292339) (lf 123153624596508) (lf 12819292339) (lf 12819292339)) (node (lf 64327135043605) (lf 74772361216008) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 13490004103) (lf 8523849849) (lf 13490004103) (lf 13490004103)) (node (lf 88859811120685952352403462) (lf 102265520652346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 95509714816837451367415836) (lf 7822257251347178405932) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 679963) (lf 129749620514876) (lf 679963) (lf 679963))) (node (node (lf 113809185431687) (lf 3522847) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926403915789) (lf 819734301314039824) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 1144013269854847028) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 738667308729532428) (lf 1892547) (lf 1892547))) (node (node (lf 29138736029715) (lf 3539273) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 918817895189413912) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 109959484866624) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1062930883168141332) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1409359877) (lf 16712130803) (lf 1098975073886765104) (lf 1409359877)) (node (lf 88521357582479) (lf 79169334018064) (lf 88521357582479) (lf 88521357582479)) (node (lf 2039989) (lf 9150395795362336374814) (lf 2039989) (lf 2039989)) (node (lf 974937) (lf 78070896099342) (lf 974937) (lf 974937))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 1450149) (lf 139651063988288) (lf 1450149) (lf 1450149)) (node (lf 69823216705567) (lf 6862999539014284247086) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 6051198663690790535176) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9346855575561) (lf 3260715) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 9150539902853831098384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135754527527676485877768) (lf 102266795671606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1044912086343712780) (lf 7852564517) (lf 7852564517))) (node (node (lf 954846693886673028) (lf 3490133) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439284441139) (lf 918821190502694940) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 17046683712) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429720636300764741676) (lf 1062946279820984368) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13221666949) (lf 1121531563521933528) (lf 1062957271447273532) (lf 13221666949)) (node (lf 123156108132496) (lf 548892) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911276699) (lf 10603724830) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 130856044986478) (lf 1827015) (lf 1827015))) (node (node (lf 80999653353768227677749252) (lf 3195149) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 1597564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551768223) (lf 102266258800686) (lf 140200551768223) (lf 140200551768223)) (node (lf 778319) (lf 7674638242969750470664) (lf 778319) (lf 778319))) (node (node (lf 97316511015053) (lf 3506485) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585067) (lf 7822131139562495524888) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181295691) (lf 9150593966940080570422) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 765690006005432334) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546515) (lf 3490145) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 954858784151683100) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 123158993305676) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503516619794991923246) (lf 8707628904894762926116) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 11208417415) (lf 8389500989) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 878300895061114926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 6641611587432091074604) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564368585) (lf 950367284923760682) (lf 14564368585) (lf 14564368585))) (node (node (lf 1171471) (lf 3408153) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 9663905808) (lf 26941055131661) (lf 26941055131661)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 9002947931467330224136) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 114910844690577) (lf 3350935) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015105904807) (lf 100065759117336) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 918836586887086138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757368004680) (lf 1062937482922655764) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268876937) (lf 3195245) (lf 10268876937) (lf 10268876937)) (node (lf 16443154611) (lf 112155286831132) (lf 16443154611) (lf 16443154611)) (node (lf 114912724066449) (lf 14228095060) (lf 114912724066449) (lf 114912724066449)) (node (lf 111830139851395719213236274) (lf 8707908128071660404772) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1138823) (lf 136905641074869) (lf 1062942977796046890) (lf 1138823)) (node (lf 10478164980977407000588) (lf 3416479) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292327) (lf 136347764326428) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726246480931749908) (lf 950373879711924232) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 110511187435657) (lf 8523817025) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282290311) (lf 102265521143866) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244511) (lf 918828887084367916) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 130856044576828) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938911371) (lf 3260709) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577771) (lf 102264245534736) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512007) (lf 113261777895476) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 747674507984289804) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3457357) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605713) (lf 954846692208443416) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 1117005965339246656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 792723705108496420) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 2483134469) (lf 17114783987) (lf 1044932977064640562) (lf 2483134469)) (node (lf 105014031999119) (lf 107212584779800) (lf 105014031999119) (lf 105014031999119)) (node (lf 1531963) (lf 100066161770526) (lf 1531963) (lf 1531963)) (node (lf 679959) (lf 116008409333780) (lf 679959) (lf 679959))) (node (node (lf 11476885643) (lf 3326211) (lf 11476885643) (lf 11476885643)) (node (lf 1908901) (lf 14228676692) (lf 1908901) (lf 1908901)) (node (lf 69823216607263) (lf 98967723868206) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321693) (lf 7674512142180183867400) (lf 6510321693) (lf 6510321693))) (node (node (lf 44531361898505) (lf 3178801) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189349391) (lf 139647641436176) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 900819985864589366) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7674728317161321299980) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813060) (lf 3539287) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92487031319406406334308386) (lf 1116979577059786780) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 112163608428616) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307497500845) (lf 107762877497404) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1006706695) (lf 8523833451) (lf 1062963868517138492) (lf 1006706695)) (node (lf 319523) (lf 139648916504604) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 112160789856286) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 116009483075620) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 95117487743115) (lf 3162383) (lf 95117487743115) (lf 95117487743115)) (node (lf 102815948431499) (lf 139648916504700) (lf 102815948431499) (lf 102815948431499)) (node (lf 1144019321196232862) (lf 900815587818078254) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1827023) (lf 882780298319200264) (lf 1827023) (lf 1827023))) (node (node (lf 114908697059465) (lf 3424567) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049777679) (lf 94568200896536) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 139650191573046) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 801718803024461838) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282159239) (lf 3195235) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299827) (lf 98960341893148) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 139651667968076) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485231) (lf 8707655926492527198244) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 40133315338247) (lf 8523800687) (lf 40133315338247) (lf 40133315338247)) (node (lf 12148056197) (lf 918841538447507508) (lf 12148056197) (lf 12148056197)) (node (lf 68723570860061) (lf 95669054717996) (lf 68723570860061) (lf 68723570860061)) (node (lf 16711950553) (lf 1071972721200316458) (lf 16711950553) (lf 16711950553))) (node (node (lf 43432789811215) (lf 3522841) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964965) (lf 711647914283483152) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 639588116927201292) (lf 876647) (lf 876647))) (node (node (lf 7674638256168252833928) (lf 3473729) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131404458746027) (lf 8264979098121896673304) (lf 131404458746027) (lf 131404458746027)) (node (lf 130305886871749) (lf 9150539925943575281722) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016103) (lf 6494001592850987663380) (lf 16712016103) (lf 16712016103))) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148056213) (lf 136347495432220) (lf 12148056213) (lf 12148056213)) (node (lf 1008921229322190992) (lf 15033401440) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16846315699) (lf 792724797909237798) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 90119) (lf 64329148440629) (lf 1044926379994873894) (lf 90119)) (node (lf 3959660571) (lf 3391859) (lf 3959660571) (lf 3959660571)) (node (lf 1499191) (lf 13690830876) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 16644014200) (lf 942163) (lf 942163))) (node (node (lf 9740205138888510980100) (lf 140204578824383) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 107214464319540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311901) (lf 7527082324569524437036) (lf 68723839311901) (lf 68723839311901)) (node (lf 9150593986187708924056) (lf 950367285326413872) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 81605370723237347941498886) (lf 3490077) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 783705504295010320) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 102266661453876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 738678309214519308) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 131404458745999) (lf 927825091357048856) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 136351925076026) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 7010555462912068419604) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 1335435) (lf 1103514964915290292) (lf 801737494722134064) (lf 1335435)) (node (lf 10551960965571011592206) (lf 3383707) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1499317) (lf 6862972508620426952734) (lf 1499317) (lf 1499317)) (node (lf 9003002018649834406084) (lf 950356287794053132) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1006739467) (lf 8120967233) (lf 1006739467) (lf 1006739467)) (node (lf 11208532105) (lf 123156241842240) (lf 11208532105) (lf 11208532105)) (node (lf 35738356146207) (lf 116559775957036) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 6493884492663606050824) (lf 2056415) (lf 2056415))) (node (node (lf 6420178585566483398790) (lf 3227943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 1116971880478670864) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 1008905280899776564) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 7674638245168773726220) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3457359) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381414416) (lf 10201563160) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028197556239) (lf 116556554731584) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 91270203015206) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 10000343173) (lf 8121131113) (lf 936853181466918972) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 10939269148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 67624059232299) (lf 8264979101420431556638) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777875) (lf 10738098236) (lf 1777875) (lf 1777875))) (node (node (lf 42333143932939) (lf 3178761) (lf 42333143932939) (lf 42333143932939)) (node (lf 1908873) (lf 123158389555296) (lf 1908873) (lf 1908873)) (node (lf 140200551866551) (lf 100067235512366) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241755165) (lf 738665109706276872) (lf 6241755165) (lf 6241755165))) (node (node (lf 44533509398537) (lf 3162419) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637904994319) (lf 837753097467166744) (lf 34637904994319) (lf 34637904994319)) (node (lf 7969930299079227113608) (lf 12214337590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 792721504877281294) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080563219) (lf 3490139) (lf 2080563219) (lf 2080563219)) (node (lf 102816619585683) (lf 1008900880973791260) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191291231262545068174) (lf 136352864600136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 134151156957244) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 9597689991) (lf 16846315707) (lf 1071986461069115452) (lf 9597689991)) (node (lf 1400995) (lf 1008913529518686238) (lf 1400995) (lf 1400995)) (node (lf 1126004372998013082) (lf 123155906297886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 91265035632678) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552835717) (lf 3457297) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695816810658) (lf 684626316519211024) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362592305) (lf 1116988373153087534) (lf 4362592305) (lf 4362592305)) (node (lf 123709890961569) (lf 1098953083654209544) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 97316510998665) (lf 3473723) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221931) (lf 783709906368053272) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1008908577555349562) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 1062927584633257998) (lf 16040911015) (lf 16040911015))) (node (node (lf 1261056275853262868) (lf 3178857) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 64325524299813) (lf 12214255644) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 136353267253326) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983726) (lf 882795691481989156) (lf 1144045712696983726) (lf 1144045712696983726))))) (node (node (node (node (lf 548875) (lf 68727329169461) (lf 792726996932493354) (lf 548875)) (node (lf 12550660251) (lf 3252619) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503578662) (lf 1117009263874179100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 116009886015530) (lf 1728659) (lf 1728659))) (node (node (lf 84122371432583) (lf 1148555359906676926) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144912193109418018) (lf 12215148598) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 68723570745373) (lf 9371756731943835041836) (lf 68723570745373) (lf 68723570745373)) (node (lf 761883) (lf 116011630624828) (lf 761883) (lf 761883))) (node (node (lf 113809185431691) (lf 3440927) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926672416781) (lf 98965710602256) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 12080119860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 1062937482385784844) (lf 1876131) (lf 1876131))) (node (node (lf 12013756563) (lf 3408201) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 83571205734424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1144016568390221882) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 882786895388966932) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 7158066364012550996100) (lf 7986896951) (lf 1044931877553012784) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 79169333723152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2039991) (lf 6862999530218191224862) (lf 2039991) (lf 2039991)) (node (lf 9003002017000365523092) (lf 116009215311886) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 9597722763) (lf 3195139) (lf 9597722763) (lf 9597722763)) (node (lf 1368201) (lf 10939760704) (lf 1368201) (lf 1368201)) (node (lf 34638576148511) (lf 11543740460) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 6493893499862860808200) (lf 2056395) (lf 2056395))) (node (node (lf 7600842271574581174406) (lf 3162411) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1062946280693907620) (lf 113259361976336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259970569) (lf 1144013269855338548) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 855760899175579660) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 783713199668314140) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 1144037459110920256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1062942981286101034) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11074117765) (lf 16712114409) (lf 1098982770468175932) (lf 11074117765)) (node (lf 123705863905425) (lf 123158389325852) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178124558541550665754) (lf 9371783745845017919518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777815) (lf 122609506451536) (lf 1777815) (lf 1777815))) (node (node (lf 42334217707533) (lf 3293449) (lf 42334217707533) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1015843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015642808479) (lf 7527109347266800336942) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 765686707470549000) (lf 14832804045) (lf 14832804045))) (node (node (lf 10035389090457605734408) (lf 3375413) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 25841409253391) (lf 6420178589958019465240) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 116560447045686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 747675607495917582) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671562903) (lf 3408225) (lf 10671562903) (lf 10671562903)) (node (lf 8929061901273753084066) (lf 837765192095219740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523156041) (lf 1144024264971616328) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 6494019616045590200356) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 10134610055) (lf 68727732084797) (lf 10134610055) (lf 10134610055)) (node (lf 10773348927599370608674) (lf 107212987924510) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738222026797) (lf 139648580960286) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973286937) (lf 950357389318963242) (lf 5973286937) (lf 5973286937))) (node (node (lf 918828891648401546) (lf 3277077) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 837748699420655632) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 116559910174766) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 8560226073697495678984) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114910844559501) (lf 3244349) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 819738699360550936) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 109963645616186) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 738678309751390228) (lf 1908841) (lf 1908841))) (node (node (lf 10805780631) (lf 3309929) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950764670996) (lf 12482723868) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 114912858284177) (lf 9150593983432754987092) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372022478413690945710) (lf 1071946878650122276) (lf 9372022478413690945710) (lf 9372022478413690945710))))) (node (node (node (node (lf 1204357) (lf 136905641320629) (lf 882798990016872490) (lf 1204357)) (node (lf 15944730714125) (lf 3219847) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282388647) (lf 16643981340) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632900) (lf 116007604027400) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 84122371432581) (lf 8523849825) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282355879) (lf 1008913531397734458) (lf 12282355879) (lf 12282355879)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 129756532932668) (lf 1007691) (lf 1007691))) (node (node (lf 96217938927759) (lf 3178789) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723149) (lf 100065222246416) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302198343) (lf 109963242962996) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 8560027917512914272268) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3375437) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 113259898847256) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 13690830912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 1071938082557100052) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 2483101701) (lf 17114800375) (lf 8707718983484380266544) (lf 2483101701)) (node (lf 105014166282391) (lf 734173610880778264) (lf 105014166282391) (lf 105014166282391)) (node (lf 16711590041) (lf 810734802667208734) (lf 16711590041) (lf 16711590041)) (node (lf 729111) (lf 116008006680590) (lf 729111) (lf 729111))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 11879620745) (lf 112163273277516) (lf 11879620745) (lf 11879620745)) (node (lf 34638307647519) (lf 810743594733699118) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 6493920521460625080328) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854093) (lf 3309867) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062946280693858444) (lf 123154966773776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614661) (lf 9150422830154240180278) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1062926485121630220) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087250813074) (lf 3539285) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 63225610018867) (lf 954849988058529820) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967751) (lf 136347764326464) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824868412175078228012) (lf 97867272781874) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 13221798021) (lf 2056315) (lf 1071964470836232252) (lf 13221798021)) (node (lf 1008894837821472912) (lf 1597468) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138001528610995) (lf 1116979577060065310) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 950352990869733412) (lf 2023623) (lf 2023623))) (node (node (lf 81000833945388945089052676) (lf 3244301) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 17046683683) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 860289795624386718) (lf 9150422825756193669166) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1040479) (lf 801715504489578504) (lf 1040479) (lf 1040479))) (node (node (lf 114908697059469) (lf 3522869) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049810447) (lf 8264852997332330070040) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1008906380411404342) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 7010528438015769264142) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159251) (lf 3514795) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 1008901980485435420) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 1008918475039309900) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538449985582) (lf 792723698397610020) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 13356032135) (lf 68727329366077) (lf 13356032135) (lf 13356032135)) (node (lf 12148121765) (lf 95668450885678) (lf 12148121765) (lf 12148121765)) (node (lf 68723570860085) (lf 6862972516317008347180) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885013) (lf 950373881993625642) (lf 16711885013) (lf 16711885013))) (node (node (lf 17043571204103) (lf 3424537) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926672416811) (lf 79173158928400) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734412161093) (lf 1008901982364893230) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 720654015100207116) (lf 843877) (lf 843877))) (node (node (lf 6493974569610265067656) (lf 3375425) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 96218744414351) (lf 819738703387082776) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 113262180548666) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361843598311496) (lf 6567779561946705330196) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14563877013) (lf 3244397) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 116553870213148) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 139652204838996) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 9003074047650059616292) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 134705544077493) (lf 1071950177185005610) (lf 1204359)) (node (lf 10478164998020038606868) (lf 3441021) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292311) (lf 6641602572536254922782) (lf 12819292311) (lf 12819292311)) (node (lf 119311307415701) (lf 936823495659749384) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 13490069641) (lf 8523620417) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 107214866972730) (lf 15503646887) (lf 15503646887)) (node (lf 69823350956091) (lf 11543248940) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 130856849883196) (lf 1810643) (lf 1810643))) (node (node (lf 113811198697611) (lf 3309861) (lf 113811198697611) (lf 113811198697611)) (node (lf 95119232770189) (lf 837748703850086416) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503843527) (lf 116560312827956) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 6494019602851450667020) (lf 1990851) (lf 1990851))) (node (node (lf 83417800140907063963435012) (lf 3490125) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 123155503644696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854107422429315212) (lf 113258019799104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 801730904363253796) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483200005) (lf 17114783975) (lf 1062947375842558002) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 1008913529116033048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638710399027) (lf 819742001921966110) (lf 34638710399027) (lf 34638710399027)) (node (lf 778263) (lf 116009483894820) (lf 778263) (lf 778263))) (node (node (lf 13624500363) (lf 3350935) (lf 13624500363) (lf 13624500363)) (node (lf 15637717129) (lf 116561319788628) (lf 15637717129) (lf 15637717129)) (node (lf 96114251527134608856891438) (lf 810743598760230958) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6241820749) (lf 792721504474628104) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398543) (lf 3211569) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026184060971) (lf 1116971880747565072) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 918834384642506806) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 8707908114877520871436) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 92487031319405306755432466) (lf 86869740339228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 918844283468480584) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307833233612) (lf 114359947362364) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 2617319431) (lf 8523833403) (lf 1071971067906097212) (lf 2617319431)) (node (lf 352291) (lf 837759151492251678) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 113260301500446) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 122606552842276) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3293455) (lf 112709673787531) (lf 112709673787531)) (node (lf 129205167038635) (lf 139651063988348) (lf 129205167038635) (lf 129205167038635)) (node (lf 1144019320927797406) (lf 918829986595995694) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2089183) (lf 936823494652952584) (lf 2089183) (lf 2089183))) (node (node (lf 97317584773263) (lf 3506487) (lf 97317584773263) (lf 97317584773263)) (node (lf 91277957943850287122169870) (lf 9371720692151699734552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8634004080183119200394) (lf 1116992771468492854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 855761998687207438) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 3228003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 12080021532) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1117004866096398412) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 9002803831672416895012) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 40133852209159) (lf 8523800639) (lf 40133852209159) (lf 40133852209159)) (node (lf 15369412773) (lf 954870335466537012) (lf 15369412773) (lf 15369412773)) (node (lf 35738221977629) (lf 783720901484331052) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101272217) (lf 1098994318964588586) (lf 15101272217) (lf 15101272217))) (node (node (lf 43433863553039) (lf 3375389) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538124898317) (lf 6641602564839673528336) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115943859833552900) (lf 1116988373421981742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 7674485122781442850828) (lf 942183) (lf 942183))) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 102264782405656) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 954865383906115642) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 747678906030800916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269787) (lf 3244399) (lf 1269787) (lf 1269787)) (node (lf 16443154597) (lf 8322023452) (lf 16443154597) (lf 16443154597)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056519836713138) (lf 801731997163995174) (lf 9224480056519836713138) (lf 9224480056519836713138)))))))
set_option maxRecDepth 524288 in
private def p33977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7475e8ef521f63bac3128829087206f287dc98507ae1cac382878911a613fc3088ec303e606f2469c5610f7d0a0687f82bd1dde0a947668755223e2f1476c83d7056a3b54131912f002e00c402780570502014c7558eeb1d7a13b439591251da243f487d88d3076e24cc2b0856d116a3bc44ef87050f121f1a892d123224a3baa897cbc51db20f5c13182870e923bd41ee8edea25b2504147912b916a249a894c263050e1d2c7758745224b3bc4755859b0ada328a4f2d1130f1a24e438288bf13c943fe1eb82b51daa098c177912521fe3b42892c2ef07ae0ad476a8263224a0a1c893c7451de20c3476f512585de0ad476a804f05023aac1878ef122471e6c3e0512185de0ad476a8263002a02cc1438eab0e8a0c3c778511f856a446415290bea23b1ed488dc5610ada42a4775511986720ad476a8263054a3b341a283431de63acc3d080b905d20c8488bcedf1daa13a47788edf222b21d46d9510583e63b0a869c4f100e6170c3b28522978b0f5c1318bc51d7a014c88282870e1641c40c583d721a5444e3c682d0a22310547745105978a3af41eb82b504c6441476882a5057a440c76690bf1dde101c880875520e224bc3fc88ad1dea279c394910f8ee2211476181f3087544363df87970f321ad2880c2ef056a440476a51039da20bbc15a91031da944165e28ebd0316014c1eb8263220a434c1e651059dbe0bbc0c58053056a3b54131845305ba3ba427191050e3e00bc02d82a5057a3b3477783410eaa0a441d091099246285449e51058316014c1eb826320e2434e21681b2978b0f5c15a8ed521a63b445e282ef06420c7c13d8edf1de23aac10c83e91dea0a9415e87f91d9a3bbc3aa8727220a114c774834109c60e844a088b513d61dc44228822a20b1fe476f82b51daa098c1e784151dd2138c5f44bc5978a1d2477a83e91dbd2f161eb8263050e005400b8bc507a61c641754bc584c60f5c1439105009e3aac15a8ed508a63ba476f821909c62f12882c04f1d560ad476a830b1dbd434e1eb82b51daa098c88290d321ff0bd417b8eab1de2013c3a28286a1a70f5c87f8407220a0af477782cb056a0a9485f8ecd1daa098c884870b0e8a1d2c14090d307a23bc47758561004a1e342b682d11d5624bc07688ad0266442e49e83a2a2130f5c8848ef50e521d541318287002e00c4027805707a23aac775871909da234c2b0856d0f8e3bc2884c2630e921fe4143801707a1441616583d7056a0bbc13d82a5057a3b3485f8eef0eaa4414778878d0e4e0b4449788ad13ce27cc3b89089108a202c883cef50ff2208a882c2ef056a3b541958edf1d5643ec49788ad127a13a41d050ff85960ad476a90ff05de440e15282bd1d9a42fc7778755051e24944588931220343ec1688eab0f1a0cac77850ff87ae43f616582b51daa098c15282bd1d9a42fc7778755051e2494458893121f63aac02782870e8a3bc43c682f705a143ee05482f5059d43e649290f7942e24c287ac183077543661a68ed106720d6c1ac90d8a1e7086405482ff09220b3c875896ca1e313bc02b874b0a1d43be30886151dd643b627780570e96144245dc8bb11e143ae50a892e8f871e6c3e150e9924a285c4a445a182d63b0a2cdc5a10d42166a873c01f0a3a06e4341854c91b7272c46d50e58ff20f4a871c9f721c3283c48d50df8e6200fc13a50dd8f4a02fc17548d38152234c4568923125e0a3c1678407076a10f41e68ed891a7234c4c280db033a13fa86dc343068a43667598ef321af02e486ac7a105d1434e39287451de21e3416887b5125e28544f947c9879a0f3c00b870b050d1f163e287090f91434612f8061069e0a42867c8e1219b289c48550cb8eb61e1a6e8c73d0f0d04be322890f142626ea096c12d003a04ba6e0cc6b167203f46f34dbd9d923b7c1f28ebc967f2cfc6e88b2d0b9e2cba59fcb2b1b7a174c6e04b35912a228c6da4b1196222cd44078b3e9ba317742eb8dd0a18f211c86350c980be1d541484eed89da010c27f84fb1dda14a430a8ebc9ddb3bd42948eeca18f21c470350c5817e1ad2861c0b90f360bb2860c6db0dd6222c35785c498ef0bcc2218c76932728144c950bf9d9a3b5419d8ed0a17b1b6c33d85f90ddd42ee1cd8b64a1731b6c30486730cb942de36d867d0de142d636d85e90aae171a859c0b3063603a22a0c379216114e62a085390cb942c63d087e8a15f1e8c17450ad88d221a643488670e4542ae106802e8a9f1d5414945498a9e192c2a450a989de18943a38512a14f1ca442387748f3b1e7c3ce86b48ef328744d747778ef21bdc3bb40c1841a0302852c6c30c320874851c9b11426240a850c901143a273a84fc5530ae1427636f865d110a1ad284dc67b0db617b484b86a10dd9426636e85190aae179c2e350978a32425636d85ed0b8d424e432888ea1231b6c2f986cd0dd9423e36f884110ca224c1bf8466a11b21943fe83d28fdb1e8417647eb8fda1c443f5508b9216289c47944dd90821372515c91313ae28aa231c20708ea113a230c4630d661182844c78d0f65421e0ea820b048d42161c282a0a1071cec3c350818db2080483c507f841e090283ec3b5082141ee1da846d07d941e62519077839608a205ac0b1016a1ad283ac71d0e12014c143507384be0d5422082d0a0e3062c1e8506f84b609c2836c04d01d5) (ReplayFast.packedGroup 6 0xeec768825f05020ad41dc8ed495ff0eec15a90bf150522ae4558010950743bc1408c7507763b4415a8ed507e23b7c63b8ed894fb0ddc03882e90e220a82539c873092528c61a483a093cb3aac8778281056a3b547598179026e2bfa4a3ceab1de213bc775859b0ada29f2475c21108c90eee87782b51daa098c15282bd1d9a3bbc12e8755077610f44f289470f4229cc18f8edf1d5623ac176837d06fe3ba475984e300c204dc1488923142a24f41cf48eb94e60c7c4a387a114620a9476682db017223aa539c9470f4228c41dd843d21de098c1758015016644a24a3c2a51d9a097415e8eef21de3bcc4a3827707fe0fc476f8ef51db21ca43f98a310f363bc443b8a73224928c676f83bb07e23b6421f8ee907fa3af40c18277087a0af477782a51d9a1d5412e90ef056a3b5413182e705d6449c1bd80a50166249475981791d5622c40308137146200ec4f0c8af0021251e877828119160ad476a8ef307760a04190831f1dbe3bc44a38eab13c23b6421f8ee906f63acc0bc8137161d278614082bd1dde0ad476a8a830e4e10f41528ecd04ba43bc13189e108e6138c8928ee90fe210541e749e18502343a45bc7f91de90eee1dd8ed907e222dc4a383bb1db20fc414089e105b2341a4f0c3bb1db20fc48778281191522de1dd8ed907e20af477782a51d9a1d5412e90ef056a3b544f08eb300c20d0c1488923115a24f445b837d1dd22f1676f8b0389c60e8253ac7450f8122de45b831f11d527861f882a51d9a0a0415a8ed504c602e41bf87ed08a63ba41a08cbc928f0ad476a82a51d9a0a047798345197923ae7558281056a3b547598179026e0d0c581454f84723b0a1ddc2bd1dde0a94766854f0dce1d541dd88ad1246449c87d88b7a1de0a0415a8ed504c6436c63a43bb8a9e1b9c87782810776322a373c2a51d9a097414083ff07fa3bd475e87f303060efa1ddc9e7054a3b341dd8407057a3bbc3aa828106420c7c13b8edf1de23aac3938771108a23ac5e28ebc8777153c15e8eef054a3b343aa825d21de0a0413183bd21ea0eec37d87010fe63af40048ef500a6100c1498749050e248c190831f115a3bc475589f32239153e15e8eef054a3b343aa825d056a3b544a488b1124a153c774834108120a3a2a7c2a51d9a0af47778755129222c4492912704ba0ad476a82631c3a388445b8407085a107c210828f0a9e27941a1834500b6116c22c84c51d663bcc05c87a1024e04c417485c10b860c7c35a865d02fa1b9c12948b7854a3b3415e8eef0eaa25244588925224e0ad476a8263116e0d0c1a28eb31de602e43d090fb05d123ae4758183043200ec0cf81e1087522de1528ecd057a3bbc3aa8949116224948938947115a24f41d9825d21de0a0415a8ed504c63874148805b00c23acc05c88b71dea0ffc65a8a7518ea116413c8321005e3bc43938bc507460644099896d847a049a45bc2a51d9a2524458892504ba0af477787550522018475980b90016449c4a688b713c2251c45689f312da24f48778281056a3b5413187290fe61c143c482e906420c7c76f8ef11d5621dc24a87b9019a0e8a893c25d06720a3c148840900c23ba41bd8eb2a1df0ad476a912705de0ad476a82631dbe0c2c755804f050e43bc1ff8ef4a1df0bbc76f82b51daa0c3477882f31da21e6c131830b1d56013c14380b305d610f489b8eeb22720a0439982a5057a0fc41fe8ecd0a923b6475e825d21de1fcc0c183bf128e22b44758a090346123c409513980820ff475e5137809e164c07851358f461ad2899d109074944c630886151dd644be277912d8b26144a2c7c4ed0e66185427f457d8b1e15f435a4a0d942a251a461c8c311f922ee40981a31176283288fc8130ac2447a892c78b0e9e1ecc38289f3142a276a890c3831dd1447e30886150a263baa88dc0730cb944662778512a22f01dc32e510f91aa41d650b893e93cb0ce415a8ed504c60d141a18ef31d6602e43f643b989d243ca140d10f13ca0a0421e83d704c60ee43a48287002e014c8728ebd1db20f6c76f43b9a21e279414082631dea0ee476c8edf22320fa476890751d790ee615e8eef0e520a947668755221e279414083d7056a098c1dc83b507c63af402982870e8a1d2c7788eeb09da41d476890bf0f1a0a3c3828925142e277283ac3d720ea014c4f28281087a098c17580b3224244a23e4c2630f91443e4f2828104c6443c76891171db23b7c88cc43d07ae11047748415079e0f343fc818b1dea0fa475e5117a21e3b444f282810887110c76f510f84f20bbc4f2828106420c7c7788edf1d5611dc8878ed907b644641ee83b51d7a3bd415282bd22363b347778755051e1c9c49687b9117f22fc4fc510f93ca0a04236843d07ae0ad476a8263222e062c75e83e91dea1fe415282bd079e3b347778407082a443a88bc9e5050211b421e83d7056a3b5413183cd080e0a9415e84151d9a3bbc887cee90eaa0d0489683a0a1ff285449149e584ba0a9476642818502279487dc32121f543f614880611d6543ee15a9116978b279c88749e5850243fc15e8eef054a3b343aa911f178a3b64768910322020edc49888b1124a0a4400590fb1de21c9c4f250fb854a3b3415e8eef0eaa447c1408ed1220224c445889250522002c0008933116a277c49788ad178a3b6488183b704f209ec1eb8edf07b6)) (q (ReplayFast.packedGroup 6 0x3acc6418edf065e44c4409847d0345320e63a83871dd212646414c8180163b2417782f105d63b4260fc00b1d92307c63bc3051dbd307e21e800b1d923af401f825b05a23b442298ee91dbe36f42718a8304d9234e0058ec903163af401f892f12463b3476a825b0df21bf41478291000e018475988d3087a279476884531dd23b7c6de830509c609cc541c919142e24fc1d049e584b60bc416748d38016062c75e818d004a3b5413483cf0e161c4c3fe87fb0ff23bd44f28ef111a60b224f2c7890f1a27944f5c2ed1da1234e0058ec907d61e2470e8e2111a60bb476887911de61fa42e1865d10a61e1c29c86751dd6185465d48d380163b2401f825b0df209cc48d8a0f11ae1e2471088d31da21e441788ef3059e0e1c77484990962223468a48d380163b2401f82eb06460bbc7558edf0432234c06d49e58f1a1e2c768837f1de522c60058ec904b6101c20b828f1d99110e054800b1d923ba412d8443059e110476f4443922e002c764803d04b6110c13648af87ea10640c683d08887110c76689311162249448b800b1d9200f477488af1de2252e398906e915f0f5c0058ec904b6252c77a874120de1bdc396828f1dde10244578ed893bf19d432e494b80163b241f38ede9183015445ac625037522be3fc88ad909e208a3e4c25b04d9110e22182b11ddd1c0e31288288887245c0058ec9007a096c396844304e91b9e02a90a888870f5c132800b1d923b7c6de83d907ce3b6477a84170ff241c2005c2a500150eee169800f0e090ee650789ea85031e543e0427984260844017400b87763b4412f90ef05020ad476a8e1f1d9a42fc15e8eef0eaa110c1d983f104f23b7c1dc84e31dd210540058c7519021f2421e84c909960b4460f8c8f1262072c41888b1082224944ae90d11182243c116400b9dbe43bc1dd8ed11d9a0ad485f82bd1dde1d5413c88d5115a27cc4f3844307e209ec005832b1de21c9c3d9877110ee2114883400b9dbe0ad476a83b91d86138c77490ef07763b4476690bf057a3bbc3aa827911aa22b449e800b04be3aac05482d3126222c449289fd0522434402d8eb304721b9c77983a30faa04cc2d181288dcf3b3415e8eef0eaa0eec76882b5217e097c87782791d5602a41698931116224948688eb31daa3b7c1dc84e31dd20e1c37343b9a1de0eec7688ecd056a42fc15e8eef0eaa09e446a88ad127a0e8476a427988860fc41dd82b5217e43bc1408ed504f231d44ef8ee909ce320a13cc3bb1da21e44779878d1de21c0c2218ecd057a3bbc3aa82b5217e097c1958edf1d5602a437382791dd20e1c759806121a2249487a88b102fe062c45783b884f309e422183f11d9a0af4777875500160eec15a90bf1da2097c1408ed504c611042719101220643cc49884071d7a22c40c59071124a1c7c148805b005d1b9e76f844307e20eec15a90bf05023b542748cb688873b3415e8eef0eaa0eec15a90bf1da2097c1408ed9088624c449988b1116a24944a5828f0522434420480091d663ba437387010f220efc779843d070e436c54146e79d9a3b641dd8ed104be0ad485f82bd1dde1d5422189311162249414784091dd24344759829100b627f449788ad127a002c8778ed50dce279486d46e7888624cc45a894b07760ad485f90ef050231dc63a8a83087a1b9a63bcecd07763b4412f82b5217e0af47778755088624c44588925051e102477490d11d660a4402d89fd125e22b449e800b21de3b544f2c3871de60e8c3ea81330b46153c09444439d9a0af4777875507760ad485f8ed121de0a0422189e493bf0eec76882630f1a1e447788ef30e8a277a4f2c25f05a20b3c3808007001a0a4487483be93bf0a1c1c3804f13c9235612f8923125e0a4400382d28df7285c46a43b9802200ec75e400b8df60ee476c800b004a00541dd82b5217e3b34768825f04c60af41f88eef050e1d54385828f080e0f4237dc3b91db2002c052801507760ad485f8ed104be43bc1318925116224c4169878d1de21d141f88286877302941dd82b5217e3b4412f90ef07722494458893108860b3a1dcc0a521f6002c1dc801507760ad485f8ecd1da2097c877828104c60a3c14890d1080e10240048eb31dd204741c38ef30f220b4c4988933116222d44fe894b0fa621ec26d843d077e1b9c3f982870e923bd2005cecd18ee0eec15a90bf00163b644ef8933116a252c49888b113fa249449788ad13ce24f41dc8ecd1da2097c87782811daa0a3c14890d1080e10240048eb31dd2047415e83871dde3bcc3c887d3074221ec26d843d077e1bec44e877093bf0eec768825f08864402005c0a507760ad485f8ecd1da2097c87790fb00163bc4199878d015e0b4c7598867926644ac868400ba1f63b7c13b827b0772029401283bb056a42fc7668ed104be43bc1318e1d1c4243d4147829121a2101c0058eb3079a0f4405b843d10ce119c38c87f10ff20b3c1c38ef512663bcc45a879113be1c143998eeb0afa1efa87ac27707763b4412f8263124a22c449890f4a1f731dc76650f5a20210f4220911107990ee61dd82b5217e0a041dc82771979436e13b83bb056a42fc1408cbc996b1e4477943b99d9a0ee463bc755057a3bba57fc8771de10ee605283bb1da2097c87782b5217e2bfc21e82cf126222c4492828118ea3b348688eb3015e0ff475e8edf1d56) (ReplayFast.packedGroup 6 0x144c28885610a4a036c3ba800f10061c12223c6151dd618443aa821900163b2412d8735007e09d448d8a0f11ae246450b89e9122e2854491844701b615842868525214d0eee1fa8ef507ae0fcc75e8edf02120d1c16183ba888f002c764825b014a001c05482911da20ce4176444586360baa1ddc8471ddd0e7e28e802e868f1fc40058ec904b61cd401f8275123a28045058873102107de276861509f9042676a8445082e042421e83bb0672111c76881f715fe002c76487130ece1d847798eef0e5a0e7a0fbc43d1c3a3884009801f00ee01d403883471d661fec3fc83c50cba07dc77a44479daa111408483bb0672234a1ddc43d082e09a40058ec907760d1c15082b10ece3bbc779872d073e3b442298edf1dd20c141a488b4873f09a40058ec904b60bc419f879105a224cc507891b04de09c41eb803f20e23af21a3c43d082e09a40058ec90026007400f807107a23acc1eb83f51dbe3bd422389171232246c50a8a17141e24bc49f896f068e3b4419e80ab13c90d1e0058ec9060a114c774834709c6307c1cf8ef1026604dc755832301d10eee21e841704d2387471087130e320f2c3fd87f9078a0a8477a8013003a01dc03a80710cba3acc0fb8ed105d2114c1778edf1dd20d1c45a41f780163b2439a825b067a0bc405582cf1266283c48d826f07d63af40fb81b28213111420b8ed504d2002c764825b0c2622c445789eb19020bb47688c830e261fc43fc82a11dea007c02d807105621cd41e68eb31dde0f5c055826f1dbe245c50a892f11ba276c4f283bb08823bcc77484d70fd208942d18108990722c4134841713d60bb47688c810c260f5400f8edf0542111c3a68767122e3bcc50a879113f622d43e98ee910f613624f5c2690e221c64150801f07a922be76a8445082e184c65d8c8300e23acc76f8447122e285449788af13d63b4265dced5088a22c420b861304d2002c764825b0e221c4c3b08c81079e3bbc4f583d70e5a3b441378edf116a245c7748a15070224bc75988af815622ba641ced5088a105c30989eb1da22bfe57f8ede87771e443a783ba95ff002c76482f1082e09a42238917142a24bc45780ab1d6642141c08ef31dd22a0e3c8907293d73b5422284170c26234e0058ec906ea3ba476f8305116b111c2718a829163105c309826900163b2400e8025014a0f341ea83f30e263af476f82a1007e0c14223891712362854507892f11ae22bc768837701663acc755821914e522be0058ec9060a096c16989e50f2211048908ef28c2709a419c86130dff007401282a10e260f52309c33904d2184c150801f00e20f547598719067a27aa309c3390e221d9c1768ef3067e3b42222ced504d23b342228339068642fc1a283411d663bcc77480b90f42114c17644459daa111450a8917088e3b7a29cc8ad1ddd111e0058ec904b60c142238ef507ea14e4778873104de09c46de80310086062c45a8eea8a7309a43fc88af07ea002c764825b1c3a38843a0849104da09c46de87370e5a41c47758eef083613bc02a86250a721442248c74100163b240188043007e00f47758ebd1d5613bc312912c888f096c39a83e704dd11167668ed5076609a40058ec904b6248c49788b111a60f5c1f983f51d7a3b7c77a803f060a09b448d8a0f13ee124457f8ed11906111c2208445197621cc0058ec904b600fc136891d1402282c39a8e1f1c361bfc16986fd0e021e4c14782911022204c031882d0c26104434e895b143a270237fc00b1d921cd412d800701520a4475586ff0eaa204c77786150e723bac02891309977002c76487351daa0c14581cef110ee422257fc00b1d92096c76a8edf060a00fc136891b141e27dc39a8b030f421e6c57f90da9607002c764825b1daa3b7c182803f04da246c50788d71232285c49f90ef1d5608645398eb301720bac65d8b031dd143be0058ec904b63b54182803f04da24745008a0b1236283c4fb8919142e24fc39a80b305d60bb41918ef110ee436c1be837f1dd23acc2718061073e0a4409986fd0dfe1edc40985610c2a03ac0288eeaa1b73bc477990c38f161eca65dc00b1d923b5476f8305007e030c10c833714e63acc1bd90c294e7029c09b80d48923002c764825b1daa0c1475e803f04da246c507896f1dea24bc766843d183e320c7788ed10f3612444b8c739059122c64b8892f124609a40058ec904b6101c4588415051a1d3437e87571dd2001c0308ef31d6629cc1698ed10f420dfc05c82ed087a3b7c27184bf10f61f9a539c00b18ee3b22469cecd1daa09a40058ec911a60f341e887f91dea31dc0058ec90e6a10f412d8c831da2114c7748edf09c60f9c137891b141e25bc5394c83925e248c16882cf0dfa001c1484491887a114c77484e3092208643e083231d55307e21e800b1d92096c8898ed108a63ba476f84e310ee124a469c92f1d9a3b54134800b1d92096c0128017005a05fc0c7818b1d7a00fc4698c1f079e1c2c38c87f10ffa1fe477a873507d609cc48d891d141e28044fb88ef1416320464182eb19763b7a68ac5610f6932ee0058ec907d61cd465d8ef110ee447c3db4cbb80163b241f5803f1c3a38841918eab0432068c30886151dd632de2be85129907002c764803f04b60fac39a8273123a280450588ef125e248c76888d505a20b4c3ab8007015202ac779828d1d56))) (q (q (ReplayFast.packedGroup 6 0x1c3db88138dfa0a522d0c0550375153e0058ec9007a3bc43988edf0c220eec77586251dea0f9c43b8cbe8927002c76480a5001e0f1c1e08493007a0d1c75544939dbe002c764831312950eee276856d09fd0d1e026910503650b5602683ba831f1cec45640a580163b242d08ef1014a0c4c76f40a59dbe002c76480a51d5600f42d08ef1031e2c0c77a8735001e10f4134825b116e21dc13a891b123a283c500896f1416125410c88031d7a18441f990710fe2204a052c5a11de2002c764818f16063bd439a800f087a042412d849306363b7c76888b710ee1e346418275122e246c50a8a0f125e27dc88982d50f6e0ce41a380a5015615847748eb302aa03ac009854f024d320e2d08ef10212124c18d8ed10f1a063c5818ef51dbe22dc0058ec90e6a003c21e825b00060b544998a0f123609ba249c5a11de2063c5818ef500163b24249803f1d7a0fcc76f88b715ff21dc6464493831e2bfc2d08ef100163b240c78b031dea1cd4007843d04b609d448d8a0f12de320c76884531dbe3ba443b84e50925320e48b8a15125e1684778800b1d92003c21e810904b61e3488982d5067202ac75981550761279687589168b43002c764818f16063bd439a800f087a042412d89e50b42084c22e820f08aa3b7c7688ee9116e0be41a38c8304ea245c50a892f15060b3c77980a901563aac759832902aa0dcc0748cb78026049a641c00b1d9200c4021803d1dd63aac2c9832901e12c0e13483f50ff20f424f2c18f001e10f4084826900163b2412d87970ffa117c22b83d11dbe3b4477483d707e60fd417c8ebd1dea00fc39a8275122e247c50a89cb125e262458183291d5627941a382ce9607002c7648ef50e6a1f043e287430e7215847758eed1ddd16860c7810904d2002c7648e1d1c4216842b0857d07963bac75587370086279460f8b031dbe307c0058ec900861cdc276818f04b622dc40182750c22247c27f8c819396262260fc00b1d920c4476f4b0380163b2412d80db11ae283c48d827515ff22dc76f49e5814a02a40538ed11d660c743cd88f186ca0ba2401c2191d7a3b0c1f981f3036d16860c7800f087a04240058ec904b61f14177831d06523b7c2338ed11d5600f405485a1059e0b543c487751dde14e448d8a0f12de0aac1d78ecd069e3acc40188b7092a086475e8ec30472234e0f98250916f09a40058ec907ae0f9c45b83d090071efc3a088731de91dd639c87be8b43002c764803d1266283c48d85391dde0b0c0844581a1fe245a29cc00b1d92111e396906e87771684079418f804a005c0c783bb1dbe0bbc007800b1d923874710831105f20c4c7558ed11de2117c07883cb8b02165435a43bb8016062c75e800f07960f0c0c7817f005a005c012810904d23b7c6de84471de214e41dd8ef50e82184e0058ec9007e096c4118827109e184477781a30e5a23c413a89cb123d0eee0058ec9007e096c39a8275123a280447781a3033e184430a83bb03c23bac3cb843b0e86144439186810586146c2a6453984323b0c755816b065203a2223c18b001636f4764825b1d7a437c48d8a0f12de27dc76f800b1d921cc4007843d10ea124c84484e51da2114c77443bb9c3a388430886151dd61d0c65b4347869a06861558ecc801f3b7c084800b1d92003c1348447079e1fe477a83cd03163af41f583bb068e211412d8735007e09d448e8a0111de063c0bf8613087608640f08eab10060682223c4171d9a105477484070776003c084826900163b2476f88d31dea1fe4872802503163af46de803f088e14e40058ec904b61cb43aa82750eea285448b48d39dbe1054774800f00163b241f388d317b62f742398be291a73b7c0058ec907ce1394682847d1a2522d60c5804d03651dd60058ec904b6248c497828f08820ce41ad8ed10fda3bca223c00b1d92096c38487250e7609d477789170eaa28544918447051e0d3476846138776003c084826900163b2412d83cf079a1c2c38f87f9002e05fc0c58ef51d7a1cd401f83eb04ea246448e8a17140227a447781a3033e184430a81e11dd610ec288884505860aac2928eef1d9a1d543ba43bb80163b24134810907763b4417c8ede87773b7c0058ec906220c4c1dd8eaa801f0424134800b1d923b7c007831105f20c4c7558ed107773bc4059879b0889003e0058ec907ea3bd439a83f31d7a00fc76f83d7021209a412d8275122e2854491892f0776003c30983d5080e105420b8ee91d9a1104768831b0166111417290d90f4222c61b28ef31d661d5c457c061052911061a6844105a20b3c37e80070529184e0058ec904b61cd41eb803f04ea246c50789f7004a005c761816b216603a40758ed10652184a401c02d002e009470e8e210c22185477588af10063b42457c31b088a437438487a30a26164435a48038c2a3bac0058ec904b61cd401f82751236283c4fb88030e862c0a401c6151dd61844016801700163b2439a85132262184e2b08ef110ee1e343db400f801e3aaa223c26900163b2412d844705da009405c83d51d66101c0308292888f002c764825b06720d9487e400f87e63af476f82190776002c764825b07ea3bd439a83d7007e09d448e8a0111de246c50788d71232285c4f48917142a276c084826905860aac2138eef1d9a0f543aa8017005a05fc0d186110c2a3bac22387090f12) (ReplayFast.packedGroup 6 0xef48748294831f002c76482cf031e1c943988ef1051e0c74891428f859e063c0848ee90672002476c800b1d923b441b68eb306d63b341c984091266283c147439382123ba40048ed908920ce41dd8ede851f1bdc12d8927051d0db6084836d00163b24167818f0e5a3bbc07a82ad07250db6167818f0dee0424774833900123b640058ec904b60d9c1b683731da23b34759844908120184055829521f20b5a167c1091dd20ce40048ed900163b2412d87890dfa124476684090a9e3bcc1b3837309263b447598ef1089201840558741052a249450b8931059e164e17787c08a9f002476c81091dd2153c2bec43f1dbd153e19c800b1d92096c2488ecd0dfa002476c81091dd210243c88ed106ca3acc0308295124a285c4a487010a720ef2248c36106da32d4768418f82123ba40048ed9031e124420481a089230424774833900123b640058ec904b61244779836706da0dcc7688ecd1d66112403080ab05ae24cc5078927051912463ab874f1d9a0ab4777418f831e3bc424984911de5124e0848ee90672002476c800b1d92096c1b3836d06e63b447668eb309261024030893322560a52248c18f1de20424774833900123b640058ec904b6124450b893109263b441b283611d663b34030840904ea0a52249c25b08920bf4889449182123ba419c89fd07f722043e94275924e220450789ff0fa5063e24881091dd20ce40048ed900163b2412d8edf07b209d417c8ed106ca0d847598ecd00c210240c7427580123b640058ec907b20424774843f0672096c13a8917142a248c49782d109263b447668365081222bc7594369852a001c16b410980123b640058ec904b60424766836906ea0e0c1c08ed51da23bcc75982f10f22106c4998939141e25d448d89f904da0f5c1ef83e11d7a3bd41fd87250e6e1cb47758eef0c4a213c41443fb80123b640058ec904da0f8477a83df1d7a096c1388031008612447758ef11a2a42a2084cedf0a9e3b440048ed900163b241ec82f90a9e3b440058ec904da0fec48b8eb3142a0e1c0848ef28a9f002476c800b1d920d8c1be8ed51de61d5c8938923142a245c63b80091db2002c764826d0a730f6476f426d80163b2412d826d04de00c4021803f007a1cc439a8eeb1d7a3aac7788ef50b2642a2289d0751231110e3b08442892b0d8c3cd82e681e709a437f40ef81de0054079449386720d841dd8ed0888701c415042dd84d20b72220c747104504263c8810888371e441ab80ab05a50fee030834f04b60fec14886f70dfa09bc4f282d487f7096c4918925142a285c48b893104de1be416a43478c96193486042dd83160fec87242d581560d3c169410986a21d5c46a40db8eae1f4a052c6cb0c55003e05c88f080133b7c05284171d9a1054774800f078e0f241e08407021209a40058ec904b6036c75e8dbd007e106c76882d500120bbc60f831321b23aac77880b30f360ba41b383651de63acc3ab8061031f0a544918a15122e09ca004c41b1da2002c6de8ebd1dbe10f4764825b068e245c48d8a15141e248c4b780091dea063c86c8c7506ce22c20c7c31d06363bc4755887704321252004cebd00163b2412d818f1dde1d54147829321b2016c004831d06360b747558947005e086402c87470c250b560058ec90e6a1cb416a434780163b2475e803f1b7a096c1a3441b80163b2475e803f1b7a3b7c12d82f90882285448b834784ea14e439a82d59dde063c77a40db9dbe029420b8ecd082a3ba4203810900163b2412d80db05aa0bbc18e83291da23aac1a68441142a110a16ac0db1dbe003c0058ec91c3a38841a38eeb08363b4417c8e211c3a042400780db068e3bac20d8ed1014a105c76684151dd23b7c203800b1d92096c2208a15122e0b5429c88ac85ab002c764803d1d56164c16a441b8e86117422f879b0afa1f1a1a3cedf014a105c76684151dd2101c0058ec904b61cdc02183471da20be420d8917142a1106491892f0881106e005906f1d910eee0058ec905f2096c54182cf1de602ac1b98eb2868f09a405284171d9a105406d800f0782101c0848e1d1c42117422f8347183e3aac1e582d4868f3ba486c8edf068e31d463c848118fd0d1e0058ec900861cdc12d836706ca3bcc759875700c20a544918a15122e09c206dcedf014a105c76684151dd2003c1e383c1080e0424134800b1d92096c77887310626124c48b891b142a283c491892f13ee0d1c2208eab1da2036c86c83bb1dd6166c2b68c7b193a321c1b384811de61e2c3db43bb8b423b7c0058ec91de20c4c3128ef507ce2bfa06dc00b1d9209a400780a50782106420a83c7082e3b347788493122e285449183471d5600f412d84071dbe0c4c4978ee908823b4448f89cb13121cc420d8e1d1c420b742a783591d66036c30883bb1dd613bc02a861f223600ba06dc00b1d92096c05284071dbe0c4c2498917142a24bc20b8ecd082a3ba449184411da2003c16e826902120f041e383471d56246c50788d71006036c2b0856d1dd613bc02a85130a1a00bc39e90e681b7002c764803d04b6036c00382930eaa22b61618eee8a9f002c764825b014a101c76f8ef10626124c48b8a15125e105c76684151dd2248c2208ed1001e0b641e083c7068e3aac01e891f1396262448d8a0f11ae27dc398854f10061684775859b0ada337c65c80db0902)) (q (ReplayFast.packedGroup 6 0x1daa65fc6db197d2bfe1348afe8b1f01042c7444384ca110a20dc25f0835003e133800e8777099c1dd50e584d243922a0c7670a8142be13390aea1271b7c849508d84d242323f6c2670fd90a1e13182868a1713bc285451189de14423ffc60d0ffd064630781908543099415042e584ce0b92379c6db0de51bc636d86f08ddf1b6c37746ed8db61bb2317c6090c5d18a630486288c5b1824316455f89e6157a286c4ef0a19143e277850e8b8f1b742e346f58db61bd2291c4f10a450bb613382ec85cf099c17342eb84ce0baa174c26705d1172636e85c88b8b1b742e245cb8dba172a449c6df1125222e36f888a911f1b7c44743d384d20f4a1eac26907a90f4613483d0879b09a41e643cf84d20f3a838c26920e109163708244847f1b8411f42418dc20902121c6e10485223636f888c91231b7c44850898cf644fa262c4c5211131fe41e8c7ea12319ec84850878dc2421a8a6c1cd03f9091e3708246a297146c32e5149844e1a642d551478a3217bc2a64cb9803e06e2249c66b0da607a465c8492a28b155c2ce5143838a104a3b5c83f0ed5450636e85190cb90836370820c9d1b1854746513f8db61b342f986eea1bf1b24103847d043d3bc628b90de935f26bc50e88f503c52846407913e933f275c4cf48498ce220247788a1110913bc633886c91de144fe364848d21f944f60e78e1ca27728940f151398d9a17a42cb5137849623ea2a7c6db0496153a898c5f704a144b636c81c1045144a636181991505449e0c981e29323284c4c846198c0a066454190a30c3124be0668f249227244c49784eaa20b441427548fd91fa14cc4c189949213260c48451258d8606640f18a1b1505448648188f703c5447e42f84b108c5063e37084d3031d4476071802ea237181430c5113819a0882888c6c3220f066440151058dfe25e2881c5170a6944064d088e0a0e71b1c83947b78d861eda87ec19d0f6d43ee0ce821e917300444e588b8a1eb07040f350f38426156c35a50ef8326087a83bc6d9097641da136c6df04d943a636c84b720ed439e37f88e2a1bf078c29a899311f126d64eb89b491d3260c47448e591ee23924d0ca271341248e02280e883d7099c49141e383d618dc0f149318c0a1b0c333893103d53b4636d824b1da11a3634d868d043d437647b897aa1b718dc31a8412a1b31814332819d101a1b0c30d46278c12189a86bc0cd0ba6052a248c6090921435636f88371119423e420908f18f1430608b82589c43199c710493b940a24ea315c6090c5542fe09a8220a1531b240cb8e1b214f286c0f3508f90ca131c107908908ce423c86b4ef18c0a0664778508b836206a401750898dc2076c1078246a0ff1d243915075840e11d40cb821ea0e7033410e4ef58aae1ad2779c6c3033207044014ef19012186a47dc6e111f53bbe3648671101225ba776c6db1da13bae2dd812c94231de4508408f812e023c0174ee988223b662278ed592b6258e50e896292b3289c4ac4ed18cfe1bc2766c7dd1d853b2628b89b9944e26e43224ec3907a20fc391498193062602514ca29134f28144d34ebd833220244014eb3810607a2710c19903cd387e416907c88c70ed42314e1d8dc2133483f462b835e18aa70dc1971b7b123410f4d1581060792334c6690bc21b92052c609014924564c18914997f1b342fb86ee9977243c208895d9426257265cc9d111ef284c47b4cb5901e200a64ec839106a1c8a49ac64511e6289c4dc490b926a242a643c86310c21c8a641c02501e131fe30688610ffd31ee1ab903298f31b7c43284cd112531de30486cf0c5531d6304862a8c4f14043134c1f8e721f025e2c6090c4d27564eb89d49607070433381e695ff062c1e64a83840e11c410f4a25843e286e37f88f4941708040e085a1045127f684581e693f3070445849e58fba1f8439149b1810614ca4c4c81710361c8a4b7c1990f6f18143db494d8e76209a4a4c3b51226118c4eb8968928f0ed481d4935944e2732106c20d021608fa401c6670c0a200a498c7c70c3524be4eb897e924f181433381c10336079c47988f5144e287448589af04521a3c30d49238f360ba248dca271449240609a821c91f713140ed907e84db131c13648f18412216c36c81cb076a12bc2278963143a243411448d58a32153245bca1d143522c636c849d041208a2457c3b507d922b61da844e9027284c4d848038c36079c3e3c9af143a23d23dbc61b1362284c481821e8ed71d6c44547038c1220643ce87228e03275c48946ff943a240230fc90b144e25da309c2012102168610f857d9216289c47f454f839e41fa29cc5170a65124e33586e484e3010c13844918d9e140431443bd8aba425a1ddc0b306f243521c9c08706db248c50a88c686d31dac3b4865c85af1e843f3426d90ca063e420888c82131ca442387708013002c764818f1daa31dc0c78ed502123ba419c800904da246450b893f17890b3e4eb88fa8013002476c800b0a723b2214ac0b301d10a3e3a3870283431bdc37c87d2831f042477480091db215f40d0828f1da2002476c818f1dea1fcc0058ec907c20424774833904b610241de894d140224a449a82951d660dcc77987910eae0da214ac0ab00c2204c16b428f80123b640c78ef50fe6002c76483e102123ba419c825b06ca0d841b38eb31d9a3bcc20480610eae) (q (ReplayFast.packedGroup 6 0x27f62578e1e90071b0440149b5839627f48a843ed8c3626d41f648d7a1c2235a91cc6a3111948de32786f0a46348c491c9237201e0c4478f523985e20c1c1828f20a46f0be417d8f24a46348c47eb8f1305fe3f3a918d2311e220c2c7e8523585e20c24182901ca4670be417e9030a4630bd41798f149973004c65c522f80a60a1e3a48286a44f07044fe912ca44b072c0e28b5a8ebf1afc30d46878d0e1d763af875d0cb93e967d2922507ba489a916c74506560a1a270c6e10dbe13827dcc1c503cd3e967e38fa51f7148ae27b911aa45320345894cb58d8232d27d2c3d91f49489e1f38f9ea44b3edc1f08fa0a4470c8c0f5511f85b2119a76ac2df0e4526d64da8954915f11dc45744b1838a0ed42588831223e3b542084f47a1ee24fa77bc2070d9211f41104ead9dee3ab40a08f46a41348242a25221832e079a90fc6ff044148764838968837b154c0819186836f06f400b81b6a437282c4874cb5838a32d290cc015014524060e082010cce066436190fd0c3626b44db90cd121224041135217937623fa900d20111fd004606680c509f6262c0085215809e03a24c1c0b91305484e2e390b094eb1e6c53a5211a30a16ba907c6a10dd9483605982e8a41710444ac88f2a413012c88c520789e61ad2902c7491041480e35c86e4a40343348d751ff8eb6321a8fec65b048d47ee10491f9896608aa8fbc04f050d47d63ca8722a3e7219423251f1870a1fa28d6c0fd235a16b28f7c0fd044d47b64c58920a3d71f7c3ed8722a3d31d0c28751e78cb622328efc88b111a1f2c24b91df0b5d41de1009076a3cb080411451e38a4619724d9c617136615da8f0c85b1375477e4d4891504554776407819d091a3e628edc8ff219a26848d9d1b3044d4766866822aa3af1cec84191d58e26208a8e9c7470a15474605780e8a39f219444951cd8a3217128e5c201043d47261bf90b0a38f20d43ff51c58c9a196c0fe51c380a214328e0c517210946fe12391bd823a048401742d380e20b4a485c90b0dc946ee41b888aa3731b8432b8651112608cc35a51b78f021c8a8dac74b223146ce32085aaa36313d42a551af895e08248a851ad8d32089a502c673140946ae37f821ca353020c0f151a78cae172a8d2c0cd2305468e2698240a32b14548ca51a189ea15c28cfc0510a1d467647b89f0a33702bc07650fda1fa186a8ccc67b0de1210e360819b101e186a317c4f5032618a20f4c66f100218bc27a81e90a650a7e14f88430ed9465e33a88190a062f128cac07b0a95464e4ce8904a323019c051518f899a46228c6c0a32317007c0d9518990ca22328c3c88d1116125c3e5822d0b5a46164d38910a3071b1c37f8999043a460634c8570a2ff0134074517d8f161c9c3b987b522f7276c4f45179841e091a8bbc047014545d601281b2a2e71cec8418713104127c648789a513e107a632081e8a2e3190429945c18f3a17042af516f8a32171a8b6c55b0b3145ae0e281e8a2d3145c2d551678ee2270c4f45165809614328b1c7410f8127ee2ac86b483bb07744fd5161838208041135147813e1a043c29146945328a42d449b3933a26ca8afc1d5005d136611f820f09b145763a3850e9053155c2e2482590521c2c412515b8cfa1bd28acd06f0a260e9a8abc6990b5545560ea8190a2a71d9c1504a178d8e066450b49c5917227128a7c67b0dd9452639e850ea1fb1f1c0f250c38d9619cc37650a580ae1d2c14350858aa616a270dc6bd229d29f65e28c750362143a516c0550a1d289e2ab85c6943b1f1c88d4a1789ee446c4db88c31c41285636686ec942707147104a0f8d86453c4e88a0b91ee38822a4c7850a91281e28c8544940b1b2c3784a03808e012c3144a018a0e2f124fdc1d7005d27d62b785a91342265a381c8150e0527c636a914893c71b0c87e49e18db2282a4b7c6c312dd275e30290a4924f1b6449346d38d92386a1fdc74f07f519a6369866884e31cdc138498384ce29f224ac727218511161338494877f099c22242d584ba0b52115c6d904550a3612e828c85a70994842426184c20efa148c25d0521097e12f82d285a3097c16844fb89da13ea27ec4ed09f913fe27684fe84df096c13745ab8daa16aa30dc6050c35185e30286168c3b181430e422f8db208ba113c6d9044d08b636c822c91071b5c44145b18daa16c22d7c6d50b5d16a636a85a88b5b1b542d6427384b609ca4b5c98312d5255e4c18956937b275c4de490793ae241a459ca0f1165232e50788ca9387285c4e149dd942e27824c3ca17130d23b650b88ec9233285c48c49db942e27d2032ca0500c92676502899c91cf281447348bd942622f24a9ca1312a51fd650e87f4918b28744624999943a26624a8ca1d12a126ee51389ba92c3289c4b0497592ea280a4e5c97513e1262e4ba898a9357272c4d548df9396237a467c9cb119d27265008a2c92e728044b948ef940223ba382ca150e0922ae50a88aa938f28544fd48dd942a23723faca070fe91c164ed8704938b278c38249c393ba1c1234ec9c90d3927064e2869c937f270c34e49bd938e1a724ddc9bf0d3923164e0869c8c8b26f432248bd93761912032c8c500c9004645e8010916722cc00842938eaa09741495151839608a636c8228a29f19ac372c6d30dc9189e33a86cf0c4d44fe0e78240a0f31b6483c476b8dbe) (ReplayFast.packedGroup 6 0x7340c8407983a201e2993d04b208a159c8234c41893a3102526c54d0a8e1cf488c4a4b8c0a1afc462408d94962934017408b8116000404651e184124782992c4c91f3d48de12182450d4a48da8b7c5ef22dd4c8e420883d07a148ce0ed84cf04891bbe2f886ef0c96193c2e386b1047d48ae35f922a9883126424f8c409007203c4014ed984123b62889c6c7222548860e29220a3970bc4919516b8ce245aa3fac6bd2395181e30387f4a6331b7c98c52a18d9a4a82954c7a125514aae05992aaa347076c8d148438cce210a138c25b04e1111618e8444a44719cc911522f880648ba990d0b9218616e498fc7650fd13af63648ebc93bf18244ef45bda1721d942de87e8a63b433436c885b1162082431e89ba8b831ad405d85c093eb154c4fa531b841e08fa95dc55325754c6630584f10d0a20dc32e513989de13cc89c53178ce61b2c5e2470d8d9a1bc20d7c4ef0e3e1c3433c8629178a06bc411531584d64a7418992a4a627116435a49b38bba26ca988c50f065d074e42081d2a61f19dc314530d8d0a182c278883b03a7074c32e530b88ea081c10f50a19c36428483a52fb88fe4bea983c1df0cb94bee0ce86c30c250efe05983be8abb043c2ae85c68f2f4ad43df879711154afe37f88b70d1a21e2911c6cb0c5146de16c82850659113626591888897113434d844a9d171df48db496f8cce25ba731c0b90f424afa72dd3071cb60c141898e8a9cb7396c1868e62a25f01443a1912e9c5b16148784e2b912e36da711d2fb1c56388c1898e2ca21302cc91147ff8ffe1c8a864c0612211097612e90c8a613497c3b853079d363a141848e5ea60b02cc1724cb382be0dbc0964ca99952227c6595303841244b297dd2fb062a0c4474d5301938e279a97fc08725fb233c48f52fb9cbe0c5c73152f99c16227c6fe52f78b4a2cba97ac2071ddd4bce1f88464a5e3338407e8b06a5df1e2c3da52ed83c20212975c13500ba0212515ca2b11054ba62c092daa5cf0de421252e58956129424f8c38a5c7017c96a52e1913a381645388a31c094b7e36e86e1015e054420752dd8e9e1dca96dc06106ba4b5296cc06125a94b5e6da8db3112e36a296ac75705214b4e3dd8722a5a302bc09452cf81721fb2901c66124054b3614892cb8ee64b264e5892c881f019c094440d881e190c20652c781720ddc17452c5806e41ba007c79b063a003a961d0e30f6949863a7872d24c24b028f8c7950ece16ec8f852c1807a41ba7a3c791067e0e8c7a3825ea57b018495e52bf86fe0ba2887c3a3221e036295ec75522130d0c1d191090521262e37b86fd0f6923464c588d0997f19fc1278cbea577145c2ea85aaa573049426252b78ff20f42945c04502a24a2a95ac7950f7d4ace30d90a320e526ce33189b2a5631ce43a08854a55f062405b802ea55b01c493f40978cf2025c0d681fc8a873c947eb83152061143e17382ed01660cda025c04b0e7a150c28752ab863e013c07852a986ce0ba2953c019004e03a2796cfdf06223cb265bccb701d53f6e3d0920c9e533ca47f58f35060e40ba794cfdb1e520c1478b4fdb86220c2c7ed529da54e4a7479082fd1e294a76181929ca54f3cdc7f682fb20394a9695282ff06223f52952cf2305f23c62951c015004a06d281bc231016e049a7f9c02100463b0a7eccfd9206e3fcc1868fe4a06f0c14184904a9fb33f6481b83132051053e066814ea54317a43764957901a255a94fcf0905f23c1a94ec3151fa1487e90f890ca53702d48bf50d991ea1bfc10d4957a1b206744db895707dd4a661b387a105cd4a5e11090e7a1ce052a692cd251b060ed46aa5295838a493e335924ea52700940dd5291816a49a407442d3805600b476142238ece0b4a10dc21b0d1e088a947c88f112220fc643528d80a24a2e05780eaa51302cc075528784ca098c164528580a6015c31452838eb61e1c940c7090fd149fe150883f0ece224a93ec48f044149e648889a7121e1b6407e8517117a1a4634885aaa35746ac48652778ce2079a838c6730d9649dc3fc907124f149ee3a08822a4eb2f1493a8c748ffb0f3c3fe87fb111949e641187470c5149de63a8bc5031649d602a81b2a4e71a8c3528466a4e3004c075526f86d20a82936c0cd0bba0522935c65903b2171c2ae802e892319d424847998f32157a934c04d00a218a2514c7cf0a2e154c5148882a157496c122824303b242aa933cec3112104360868113005d48b6027922ca4cb02bc0955263990e3b364468ecd111d49863b9925f9396248292ec7470e453e7e10782429ee3274470d41158a4204542e34e1f9ee2387c1ef83db1f413dc67b88fb707ca3e7a478c47711e1496e10581d5048149668f684faa2ab082c8aa5257841211dc42d8ed880230324008525596ee0ed45c152538ee6021c928c8cf13dd493e0cb86bd214f429c83a524d8b7617f2925c0b32493011407549fd8aa616b2380c9fd0e0246ba401c19b1005491e16c8460a48b1abc447524384220f428afc1d922bd48ee366923a9a07357c4078d02936b0664333820113693b661da84af1db227f2920c11704893b2636a8ec8a47f19ec2fc86f4a20f1b0c0e29106a47b0804896523b8bee1bca908c671010645aa4fec1cb13f932d60cd8cb492bf157c35a47018e02257a7b7d211045d26ce35f84f71365387e7b983d91edd))))) (q (q (q (ReplayFast.packedGroup 6 0xec10c80d481b3029c06c543980c20d0c1484543a872150c18283071e6d150ea1c8f2b0622150aa1cc313062a0c24792541da872507478983170a855076186941ca8733f7478c830b1fd9478e1b491e2a20320c420950d78f460b9a503c19713c1179e2f38a068b5b154c2e980ff0b5a440486b5437831206ca9a2c609286d45068a09345286f183441344d98496073c26c94368ddf2104449469b84da210417687a311151a4e08c86ef049a1a8435285c70cb208fa097c69b0d2604bc1175437839e092c122543590ca222aa19c19b09f950c629784faa85f114c3f6540b8266502c6d447a58f4a0ba2a16c199244d50ae0cc89e0a853082424e822aa84f10c4544535d90821f8c26888908ef71dfc3bd8c86a35b268486691aca45736e4706c8a51c1931060108027024d280640c86771401130e2618c408ddf093437746b98cc21ae24f5c6632455108e3d2935c81e7108c1ba845301e627ac17652b38d864aca948c60925214afe36492bea4f3175c93c4a298b9e28a2935c1d524d550960e290a8942f199c50b50fd8cce43f28d3d1a7112102060408532a8470fe43fc88269afb203c6be4cc98946129c664542190ca46ea706cdb7113e38328e7c4cb239d507e3a48826a83b0c3c78a541b8e82209a7adc2d907560cca77fceff02823d6aa0ccd4d0206331a382c7051021504608194109c5736d444b8db29b7338ac6dc53eba7d6364aa0bc67718ed50564d090cd01fa455e116822b0c82455aa09c39b162d4e2e07d938a8abb17bc2ae5411894e08b2a07c39b19a9481e3059206a817502c6c9540da0d2408417b9034a81717845925409823617aca03c5570b911ae635c8616a80b0e7464953418bb2353203cc29900f13bd636e8ef48a1314243144b3182062cc208fc11f2681500e4c389e8a35b03f48d686410b5d47e610491f8a803155c2f391cca7ff132c76651b38aa603f48d951f981f647e29fec3ad021a05da9fdc4b7040245429fcc479193d4fde0cc861aa7eb066468653f3803200ac0d953f1816a03c29f7c479277515962b28a4aa7db027c1d793aca7d717546cd53e985fa3eb29f3c0370e6209ca0c5c18b27cb014c0dd53b589464ed29f1c975125945760c98a82839b18a48ae8c74834b06940e640598d0606b402c53c387564f0a877d0ef18e94f8613482650849313e1b99380898712ac62743c18782130a9efc6c713c14f761008197244d4f6e86688b0a7b309a41338460a75b17d49d653d78fc647329eac48327754f4e08a8278a7a3210426391cf084a150423553cf8996424a0e8c1d1005d4f363a1874117894f2e02681b4a343154c8d053c98e221f029e3c067005d4f1634185f50a992dde0e081cb16ed4f0e16c832ca783033427b89d6a77f00dc13941cd842207329deccfb07362cea8e1c58723851c163828a08a7771b1c069822099db33b407e8b0aa6ff4dfc11553a189964e829dcc39b02994ede42084d111194ed62538cc0937b26f44b453b38f5e324a261c4c3248d4ec603881268a0b49a407540598a0a280c934928500b147062e791c0a75f27949c050bba1762b928c9c553232615c29d6c0e502f94eae1cd8b0e8a0f141c98b53a988fe2fca8ecd1d912ed4e9e0e08802a74b16dc32e44418c52110463a51db81fa154c8ed8220a36314548d853a38402070433890a88f6f199440687b6a7430b6493947b78402067423f87b6a73f1274683539d894634d29cbc4f7272d4e6e47489b6a733154c9c453978cca1afc30b4de59bca1f8c67953959082131c8e753938e86142a9c8c5530a2e173c08185aaa6f719ec9bd538f8f4a157a9c6c5d3213d4e2e1cd814aa32b13d48ca53898ba616aa9c3c65311154dbe38387e8814b19cc0525333a6de4ccc69553858cf614642f68546873f13c41cf49b18bba26c29c1c67324d24d82904c5ed0a3219ec904932ea70321042688892a6ff433c0a546398db218e2996c841111518e62a980fd0ba64cb41138639118a24329bec5f102294dee2f686eca6f31ce43c353778aa6292a9bac25d00be0e4a9b9c2cb065927064d389c0a6e3154c4d089bb0c7242128eac70723a94dbe999880d1be91476383851ca6db0c7c917536b815e4da60338126a36b015c8da5367917a26fa472c8e502994d960578126a6c7062c1e95039a0d240e41828ff6a6c319cc052915d24454d7e0ee865ca6bb02fc176457784c6099c19645738ae61a2c2bb51498a7a45229adc18b07e60f429acc18b08c94d5e3cd87be8a3b1c443df40958a3a02542a553558e121c64411535381fa16aa93dd34924f54d46384871910414d3e3a3805122314d36420889086530ca43e246498c921ad29a5c7f9266d4d2638587190f7d461e2a99186a3c31b648f040ed816603b29a3c11b0b914d1636e851913bd4d0e16c838aa683048c017530389664c0a99fc283066d4cf63d780cf0ae94cee2e88d9aa6732a3c549802e8abb14642ae53378e92208a99ac08303d14cce404880b1a3d4b9607d822a989f128c24e8d3a98834b946208c4ea663004c00a8126a65f19ec2f688d4a65b154c07e8227265746142d54c8d88da11cc2378c8ca6533f748e59010a04b409483482f91fed4a1e943880b10123432943cd13101a369a8a6c4f10c16197238bc70f0e2e1e1c94340e181ba038401741d18cf2069c8a641cd8786) (ReplayFast.packedGroup 6 0x16b469a8471187a4d44a438d530cfe0804032807d198e28546a586c7019a08848ed88ff1a9a43343f1822b01ea483c2e4408181ea1f8c0c0407d97ce080486780cd28f901960998be71a8e16b469a8471187a4d44a438d530402019419c80fb219e135c0668d4b0bd204b47af406597ce351c2d68d3508e230f49a894871aa6080443d8a91151a020406480cb019a03146a585f30bd235246a6851701fa5054a1488ff121a24444b189a70b5e4d4c3c786970d1611442278a8304be060c4998939116625d403e81c901b60192040cd470b5a34d461e9351290e354c94b8d5b17ce11c41008a91151a1b2442d8ef711fe240c8668961282a4c744c8822b116211446a680ad0f2603dc31b8641038e097c2f485ed1266352c6a488b309f2020294bc13317ce351c2d68d3508e230f4a438d530cfe08041778d5b0d924a5c07e8d4d2542352c07787c527663cda9c5d105044116b62d68d5aa19f4b94867938a8b5b506461e8d47290e354c33f85aca52f2f9c649940501964a5a8edc201019a174c8ed5481a32623fa2d6cbe7090e1b2458b8865040216b46a692a11a96033411088ff219a4b94a40948d198d16b658b85ad0b9a174ca3ec6ed0d9a352a2d6d47d162e03f44328be7040220dc8dd844d23be1f2c6638ebf0a2e16b46a4948fa122352aa0cc86517ce30f46a394871aa608041278d5b1146356441b844d1b7248fc2e685f11a923534a0c851723bd52363f1888ea91747e42be8ef6a4fb032c93e5489914a356aa43cd5b290b22946a35483902a20644f252e5894e4b92a40cbe70402125c265822b01f6331aa3fc89f1ab951f64518d588f3f1e74745455f8f3e157a992c117264951ee4528d52a8f31cf442a54778e0e1d6c41388548ac7158c43c542b8d8634d49a884712855282e5058902a8eb1bfca39d0df1ab551c62c3928ca8df16ec3f55239906e48e485b54318e5650c2a36c20f10ca1334233545b8eae1e441a8945a85ab43fc87590d10dfa0b52964c29125921dc2a35c6cf0a02165aa34c4d5024a224c35786b30b9619641235467940a07cc05254139b6222846d945fd8bfa189c2ff4d378946127469b53c9904a3f1a6becd7d1b1930be9da8c3708e630ba9dac46d09023132433c78d10cd11ae134826708d54e760e7823e845f49e4117528799f20e6c59c4ebfa826331a632cad511462b32631cc3318920ed461e4c35987230d205dc0bb025530e661c8c71101e318a61cc80b101a3192613cf0b026a3afa612d287184e30e424d8c24984f12642508c26a6a312749ce41d38dbe074a943c49d276948a61818fce9b6f1c1c9e44da5a6a2458a588cb1124522cca688d2871b6e36944078d10a77f1cd49df438d84ca099c1c65333a666381c694880f1be5519632e879d263d48a64049228a20719bc7dc50fd8a2e1b54337860503321b0c87e81e5100223cc47c89b9132620ac881876f10a91a260e29221032e11fc47988f513721bfc34a8689043d472ea3292352396403aa32cfd71fda0bdc7e854638afa43ea7b7c5170bae03f47b753db88fe080450890fb0c6e4f6c47f50fb8d8643ea9fcc24922794dce3428837039e1b841258eed0d3e1a8c352865d2376434c11f52e9849636e2659c239196543060fd81ef0cb9429e3988315258128a61a287d48c8b145c338864511863aca4fdc20708fa3bdc22880c326e525ae42d847d040e113a097c6d90a2e040c0978a28917327ec39141818bd2501a080c197214d031e24e85530d8e080436c89bb0d3a231447f891512d6268c1108a83285222c422891c10076031c0c08101083622e449b4fe38cfa20dc42a4913922645427f0c6cb14064d827c5c2412182091a7bdc47127f1219e43382d49ef320dc4484f778e7a14426ddc5670a5613ea6dcc67f0de936be38c87c09137226c6dc4ce99b5e22846dd4ce399d23ddc67a88a319c53dde45288a119cd33a667f8cf7114e33a21f3d2e904e50f967bb83e5254a0f9c1ec8f8a9eef3ddc7bc8ff107c63f827bcc3db07d23f8a7bbcf771ef20f747bd52a587ca3e241f08f9887cb0fac1f283df20854a7694e92a5062e0c047884f8fa8c600fc0218f8ea8c73de40208fe6a8c31cd41f5803f04e54bf601c92fd010d517e055841b020e237c49b545d8e5a09caa2dc291000e097a377c1db0dde51663598246a8af12ac4f05455849a48faa29c103045b072c116514f8bf2453aa28c24f1dd93ace3378eb281271a0c1cf802f0126151a4e0c20710b62702a27c06724c946ce4d789eaa32726848668201236545b636380a5262e064c27a919304351a4e2f8869280b3027434186cf0a0212442fa80590a8e069c1cf80df22d9067e0c1819ea89b146c2a552e18e8e467a300c6810cfa1802425c73b1096208a706c01f004a04aa595c531165536e66dc8e0d1bf5226e9708db5113636a26dccdb91b5506260c48214a5fb4bf4138544b81720bb285ec24d21795126266820f2312424c32d8e63048d234646884fa85cb02e417254478c1e18240dd54458b0a0ccaa21c7f9079d510602e8033026a021aa1fc7270eaa14c43b954338e560974a0ec4fb130e2492956c7371232261ca198272a3fb005409545438a8650722e0c5c123f949fe93f92ad03b2091a315c6790c55393e3d182ea9c9b393472786b4a87b1b04243942aa877209c987882281ab)) (q (ReplayFast.packedGroup 6 0x353c0c986750c5a13d46ad88770ae513e658b806516ea00240418d4900f601f40568c3d1002523c5f3820100ca2dd406684f91a9e066433389d7029213d447f93852326353227ccbe7019a1b1c100806516ea070498b80a509ea064c8d29073121a241429c8227133a353407a85710aa2425a004c07d17ce02b461e820100ca2dd40e08801162e13e46a780091a961b1c06685fd262e029427a8193234a41cc486898f11ea241429c822703ca26746a680f50cde15c44d88d490aa242522fecbe70012352c363807d015a30f40328b750382124c6a94009962e02b461e807d09f2353c0328b75038220045f386271a9219bc00481e5032602943458d5313223dc2004cb17015a30f403e84f91a9e20043138be7040201945ba81c111e623dc86689d123de089c70d8d4d01ea03ec6a990b50bd2331c052852122ee002227ccbe7040201945ba81c10d86066433381e511e623d447b90cd0dfe1de44e891ef029241cc88d8e1b1a9a030c6a584f51aa6155c36685e90b3101f65f380ad187a08040328b750382200458b807d09f2353c0cc866703ca23cc47a90cd0dfe089c09c814889f32c5c40085cd0b5a430c6a9407d97ce08040328b750382020c0a1813d1a92089c48686ff0292353c2d686271aa6352c03e80a482931b0c0cc821c815b351c0568d4f10022c5c6ad88091ab251ec33e8697039102b605680f510022f9c0328b75162e13e46a98149024a16b470d89d113b2351c4c888f711d23afc345814b019a352a2d6c5e10bbe16b20a4c06516ea354c4008be7162e35349a085fd1c36274447b898d032605246a586270c8505260328b7517ce386c4ec88e9139e26644e689a1019a154c43693892576052427a85151a9201ec33a8546931b01945ba8be72682386c4e888f71322273c4cc89cd13423534400868b1a9621b495d84f51a9219d4316468b900201945ba86270d9e1a2a27cc4f91272351a27cc801262e02940c984f50d9619cc05680f517ce2c5c27c821b120a14e44738d4d024a351c75f814b0b9a1bb227cc801014a064c5f3806516ea2c5c0668d4b0c4e3524041912110022f9c05281931ab61b2410f86991a8e2c5c40080a517ce03346a586271a92064c0568b1700ca2dd404180f503c623cc47c89a111ce13e40928d4d0bae45a227ccb17198e2a449dc40ad900202b407b84f891fb23f40f148b39a8e17264518d5a81ef2c5c07b8d35262e02940c984f50d9619cc2e489030a7223dc6a6806516ea1bb42f68643a35235222e4cbe7014a064ca3940f7814a064c98b84f50d962f9c0328b75162e2a3c549820f1a8e03dc49c821b0d1a03346a58627116635246a6866f0106175c28b8533131a263c4ca891b118617240f291790c86125c26684c91aba331c3e78882927324e45f340f7841e351c98b84f50d9618243708b17151e2a4c482899d0a7235344598d4b01ee2a462e690c281ef2f9c06686c70ae2154435a886501ee35724d8c06516ea145428c8d490cde26c2459c6cb0c12141c0c08ef5216a1d944344539920a2674481899100ca2dd45f3886d1a96189c6a4866f0106175c29c486d8d8e03349c644f9815a2f9c0328b75162e353c30286c30332351c27c86a10d9a356c6a58487101203346ac821b11fe240c4828813133a27ac6a490971a9a1b542e985530aea21b44dd82071a6a22cc546c837231d22ce3668d4b0d422f9c0328b750332356c24380cd0436240c40989eb1a92425c6a685d31166357227cc0ad1a9e351c4008b1709f2356433e86ed0b9a2f9c0328b7503321a5c6ae8a8d1a92020c89281e3236634d447c8d4b11ce17a46a690fd037e45e42648cc701fe4ee2546c67d0dda17345f3806516ea066484885ed1a96353406685530f2634d445989f5843624e62438d5a916701945ba8be711fe240c4d088f71c4206fc3209179210a13243e78cc68f271b5c3618605040e44a442f92168d2f01945ba8be7106e463c42a8d35224a020c3c28d4889f3353c4048d5a815b13e46a78b171aa6031c0568d3517ce01945ba86bd0cd61b944e888f704b24c6c0df8e20815b2f9c0328b7503321af433586e5015a273a345cd4903d3020c89381e889f313e46a345c9837e193c5f3806516ea2f1463a84f5032607948d280830b5b352c3138d4889f3354c58b80c717ce01945ba86bd0cd61b944e888f71322273c37f825909f234d41078243099a51fa27cc80117ce01945ba820708e22a0c88981931a96189c36793351a9101960328d5d01ee351a227d0cd23c9072644c8d5c818f031c2f08d48838f093c6dc40f79132356a06dc0fb0189031e2ef93412132352a062c4bd045502b6a3a8be680fb064c83940659a8e0194a448d5280cb2f9c03e8b1700ca073c1258e1d1a6a356c6dc8eed0b9a1a943668241047e352c26a80f5019a3afc8738ef680fb2f9c03281cf0496387469a82071ab6216c6dc85cd197e352c3498d4d0aa61b5412581cf28a2281491f86a51a9e352411f8a4b0a2e03d44d185aa80cb2f9c5488a8d187a521c6a98d470b5a34d42388065162e32fc1278d4b0d8e356c42d88a31ab2456c85b8a05247e17342f886a31a9e35246a691bb0c0a145c06384f70f961ebc4fa4065987a16b469a94871aa619fc5f380650b9a1bb435086cd1ab6352c06685d30bba522c6a68d4927ae331a032cbe71a8e) (q (ReplayFast.packedGroup 6 0x352675591651e7908be07e822e9a8f49e445e869523dd34d60cd90f49a2b0804a4090729a0319bc68a4cc789562c5a658c4d3269932be07e85d70a2e07048ce8eb2994f1b142a985d3232603348ed8997194d32b62f881c6850f4a141434cab8d8e0334100921f20f132a688b91e2829f066404189eb2736053a653c8750ae925be100896e8feb00649f99360845308043fa857d0451326e3608c229933011c8c64c97896a281a649d0e304e1324635e8201121643a2647ca0b2251323601c9430991718a4644c81d036530f6011802d03be4532611c6630c35308625b9452979720dc7bc91ff1119187e275861f21012f1e37f911297873ff47ac834f201d2f06869824696eb1c0c42a450d80aa14325afc1c51d652c5e100866728592c06335922095ef1b242468a06881b25944ae840c95e747642754101820210bc57b410196ea04023fec6c723b504066498af7086a040464f8b01162e2bcc5e08bc31796126423683b50ffa40ea579caf7086a040464f8b01162e2d7c3fe8af296bf323c64d847f09320ed481d8aff16be2d760cb8f8c928f12644a34b178b5232c2580cc9f113232ba579cc9f1932323424c903b076a322a497ca1b1f7123965098a1b22511b9610092268c8b1b543224101993e2bcc6578c9f162e10d421784390dca23945ae88a5193e10d4644842f19222f1c0e28481092e1b245038c21099a325c42d83b5040e040431a8ee891cb32a4452889919551b966458caf16ba327c24b84810012071465a88e5194e329486185ed0be232843728b0091cb00240e28c9f196a329c86185cd125e17cc2fb8ca11602020c759839b01fe2392497c009196a329c5028c9f0902328c3628ca3193e0ce45e481970c26308c1268b0101de0ec41cd892e8dcb3acc1cd88fc8d771aec3724be78cde145c3444b17962e31f25bac43915ed2bce5798cae962f2bdc21a842f193e32bc44c8c8b192632c458b84cb11e2326258bcc2309aa32c257bccaf193e2bce4518cac95270174297808724a21dda547c79522c529f66728cf3114a33ea50fc587229127d639e919e93a305bc2c380ee939f1d3c3b989e721fe0d4412e41f793ea0bdc18089cf0f52274415a8fb0808301040fb49f5939e3e6c15a8fab061a3eb24ecc75500c24b324ebc01d01d1263e4c78f0d1e120c0478749d19f363e8c1808fa0939f0c4c9f449b593d227bc95688cf011126c63aa92c8935f26bc7cd83111f5926be17f82fb1f41265657b8af3114a2bc24c7c98f1f5e0bfc7e1498f862e0c0c7d6498d85ea3eb249ccf0d05e63c2245dc2ef01dd0f8e30a804103061fcc1f188ba9203228c6f04697849a1a5a47dc24d11f523f686e84ea91d319ec2f6920f239922ce4d1890d22ad13f639b84fd115747b4138462d8c5a27aa3afd1a30d66063a34bc1172465190e25189b48bcf1b0c0cc849d08e227822d7d15f0cb908be0e58831097608ba2cec5170bae16ba28cd0db0c3507262a9933c818f13242a740ad894612bc6b440658332446a004cd5b018e356c2ce8d471ab602b46a785190d461b346a585e703922f9c0328b75033200248dd923f22b61f2c6a485f113d63534316c9ad134247022f3cbe700ca2dd40568d4f0332356c3648009049a351c61e8487287a50aca2b84970b5235722d6c4970b5320dc8c445199ab614642cecd591146351a28cc009229e35240568d4f00ca2dd45f3867d0de21bb412685f7187a352c0e08a16815b356c004806516ea2f9c05686cb229e430c5028d490bee09343378d47187a226445181c1040235746ac88370a3242a468045198d9619cc40e931728f229f2280c1c1040242a20c3c193043903de7458854818f52146a94009951e2a4c58b80f70b9a00248618d53018e17842ef93410b5a35246a585570a325004280867509221b3ca3585e70a8e16643a087950eb6280c03380af0e464ce484587f7030e4502004cd4f015a356c5f385a900ca2dd4333800917ce1b0c0cc861b1026287c4db890901ee173458b868d043621e406180cd0f52352c36690910b3a35242ab85d71a99172636193f68b53121c6a340f79a8e02b45f3806516ea2c5c2e48d4b019a22cc6ac867d01ee340423f8197043623fc48189050dfe268447b899d12f2078c03d80831a921e149978d4d0aa621b427a854b0a2a4e242d4813b0f9613ac24b88811ef2357207bc8b31ab22c5c5f385c91a9603346a380ad001201945ba864301ee353c333875f136e24244fa40f7815a22cc6ac867d162e2f9c2e48d4b019a18b46a380090d9620745e280f712724a3479d46438cfa01945ba8be7032606646a786cb103a31d22e4cd470c8617246ac4643815a42446a486431a9e19cc9508d4d0a2e2c5c0328b7501061b343168d4717ce1a2c680819703c623d437f8d5b1132437c6ae8a8d1a691a2e337881d043a2f140c984f511f9190e58b806516ea02b48488d49010619bc0048be70d8606644d793f68c5b02b40048b1700ca2dd45f38c3d04a224045028d4e8bfb49148d345738332199c9594539819a1b2c3399113120623dc0f281931fc24e0c75444f99156261427f421d903a505a056d4871aa501f600e80ea80132f9c0328b75162e20040568c3d0382080403e80090106352427c8d530d7a386c4e689cf219a1bfc4cc91ef044e353407a81352132052410e82211a96) (ReplayFast.packedGroup 6 0xdbc65986dd11123bac2da915709be135c43294350ca6073481b86b50dd209520e6c23902be0954010823906de455c26f815f11123bac26b94350ca621940e68845196616d426e93310dba1ba42f485ed22420ec48738455064e09440f9843326c2450226ec0230052049a0e6c8890472057c1b78251087245dc893823906de32cc36e85b902be0954374865304a219fc2da865b21f213741d885ed0bd23bac998911b110a40dc22a802100460c9c0f98433039a34a441283e4864f0c9c13d87a71d8545de11c815f06de2224775915709be50d426b51578472057c8a6c42d04a144e663488a518e1445e70490c19132381a444c15f0472094489c823902be32cc36e8255222e19fc37686a10d46222444585c32181235634180a111a9222632b88890b893806100937e8b7f1b7432885bf0d6933a6674889f113a22647005141904a0f94892513984720dbc893c42d09bd303e60e880f181d44966948d0f114634aa890c06f00e60d1c88dd09d0b6a1bb288bc6ab0ca61a7c0af823904a2095433f836f11163bac37650fd8bd20952168c79106a20b4287cd0e70cba137626e84d6a1eb09c44a59054a1d31b3495a425f8f220d4497190f904bd439e22d9312a1c73ce47f7831520cd33ce59b839b19e5437621a842f079d33b610791f2966333b407d8b308a17142c8e99478a19f20249cb4a7f815e055c2dd807114fd4286393874f092a45ec3b9509790ca4ffa84ac35728bd2cae0a38b2aa11700e4a195085807e4ab2533c04314cd41f601992eaa0f319c47dc41c98d8a07226aec0b91ab90f8e39983e280f3024403c44fd808613f2032c66700c93f863398fe09b771cbc6dd4f6d860e4b02558c737156129d61908a74983f1e5460f4f5782ae51c27a8c15126d5172633385c880831ccc020484b8fee212a75fc37d285d02fe05f938e8f4b02fc3d24a018d9e280256fd13901190046276801095b719c49134ac990ca4f42560c6d526e12aee33590f495731b2c9c14ab1808613fa54bc1f905912a2e2be911289c313841508075222d242e35e890a94f3080493e4a71808a4742537c543066e0402536c045016605a40744a3189ce28c2533c73724b209c2532ccb50011142636785088e1b17ec38685fe949f045c1724a4b8e624b120e4c5d3039128fe83786f7287128ae1bf92ce93333e9c7d883451f89225e70e865b18f11fbe3f194688e3713543f181250bf908ae08184a7045502360468ac115591c5632d918e897320b40e289b888072f142018628842f1334107844d0cb63e2a098d1c11346266436385530daa13dc3168a4b042e15c2046cebf14da2ab40468a9b14ca04c41368ada8263006c016802900464ce40468a9b02622b346328a6e826329e40118715054200a475f813109462b3444b867d0db62ae438d81030972135c1768f511eae0d447b684390fde20dc61e44b99572040c25c889915b62b3438d8715156112e65668ebf0e361c545588029004604c455c871b0e2a1fbc26f84b915bd225e75f8897159a023454b8a2b159229c42638aa9149e2a2c41b86df14ce10e451f8c3d0c8619dc55d4a71912e023454b8acd145616a45644a2b912e29c455444bb897620c4515907694e3225c5384ff983ee3ed275fcaad159a023454d8a65151a2b6a645c6cd049a42da44bcacd112e023454d40c58206031255ac6cf261d225e55a889718cb20dc2264ab58e361c5444b8ab190ca1fa48dd4897912e227c4528ade912f2ac444b8ab4958f3ebc7d4834f06763d2c0aa8fb489731f3c25c8f6c8adf17342a9856e958b09dc1644abf8492073c55f4ac191462b5255fc4d5248102360468c6515592af608b939c956f173c2a98517238216ac1ae834b06ae3fe2543d223245e4c5a377c4d30ddd29fe1c2812a8c4f20743134a4182024c5494e490b9216479231ccc89154908760e08638811b2ab456a808d14821aec36d930d0012087453688f1086e2a122b7c6c50c0a13dc33191e1132e26b42b788710c2d0876046821d148129c644c8ac6843b0874537cadb14cb226456a421d839e4c62046c08d043a1aee35d8ac494b70ed47c446bb914a2b5210ec1e11912087455e8c8f14ad087633e8ebf038a0022046c1e120f20874452808d14e2299c41b8ee9037e29146448c8f14c9023610e88a5011a2b12114c4ef003600b433b86cf19162f12046d0790cfa1b6c4fc890d0dfe08240f0801b005a00a40118c890452023456086d3106e29fc2158c3c8453179c52b421d83c229bc10e8c8914b6179c55f421d93f243344e6849d03822ae4563866b0d762adc52d84710bce1af41148abf140e064c10e8a868d77174435d5079913229bc44c81e120f2322452d8cc7157d41e644c889f158d3226277801b005a488c64493169ee30804512ca2521e93cf61cd84ea9e131b841079206835f1b2c0d74ee98db619f48a64ebf90763aae37081db22993a96331880f13c51a9e35586a70cb91f5e3c587310f66438c96246fd8fae1bf43ec4e038d7a4282674cce92456380a702c49d1b1533a67028ce89c3705b40774db98e92508a6aec23906f64da26adc1371d492f56057927124c92f465e88bd309ee2f526acc1bb002647f2210c4210cb91c162e480650e661c126a9c4d303b63e2c35993b69a9f071483e4d4d86e60ec26a5c58104b9320e0268c830369)))) (q (q (ReplayFast.packedGroup 6 0x39bc0cf88ef11b223348cf8e130282035400380848373010472b83fd0113183c30686ab0d5a06e40448468837339c40ad8e6d0c1a183c1e98e6f037239cc271843f03e2182c70980411cae0af473c854d19d2358a0f8c60f0082395c30493e51c4a39c4306860f07a639bc0dc8e73087e38e410c83db17b506e60dc8407052610747328e2502b639b40208e57057a0aec73c8e13028200cc0f842938c16384c0208e57245a39ec20382bd083a39e4732872719d2017c3aa92cb052506e6306860f07a639bc73880411cae18243018e25009e1d1c1ed83dd1c7206e473f47478c06389430580411cae39c415e8e1302b639b40208e57245a39ec1868e7919d21534642827b268a346443b8e7e8a9b182432886470a9615342c391b48c17010415d8e568c07010472b86030576384a301c0411cae180c1528e648c0700cc0ad8e6d0282030c30141b9837210e4902460382b601ec0208e570c12194432386030c1646d487690a5288a1532305ce790eaa056c736805f1cea14bc04388c71c8643fc88d460380820af472b41f180be010472b8609052624ac46780870a4a14bc8768e7482b7010415a8e5681130f4420a8466808301040f88e3880830104160804102b638c401f80891cf239b43e4891721fe180c194c7552871056e01f80891cf20104194826b02b6390c0fc860b0f9224844e5832d008a43e48c882650a4a178c732460b85820102301c2af1cc9056e0ad81510659178e39685e283e3010402381f081130b1c020c0410e8e39b2020ce13006e1f2448b892121fe272c0448e77008239f42f28e65056239e439681c38a624b72020ce13011239dc0a380370f92246449f89211396247c4d588cf06520bbc7078603008239e429881c30eee229c1d340419c26022473b8147006e1f2448f88cf0c121d6c020860b04ca0064732805f010e14942958f771ce9010670980891cee00dc3e4891f119e32041ca8041065209ac30486510c8e39ec1988dbb1cea1cf402891210a2229340f080e504b2390a044ce13006e1f2448c893f072a022459f8e790ea638c409d875106520bbc1a183a28ea702244108525008216ec3a985fe9043384c1ca8089167e40dc73c40899c2600dc3e4891f119e0e54194826b228238c40448e2506620504043805f1cca3d048f8908a8113384c01b87c9123e233c8a08e310082055c0448821249a422e73c8e13206f422c73e482186520bbc4104089806e1f2448f88cf228238c449089cb0e5a02222f1c7550ee50106709803704d61d1c73687c9123e248446789cb0bc6010473c872d167e450471882c91e8229fc96e8e7c9e830ca4177826b1c4a0cc48f892611cf92cfe194826b19d240dc198475382c2390a044c7730eaa1d3c7328a7f1cf9010673680370f92245c87f91570ea600dc3e4891f119e450471885e319020ca417785bb0562399402f8087011204cc0a081e11c4a3d0471c8041167e20862b0858714ce39d2020c60d0c121e0c3c2853d1cea01044108e7ea2af455c02f8750a2af149473685e3006e1f2449088bf123e233c48b90ff06520bbc8ab8133028204ec0418e251c62448473a8737231a39ec8458e7d0eb616ec53f8e65167e15844c587b505221e2419c87e8a31b00dc3e4891721fe16342fd85bb0ea71d4c73e51579cda00dc3e4891f119e02148458e7d0eb6455c305937904d210d44278e6f1cfe0f8454051578bc60ca4135833103c2182434f86470de205b47a08b3315ea066471c508b806e1f2448b90ff0ea717943a8c2b11cc917961a292e28bc71a7c32386ec8387051c01b872d0a6245043b987770bc6021c04585e50e9e1d4c3a886710aa6070c45e89a50b611d1e70982c3055639e47328755006e1f2449089cb0e5a1d1a81bc6090a4a14bc73a858527251d1e30686090ee61dc4084852f108a39fc73a874710411f2619482ef20de1f2439a872d07ae39fc8d28e789a971d6c3054ce98c12455a194c3291ce1137e297908a8653040426f8801233a1a7c3239037062238946a58ce90dda16341944ce98ca6191c96b8ce9058621526a5c101206e18241888e25225e39d48c686ab09be4674329888b111a0dc460f83b11cf2211c8d944df9cfe46a426f8e710e8246746a58101062238948d38e430c1a182412c84371041352e8ce869f0c8e352c37881750dd9352e26f83d7235246348ce83b105860b0415583391cf2384c7328d4b28b9137e73f84df235146ce099815502ce38c45498e12a353040481b8e70a34f05ac72151a58c1a18244a6519f83f2390a8cece6d1ce20c14080511ba8720a4488d8e308c171834305873923e946363048043007a39d48978e24a2f70cb408051778f2a1fa28abc5250a5e14c473a91c31ced450602e813b010d449e1988100a24318240288f77143e149473b81470115446e11c833909ad07c60f88e42a1f30114305860f015e4f1a59fc5fb167e39da0f8c6090c1e07c40da503786260be473d4f418c12183c9e546498c8e192278cc75725b63c469f187d499671694444d2db1256237c083488585e63cda181c88506063c7c1808f2486070c5c181900e910b3cac80882ff20611e9e3d38307061e0bd47ea47a78f4e3c641788f228f4f0bdc1848f108b6b20942da940d06160c347a045b596220e7468844df8e824d12193c7070e121f9a0e6c23902be) (ReplayFast.packedGroup 6 0x7cc7dd44158f6e37d41a3867f10c21a8c58543478d463bb214fc2cd18da2194166862909ae10bc216841d110e125c60c860310ae080414f8fc51f4e0d1c5b3834506ba2bca1a3c201247a29344868cff1b1a258c3a3429f90ca0b3431484d7085e10b420a841d110e125c60c860310c2218c35786a304a609448a789ab0c9619cc1a386eb036e209404683e504c60ad415d82bd21da0a7c39188d90b2e25c24d5c2530d4609448a788650c061bb42fb8971974e0804526860b1b1918a61668c1910ca180c43088570d4626ac4b88a9d085e437421c86292076080492a8fbb032e489c503825304a2197c33786c70dda453c2fb8dbe953b219416686a310ae21843018c19135625c454e8c4d1b1a08043db8a4d1f7635fc59f8b82953b219416686a310ae21843018c19135625c454e83cf128e10ec61f8d5f0f6e3eec6a88b3f83f62c2e0f98440953b10b460c820710ca0b34351885710c2180c4d589711f76094c1288a9d18e22eac0cb9227153f19bc8a78dcc953b0b3421688650d46215c4308603183226ac636886512e229345d349ab985a3364100849d1f7626ac67f87b71db233c4665860f16ce29360cb8ada9357336421790dd128e332a4b8c4a709363132466c35708a11d4e1a78357201518a662683cf187e135c4a3460f83f607cc21884408c17065c24e8a070dca1b1c3378dbe859b3064432860310c61acc3a988cd03b6134c12382cd0dc6182ca25862904b2054c0af89691082183c152842492d30cb44b2d2310201183e217886110ca4d8c30788a71f1a065c5d5460f914e183a46cc74512e118a621688cc8c1f363424d8cfe8c17233416686e303b6134c359860a87170cbc8e58100859b233426986b303b6091c3a98c1910ca180c166862911b20e2c26981db07090e2e35988650c0630643a988cd059a18a446c84d303b60e2c305c42d1f1516d62a18100871723342698841082e2194359871b011a076c123811d0c164f84217860f071628ac9a6438ba11a005c432886126c61a8c1c589e512ca040407485b5246219cc1438c7492cb09ec196832f0f7a03aa2dac2ef01d248c43a285b50605236626986b303b6091c430886310ca512c66c8cf7049609345b38b0b032e236484693631c1a4ef47c282c11d760b0c041932f19d5236642084250556236422484e7201d236627390268c530b3446684d30d66076c12388410ea63064432860310c2218c19c849b28963614125824d17062c7c0cb839b0c5210941558f85201e06dc1aa9321206518a69b18f83069a105c7bf42cd919a134c35981db048e21049f0875318322194301886110c61a8c4b4842d059a42349b1802d1f1a065c0ce8ba3173a093433990b90c5231d4706851f24b90b3643286030ea623344b48965085a218c26986b303b6091ca258841084a0b3412688d8859b40546c28259059a054c0af8101054a0cb24b4c8cd085a1acc46684d303b6091c60c88650c0621841c293631f1a065c5d34385908210941c2934c92cb233426981db10821d4c60c88650c06218467b824b049a2d9c0cb8f8d26c6109446cc2ab277a40a2466c75318322194301886110ae0f3c4668497110e135400488d912d2336467b8463049625945b388f712ba18d691086351a9d25a62258d85049609345c18b1f038a065c1cd84eb12f225ec37f88f704363acc0668d71212235d246cc8650c0630643a988cd110e13540048861079e23641248969089636224b4ccd9252a2d9a46ccc190d7a1b8c43286030ea6233424b888709aa002411c8861079e215c12c88d919b22c2c10383b508c63d744b481f9120e42fc76b48d990ca236458f844b876a112c82048d990ca215c1cd84eb12ee25842318d88919b219430187c910ca21841e78877928e0022410c677106e1acc35186df0eca2dd23e4c8651b111d4e60c88650c06218443186b30d46468c3a98a9f153a1f24120925b0c9e19640e78b83032e3dcc21d81b703663a2c50180551f823b047de854b0a5e35c23e4c86310ca221c26a8cd90eef3f143e48f4906960d743bb47c9a8963eb41a8833f0eef3e9c1558fb08ea7219443086b323460f3c3018fb7076a00223a8c35d06a23d74a259012889712641da903b04723d741a5835709d6112c4b089768e8f0d44228460f86e64d32305c1db022e091a301c46d27511536243847317b5138e42d8207137a114221fc23902c20952172c37705c90f8e6da8db3112a36c21eec34b07450f4e44e90c08657226460d42938642040210cc8710f6507c639f872283731d9c1c182a0833f08e4129415b8d564e1a044c28502010106a0187728077010472b808907fa00ec0448e710082395c35686ab0c1238e40cf815b090a11cc1f883ff08d239fc43b8e7b065644bc64a86151ce9056e0cf8e3900760224738815b1cda010472b86ad0d56182413b8c9f061a11ec73d912f1cea0fc41ff84691cfe18546b2419f82b639b4738819f1cf60c340208e5701aa02220cfce390076022473880411cae1ab43558609065644bc73a83f107fe0aec15e8e6f08d239fc7098e790a9a0f8c30a852f1ef635b206ac277020100ee04480411cae09f4304860f007606d47388e251c72086435680890082395c35583f108d22fec60c847317dd00ee0ad8e6d1ce23894185808907ae010472b81e1037238e401d821907e2)) (q (ReplayFast.packedGroup 6 0x203c438904b09de430c98b8673279a161493a82d30f2d13be0db8c0f16ba2e6a1a3c8610d460d1a20ac41518d510360318297005a103420a843b09a631aa20acc1715ee2e92206c06303ae218435181f3068f1054372429fa1be48744b542979146018a0ebc0631146018c01681d7052e0a7c35991a30d4610ec77688a518250a7e43288610d66468c1e7848110c6215c35188a5114610ec89f888709aa3bb467a8d831aaa349423190410ea2103214bc0631146018c01681d7052e0a7c24088a518d20d1c5ad8a05036e1d7214fc481114a1b2443088570d46228c1008af71f76221c7e2829f27b623c42778ba11bde355420a84d1032633d410f88ff219a258446691fa89df0d1c5028b9a853f21946c1834717010a5e0eb80631146305a0ebc02d00c6075c14f84810d4642dc14b88571f76221c7e288a5177223c41048be509a210c45eb8b4b26062434866896312ee114419f84ea852f219414b429f8d4642dc016806309de00b414f806283af00b4031860b044a075c2cb460b80c600b445286a3216e182c0eb8af711e219e42188b9e8cf31a8c85b843916e5182e45286a3216e21946238af708722df22cbc6a3216e13be240886310ca3eec44384d5114a1ddc66941d7805a018c0eb829f90ca218435991a3079e1a8c85b848110c622947dd8fb7110e13541da87771989075e03186a3216e0a7a016c02d085e075a14fc8a518cd0a5e4528bec83af018c359802d0cf2468c0eb88650b2e127427741d7853e182c33c806310ca075c24e88a310ee14043358a051b05075e03186c910ca21843a393630326182c359802d0cf2468c14f8841080e125c24088570d461f244518c4b0936081c86f8c2b2276240c484829712a6288c7d3842500be193c0eb828d24ea06cc4928801009a24641f78879214e3c323e4c8a316b51d1e30586b3005a19e48d1829f00c6120443288a91ee61d1c0cb87c910ee2d6c4508b5690ef12744518b808f93125c43286a30cee006c63a8877094e12745b08a390f9121de24b886516a228dc24d87c9169d1d1e359802d0cf2468c30588a9092e018c43286a30e8e2ec424d8baf177221dc4508c750cee2ef2454c8610d4642dc38b48778d66468c5218a4510c21a8c3e48441177a19cc4508bb88f93520c9a6474790ca12745f7460b8d6600b433c91a3053e018c24088650d4606dc3058747104a42dc7b988a5033a066c5a5460b8c161d745aa849d16f51d760cb8f728e8f12044078f99033a066c5a3849d168519e6016842f0cf2018c3a3874b914a228c6fd4747853e00b424b806310c21a8c1c286e50e2f19cc22046e5890220949998f991146305c0ce8df2870b4d340ed86b3048e2104430886310ca4d8c0db8385264119e6016829f04a6094421780630902219433c8673104a1d1c45184e7206a0aac0af83ad201a3dac1ac8cf88cf30a7c12882530d46453c24b802d269a10bc42080630902219435586df0dda05d40b681730be219e48ea87650cba075c93a875c8cf3023438b8497269a1204430886310ca1fa464382970cf21b943a593170ebb1d1c27390348e8f202c61c849d1af91b9646c8a6e8cf34cdc84182c88c531d94291460b97d612745db459791462ef2277c8a317e1105633c8440853f10b401641fb832e3e242248f82805b2194031848110c20f3c0fd849710ed006e016801b09de06cc98741fb853e125c43088650d4607ec20a85970c1642dc7bc8625103218a41258c2514c2297c4f246298d46125c0fd84150b2e182c3128009094221946448a99092e3de4432948319a9189663a8bc51fc613bc39e946727e62f2a305c597053e219403186b30c16228c625460b892e10ec2e8c1cf049609022cbc06310ca174220ac29f082a219462444158012125c35986a3092609040e78415216e10ea20ac06310ca10542cb449380c6219424985d1914a36022cbc8a51af1124e432824b1af610560318865196a2dfa0fdc00909420a7c4328861079e125c03184810d66193c20a84930482165c20481fb0876214433e90431f16203c66845978c9e1acc24b84930482091c03184810c9a125c273889104463ff40fd843b02be19f412c44938d6621940318481053e002425084150cbe2ec462286c9033a203c63183ec882b193c24b86790cee19cc20a8c4b1142311a20acf8b19c50b3643088631d163f8a14fc4a300110a6e8a7825080c70b34314806304a6094420a867d0d461bb42fb914f1832219430185971b12182c5d34063853e2194301806309a2165c7dd849d1b11018e3148c19059a105441b829f10ca180c43086df079e3edc92a81971ee64fcc0db8677187a018c2cb8fbb093a128c69c406390c621847458fc10cee184441b8845067221ec44388551f8a189440c874f1f7a1c8c395829b0ee23e9c4f389e913da4b244e3898713920004031805f0fb213fc45486c70ba2124a314c439082907c6427875d07ca098c0f84597859a31b220ac2cd082a31b424e87c8882b0a7c1668c1910ca215c63684151b1a165c2688d5f129242022cbc865082a363460c8603059a31b443086a31f76165c31483cf128e357a314c8610d4607cc3078f8d033a37e22cbcbab04a609440cb8a9f0dc9105660c88650c060b3414f8c6d040229345d387b7114e218443288570d4610546c28df11db219e42208d5709a2) (q (ReplayFast.packedGroup 6 0x1a8c1b49091229e00b46cb8d9b068e2c921b4c6a3005a068413582d3040e11f40eb86ed0de2215c1b485f7070b2e340cb86c92276364c0418b2486d317ec1268b8d040e1b2436988ff120623dc6cb83691b3a4e8c62943698daa065c1038553137618f493b8db083af197c3398a11171206dc0cb81d6868f1b54099826b03420b4c23e82070d92215c2e991130aa623fc56089bb0f96391c1288cb108750b4e01688651ad10b3633b829783b2206442a428783e60f92135c02d17f507c60cd8bf683b31cf439d8bc483af20946888f98834336cc016c02d1a5600b40d084392249068601681d51146075c21d81f103ae2194016854d10ae1a8c85b867d04d6068400486a3216e093433e86ed0b9a20dc19c886310ca1aac36f887b094207641438887046e08e41a3865d1ed23d3c28a8345071a13ac7ac8f6712ee0b0c4d083691ec90a1e351867d0dda42dc41b88630d561b7c7bc8f5f046a16ec98f865c83b320dc19c886310ca1acc07a82871ef2091c0ec829722a6400214bc343069e40a480a82c1077e2c3c76d81351e5d0a1e19c886510c61aac36f8887046e0d1c3a9828720163fec1a582ed1ffa02cc1608f1d161e04d476542878ea60d741a19033203e0b041df8ee51e7204d4587426b805a2f7a0f8c02d17be07c40168b6b0cfa1a8c85b81d710ca00b442b81a110ca1acc35186df197a00245408a851a0e13540e28f79059a323c3f087031a3d068637686c90a9a094409981610bee17e42f88175034230cc0048d071a3a346c68b86d9235e08242a9890d12221bfc4b188c5134e3bdc9dd84511d0238d48e080a71e8d07c621d81d7885e00b489241d5914a348a0d0d39f1865018e9d58cbc805b2194031802d03ae0a5c21c88370902218443186b30d561b7c1c2840d03aa06847bc88a5050e09ac38d8f8b0012023433e89470d4e07c454c8821092509ae4328f790d66091c51590150dbe20dc135900110c61a8c16982590cfa1bb435385b7263d0b4e1268597067633144a38cd2850f094c20a825084d71acc111824704a60a1c12841a183aa2194031802d03ae0a5c21c840d070a20dc422848110c2218c42b86ab0d461b7c43d888704d6094412c84d5047219f477486ed0d4e0d1c0f88fe3100206847a78fff2016401c222834b0ea63ff47fd82c1056a0bb47e68015004a06cc16944458e9e39ac7338679089640243648879143228844ac82cf088a1dc44f389c70fb21f4c2d3879109c62d8466090db24411116396872b1f9a14dc80141a18a2a1734422848109c2111450c8a231342260427581a11ed213bc39687270e563fbc83390570a6f14dc71641a18eaa0d140d0860b13fe1f643e9878f0b55182e1a28755077244ac3b8825d0e5a3ac415d8f4c83430d1496d81a109dd138624086591d223a4c8328f65207a288c3ab835d25b6112c4c0892d0d9213ac4ba87d90fa6169c3c8901b09c60bb40598b05026e3cd20f8ce8b27e607c2222c845090213844b38963134e25e4275844506d20d1443c86c917b1138624084e113522604275860b088b3da482084ef0e4e1112305c755068a19e443c868f0d92182a33cc7270f161dc498087d28cb341947b2903d0eae0d7496d844b125a1b244ba88790f161f4a270c75509c23da48208061088a1ea43938771259213bc4f487532066246480f82b5077e3fbc87192c11e71111683388790d92112c3a98343203e111481944e186d221e434786c909c20d74305cbcd115a2f3a270cf5d1ece0e34225cbcd076a2f3a1c6c351068a3d542228f5886d31d54393878b0ee2279c4f490ff138e276c96d87d30fa20d442d58f550aa60b9c17787b4868f0da4270426b910e0754432806303ae0a5c21c840d106e120443088630d46112c1a3825309ae19f477486ed229e0eb40b985f702c20e340048e8b1fc60b24400826b0e9243c4a1d819307de253c4aa90cd120e182c364908115063122305cbbb11e22fba1a3c063110e21940eb840d070a135412683468897221c0ea886500c6075c14b8439081a0e1441b86df050e094c26a8346850f1aac351867d0dda453c2f88ca883ab21940eb82970872103441b886110c61a8c36f864f0cb20754443823704a6094426b8c3d0dda05841d6817302da0e347458855050e0a941ba8968850f0b243b6907e83ab193c4328063005a075c14b8439081a0e1441b8845090240ec452844b04a6096411a81d502663d7c2cb828720020ac415782a510aa412476d8fe507be00dc7c68a93118241122cbc4eb12ee25ec4ac88f7173e3604608863500110a1e7bc883710c2218c35183431bca168c046828715863a2a143c84510aa412495e84ef05de1c943968827050e3f92225c063005a219424082971ef2075c21c840d070a1054128823508963d7a277c0610eaa0d0c964444b890221844328009128e2a6c5bf8a99163a32d41668d7b1032520c8f58cd501fe35da20ac481207609340048c63128e2fbc57b8b7e881b10bc14b438590ca0a5c43090dc868f12044528a7d0012112c6c041a1925a25d40d042d387be3e5c7bf8f931d761d3c02f872d25920ce41ae84d704723d1214bc1d7052e07cc0318347052f103403188a5052e00b424088610d460e147c6841505a6413c38b8824882b304c0cb8ba0870b1034031802d052e10ec20a83850e950b4e43186a31002) (ReplayFast.packedGroup 6 0x199c0cc86430bce289423f84870a9a10ac69c48c188fe230254dc7e3239d2a4e26a8a8b9da21a942e8469181fe12e636a86712422175c28b88f313421a4425c457d8afa4202544c4712422126447e459d81fe1672542c471090e35fa540c48302010a6e14d919894c309349924a5f889a193450a4a45a122370a521cda31be6228c6fa46a78ebe134c0ed88410be61bac0c78cb10d662f0435344bda5120cba03ec01300f904be25e812e947b11d464b4a39906e28de9588796945b480477b4a218bb632424ffc20727dd27ee86b91ba93db10dc00d49c9808a028a4dec01b237526ae073933e935311fc2438d20933f172c046498184da226a4b8c1c1094e479206fc0df223925b697982c892d70b64a3649678196086a4afcdf5114a368a38ac7151c39252643285a6928f134c4a1c42b0c49242e42d89fa8b4f083c37084cd231e169c8494907a73246c484f48eb91d6241c7f583171e2d241e18983151e6923ae79f8ff50622418a196c337065a4f349ab4651817e439a201d0f1080507f633f824b039e07f22dfc6cd1de902ee03986510d6a16fc05d48ab91562ac2466d2230b0e430a457c54d115d180e24086028a9b15345f184711a1523065b6848716890da69fa8b6883e30da40f88b48891722bc244848b17fd22be6828d1308fa2f72456c6a508d122a645488ad060a0c1c79d48ad9e5a40d2454cff11fbe0c2c78d48858c1249a49f848578686215a43bc16d1f41215e89983289087004c00e80f09043017c3aa925289df1ca442384ee8df3237c4a146f78dee1be43ea42f185e2208417c83051f5520867ce82f31f350bc67d08fad05e23ec22e2c4f109e6171404647ff82021fae8e587eb0ffe0bcc1868fd48fff3f741808fce8fd7472c91a831326510c0e18181008fb30f0c47547c981660baa3d3c67127b91dde10081c1141605223b6c6d526ed0c0e181876d0eee0bd444247778eda40741858f228edb0c3418782f71e411d761a18ffa8ea746f4855475183ee3eba17dc7a705f51d1e05e823e85f70bec3a3831524511d1e78982fd1e3d1b96012801701d11a3e00a92928cf31d248fb4661872a051c09d8efe8cbf0d1ca1b895e8cb30b6408046398fc220fc8e74637838219ac48546318cc23242193c7eb064e4822312c8370c1f006c446460b951641da2fec7790b9117067068d588b731b1c30942fb8f4e3f7480882fb1e5516ae0668907133e460488942e785ce11fc2368bf085cf2f842388d0884270ba43d282e704261ad22d3c6530b81165e98b8a2d0149151e23f819d21f6428c4f54537899a33b228fc37f00ce16ec0ae851b817204aa1b6c08506da4b8a270c03326e9124e42a844f886a4d12225c2671d7e1ffa224c6770cb9107e32e841580de25b2206cce519f6228c67c44078d02151a1e7c08d0fd2498c3f2403580be0974298803507250e3623e92f4870b207c63a42d38be24d1a14bd3170a0e140c2fd426b90c2218c4f2926683cf19cc93a41d7a3a2004c93241a191fe18dc227402d8026462a00dc1d708720e340168b8d070a075c41b826b03420b4c103802d0d461b4c00d89031026210c1668406803700b41c281e703ae006c2178d448037068413582d3040e1b4c4818813108623dc016847d070a079c0cb829710c2218c35181d700361c8c7018da3079e10342178abb1875103635991a300110f3e0eb867705a609ac01681e7070a20dc35586df04a6493c0df865d0eca146c28f8cb11a82175469e401b9552006c3358a1115490a5e134826715124fcc7c18f731f12112412984d31f19079e01681d703420f3c13582d3040e1a8c85b86d31206204c4218639052e065c33e8385106e11f436486ab0dbe44ec0f3842f0cba2a2464387650a363de469e849701062bdc58a824d1875079e01681d703420f3c13582d3040e1a8c85b86d31206204c4218639052e23fc866867d0dda0e140df90a90cde103464384151a7a42448a785ed1a7e2c546a081e71a85105685b81db083e09447bc914f0fc231449818cdc881b2a84544914f03b6094214bc1a104d60b4c0eb83cf040e1a8c36989031026210c33e8385106e00b414b8407885e350a1e7c02d17190e160eb886504d60684169847d005a21843518407079e0e341da840d11e210545a98385036e2e240ce8f88870b1a8c85b824d15c628ec51e867d106e218443182970e460e145c3844b047213547ae80ff16c5112e51d8a3d1ef240ec4f284ad16c5105633e83b508fa081c0cb86d31f120a7c48181b7092e254c20a8624888b154c4de8462881b0b4c1c6886103ae20dc13581a1040e00b4431840d15522a9c5c581970da65094481865f1d16254c42a8415900222ba206d29517190e360168d0e870b20dc28f91eb217208dc7bc41e784d60684169847d040e444c482899d120623dc47f80cd0d4619f441b82970dda1734364886110ae1b54436916d0aa613d4a1d89bb032618c40f34369833a065c5c44347802a45d20ebc02d03ae06841a394131b550d1e4508da883af09ac0d082d3005a1a8c0eb867f1da2514477686ed224a0d1c2f9847d040e21843518c551b2623c475280090c1e368a1a3c47d0d921aac6cb8c55164a23c48ed80cd0012366ca4581d319ca1f8c26885b90bf9075e892826b03420b4c23e8207005a1a8c0eb86ed068e17c42f68384868f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dec1bf946c802b06d400a82d313022e9458a85e71b0d06d600a82d300122e943219138813309643af4015802a134c42084270c1d005616985ef04820052014c6c31c421f1c032401584da0b4c21d84cd041e219400a821724fe25b404c8029112e05640da4099802a1334107886505a6085c93f896d28da11ac1918099048642c441f9188848704648bc8f9f02e62b349354015802a006c169818f08750056161801484831c5412c815f16d9005615e801482171354085925b011a1d4a085c4d50fde049432d8244802b042c12c8015112e0b4c6588d8705a62aa45d2402984b2224432d82410d66223a00ac10b04b21d7c08582430646005451587e304b2088c1698d8708e23ec47d68fa70676338a00ac10b04861f6c3ad82d3002a1ce49bc90990f7d005619187e304b20b4c3ff82670fda1d1c00a8029037e49ac2e68ba5191e283c6c1432384b21c52121c75b04864724191827d0fd10c8e26a87dd05a61d6c191873915960f3a191c2430eb647243ff42438eb6090c3f490b104fb1e543ff42438216096426a8243048a1acc8f3423d911e218ca2541b596d631e2085c2d31596042c0da811916e5042e0468a4f04fa0af439c81b505a61b7c308810b047a194c41f8ec3190e1eec44786d10476443211ec7390dbe22444458797047208f43558c8727da1a1a085c10b022e0b4c0f58cb108860404241923119c6054c4cc427d836a293c39c808d05a61b7c308827d072e1e6c1918ec311220b1c0bc8177046e222c3df86ab190e17d43434397836a1bbca368b3e84fb1ce489181b505a609f4080848319c60e5c7ac8c7b201d293e5b28b75022e06d41698611149e2deca2584230e121c4443187871116223c04f864d0cb6194c32b8239047642749d686d096f713348494a4fa892293a5bac1b516e71bbc5b68b3f85a617be0048ba5038a17ba1c7c891111e196ca2c427d89aa0e3a0dac1b502321d6c169827d26f21ce484c92b484fb0b4c3ad81b5023209f43ed87e30ffe2db428745ef967e323c6c1427d84fe09dc13e82bf0f0e17bc84c855d01e205e25b6d18f16d7133432d9178836b1d6c0da826504ce1c743f484d5022e0e220dac75b036a1ce43ca83cf09aa1fa25b3cf431f020d3c7be41b58eb618440da90b116cb0af43ff41b58eb613543ee8117079e421c385873f0e76085c6a983d5056210141c481b52796005419b82ea8e8f1fb4515874696c315ec2c586b48fff0cbc3ff4b5d85f6449a4f1c20113c5282e287838a93c743ec0d089e293cb1c4c50545c18fc602344f2453b8d0a20dc36f81cf26e6092c54992e91da251542f6869f0d4a197411f853b086e17040fe4b5b990e46ea5abc43716852d564528b3a95cb12645724b51a5f62c625a7d1eb02592d2600d818e968f126c8824b4389aa189258fc3a902012c7623884871b090b4e21c82d2963310c40044ae589423352357c4710d5d2ac697d8a9984da0022316c47f115d167e352823e85a70b4c316859f15ca2a6485d8b65156209445ac90b722b6080407d84a70d9a17349bf80cd17252ac62cf8a9921762a344a38b7f0012081c2388499153e2ac254cc59f15ca31944a18b7f0012081c2388499144a09445ac90b722a21b344868bc71725289626a877b886a18922cfca250332199c546859f128e00240e28fb9191e23dc66a8b1d12f61284a0784eb0d5f121c6c4459f951a0664333867d106e13544a187ef1122223404687e10fba1a8c35786ed001207147dc9111191e23d44008a991b121bfc7f183cf090e086c39e877b0e72030c2cf85fa961f2c7c4728b188c5b18b45874a9fa20a43ea316c2d316922d1c136862d0bce2c5c2538cd48c5b0b4c5a1862d153d2d1e5a1862d168e16a424b88a516972c5c6364b438c5a2d0c31685a9092e2c5c6334b498c5a31944a18b478012190c0e28c8f18912d0e63385e71b0118b612c8837231e1d7c00481c5191e16b654e8d8085a70b4c2d68a8d0cfa0934349945516161bd491c90b70b9a134c35191bb0f9618b45bf8b9717222e9c5c9885b026118b685b86a323761f2c33381990c5a44a448188f71f720022316cd771ade18b46b945ad85a616b45528b42968b1a0442a4b438b5a2e7a505c7190fd116b641b918f141616b459fc1c5191e2a72505c1990cce20dc8c78d812252240c47b8fb90b5b251c00442d385a6282c33e8b0b167e317433e8b0b1726179c3218b170b5a34c259fc67d1616250c1368c5d0cfa2c2c5c985e7162e129c6674a0b94162c540048643161d282e5058b15953e319a505c26d14162c3e5528b9e9417179c54e8a0a961717dc50a4a0b961610ac32181c1040206643618d57090e282a585cac1160b11fc2438d269583070410081990d86282e505821e9577441498548c588da441483a42d3944a2d645128aa5173e19f441b820115760b4c19c8b7f174e4f6c42d8b6b118a2e5c2f886ed0d46223421584d6918b08ac3b6890c85a7289455d82010db22a945cf86c30c0a2d944a18b7f174e002442d9081121a1db44628b970aa21f8c1694abb84da002497d8ab1886a2daa552c8a5174d28963338a25154a2ac46248c6d040e28442158c3295633124554c8e50011250e2688942954b28941368c6d001232d421a8c32953f22946364a258402070451285a9092e486c8964a9d914a3622512c2010d86) (ReplayFast.packedGroup 6 0xa0c21b862d0d7a2d5454e88a5040e12649de8d2b09d6120c4bf938b0326275406686690a9e12446e4428396ae026604c8a9d086a22941418aa4830f08340c3809908c710dc00d818f0011026604c8008830f10e430c8b1d041a187467981871b0a2e8c1038499038a13ac4bb897912f6256437f88f7222615bc7598dd71a4e189c6e24187963a1b246c08ae5040e216c9c584eb019a25dc4bc8dd512c21bfc2318a83030e348a30ec8370fde023426a888d15861a8c166826a8c33083459b41ab802206aa2fac60914021b3c43488b884532a34120420d8452179c0088df5113208322f3c24d140907fe35281ff21dd0836114824d140a004410682291bee09343498a8d28aa28146e98837216e1a8c44587cb0d6e28145428e471bea370c6f18d7b23821b542a989c0845308a4120456f893218d2114c837231e10d400d8625031e002411488a5153a34ac94a8439154908a600484971b0208a421c8b9e845337f41148d228a9f37544528dda8a8f126c46242cf8b8e0232106c011041908a61da8197053d083664582411916083421a8439106e463c00d818f001208a455288a5153a0a0e94a8d2a845308a441b918f0036063c00482830d9e2e7c6c082cf282e510c2a381971a45151e52d8d22859f189424b81930a8e2004691907b129e25544ac82cf0c69151e9f9801b031e20dc8c78aff111619dc30486e110aa49d463f820b0f3d0a0e2388a9d1639083664581ab92be37b200ac26504ce0e22008c0150022430200ac011002a38220a7d331223104462ee814e811f0444047410d811a0432047c24f039e0834349808d011e00bc0d581fc8227044c08680e105064f0a06dc19901b512862508d3b09363332250c4a10932336a28cc3151e1912a63a38d60890711c455d42e781761972169c4a111fa284a145c1991426286c2a340db962e139410086c3043e240c47b8b028023036c0088d89051610e45d3428ba252240c47b8a13085e002206dc439002a004406d8899040e2ea433391291422240c69688f7142610ac00440db9132362a014cb472251004616982e7002a00a40088e0b167610dc695847f05164ef467d84a9090631b4100946301b5120e23f819d09d625e476886ff0d9a086c0668dda8517031c5a88c6c84c317a44144011802a0b9c16980291132061421b8d2d00222d446374011901e067456b84870d86031c2a7913719fa125c004839b09d62a7c4bc820309061bfc4a88779257e0a2c10d83ef193618743988010830b226459e4029885e10f417380150c0a14647058ba715a62b3c0048b3b0dae066433384a51062284c0e28643220e23cc47a88f7005231b44ac891b13721bfc3bc897b0e661044880854705121d640c2847f0d1a13ac4418395277a1f2c2649342830b1fcc33386d70d861814382881110ba28244418a0d0f1e09840c289be8a8f2a044b381008a3300540048899175232d421a8d2c89873cf467e4445841e132488f42e7802a0b9c28c82d30a8e10c4127844509b6130c6c484711f75111665f86c30c0a1a4c21b8e0b0dae36246958ddb1bd20024103849f10be11122a3c899002a0b9c28c82d30a8e093c65f8cad038e48fc6c58c6f1bba372c2b78dea8a8f226421885f48a33146444c8ba705a6146444c867d0a8e179c3c98b0b18da376c34985531bd1151e17385191132362228cc2d30cfa0b9c00a86c31616362c5d48ddd0bce199c637861928aa13dc6e5448392ee25e44ac87790a310b9e17384310a8e0b4c17388fb002a120c3778cc7174d1bbe16982e711f6151c6364483975a31cc241842b1a5d120e100866708fe120a2a3c2e70862226424382d305ce23ec00a86c3175231bc0cc86671ee10b9e169867d002a0b9c585800908721bbca2a8ba71bb6151c6e447479bc22eb42a38dce8ddf1bbc2528b4b174d1bbe5d6864318e50b9e16980151132002417385f5801219f45858ddd28aa372c2a384391751151e0e28a1685cf31bc97d86431a5a10dc5d442d3802a090697c88a5113237fa00ac2d30bea1d1c17386ef002a080487d88ff219a151c00d861104824edc3a584a725ca2c444f1474b8e8e0b4c67f93db19ad090697d82d30bea1d1c1738d371a06278a00ac2d30bea1d1c1738241002a18444128c6b04964ccc7e345478dde0b4c2fa874705ce090400a8611197e093c4128fc7101e35f46ef82070a8e48fc6e647478dde0054120824315620b4c63546ef8bea0b4c89246d18e96381a343c4871c0d183e2658b3918d6424c10081cb09461f2c3f18de70ffa3dbc6ec90911b8d17d621980148bdf198c9e0444388e2121c6c643978f7a4b4a121c24b2279090612082d31c0d0906169874a802b0b4c5d2801505a61844120844305ce2d2412188ff1206433440985c90bde0e5c61a45ef8482005400d93b6890734d450d90fa888709b400a43978bce25c466b424383321b0c894821f0402312a120c427002906d6126875e802b0b4c21d82d3174a005400482d30c8631aa00ac2d3002a00244728d86802b0664333801505a606d41218715231e093441582411abe33fc29b81c51f7212841d9920a8647463c5bd883f2161091636685e92289090e5bd837316d906d626681990cce00541698715049a06d41208d5f19fe4ef42508f8707e614da120c48700122ce467c8fb90736128447e41b596da)) (q (ReplayFast.packedGroup 6 0x12448618a050d9612944a48251053631ac2f88463210224444d38cf91bb2379c9c88dc6894b281486185f709060942248ca05002a093c59c40158996424c3f1808d140a430c365867309222524128829b02ea05840b68015212e4f3421d8403236e16d2248ca05218617dc0d482508907083c365860910ca133477a81ab0876048636d86cb0c12083c43286b50ab2156c266846b1e1219cc090915f005e45e403990b91fe60f2640f85068353132410786cb10ca3c2423584c9018e083c36586730c121b6c43283c10d6a04842ad915f237e06a41e44463836200221e4c3c322a90f0683882fb90ca132c23241b1802201fc521818708c601fc24183c0824306c4284411d898a048408e92b9011a083c0ed884110ca4e5431c8ac9189e423c248837f078e0f241cb82fb03650f061e081870ce6118c03f8a051616094419891168923182424885090a464d7a243c0df02f10f060c38463078201fc241d117052f19cc36586ed0d2e133c0ed88410906063c75593e10036083440f8296890721043f7433190821344198888c8783061c1e0914d140911c64bc897f0dfe16ac317821a8783061c36586730dda51442f8808d08c601fc241847108fe2a041e08d86890701fc5d28acb030e118c63586cb0ce6445c42084d104da22341068d8700360e1424e819309050f061e08d2888c701fc0088a4300fe33e40c3846300fe1292231c07f1c0e118c0c3867300fe121c6358b0b2542080425392871b822bca231c07f19f2061c03f8463094b076c88b884109a6063c65886b310c64c84123446380fe376403f84a5250e118c258c07f167112960c386cb0ce601fc63586ed229e51442e685f11b8e2e946f3851712e2040c2a9932a89432c2c12844839bb24f7c635446380fe31ac253807f030e2a4467c8dd918d603ec0668e0088571f3c2ce43318852006a17dd269250a0cc2101c55304050a7e7d6833b1f4d09ae1d78100845301fc343420d84d63b320c3c6d100ff10bc21c807e81a31b2ca2840998946244a03fc0d1030e026403f82290d960024840890f11ee083414f8ba71a564884337829b1b910a7e251889917522bdc696420d8012420448889a719121b2c304867d0db620dc312801b216e0b34861829b111609442f8816d02ea2c2c3cb85970fea520c26b8651053e064c10682838506372214fd22326c243c4009833105f606e46518ca1194a2adc63e4283a102243c47b9103118216e45ca420d890e083203fc0d1030e1b2c33e8099045231b40048b59186629a453590b721860a6c1288c5b161617c462e8c5f0daa145c03f4229830e034404c881d014a06c498b86cb0cfa2814861829b04a22c2c0b68175080647a4537418781a2026400882290862061c21589a8830f318433e8b99030e250c231826d050627842158482850712742538cd0845310e4068867d013200441148187050610d423189a9053e120e5cc81971a3d061e0c38df488c71adc36386f10dda44c46e943ef906e19f495890e8853f184c4f08b708507125c24e84a30b5234ca114c09900223182106c6c90c25081633b88548407173c8b441c9835a14220c2c4612486119a068c4390482026421a80d1162a1af44528aa50c4a34ac24b847f140d03466fe8c67160a1b245cf86251a46125c50340c9873633ba04cc099002203241258a051bea14ec0c340c98022083404c80c901a2061421781c91c1636245d38435001212c469541c9944a080a0c2c09901a2004410681c9040603240c282051132080c3648229085633f45d48d2d0736151a114c2031b15081644c84a11b162ea42438205103a02940c990df0dfe25e42614185830a080e36586090dc220dc85b8435003618944458233046e1e742de86b4839302640688011041a07242178a25040622645d44203944a032444c82031b1608166968009032e0ed424c829e84071b24243881d014a064c6c5820721be23fc48186ff12b223dc4bc8009038a12647dc913b09d63acc86d807b072a0e746e5828902021e1456241c9944a08340c240d1802237d400881c90022083404c80c9086a080c0688b32840700445a181868393251c0c3c8991bed03463648a85173200246bd8cef038a2b94103839b09d64e2c4bd80cd11ee374c7598a448193061c3658ed1030e0324068842f086a2cec5d386cb0392002425281c51a56376c23f8197019a086c47f89030dfe268447b89792442078c75984eb0c6604ec6e4939926f637a20e4c67d00121b5c4189091254234ac6e48be71bd106ae7069086830f37d4068c89901932a34064824b140a37da064ca8d1752061c0d58a8d1c161b2424390c30b9a1b2c54680c91bba03340688d2d032e086c481890512a623dc4ce81e30106372c9bd8deb22da0724436880101f313f41f740d1819a1734546842b103a0024052931722da07140c984f51bd6460c2f688f501a1032656c8ad721861734365867d0ac242449508dcb1bd6020c33785170d1634b40cb81e3227623cc47a88f90d32081410189a10dfe264c8b4821b0a6614d407c80c90e5613e2068cd011b9501fe33790c30b9a065c24386cb284a3ee43448205040623d447c882b106620bc37f8993059a086c2cb80d110024afc3d687ab0ada271403f853283572a3459e4187951a37da04cc2290356090410681870506118c04c42838132) (ReplayFast.packedGroup 6 0xb9e2d09160830f18240c342d39b361f3c672423fa2e23402048c8a7012108ae7e283511f59074640088090c56290a0dac5570bd6045424341b1a03641241a69006823b09ec08041179da604d47ac40db8f22017c3ab8351018f0a449f187d2812f025c0e8402981de1b3c948401185ce00a40088091914637f203fd1650a1a07f2014c011113a00a4048807f08c500a60d883ed01b600a2047c24d09aa045c91b4029836202440638029011e06d42138c36811f023c0d883ed001236244728ba68053023c0d8802907da02445738b13084e2c3a063c08f036200a41f68011168231cc5d68d8f049a066489489031026515491d8dcf13d62402047c1b10456023c1008e0b018e047465f94512742376c1368101001215f49ea411d805206c459d40c7836208ac0478201018e32fc1278cfb1bb632b491f8de9023a3722063c029036208ac04884331625023e0d8822b011e031c636408f812206c4115823f0052023c1218c6c847f44dc2148c36811f2d046398add1a5e023c26c422b83620fb411580db81b62e9a115c1b1005208ac63681a5167508ae0d88029168231cc47d81b100520fb45a08c73049a515491d84a8834b093438a408f834a023a014c02907da036c00888a3012201fc8928433174d00a61f680110456228c0148c6d0022228c549823f1b12024403f9125174e2394145c427001108fe5498011114609b45d3800912d60a2a014c011114631b400888a302664ef400888a30d860b4c01481cf04963b4497486a50d9a173489f823f092e03d419686af09d50cb64bc897d0dfe239c0a5814d019a01ec6ba915d03f900a616986af05a600444518ba719f600a46c442d38022228c5bd8b6d04da090c3e580f500120b4c272946d05962e9c67d8a1306be24ec47c42d384862e9c1698cfa845713e40084091812208ac19683b288ff167c768422b80fe0244115850507ae209423f84fd04963f1a282c3d7266513f600888a318d913e64518e0a87db02441d9c07f148508ae008847f012201fc52186650d860674406895707da0ecc1eb81b7104a4a9208ec22b0206047448844cfa342488a264c26d0875131664c8fe0898719cc365926901d60d1c55c44b18ba63452253d2871b6112963ab8a28893b180c2a6449b82c64932120c24125ad11c62e991928493092455e4447806e111a235c15114e10fe61fc934a888705646ae40658d860192209c0391b750f063968f6c865b1edc00842fb80a2287a173c8a7002101fe422807e852f0dcc0b18eea8507158429c42038d9e1a2a0f3c03f136904c62e7813083b31cb44ec41d38e9e45f20e4c6c914f102460488a04835f3ab4613813b1ab506ae3658673066e0cbc0598504830f02d428241218b4a0d7478c411d934e080a04cc9030435024600880910356004459a8091823a10cc08e824b036231b4100824f16762b440088845035e1b2c3398609003634ac23f90c3024200244168099094642040e581870e0232ac1ca93bd121e0ecc6c48ddb12ba0bec84b81c9082609e428381d90e920a2404882c88243173442081d3265a223428a85b709a237a459891de823b0044090801105ce047435781e70266094436586730022211433881b115aa2b446c482070506376c36380cd052e002421d849908e24e2c0c993bd070a120a14bc11d0d5e06c46c4820703ce0a0c6ed80cd0d8e04cc128832d2716126c14b8cfa865b04cc128829727790a0e08e81b11b122b4456a81e70266094400888450506002421d83c92122120c6e493bd15110a0e0f3813304a21a9c86141e780220b9c0088283002204740f386cb0ce609440d88c6d1bb6362410089f9093a29344868d2b0dfe430c14d89ff02ea05b4201822885cf228c5d341e78022079c141c24d11462cea0f3c6730941047608e8011024304840d5c89d1c1506a68528a8682432cd4008411d8d960044422828304a204744a48427099a083c43286cb0c12048477a81a90355047614182510d960044422894904a21334432820f0db61b2c30486b51dea156408e83c10356079c8ea87e916f504762668865041e11ac36586730db618242628841023a076c1734283849a2a64141801503622e9c36586730022430c8a78ad518da376c5688dc90b9a17c410084a3210237a456d89110aa6064c4d39169070a040c84b8cfa850700540d88ba703621b2c0088845224a453c0cb828318d906c64518010802b19cc5854011802a004403f8a42830f072c65d9080802b005403f81b1030e2814196824b1b0e0024635844308c710cc892444391e2381a196c187140a0cb4099825100fe005422190c30b9a1b2c33981b1222e361c0048207093210ec56584a71bb2444c2318903250e23dc5668483094a207c2819316894f2b2c88b867321224a841e4808d090604cc94384eb12f623dc252cba516be371a241c4d5041911c64978a82865b01fc00a8187140a430c36586730362361c0048207167209342fb85f902ea05b49128c6b1162243437f843b080637649ea8229865a040200ac01500fe445a00ac2290029118e36380cd08e213aa00ac01508c604cc0c381b100fe120c121807f026606c4943800918d6332430f448390ca281436582510906169a00ac463026606c40c3807f002a031c307800889230f24892446388c6061c502824f0961118e03f81870362))) (q (q (ReplayFast.packedGroup 6 0x412c11dc49506ee439c0e1c23b065d03c639892ee811729bc1c580f10386040404585c5051240b47eb9031206640bc29880370e624b744f489ef130e233c209902b00a203b40998821010e18b402e839d1eb10a262e285e305123fb47f58fe90f161c9c3a7853125ba279c4f490ff138e261c2f284130c5a3f9c028839d1e9a0d2c2d287d4873b099c17292c7130601c413c87a3082e10742324289806e0c2482e9063028e14c439692dd104227a44f7862d1232233ca2e914107ae18cc9638983082e10bc81f935507c241a2045ca6f0c6a04041c58a6f0bc6022c7f5862f1e9a079c7f3805110ee03b2045c10114de0e2c184906301163d9c0f3905500a2190c07641e78a5e15f2045c72d0612055c076804d00a23e5482a852f25ba27a44f781e7210a233c02f808b0c5a0e741cc837719c9070e0788a6f07160bbc25282890386419c82f90651fde1cc452581470a6200dc48f89211232456441088cf139624fc273900b010e1dcc1d1904d00b61d3419c841d0541070e177868d0772070c7f68feb1fd21c9c0a3853103a64b748508567139621c47f389451fe20e9c9a788a50b7b430c60841c385de070c289d05d20c614c4396844724be4b720e1c2ef01661cc452589211396070c1bb80710c1e306c34d82a10e221da4a1a82ec8387401c0e19004892b0ddc9d8428981e20bbc252807b092a0a2416444a594de3f5c8189033205e1cc43eb8a4b10e2248481a89cb25ba149429792e12055125617780f114de12941dc8f6902763f140b68af487730ee47f68f6720c60f74289844687731e2c2de8feb1e9a1c9c3a7834b07ba250449e893f0772271c4ed87710fa6225424a45bd8e62292c4908919139624fc1ee8f650b7a4b74292852f25c23d82252c38b14de055c30084a52015180617780f114de187c30090630e5a1d3c223892113964b7408485250a5e41a497090548c3f29bc1c58fcd06ee1a1c5ec460194de055c177838b1496246449f8a310c0212961bb839a81e30e2c53780b3094a187c37786fd205a03c481846fd94de129430f86ef0202017c2f185e51256233c38283090f163fa409086fd1e991c1682e8fed028e00dc04387018a4a14ac4fa90548dfb0d14080838b0f1609d45ec46ef80be29bc17786ef205a3f5c8189033006e292c3c587310fae1d5c48b891f124221c44e38c81119e22fc81a841325de1cec815805113ea446429290c3010e177c2e987d1109e22546fd46ef80be1a34833905f1fde051c01b8a4b123e32044678413010e415c29289f48d1b17941a2892521fe246449e83a3028e3fa4525905c8c3f187c1588ffc81e303c460380510d13159c815461f8d120bbc346861e8d7b051c09d8f628d1b29bc25282b1200a051c57a81531f4d183e3eb889917f5178e83383091fdd129630785e3094a18d213ac75706720dec97182751fb119a63ab8f1125c5199613388691c9d12963328101061219a2174c10107161a3483385e5068a1294496878912ea0ba437e837b11023f62346c3091fde1e2c25245e380be0bec1c582ef0d1a3f5c819803721ea245c87f92db25aa3d641ad90290bc63ec2346c2ef0d7a1a343778f691fde0d0c30c80370a2643d2377c5e5124a43fc48c893d14960f747a646bda0ce3fb42f280370b0243d2346c2ef0d1a3f9c7f7872f0f161d5c2f28345124a24b487f89db12ea24f4357c7b307431f4c44c83a08d1b0bbc1c5803721ea245c48c90ff127e1794345904d0bc63f12345c4e706820e82307c60f0d130404158862d8c5a3f32307c2ef0c1e187e158861e8c1f183c1588fcc8d0f0d247f285e31f41183e17782fb071600dc87a8919127e0ac47fe860f20150e6e57a8bd907362fea334c87701dd1996077864382da3f0a31cc16d1f6118d670d8fb08c673d641848f668c5f055c077462d9ffa0c2480446279ec23da47b3873725dd187e7fe8fcd2012402c7a78a4b0c3b144c1ee461982760e8a10cd031206640d43c582188b7b3d9c2de88711ed5184e944838a8c1f28c4300d0011f4e178e1bd8157016608e465b45bd9ed21f5c7b3429786ce0a5c29c946f0ec6463a2d5c3670f4216aa020c0411919010e39b804300be14aca0e92d48b73017409e81068b6b14c44e745ab863648322d3c38704723d422d0c7670f420eec1bc9311054209b43f3459f86121cc4977834513e627dc87f90e125aa00044a5459d991a500c96e45978e5a1d542f189e713d243fc48c8291000241ba2bec0390e5615be8a0925125b915b62b38a66894b17949f184a487bb04ec1ee455b8bc6497c853454d8b4a302a2a3cbd3180a040c5da453b95ea300c0418b4c8a7316ec8e44535a1fe442a23fc1cf08fd146628c92f101f6040c591451995f6314c07f8c28896b2ed45d984f7176d12ae41b8601146d127e24f84ab1c0a36d224fcc5518de127c62444ab895612d46b4450d9792108e60387af18310cbe1979311084644d2284c70b1b5d141e00886c70d923662282c0111b6113f60fb8f74847f020c337899111ee08fa275c1b3286e4d62272c1f71f8513661838fa089533f0c28c8fa0890f0bbc0d486730d96430c5028b0b02da05d419640d381a63cda196c2ef0659118e07480b30162119a214c5eb0aae4f4c77a43ed9b661ebc6cb43b39b2613dc6cb435f8022032c0698b20865b150c91893cd0f85) (ReplayFast.packedGroup 6 0x158408381570e624bbc4f989f721fe43844a5800103060abc7a7813f2009055e82e813f1ecd041e537810101ca01142b0838b0166099c11d92df08c60abc163857f0b22027c083900920c60d142cb8fc30a4a2a5c8c841078e624bbc4f989f7117e43fc8708945129628c400081832001027e8738156809715840598ec71dbe3b8c772840b0b3e1cc497781011d9622fc072894515ea28c409f8edb1d823ac411c8494800b022c1c58a6f000a0bbc20b840b02ca3e841848fc2800b03c40458a6f071600147f68fef1fd23b1c3c5924b02a23d3409082af1f9900160788a6f000a129404f906720be3da402581651f89012e09f8b2d0ace415c0259065257a119204fc0f1000a12940eb8133180e027c60182af058e0ee41d283a3128224f489589c7020e402496c8f66820f0ee43c581070b9e1f520ebca6f008a184a083c731077240147b1875700c2075c138894b20a200fc0258106894b4a2c53742898a4a165a083d05b200a3e444d886e7108e4182002c0f101163b7c7718ee5000a3ac41a5813f0b4a0e8c4a0893d21c223744a580010006041a002c08b14de00140a98ec0800b022c0788edf1dc63b940028ecb14de0ac477080f3251a3b72079c5290ad90016398878b04b61d5c1a2859f03ae159c4a5826f1dba0004002803f25aa3aec49286e713b6270c77388050f6503c60458a6f01e615842c380f120ce3fbc2f18ee520ae1cc41388a671156245c49085250c2243fc45f898b0f7221c483582891ed250e4232c2af20150a265378169008a464421c81c388662092078ca6f01160e2c07882ef038629b476341c385de29bc1c5830914da3b8a078ca6f01e6162c2bd85870ac2022c1c580b3020203940788e5f1cba3fb47638fe70f161cbc3da89f3117e43fc4a28a311fca439c0ab8f4d25b63f341ba839a82af0dec0e1936881e303cc53785870ac2022c1c5815708c60abc0788f6705124022231c2af01e2402482a834504e22f6448c837b127e1076518904a81e303c44f989f721fe4384138894b200600040c1c34525a9055e7718edd192603c2079c08b071629bc05980f31dca01140b480ea81e7022c53780f302da05a476040f381160e2c53780b3082e0bbc0758031009a01140288ec71dc63aec76e90f50f161cc448b891d124224644e388ef117e272c49f80f10f6628c476d81571d9603cc76b83df0306068c27b92dd05623b8220bc10101da0114205cec706123b8a1dcc34506963d3a1d2c74f0eae401a1d0c1f91f850a2682a92db0b0209c211dd0f91c2d075e3c58917124224644e388bf127e1aba0abc757068a0e82045ca6f0116055c11d902d2066075c7d8815304eb3d64a03854c83af15847eb9031206640b43c582e905de29bc144827523a2075c0289401205614ac6014275a0621e2c1c5837704ea3ff2144d033205a3d6409e83a48477055c0458a6f0476417c2f181470202039457a423b82ae022c537838b0476040414483b91fda3fa43c582b11f9a0d140908bd904ea3d321dcc38b14de022c0ab823b02020a242b08037061241740a383b901c60ac4804805f0bca0d14021892b17b241544679409010e302c29285d50b7a3dda1dcc15714de022c11d8101061241740a38af4874b18cca0392f68477158417780e515ea051c7f4905d0f160ba20abc08b0ac229bc2c3823b1fae40c4819902b0e62055c817852f0b39055e11d8a6f011615ec2c590330ac23f5c818878b05d2055c7ac8587205613b4398803704b60e947fe875725b60f9c49283d7130e270c27f87f1100e18444a69034874b08ec5378639071629bc045857b0b1608ec7428e830ac23f5c81890330f160ba4177840b0ec2055c1ce8587205602cc372917f1f0a0e9448f8c810b1e40d439d86650771102e1ba90e726090ee67ec888f1102306a1d2d3e728c20f5c1ef9035204e105c95b439d89e2267a0abc2ef20621e2c7418e85071629bc059815707723ff413a90af260a1ad48738463041e4cc2174c7312586292a11dc08b14de162c2bd85870ac20e7411d810105d2178c1d28feb1fce079c7a643a5861218cc83181e720a908ee537858b0af6161c2b082ef01ca08ec8328fef20ae14bc533439d811629bc2c5857b0b0e15841ce81010bc60ba42058fed1fce3d343c5872f02760d2c1588fcd0eae1794492892d21fe276c4ba893d0f621f4c44c83a48817040453785870ac200dc184863320aa017409d8737056240242f283e7124a24ac1eb8987119e13fc042861103c2066c0db8f9485d304042f18e5b0b9a0e2c53780b302ae102c72e8fed07721e2c7e6827505d2168c0eb440b8202178c72d838b14de02cc01b83091d2e3a6474a90550e6e0ee480485e505d224942d1898709f6149c29681d70bca24a44b9834501ea040453780b306f609d47ec87890aaa1f3427382eb22d210f44d284c1097e072c20588bc87730b949638495041e44d21cec08b14de162c2bd85870ac20e2c05982ef01ca08ec8338fef0e62292c48b8921123243fc45f893f13161ed43c4839d0562402a1cece9d1d3e017c148868b0672413487382ec84770bbc1c58a6f01660e7472f8e5d1fda3f9c3c5872f0f6a27cc45f90ff128a17941ee8a311f9a3d3411d8fe4873b0bbc1c58a6f016600dc87a89171242246487f88bf127e17941ee8a310c4e03c474b8e9b2012)) (q (ReplayFast.packedGroup 6 0x1284831444382d6110a2c5c03b1c6e0d3c734435386a63d3c1a68f5486a70d641a98ffa8afb3b1c77182fd1d9d15567af9001069e40521aacfd11f9a0d3c7a6422b86aa0734115453b9e1a14b47d04539a0ca0d6c824452d8eaa1cb43b8925f258108f6849823c8a4f3d9c77e83151e990cd67f2904b062a3cba175c2eb066a0c54833835d1ecd1436a1089fa82d305a480444a19fd60bf480d4449886e209a209c72d2612111a1dbc609089108ae1158fa686ab0edc1aa900b069a407a1dbd015209a0d44800435586b60d547fd43359fde0d747a6432b9e3a0c547e642eb9e720d7477e426f866a2902123cfe9062a3cca0efcfe705fa405a0d5d05f06ba3d8a0b4cfcd00630bf47fd4001820e14b40008031212209bc33e8b0b05763b4c21c853a8063000429690310aaa40bc3938a5114aa301c60c87ab10d621c481a826f108a2fec44c8c1b07fe18945ef8497054a3ff43aa9167087210bc5a68009038a20bc1db860712b61042000c1070a5a40c42be8001071629bc7eb80b30e6200c456f8169205e06ac13788450cfa285458592a10b0e03a42a0902b05de3ff43aa930904e105a6366909101661e843ad81690cfa285495086f10a721f943f4883718ca0df41758625111a039c21b86b3048e12820b4d0830b8900c6537838b016600043d081070a5a40c42be832b00623064438903504de06ac07581df0a820b240b4816522b5077e52b87df0be232b44c490c30b5e30320d5c013008a16841644031865600041c587a114de041c3ad826f0cfa20dc01881ab0fd20df491c888d02da1a8c37641ab806209bc53781070a5a40c42f8902d22b6054c84d858b180d00c613780010eb60cac2969031020e14341778fd70e6229bc1c580b30f4203ac0d58013002e00c402280510b423b4c8158ffd00be4b1448f8c81119e104c81685391eb2077c2fd87e90efe14a20efc52d20563b4c41b81070cfa3a0c74280010fc616dc9c2852717a21974546826d096a077c07d92ec8b8b40d44388c188b7b0df4106458f86720de42c78ffc8b5f2f7c5a681b703363e122cfc2531f6103c607891ea8b3b153c6cb45919b022a746b4458f80c226c22c5c9f50d11045e08b8f248aff04f47ac416994de05a4164457d84c6099c1c545679f863ef42b38fbe8a5b0004137852d065615545298a57183215f463287e10fba2fbc5fd88a51822023c4a18fe3177600244c488f117bd15f62aa8c1904de0cac296800114ae294c36f8bfb114a304433e8fe3161610e42178435169a00243128bdf038a200c6068609102a281440c90c30d9647ac126816d09ae19440e9456d909a19722aac26f065600045298a57057a1e043ad8c87179620dc1c58a6f0f4202cc2a6c84f089514b6195839b04de00042968c1917f6294c3f1808d0fba1f844528c1112863f8c0048989290610e45ef8c0d196a2d32296c39b00020cac13787810a520af41c545298fc60234133837d17950cae5fd832b1831149e1c587a114150ee63ad82d683af10540eb423b84760ee445388a3182913fe58a8c5489f71c4c3b1843528ed13e6389947689db2cdc5aa8b24898309b451544bf99ca228c67d44a59f823e9c95e8f48892b1a0415d944c88cb1194829447f86fe3baa232cf61257a400a231c6e10b5d110e2728100848f457c1234417825a463c515433d867a3d5419d8f4e867b0cf43ae4415828e0504799440b9e9a3d741ef8f4487c71af476f813f1d6100160028f4887a73f347a68feb09de3fc2078c6bb1559024607880910da10ee660988a51839031e3ab80c6874b368c5c68db3196a343a199c2632126223c947827b1c9d0c0e5928b3d11322cea094c033010d0006000812885670f8c1e984f9222d0a2605c849484eb092c23f426f97f6305c4518c1884772ff45fc88a117fd086605c837b0829000615e800083af3aa40a2800a82af055c75481371d61074e199830282af04ec0a08efc8253000460c8bfb113222944518c1b1822305c8dd8fe302130ffc00d4107982203ce60c88a517f503c6a098da8813f44ac0c1406f80de04a2045cea11d1e185471e403fa1d6516a002c13b1d810006045800120663b4c00282ef007e027c816810704e9027e1778a6f14da0e2a01fca6f008a0e2c07681651f610016000903120663f5c398878b01163b4c5378101000a171481680f10ac203943da89f721c209c44a5826f205600fc1eb857f0b223e1413a8a6f008a3a0c742838b0166099c033809f255e40a435a88810036306a078d03120661e2c7eb8a6f25163d640908ffd01e20acc81740f1a06240cc398874f01e640ac07889e902124b7481a852525c103c681887311232276c4a58219007e1b9c7c2400594de022c0008ed3008a40c4819878b1fae0e2c0598169000a03aa025c5250bf5001639885610b0e1ed4649902a8003022c537838b01e2001402580010bc6055c7f48107280e15347a641578002178c1c58a6f011603c4002804b0612417408394070a9a18ca083c2ef08d629ba000ca6f0716022c0788005009601142b0810101ca2bd40008fed1fde3fa409f8fa11e9a019c16381f91fd6028c29281d2800303c40028a6f0202039457a838b0116012c022800120be04fc7e28f690886019c82682af058e07e4805906501460d04144400181e20014537810101ca2bd41c5808b0096) (q (ReplayFast.packedGroup 6 0x11944a090e104e23f347f588571e990f4e280845b07a512a62608f2488873c9478e84431e690c1e7949231095222a418388470e52163c7ac44f3a08e3cbc2b49044895312a479444f18cee205442a42cf89e213cc16745018a023bf2293c43300350f4e7ac813920590c1e18383d28a1b04dc26045019e4a04fc79944a9895222a200ec01d243113067fe8fd70a5a40ba254cf251e3a13bc77e446b8b6e3f02221c8571df903667eb84431eb240ac01e827111ae036222dc145026e3d8a20ac45b08d640b420a8ede88d7050c0a28ed288b73c9420a8ea8888740ac2b4902c88270bd47aa41d783ae3b4c792814320590f8e120835986b202421c5c43500350dd61198254862b0b0418a4359886a26f21a6c42f09ad0cd62c684aa865f26bc78642eb8022041a16bc15306b10a763fb933680830c7c982400180820a9412086df05d600040088da905ae0104537838b0166024441b832f06f216841dd8541066a1fb4672829d00ee01d4072914716da00241db859d1b2631546d1866314410cbe41b838b1ef246eca1a837510c6282a16bc2eb05ae29bc152804085af010415282d7065e0bac000801100820e2c1bc85a1016615043f6833500d601dc03e855716da171c87e800516490b5e020832f05d60d343b3837905ad0cbe02082a505d609040ad86df07c60e2c048883723761434a1a86a30d660cba1f1c04105d611ac1ba834c86b301c411c936486ab08e4144434d854a0e2a069c3e301a63b4a19ac4c104450cae3448ec0862b1a1c2e742eb855601020abc2531f85004e00989d6822f055c08b42e9816605949244297868a44cc2f242479fae22ac815423d81660c7c90a42138d6a439c05e87ec8083024402080010022178c21c842f086a2e340048d0f0cd64a546b482411b662a342808c548357004421c842f086a2e340048d0f1602065c86c40d38afe40b2002c0051f6101060209009042606ac1d780d30201084e02086ef035701041748fa681a70ad41954041847a01041d781010356034c0af82b50951034e020823d03560eb41d7813305860ad431c810111d60bac1ac87a125320cd422d82c10b5e040471182471d2e3cdc771821300662084298852f20ba41542c1810701a61672123c5af0202388c316834d062a00cc72e8821042614c42978247052e3f9a1a6c5af0202388c7148f15042600dc41085310a5e091c79882978b06041c1f680d30a9d06ae1d68639075e059c0aa816f02d616ac0d58ec10c6a3d2211ec0410dfa0ebc22141b1852e28aa020c041058606c41a6836507620bbc18c823d20c63cdc7f6872f0a5908f616082c3008206c41a6835506ca0ec418c86330bc608f4515829708260ba429344139d523b1c76f85e10ab508f61b283b106320bbc31c85e3082608f47d0853b1f8a22843eb44139d823b940e6862e86ab0d941d8831905de18e431985e31e6a3fac7e08731214e073412c89210a7222fc515829720b615ac0a187b91dc22294050940a869b06c41608633069a0ba4344434d9d820ba612c822b887202420d8c04105860c6c2d580b321660ec4346804506720d941b1855500be104c83190650c4e4122020c0410df9025604a834d1e42050c80c4095a08e050c797404186aa0b0c04a901d015e1a3402083a90da104ae1a681cd209502561618355036202bc34680f501860e543198041075218e42f182e90b9a3d5c0a588e713a6480c11585bb0bfe04ac04a86810cea290a174c3a90c720bbc057868d058219942b381cd05d23f4480c8a4b24be50fa332c6650c7101060208100836302bc0d8868d864a48520d8c4a102020ea431c870503610d5616183551ece4074831875521a224944c3868d056e0c9477180ef0ac2323482a89d120ba04f4319468da03a418c1a78061082716bc3994355856a0b0c388805f0d1a1d543938747076218e417783550e5e104a3a3c3390e6726c4397c84501211a36250901b1eca1a347f547118e221d54160857d1d9e219c758471185823b82382c1cd1f811bf615a826e8ddf05ac7d346e782be3f0a370c1751f851b4631c834d0d7b412c0e68fc28d7705ac7e146af8eb616ec858469b960e0044575468d85aa245c525423d839a096411e843911351a2e54680908d133c3409a8f488d0f1a1c79981351ec51a1e0a1813d1df90ba61a6878d1fca0ba42b0928d264d159e7d08fad0f1a0ba42b0928d0acd19960ef81cd1d8118e65ec801119c918d609e863506720d741d8816b1f8918d653e83ad0c672bd40088b248c5f0d6c76d462d9d8e0c54754433d867a2f0a313c78b11020d6c063461f82ca3f0a074c2ef01d104a602f81288c2b3b04293cf0d02863efa1acc35b06b2438c73185268c2720dc8dd837111190a16131848309aa0a1431240d380220fb4069460f83e22da2303c0111699180660380111b2d17ee78e8ecb028640122f1cda900223042235c2411ef20242020c0ef0ac211ac8e8857d00a201021cec7810bc61c7c27985c10739178e3be878117960dc45ad45d595a22b0c4528aaa8a3701c428d41df9d9e0d3476d41698ca6124a020c4a102d2077c2d787550a5e01022e7cedf1d5204e475845559d963b8c7728eb11db61e2c4408061018d077e0ef905486a70d4c2aa456ba0c615ac79a45c59dfa3d3c7b2852d1e9916de29d8fa68b5f1c9c3968fec8943) (ReplayFast.packedGroup 6 0x4622260c6670c3512ae3fd935a808f011c2754123824612aa25ec8731de512ae2908078895317646cd44a5897a0cda24dc839229505ce0b98544893311d46b544958022343c91080088927124c3718090892711ac3718a8d000200442c8848b88fa36ca23cc1c510623b22235c0111c551196008848f08f235aa22dc0cb091e086a0acc89702b251b2190c6c9064102c6058846488a30df422d43c18ca60f02225c37f0d5d110e1bb851a870320d427842d787020b5a215c5d3120d105ea23865e840719dc10144158f42112a1e9c47d09c50f063238492875f127424540bb8caa02ea1d3c6cb0e2d0e762478000870700445dd43758c0e2e321b9c95f1b41086610c935d01190d061a090de86b348040e44341943641e2078c0ff0ba645ac47988f912b2268447380f113fa0d140a64335838219bc10086c70dae154c28b93670d3a21fc48a923c85cf0804173432190b6081c4dd431d98322d345328bde862b10dc12843078bf2071a13bc66f04ed0b3e62c8d95195e367a14fc1cb26cd0a1630880110332183a13bc6bf033613dc50e8d3480db258c03642578402182a062c42b230a0312123c01118a9088e28b866d0db2072c4168d4713e107460e88db2843b31640088bbe843313441064209a35a2204a0a41eb8cde21543b78ef083cb0714416864483ab228c0e8c0111831036636080d880d319cc5018069014501b642f845080d301a403690b8836b199c0cc81e483572a8c0088a48833f2c6c0088aee82fb2bec0088ae882f71b14104821c82d321140e8416382de0ec20aecafb16662b8c58693a7165105667318f9e821f43349fd40f1905a450a06cc6c51ba5034e09f81451d45026e0a18efa804707dc762400f8a624bfc22340018122003c0008435085e088c4de82408003003c157800f055602440118001048213b40698335022d01de6da80111835008e00782ab004501d67638ebb07be3b5a011c24106b2090436f800f04ca00043ca8767054a0abc0488837086a10e4217800901361fa4150801f004601dc03a81b5076e4d243df8cb907a21d041f283a503aa34aa04dc3830c4902561d98da2801f003c06180910bc606ac083400f812200041f1809b01b2003c1b98a7d01e2043c27682c10129043e000800f0f2a0ebc0af81010f821d1419740f186e61e540b185bb09361fa42ff85850eb61d94340853881b3026c1208091106e00041f180d901e20c5427640f18f2a0eb41d787c50f821c1c95891770c96289a06cc3e30482024404d800101b212ac2c485d501e229f41d8831d06a6162c2bc86df110e1ad4276837505820caa078c0d90fc60ea41ce85ff151e110a06cc795075a0ebc260409b8482024441b83e30002026c0ae80d901e213b420a82bb12d228ac05c850081e303c404d8091108a0f8c08789690592398c0ac82ef08d5043e0ae800107c6090404d80910f2a1d143e0827708720aec0be819f0c4903c600083e30482026c06c8091106e175436f87950e721d6c6a587850fd2434c078871f10c22f2c08782bd12d2086405c856d0895043e12080010e7202442ea83e30eb61e5404d80d90fd203c438f8bcb10c220dc08782bd0a9a25a206cc7e301b1057604d8241012220dc00083e30f2a16ec06c8a7d0fd21d6c28e84350b0a05742ff8417092a25a20aec091087217340b0815d059229d414f85e3020e51b400885911a1e380c5c640d98fc20e1c1bf83a712d1026e1208091106e00041f1879502d2026c0808c1f0f82458c3838745256225a4183864b0f4a484a04dc16907a613b4177816907a602444228001013629f419e832101b2155425485c50ab63f3478e872d078200f448f915911b6004453940d982d20b1c0bc409b82d205e417783d3012209041f1800118ca07ac2c8809b0e861d143de80d912d21674217800909320df4279409b82d209040bc817b01360b3c2ea848304a507ae39c82bf0a5225a20b4c091048200041f18795050a12940b487c122c61d1446c844312d210e42ff801d0fc607aa0b4c285094a00041208091095616142bc85890ac220dc42283e30f2a0bbc3de825714fa0cf4190834f0a9e17fc3f4868102d213ec22d8611048e0d04276850d0b89153e2ea80f0869f1834430845b1119095e14284a50002090404884ab0b0a15841f1852d071225a426a84390576095c1a744a58002090404884ab0af216242ea86df07c61ce46a587850bfe1f8c0788a7d0e3e218419e821317950a1600083e30f2a153c14281010f8a1f048b185eb0e0e1d1418387e8850b153c04888450baa0004177828502e6159c3de85eb011a129453e833d064211aa252c09b0266090424184a50b3d159e142817305de153c048884500020f8c3ca87bf0e8a11aa2adc3430b891556817900706863d92142c54f0122090400083e30f2a0b2446c817714ea1efc21c833d0bd60234129828514f9153e120809100020f8c3ca87390eb61dd42f587e90a520af44b4453b9b62004460b434f9e923f047d68fa71d823ef40efc34f09bd02562fd81df012914e6160854a82a30544a27452d8fc6023413385bc853f0a7c2cf4501a31e4da2260c7c50f8217ac9b744658dca085222dc6df110e084a221c83716890e9e3ca82630e8a0f3a0c6c18d0799077e0e6861481b303642214095812a077a1a0cf1d06823cba06cc0d9074e))))) (q (q (q (ReplayFast.packedGroup 6 0x44a07ccca71b36033442c8257097621cc43a87cb136623a46c940c5940a234c0524099825e2fec6cb8201044a200404c84370a96123412b8b1880db0acc33e81d100ca01dc0978bfb0402089409986cd21224a8450a86f11b26366c2e6825101fa082406288ff143233940e4810101f2200436488590402089421b854b091a088443c80c30f52049416582d9093e35a403688b2824b0ea40e940f98266089433e86f104a21b241008431001208bc331851b0c5602942a581931b790266099837504a215cc502851a80cb01dc0978c5505662fec04c8611026601945c68ed104ea092c36681d11b2e033407c928b1e1a123421b854a81f3092c0fe84370a961a3c246906d1e19019633e8bfb01321b0c308860500ee1b5c333819901f2364c8488d97024a366c2e985530f0a10bc0048831038a04c447b8813117a06d48ca806482630334481899b043644542ba4125a12223a484d81250f0a0c9a07cc1990cfa1b0c29280f91b364a846cb83b3019a17bc2ee823f0d32266c2b840f98106066433386050bae145c07c8009107607ac400893081f31b5c41881c5126a340204ccbfb00ee146c36590c31da217341ba82b303a202642f985e91b26366c041851701f21234101854a81f31b2c7688375218617cc6c980830bd2366c5fd852903a21b242e686730db603e498b8c7709ea064c11f81eb120620d441c90df03fe15fc6b440f98d963b441ba90c30be6364c04185e91b3607445fd881d0a96065c07c86d30d2a19bc21781e3001211e447940f997f619bc48188f7085e125204cc51b03a21b2c7688375218617345fd81331b2e033409880f91b26020c1248099103a130c2628ea881334c5c05284f5032608fc04c424983a22fec24684350a9504c6099859f020103e628d90c30bda366c2928bfb1b2e033429481d10d921b2c768837505de04c4400881d0a9612340cb821b120624144a9899d01f24e32098d0c30bda366c36591971b2e17343399317014a45b402a914908fa0e0442a8d69107620e4255820f08c503662f180d90c6601dc097813118aa179c28d4131825e315415994551b26198c3498d9b0a2e093491d8d970aa62fec36186d70c0a19f437881d10d4a2164098887d05a6298434b82491ad200241ba8207038a4d9a097c89903a1036603b8633025e146c159867d1616074442c889901b22fec100827b0227044c1ba427b8cfa2c2c6cb86050db232b418384311b36364c00485530a2e198c418829e84ef301c13b8c02825f0acc365945106ea070486185f1140a05d40b682250536182436d867d1616074442c889917f6365c6c98d9b0a0e0cd4337863b025e3394114840321e22a1c942854b261e09ec51e9437221a3d6c6b44229865a08a228dcc0d0022368a231c51b08c5039607281008b3f123c07745918d1609022c7cf0b061a3c3a1dacaed076a2bba01fd0ff007d162e97f82728a0314047e18fa106123ec22a2c7a10815146e2a2851a872f15141cb411f8a8a047a271c54509c50cce2a283328b13151494744298a8a10a22c1c54516b5025e2a2809689071514241457f8a8a17d206fc54501bd15de2a28c9c882b151420a420d8a8a08322b6c545179515ae2a294828127151404945678a8a4eba2b2c54527f903862a280e083bb15140ee455b8a8a3a2a13cc54504f1153e2a291ea8a3b15144c444e18a8a1c0a269c5451d8511d62a28c8688c71514856440b8a8a1c8a017c545005d0f961f28ff505f2408a1f2c31306023f4a1eccff11fee0c347ef4265820209bc9548542849f4fac6d440c18a8a19742318235018107ee7438e8d1c7506ee2a28db70f821c743ca8b5a835714bc27040f783ee3f2203ac54501ee009e01386e30ba900ae420826504d2134c0ed8424804f14741f2826304d22a9c53d81ab005601d40dd8287148e298c1008a3314f61c8413180270e1e09a40108aaf104612343648625284e125c8a888f1121a2a5437f84cb043e29dc093819301f6102a015ca7b04c600ac00c82690366387c03a825083572a9c0d58aa714f6099c134824f0a9e07ec24b84611529093e12781ba83f729ec523847504ce00ac00c8269147606cc0fd854e8357298c03aca7b005600640dd824b0366291c131801904d20084126824b146628ec0cb81ab21222a84051808300ea3ad41ec8eb88357098c00c802704d206ac07580cd1e023c0c1ec8f0487cb0f94555454f948e29ec51d8af7155d0f962b280110ab506ee50282630056006413481bb0a9e0f922b2cab3002229722adc89914b1155613382630aee25922a7c7210e1e209a2a6c7072501152e687801117bd03be2b080cf0f5e1f140778f3682930524486450d8a1a13922a2caad0022295a0bbc58d1429043608681768a730e7c4ef40c981922cca05dccfb18da03ec59d40b7817602dc03981268a532aac28ec01114a5146e1338ed48a1b3fe417987508a03140418283131f6914067ce830d1f4513ce7858f0d060a3c1a14ac543052a1faa0b9c1730a9513c639f90ca89db1b3c9e6432f935e4a7c19741498ef21bfc0a4856500c9046e10091ab2479043608d810c866f4a14934833689bb310426e8b4e821f043c4d644bd8d9206744078c2285cf065c1734397872e26aa24dc6810935068650881a121f5044e25e8ac0811b046c0468112844703f411144e39d86) (ReplayFast.packedGroup 6 0x9dc00f852902e6009465685f10dda1a8435186a526fa46ec3ef87db0a3a06dc0df84d701b236e402081d3009e0c7c04c802f03ba0642020c0d9008228ac15d8178837f14a4012867d0be21bb435191bb0fbe007c3ed851d0d424df434f915b195a2c2c51c8277106e1b7c13682a1109e451c1748db90576122495581790b8619740df822306390ba653787ff05d20b22111c025195a14a433e85f10dda1a8c8dd87df003e1f6c28e8173092e004462a81038022479448687790206486c6d38af71a19040e0088b99170a2da425e8b8e804b05cc00f8837004a10c426b943513ca153422440258206004462a8173092e0092081c10306e905ce33e8b0b147209dc00f90d50b52189443183ff01b1040e33e8b0b04ee007c400822322b61bb435186b723762fec3e5834f177615344f287cb1472070428d86391816040c33394110a2a24343bc861709ea101c0b981650816074a1a7cc0b1806145c081422384ee19f458588370b9a17e4285834f216e1a8c5fd8bbb0382105420c8c07230e088a20acfb309d23ef21a7c67d161628e413b801f0dd205b453781d3017e0ffc00f941f00360d3c8dd42778cfa2c2c51c801f0cfa1284861915b0dda057c35086a32376184c13b916f13ca105213bc67d09421bb435190d52376007c29484b5056a09da25ad0c30cfa1bb435184fb237509de8ad816b04de1e8424b867d049a071c8618b0b0a3a06342a58bbb06ea09dc28d418d80220632250c01f0be205d485b86a32376184c4f28a05082b1534186c435104d040e0088bbb17b2301c60581c12822040c2a9830c879b0044601418d98aa00961ba8b170a35007e7f18529106e19f436f84a1096a10d415e877d0f0210bc2b684750b0609f42ad84d90c1a31fc1e6818d003e009429184152542131213ec7a104f9136663285291fc61df43c085830ada0af425a867d0ab61fa463f92a108a6131651c87fe897708dc12844b585863f8a250c7851fc5127e594869b15e211f419e445782ee28e220cc0110a8e12d45e8810304450f9623b848d17d10c16571801115c10c0e033802e85f321ec18142f7946a004451742f58e924d12064c0c91b450ae69de8db2856f182401d82f7225e0adc71482f31c4d0ade17f82f51d05077e3018bff08ee2fa2021c60911761584021804f047a1064110803b225e38bc7258e4905e6391415c82b70546394470881df1c81010e71f83e505f2392401d83050086391217cc2f91c910f961f28419847a07dc729404391761634304912f0ac21ab435586a90d3e4424059836706720d841d98e111c9a392c71f8e55008639020c6c8530cba10640c6445588ae11541e543e59ca638fc1898e4885f30be471f439787ca12820a4c201029248f2180c0bf0f321ffa111c011093e0c02034c6cb00d1006600c83968413175c11140d98a1e1ffa01cc03901b1027604e93c4805700ac104440b84ce12ea134c2690ff2102a109c37d04250d3e41e834e87a71b241e944c38ec613e224fc4f71811122635188ac88b71b2c9118ab926c243c42a18100878f33740418b62860336440088c0085ef00ec17b82f306023a2217bce8305ee3a5a1e1c3c3078e10ea0ebd09123210126027804903ad0ede008848f0912344a186d1850b61034e404845a8137026c72c8e61061a397204dc09b060a0c4c744409b9d2e0c24741400b8136002c069849f1d5d026e1db809a86230c44279830b09b10c462798fb106223e721c9c05f0726179213cc27908d1034e06986610015034e33080d289771d6c2a24159899a0562255c5b30abd11962328240895310ec0fa82c8894b21443108824893f04fc09c8ea6876f04f41db409b9dfe051c04d407180e249ba242c6dd274911ee269844c884b210421244798bc6177c592447389522c92237c5e32676365a235c1a7005d11966328a7c88b706642e490a308b50ede3308eff026a3c9a18ec31d18190cde19b8c1517f211cc5f640df88ca037a19bc0111ace11f46d642818e8a0a0214fc577076d037e14f8be908f62ffa02bc263005e037c02b8598853f12142378bf281b31cac297882080ef0a7ca36406580ca2fec235806c80cb01dc032889f01b1019603b889f00ca178a177c2ef0f910996177826482c70bbc0b140ef85de03ba140c2ef050106ee17781ba82030cdc080429585de0a521cbc3970201118e9238100888b129408043bb85de466a0acc2ef02b10ece177892287630bbc953401385de004a058c2ef01610eae177850887530bbc8bf438185de320a19ac2ef110900a6177802883530bbc0d4432d888a0402046c08d02010c9e1778842864b0bbc94d431f85de19e218dc2ef24290c6617786e485cb0bbc172430785de29b216fc2ef1c350b6e17789d085b30bbc85242d385de3532165c2ef1b490ace4858100853f0bbca24429b85de393a13dc2ef0f49095e9e1810081db0bbc07640e181c20402124c2ef1fb508fe1779298845f0bbc731422185de474210dc2ef245d0826177908e84070bbc4c141ff85de0eea0fec7bb020107ae18f810083c70c9408040e781ce04020dac319020104c618d8100825f0b7c080412585b60402089c2ef076103e61d5810081bb0bbc3e240c58f7a040204cc0dd020101b62f180d900cb01dc0998065044a04bc5fd81d1056601b46cb8099018a146c07c80090862)) (q (ReplayFast.packedGroup 6 0x9200fc00b0d9a008c2c681630bee15ec2f49091003e16ac1b8805b10ca037c2938062804b0ad416082c31f1e10142be8397100200947f384df1f99018e12884e480b71b7c44693b70c9a194c41e870d0d6a094405880318866061200fc02302c64f3c00585f70556056c2bd86cd0dbe037c00f80b10a4e1ad200fc02302c6007c00585f70672161c2c6800510f600c402680e904a228149514031a122158446682b50061010683184df20a900c67c780410062009416082c30afa0e5c26f90c720a901067f68fd11f9a3fbc3c580db018e01047634025804a20948b983d7072e00c4a2e8755122e43fc12e82910afa010602d89c8806300c48044025a04a0bf4810402380161b3450a86f30c9a193c33f816b04a2044c26a8891111a0b4ca2c400b800a002c86180dd0082192c326867b0cfe00942d588bb064e05ac0b381550de61a8435185c7111a0dc494184e501be09b40dc81f7117604cc1c0802309fa03dc7d48fcb158e00d2012c00b0082193444586a3004a1bca020c6f5004b05ac45d401f81660d8c4479093053500764518d68802f3bec77e82f31df1002e0b788ba800b007c294800500160e2c8dd87db0fbe147400e80170a95007600f8529106e1b2c16688150a9d005e21c842f03a2146c0048cb506e900160028025003e14a430986a3003642dc40d84830175002e33e8025000a0e2c8dd89e50a9a4354089801f106e1b7c00e81cd00820d3413a8017046e002c34f86cd0d96030432e84fb104e18a485880d500fa09ba020c01f004a0e2c8dd854d13ca007454680c8803b281418640178cfa007c41b86df21aa46ec11b82330a9a113ca32400b804a094400f85290dbe1e1421a86250036023c11991bb0a9a27941e0882709361b2c2704005804a007c294867d003a010434f86a30d9a46ec0028817103617042a783ff106e1b7c53787ff04fa0364059807d21622a3413680eb0eca005c21b9306800b19f441b806305760104365801d0d4646ec26190d50d3e009436f800503a60df485880990c66002c37481ae819310e4128409986fa170c05c841e800b0104365801f00c6507c38c8db90e921a8c8dd867d0986435436686b70d4a00944008529009e08f40758469015e1a3c15d82a5085e10e400287e901920ef404c8bfb093a0cf431c40998022026408481f106d1042675b8b67078d001624b84d5022e152c0c681df000a0ed47db40c98736032414283750982199c4db88c30929026624f819e80c7007402086a323761b2c33e84c321aa1b34012801f14de1ffc13e80b3249201f41be80d904da0a8442782c88083007400f85290cfa1bb4020806314de1ffc0598109013209f43ff8a6f0dbe205c40d854f0b8205ca04cc15d095602620b9c0d90b5219442bd90e682bb042400e80630ffe29bc020867d0dda15ec04c4109803a018c3ff8a6f016642dc0128837112250d48dd886305da135405dc3150035018e00f83ff137a007c33e883707fe010437690b7004a018c24281ef011d018e012801f0a5242dc3a48439022e19f400f83ff003a009402080630176074c3a486df13ca209c00d818681770ffc05f809988a21892031c01f07fe1d2402090b7003a009429486df00c6074c3d0852d13ca1fa4413876508720a7c047c4bb0c49018e00f83ff0cfa1bb485b80250dbe15ec21c862500361ad411982508083007c02083ff05e9010635590d502b619f4376801d004a29bc3ff827d01660df417684cd08fe01047198e831d1221d405d404182b600743ff80250d56435413e837d14de02cc176826d0c120ae406484350872002402090bb196a018a020c01d0d5643540ad87ff06fa09f453780b305da09b4004860907490076020801d0cfa115a020c67d254228e200ec08f0cfa030437680410dbe02648bd8a390af2007421b89ed0212189200ec67d01821bb4294801f011e010404c917b147215e4848884f216e20dc9588025086a007408bc48304a1007601281171ef216a42a087ed003a0b2208bc4511379042610991ba81330264060c6a307de46ea04cc01f07fe0104149808f0cfa009485b86ed01324a1451c90910b0a15e421c8ab504a242dc29488370cfa1b7c060801b005a18a48dc4099a16e19f4376801f05760ffc0478041106e4ac401288010a521b7c51c941b212207f42bc871310c21ad42c187e9079e08cc1c38c650432125c21c854b0132057408b8173021207040e28c3a82e712045bb93b482bb0c140e081c515f1026604c815d022e0424167880308ee3592084cb8f16a62dbc4788b788133042404c837482132ccc08b848108da35fa04cc803124e2bf46178116811f056c33e8529106e4ac46a583c0808319f441b92b103750096012867d161628e413b801f0dbe1b2c861881d229e514404c85f10036121c22d81d3237604043d08416804b19f45858a3904ee007c0128a8d049a023c34990b70d4646ec4f2854d104e0ffc13e80d8804b19f45858a3904ee00940208a6f0ffe02643518103a1aa0df48dd40998cfa42dc0b686ec8083009400f85290e920834020837d021246ea020c01f0cfa2c2c51c827703a60ffc21c80990bf20094294801f0e92083424b8943008102660128529003e1d2410684970cfa2c2c8da894322b605942a48041863a00944a18011048e040c0e581c116dd009633e8b0b1472) (q (ReplayFast.packedGroup 6 0x3e540ec87731fda1ca49b69068811b0234049405f80be0d141b640938dce40c47e1815314de074c00081c700ca0014049822f14560354264409380ca02e4833833306f618e41528345201102360b08fc281170d1488783a3000e027c4a040798c8629ba02dd0c30001014e1579008809b0a948044043a0c61d5401c825d20aa24b487882d9139614941ff877300771ca4834403182e23f0a014c61f14dd007e80483450a6a179200bc6ed02da1bc2005c017001600c401d801f0c660e6431c401f80523c9200bc03b0062002c02180050022007c53780170352344441280b120d1005e018800b003e29bc0088077008600ec00b82e30aaa09fc23d401f8022007c03b8043001600c401d80170cfe001453a80dd0192031c276808b1151005e2aa886503a625a43a2801709960eac23384610ace08441f883d0802f25a40e9804d025a146400b84130131013606e82810d9a098405b8180807700440854031803e10cc1db8011008600c4133800b000a007c08982e106ce0d948e78657107a01e40268d11104a00ea026c67f00a61b2c22040318016007c43282b504de044c1d584cb085a00c201dcf3b0053032c319400b8086002c36f88650086001400f867f005222ec3668a430076016c026865301361134884404d8dbe219400f8043000a016c33f802911761b34521803b0022013404581c30119022e2198d10809b013405983a90dbe21940218005003e19fc01488bb0d9a290c01d801107960b2c22e8287080a343a02dc67f005222ec3668a43007605dc3ff403b8762004c15a823d0636013c13c80b501160fe415b803a809b1b7c00f80430cfe21940148005002210cc1db8d112791010e049807704aa010c026811300b608f42864043812622ec03b82550086007c43286df0b2a0c9405a80d2812701dc12a809302060cbc04b8281279e044a081c09314ea040c18840938126263c081c11306ce4f3a069c31b07664714226805b8226040c88480ec803f034c11282510212004408686cd003e016a086c0d304020424002801110ca1b7c08686470ce6290c08b80cb02361ddc5c7411b8402089408b80cb04a200442478f0d064a3dcc0cc8b8c822f00441828b271652123c777410d81a6089412886f10211016e02d88bb01ba3c3a069c0d300ee0942069c109000a004443286df02b205f45a98c57043a032c069848f18c23c343398028821309640ac8109073a0872084c01102120e745c741098212096404880cb021a045c36181990236047e24b877a822f00441ce8da6821b032c00888650dbe19dc0148f0d0217123c6d94109932a00441ce8b288207095417840d9915e127406c410180020cdc07980f98022122c6b440f788ca0242076c2550a0103a602280af060503862f1849317f50306060809081bf1e8427140d987ca12645ff400f806e003a067c58700a203b2064c741018f1e6c2c940c18ef6090205fc46d0b5902f66b48db308ee152a05dc2ef047e29ba058d035061e3cea04cc0171ea60bfc7ac4097812e026418582ff1f5502664c68fb0812f24e4785409381263f0c7da830b1e1d024e04983170b1d024e7d8830f1e19022e1fb818a807700ec04582f303f502360469038811f0fa41f58fec811b0f641898309206902260ce8a4280fb07cc45a405988e6178a029c1ad08d5008e2e98022809b3194048402f817202bc5ae40278802009c00d802f237615ac21c81b6805f100441286230036182436f8053005e016405a804d004e02243ff8749054a01f421d81f31dda0242044c3ad01d22c7a02cc26f03a6086c58f402f88022094311860923aa4d5400d84a50dbe009c3a084d300b2132c26884d5087607d40f681f3034e06b432e802f0aca18cc93d808d023e01cc044408d835e0cac1d78b1e8113148c8448090805f02d40c4802f0d6a0f2c091879880b3100401387410419014e200801b004e040c9aa80530e82134c296888a80a7100400d8103104a188c304828f094a1b7c013805904361d240da82bb054a014c14e81eb024a196403e843b03da07cc0d3865d0216043401782150a420e7c35a80bf0e1a166a02cc4010036040c41286230c120a3c25286df004e0164092865905ba0224046938108762c7c0f981a7035a29bc085802f042a111414c8b610952024c8eb408d8cb20b740928401104a188c25286df004e0d9c1be83790202023421d84a903da069c425853923ad02360ee842481131964092801b004e03e4537810101ca0224420938109a2077497340898c12006c36f8027087607d40f681f3034e2afc04b821502460c0435a40598802006c0819355011201641d68a6f279e0bba02cc4010036040c04488250c464d5425286df004e0d9c1be837914de013419a82ef09d601649db91d709510226200801b094a1b7c01388250c12188c0148a6f06ca0d8c1b39381112610ec32b81a7035a01e401780bd218901f6268856703ba1fe4212406384c6099c3ff405b87da0044211402589964f6443287d90cb2118c1e293cf0b82022401280f9011a095c1c4829901c10096432832d08660942011c6c7019a12c42388193132e133a00fc35f15e2033c5fa400b800a002c84880230bee16342c381630672007c03b8a9309aa1a9c18c83b101be0834384870b077e0f5402d82ab0049016e002843a804b0c642b083c92796) (ReplayFast.packedGroup 6 0xac818800d02763d9c7e180390472179449290f70026050479b81eb203a0b4421e8791068a02bc0078e971d36036c334887b0b46136c968806f00e600dc21f4039805640c40178ee30bca43fc49e841c806f1bac210403189ce412a006c02f1dc600ac8188013057a0a94831900900720d142f2829720aa249449590ff00221bec47688cf127a0e8c04b804305b23cdc2b083d707fa00cc09480d71f2a149400690ed0c22068a017c2bb002500ae15a8012803f004c0f1825f01523cda009c01f00763fb400780310ffe29bc7e180131dc601141838f57251641542b08a670a4a07e48c8401380a240247e1803b006200bc53787ff2062007c7f6800f1d2e3a6c01b85e5007a249401583a9123241547ca94610e6e41a413983d707be40fc009805304620b7c18c8b6108be4392029ca6f001e4b4407685e905bd014601890310076003c3ff8fc306aa412c1a483770c7100f60188a6f2062007c7f685e50b020182018c05100a600f41608ee31fda111c48b90ff007600c412e835b0d79014e007811280a30ce41608ee300760dac80492e306ca24b44ba901d0f220dbc82583fb007b0b0c831402b8b0e01441dd401f803e3b8c160801f1dc6014c01d801f1dc640c453782c71fda418c022800f068a0e848c88525052a165a00fcfed0056144c00f82c3206100ae00f90310586007c8188fed20ba00ec831872d005640742da80308057003c1b28112803f01ec82e803b0f96003c1ca87ff003e00ac8318b2b05920ddc221827b239900ae00f803b072a1ffc007803d20120a2417282030056019201ec39514de3fb482e8147006e0e4c292852b20aa1cf4028805b0a21007e1ca8a6f0ffe41740a3803b003e41740a38377007a0d2482582d71f8500f6007869a80773fb47b3803b007a40c41a580551dc6017c82e85a500f20f744a0893d21c2271c37b92c480f340c482e8f670b4a04ec3e5800f165e501c45d405f9ece00f481880551dc604ec7f6803700ba00ec03c81e100be021480488c9123201f403040799ece00f481880551dc604ec7f6803700761ffc059800f060a01e406790550e6e01f480483e70752003c7ca819b1666488c000407d807a40c47b380551dc600ec00787ff019e41540f382b120c501e6818861d00c3111c138906305f6415202ac03b007a1ffc05990311ece1f2c007805520ba04fc2d28b2f280e492202ac2af0076011401e90311ece3fb4007900900c2060c4928919052a40c4138905505f6161c29f92e120c613bc834403d805200ec7b38fed001e015445d856100f20b0c16d906320aa323401e898480f33d9c3e5800f20ba501c09e92f680ab04c480e80ab06ae106c499893721c2237c223906304e2415417d905d0b4a16e201dcf671e6e29bc137803b00aa3b8c09a800f00f20ab4804835d0d3501e602e8135014e003c19c836120124b6c49588cf11be41f408281e1044a09447e1405594de0b1401dc03b20aa418c7f68f3704de29bc00780551dc604d402e852f28824bf446390ff25b640241b0811280ab0b04537403ba0c629bc0148a6f0076231c01ed0ff25b600c201dc00f1e6e04d417b8fed00ba1cb4537907d00763e54018803d014e096c96d83e7124a06544ee403b9fda3cdc83e81e1026a017401e800f05ee1cb4053825b00aa00ec80492db07ce24941eb807d13b900ee1558a6e80530b04771400f801e00a4018c2ab201100a601d906301323fb40188ee30266003c7e1817520ba00a479b85310e5a00f4410403b801e02347b380291e6e02647f6803d00f202c4392873d20aa02d4771803b0a5615a44689440816b0b1400740b180520264137800f055a402413580b520ce0ee43ad8265216215740588786816b02347b380291e6e029c0078133013600ea058c0050001027e030835d1111026e030835d1965026615a800e80f30eb400740318062003a01dc6e120b900a635d800f805202347b39031001e419c1a58638805300a4158803b00f2417453787ff001e419c818808d1ece04cc80483910eae4324090878905de132c032402980763fb40148ee3006e29bc0079067206202347b390630e5a15bc298864320b9023e002806480770a9401d9008806b366c0088c0a801f00d480482a5006a40247f687ff14de07fc04790631f8602347b3813302ca05b4771905d00ba003a047c0350562402201acfc3006a05b401d8a6e80fb05fc0d94035806a023403e8179057e29ba03ed05d006a02347b3903102660594771807d01ca1c0404782bd1fd9023e0308037010e231c46490ff123228fa03ed03120ba00d40468f67068600ec3ff827d017609241be904b00fa1cec20587f7089a019203ecfed02ca3b8c0468f6700c241a403e903f08120f841468581277d01f67f690690e6a0594771807d006e04cc2a5858b078a14ac205873d20a901f61eb808f00fa3e52049c73b04d100ee15e8035811a3d9c81883430266418c1948755125a43fc4e5893d0126074c3ff8fc302ca05b4771905d006a14c47ca87730746086c01d4097a062418c1d1803920aa161c02140939f86418c0498ee302ca0aec5374093a06202347b383291256237c467834300c204cc03d8fc301263cdc0bc8a6f014e51040d5907d020a149482a81e1044a43c42fb8156812702347b38329125a272c3aa8343026605b482e80350a62)))) (q (q (ReplayFast.packedGroup 6 0x1b4c35a8193224a218c1c284d3090651942c440219d62003c502824d0c66385433992a10056430a00fc00f140a093436586730c1200140348a03107a4644051802100d6007c1e48c99074d007e41f86df09a611d424185590d6a08cc1c787a106a6103200cc00b001e001c10380010062281412686732542430c3538633000a2e34337801921861a9c00280090a52509424884828033129c31c80090d22366a005c001001e2814126863321861734365800708fa1b2442d820700622e3433780831b2e444c14188ff1206242431f863d0c820c844c888f7144607a42b1853280030754000400783a200dc01d803d001e00cc8c7863304860014a3684cd041e196c329884122f203d4003801917f62194018800b0cb2330c1e38b63242212e447c8ce111ce16fc9368cde80332ff4673800b0cb1001e002853b0672133432d91790c9a18cc121800528da00c403b8b7b000e00641ca81b12186285401f8a42800f20fc4158243000a51b43b780071ba22e345fd93171092290a00cc4cd27b200bc03b811d28da2dec329865b22f2210436f864d00e220fc41e86330486001429b8031059210ec1e183f300f6019c051851f003203a400f8d97012a2fec2ee80cd1a9100fe5fd83750222365a01ec03d034a4fe410b946d16da0464191403d806e00ee6c08005003a361a01bc493006e22945f4403789261b8c546823a8067228c000c53b006e001401988a5066e000201cc005001d00de546853a806700440198c1d0022001460a40338dc6003a018c3cd1b2500a63d48244804b066436c86c9247a27840a4890d10de17f200fc3f50149005e33986cb140a094400a84030ce61b2c8618a05002e05d41144013804a1bc2001c0dd0005003e048800f05d62fec1ce81d0801f003c00984370051003e007801f006207f40628801048220dc2ea801f00020bac5fd8033001204042c880f710ca50d42f18db309fe12349fd854b121a433440b881d0a3a1de44e6854f06e61dac3b285c924060dd402c809d049d00ce01b8240806300c4019403784da0402019c2eb048220dc2ea80010026205c40d8db310ea04042c88c65286a095426e854f0a323d2a018c2eb002620741b980310b9a04041758bfb0482164407b826d0012178c31884fe8063007c072880100260bac40e83730482166c08084f50b2203dc136800905d62fec2f184ff021e1ae2009c2eb17f60004009854a805f2dec26680df28d9003e007824080530904060800105d6094c5fd84cd09260cda00fc2eb0482024441b859d018200a41f18887005e35a413684cd01ee002462a81cb003d00be21e810080531674120802f08f200a4080402f8482178c2ce8091020200a42ed91471b2500a62f180c1092e133462a822b06ea18dc079401f9b3611bc0de4013891a36ca007c091001e214c06080010026152c00f8a39005202fc05e401f8026152c00780c1003e0404014c2bd05863e9422987fe803f004c00780c10122175439c81bb03fa040442988370dbe2194a1a8d4b00ea0b0c15e91c708a611544b44013886a0242007c091086a024441b88550d0a081406084970002036438a818d020d0036371806c800f04bc04985368007003c3198001001a001c818800320ce003c0098ee3027605047b38f370b763d5c53f9009003e15842f98029044200bc0f5901d0676010404784f0805f001c81880131dc6050479b800f02763d9c0019067001a16ec00f8029044215847ab90551fda1ffc533844b0a5e418a014c04f01ce08bc3ff401f815e03ac5ea804f06fe1ffa009c00d000e003c0098045005217a400f402980260114006800700c6000c833800f00523d9c03380e925160544968820b0be60e1c2e891908053003474a8029005717cc07a8065000a14ec0ea8d9b1b2603f462a82750d4e0dd40f280088053004c0228007001e007e45d82bb0889004e00680072062000c8338f3703a604dc28f8f66801b0004003903120ba051479b813f1ece051c7718fc3251602bc0019067001e01940068f510fc6103a006c00320ce169c022800f046217440eb40078052000c833800d1ece001c79b814320ba06c437e400d800e3cdc09a8028800f0b0c1608ee3001e0ad47f68fc30006419c2d5901d05564024831800711760b0477182ab2012000c833800f0ac2044c16983391ece010409e858720b9001e223891721fe0b5412e812b1ecd000e00182a50025000e804802b2062001c0178ee3052e00c40019009005640c4003802f1dc60d14007800d203a0be406d400d86f62c22001c02f1dc640240158007001a41740018f670136029c03c8f36800f40c4001800d20ba004c0078145027e012479b82211ecd000e006905d0026000c79b801f0286001a00fc01f005e3b8a00fc0031e6e003482e8013006600dc804801f20620e4c04585250a5615848789054803f004c0da801f203900de0098037054640c201bc0370006003c1ca81d305120ddc5848349209608e47e1403780063cdc006905d00263d9c05385a50272027c80482a71dc6017484a901d036a40c41a586190df216e2001c0130006001e15d8ee28007004c0f1903103d6407419f800d20ba051c7a383a30006001c4a0893d119600fc04390090a620aa4831400d802601340178ee3005640c400681411e6e04ec7b38013009e003c110802f1dc6) (ReplayFast.packedGroup 5 0x3e42e681d10d3e125c3008bd51486081c42d80710aa60334302876d1e3a0f4c4d1835113f9007e00e8011003e00c46cd800f0bda4ba4007801d003e00c434180111b3617b40018339014223549c2878321364a84861814e803f019400e800f0cfe14940088005000214ec00a80091b3600ac41680fb0402072c25b822d121a243c48886ff0ef22574473801f0a96104401192a10c01008e83983db2225007e0e88525000200ac1008015000a14ec33f81c901aa4a84300801f2226219407c401f800600540088601003e0334867814b1b460e543658023045100760328375001e001429d8011002a000c00481c503a21b2475e8da30d9619cc8618a0504a20004848937b0c02252401a80cd003a03fc25683411dee03c40c988ff120a01ec91189a1133a14f421540338d9600440b4880b1a1d00be2f98030804b0754047853a804719cc36d86cb030d00864048a42802f19ec01840158c66000e0328003005600040e894550bc6229407040038006005c219837480070744032800311460092001c0150006152c00b837503a201945fd8201091a068428d802501a222842f1400380ca006c2a581d1092e2234420883d001202b425b84a3030a18e45fd8659091a0fb40014017802e074401188a30a75005e0e8806517f6005c2a593a315ee047c29d40178042146c0f08225002e003a012c0390a75008e01c806480432fec0e081d1002a18040328025092e3af43bd853a802f1b2c8a78016802b01940078cbf000a1b341ba853b004200ac011801503a220244518bfb01f225ba015c38318a9008e0078023002b005428d402380ca003c65f8375000a1844011854b036e066c29d854b101a18440e8882523ba3e642408bfa80470a2c011803100ca003c3668021197e0dd42fb8529005600d42ab85f7022a219436686df0de62c2c323864b0c9a19248798429216a223422c821101c6057c02b896880570194002853b105a071430286710daa145c76488bd11e6243c52f86391c4230845dd4023a122003a010d0bd0001007e31985dd0c010066844803080274244000400b8962008c044400790ca132c32c8467042249cc231844d001e19340099322800300045fd80011b66006400780050016290c003847d040e00045c68eef001e00142824019801e00140058a43000e11f400080311da21b3403f8d9709ee14ec40481c320b1002e00786cb1da2003c0008031140a0934319800b01062e32005c00f0ce6002c95090c30002281412686330b9a1b2c003847d000a00645c6801f1c3238547698aab0042182423e86c9040e1b7c07a81cd046a08c40a688e111c60c8437f8551043e)) (q (ReplayFast.packedGroup 4 0x7240034019805608040098009039601948f782270102366a00bd1af095e0d6448680d5163e1bfc4b182b280270094032801500262e345fd800106623392009c02500ca09b46b48db30056004c6cd8caf002e00646cb802f1429006642d817a8027019400280251b624d7425f801180022fea006c1330095002e09980ee8007140c0184001801e019400080050a76000c006800b002231541ba84b30f4e109c2a5400183a2000c008800d0002315400a91f9121a22dc37f8005040e1b2423e885b0026522c8898879018600a43004001800200d2009c53b00660082001c00303a20034005833900220054009801d04a200646218c3116a612340cb80651ee6006c26381b7068e00b402384eb0d9619cc09392690655006600a86c901f6152c1ba848d05cd004e213800a801b002c213800b16920192000c00f001a1b6c2d1800b0672004c000867b03b62104658818f0d461aac359946480270744009802b194e0052009c0650c02004c00a8601000600ac00e837504a232bc00c401d885a002e0078009002a019400f80050a76002c0188001041200aa005c01d003e008c00590910c01002e00a8065000a002c219854a80470194002801d0cfe007c00a80ff0dbe000c36a85a30672004462a81cf0496090c9748ed11516424413a8a051ad2) (q (ReplayFast.packedGroup 3 0x50942a54003800e038403280051b62002c6b48bfb155600046728db3002a00441ba838d1b46430c2e684830e36366c07c8d97001a0334001916d004e488a008c065000e2fec0008ce509aa2a2c070400b80ca0064432800700ee0cb2003c00f004a00540088ce5002e365c6d9802b002600240e5806517f608040668a2d1ad22194265800723de089c6cd80f50fc62a6c32b85cb0d62119c32c848f0015001e0088ce500ca00ac00980091b662fec00b8d97019a28b40038d68802f005400b80198022339200bcdb300ca00146d88013001200ac00c8d6924ae152c00b8bfa803301946d9802b17f60064003c90d0dfe) (ReplayFast.packedGroup 1 0x1e0194002853b03aa001c0708065000a36c40058d6917f62aac0008ce51b6600441ba838d1b4619c410390c30906000c35383c90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33977 : (runProg 6 (evenMask 217) (s33977,get4 s33977 0) p33977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2946,(R Z7531 u94 94),(R u1 Z3 1)⟩,⟨(R u45 Z622 45),Z3823,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1349 92),(R Z5158 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2101 u120 120),(R Z5866 u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z154,(R u64 Z3220 64),Z154,Z154⟩,⟨(R u84 Z925 84),(R (R Z4454 u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1532,Z5431,Z1532,Z1532⟩,⟨(R u107 Z2276 107),(R Z6457 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z318,Z3452,Z318,Z318⟩,⟨Z1104,(R (R Z4809 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1768,(R (R Z5594 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6902,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1191,Z5009,Z1191,Z1191⟩,⟨Z1979,(R (R Z5743 u56 56) u120 120),Z1979,Z1979⟩,⟨(R u84 Z2669 84),Z7215,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2993 u126 126),(R Z7603 u94 94),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z3878,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1393 92),Z5217,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2197,Z6008,Z2197,Z2197⟩⟩,⟨⟨(R u84 Z187 84),(R u64 Z3276 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z988,(R Z4554 u96 96),Z988,Z988⟩,⟨Z1577,(R (R Z5477 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u109 Z2315 109),(R Z6594 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z343,Z3496,Z343,Z343⟩,⟨Z1128,(R Z4860 u96 96),Z1128,Z1128⟩,⟨(R u107 Z1828 107),(R Z5641 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z6962 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,Z3680,Z483,Z483⟩,⟨(R (R Z1223 u20 20) u56 56),Z5048,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1995,(R Z5774 u96 96),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3044 107),(R Z7702 u94 94),(R u1 Z44 1)⟩,⟨Z773,(R (R Z4108 u56 56) u120 120),Z773,Z773⟩,⟨Z1468,Z5257,Z1468,Z1468⟩,⟨(R u43 Z2223 43),(R Z6238 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z244,Z3333,Z244,Z244⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4692,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1596,Z5521,Z1596,Z1596⟩,⟨(R u45 Z2335 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z365,Z3547,Z365,Z365⟩,⟨Z1153,(R Z4903 u126 126),Z1153,Z1153⟩,⟨Z1877,(R Z5665 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z7032,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3735,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1281,(R Z5089 u78 78),Z1281,Z1281⟩,⟨Z2038,(R (R Z5798 u56 56) u120 120),Z2038,Z2038⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7365 u16 16) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3143 109),(R Z7785 u94 94),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4212,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1513 u94 94),(R (R Z5299 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),Z6334,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z285,Z3392,Z285,Z285⟩,⟨Z1082,(R Z4733 u78 78),Z1082,Z1082⟩,⟨Z1624,(R Z5544 u96 96),Z1624,Z1624⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z388,Z3589,Z388,Z388⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨Z1943,(R Z5707 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z7138 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z565,Z3771,Z565,Z565⟩,⟨Z1316,(R Z5124 u78 78),Z1316,Z1316⟩,⟨Z2067,(R Z5837 u126 126),Z2067,Z2067⟩,⟨Z2831,(R Z7435 u94 94),Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2958,(R Z7535 u94 94),(R u1 Z9 1)⟩,⟨(R u45 Z634 45),Z3842,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1371,(R Z5172 u78 78),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5870 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3255,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z936,(R Z4474 u96 96),Z936,Z936⟩,⟨Z1536,Z5438,Z1536,Z1536⟩,⟨(R u45 Z2298 45),Z6478,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z326,Z3458,Z326,Z326⟩,⟨Z1108,(R (R Z4822 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1775,Z5605,Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R Z6919 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3639,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1195,(R Z5015 u96 96),Z1195,Z1195⟩,⟨Z1983,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1983,Z1983⟩,⟨Z2681,(R Z7239 u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2998 u126 126),(R Z7652 u94 94),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z3884,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1442 92),(R Z5225 u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2203,(R Z6066 u94 94),Z2203,Z2203⟩⟩,⟨⟨(R u1 Z200 1),(R u64 (R Z3285 u56 56) 64),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1019 84),(R Z4572 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1581,(R Z5501 u126 126),Z1581,Z1581⟩,⟨(R u109 Z2322 109),(R Z6722 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z348,Z3503,Z348,Z348⟩,⟨Z1137,(R (R Z4866 u96 96) u126 126),Z1137,Z1137⟩,⟨Z1849,(R (R Z5647 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z495,Z3688,Z495,Z495⟩,⟨(R u84 Z1228 84),(R (R Z5053 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2017,(R (R (R Z5779 u56 56) u96 96) u120 120),Z2017,Z2017⟩,⟨Z2734,(R Z7316 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3076 u28 28),(R Z7771 u94 94),(R u65 Z64 65)⟩,⟨Z808,(R Z4158 u78 78),Z808,Z808⟩,⟨Z1477,(R (R Z5264 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2227 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z258,Z3352,Z258,Z258⟩,⟨(R u84 Z1038 84),Z4708,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1612,Z5529,Z1612,Z1612⟩,⟨(R u45 Z2339 45),Z6787,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3555,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1157,(R (R Z4911 u78 78) u96 96),Z1157,Z1157⟩,⟨Z1886,(R (R Z5676 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3741,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1293,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2046,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2046,Z2046⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7384 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3151 109),(R Z7792 u94 94),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4237 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1517 u94 94),Z5304,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6366 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3399,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1091,(R Z4751 u78 78),Z1091,Z1091⟩,⟨(R u64 Z1640 64),(R (R Z5549 u96 96) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,Z6857,Z2476,Z2476⟩⟩,⟨⟨Z392,Z3595,Z392,Z392⟩,⟨Z1179,(R Z4981 u96 96),Z1179,Z1179⟩,⟨Z1956,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z7142 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3794,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1326,(R (R Z5138 u78 78) u96 96),Z1326,Z1326⟩,⟨Z2077,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2077,Z2077⟩,⟨(R Z2836 u120 120),(R Z7455 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2968,Z7574,(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z3859,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1383 u28 28),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,(R Z5966 u16 16),Z2155,Z2155⟩⟩,⟨⟨(R u84 Z175 84),(R Z3262 u128 128),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z959 u20 20),(R (R Z4499 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1540,Z5449,Z1540,Z1540⟩,⟨(R u45 Z2306 45),(R Z6581 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z331,Z3464,Z331,Z331⟩,⟨Z1112,Z4835,Z1112,Z1112⟩,⟨Z1781,(R Z5614 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6933,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3654,Z455,Z455⟩,⟨Z1199,(R (R Z5025 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1987,(R Z5754 u96 96),Z1987,Z1987⟩,⟨(R u49 Z2694 49),(R Z7259 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3018 43),(R Z7656 u94 94),Z35⟩,⟨Z752,Z3991,Z752,Z752⟩,⟨(R u92 Z1449 92),(R Z5237 u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2210 43),Z6118,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3320,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4584 u96 96) u126 126),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1585,(R (R Z5505 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z6739 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z352,Z3519,Z352,Z352⟩,⟨Z1144,(R Z4887 u126 126),Z1144,Z1144⟩,⟨Z1856,Z5655,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z7002 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z505,Z3710,Z505,Z505⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5062 u78 78),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2022,(R (R (R Z5783 u56 56) u96 96) u120 120),Z2022,Z2022⟩,⟨(R Z2755 u56 56),(R (R Z7334 u16 16) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z3094 92),(R Z7776 u94 94),(R u65 Z68 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R Z4173 u56 56) u78 78) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1490,(R Z5268 u96 96),Z1490,Z1490⟩,⟨(R u107 Z2232 107),(R Z6274 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z265,Z3359,Z265,Z265⟩,⟨Z1064,(R (R (R Z4714 u56 56) u120 120) u126 126),Z1064,Z1064⟩,⟨Z1616,Z5536,Z1616,Z1616⟩,⟨(R (R Z2381 u78 78) u126 126),Z6812,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z380,Z3564,Z380,Z380⟩,⟨Z1161,Z4926,Z1161,Z1161⟩,⟨Z1890,(R Z5696 u126 126),Z1890,Z1890⟩,⟨(R u49 Z2577 49),Z7087,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3760,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1304,(R Z5106 u78 78),Z1304,Z1304⟩,⟨Z2051,(R (R Z5819 u56 56) u120 120),Z2051,Z2051⟩,⟨(R Z2808 u56 56),(R Z7414 u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3169 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z906 u20 20),Z4252,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1522,(R Z5310 u126 126),Z1522,Z1522⟩,⟨(R u43 Z2252 43),(R Z6414 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z298 u78 78),Z3418,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1096,(R (R Z4758 u78 78) u96 96),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5575 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u128 128),Z6870,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z396,Z3606,Z396,Z396⟩,⟨Z1183,Z4996,Z1183,Z1183⟩,⟨Z1965,(R Z5723 u126 126),Z1965,Z1965⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7177 u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z602,Z3800,Z602,Z602⟩,⟨(R u92 Z1335 92),(R Z5145 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2084,(R Z5855 u126 126),Z2084,Z2084⟩,⟨Z2893,(R Z7459 u94 94),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2986,(R Z7599 u94 94),(R u65 Z22 65)⟩,⟨Z688,Z3873,Z688,Z688⟩,⟨(R u92 Z1389 92),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2177,(R Z5995 u94 94),Z2177,Z2177⟩⟩,⟨⟨(R u84 Z179 84),(R u64 Z3268 64),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z968 84),(R (R Z4538 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1573,(R (R Z5460 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R Z6587 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z335,Z3489,Z335,Z335⟩,⟨Z1122,(R Z4847 u126 126),Z1122,Z1122⟩,⟨(R u107 Z1815 107),(R Z5623 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6942,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3672,Z472,Z472⟩,⟨Z1204,(R (R Z5043 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1991,(R (R Z5766 u96 96) u126 126),Z1991,Z1991⟩,⟨(R u113 Z2713 113),(R Z7263 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3033 107),Z7683,(R u1 Z39 1)⟩,⟨Z758,Z4078,Z758,Z758⟩,⟨(R u92 (R u84 Z1459 84) 92),Z5247,(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u43 Z2216 43),Z6182,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1028 84),(R (R Z4660 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1590,Z5513,Z1590,Z1590⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z357,Z3525,Z357,Z357⟩,⟨Z1148,(R (R Z4898 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1866,(R Z5661 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R Z7006 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z509,Z3716,Z509,Z509⟩,⟨Z1261,(R Z5068 u78 78),Z1261,Z1261⟩,⟨Z2029,(R Z5787 u96 96),Z2029,Z2029⟩,⟨(R Z2760 u56 56),(R Z7351 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨Z87,(R u45 Z3108 45),(R Z7780 u94 94),Z87⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4182 u78 78) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1506,(R (R Z5275 u96 96) u126 126),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z6302,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z270,Z3376,Z270,Z270⟩,⟨Z1070,(R (R Z4719 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1620 u96 96),(R Z5540 u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z384,Z3572,Z384,Z384⟩,⟨Z1165,(R (R Z4933 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R (R Z5702 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2591 49),(R Z7109 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3764,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1312,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1312,Z1312⟩,⟨Z2058,(R (R Z5832 u56 56) u120 120),Z2058,Z2058⟩,⟨(R Z2812 u56 56),Z7426,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨Z139,Z3183,Z139,Z139⟩,⟨(R u84 Z921 84),(R (R Z4408 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1527,(R Z5421 u96 96),Z1527,Z1527⟩,⟨(R u107 Z2272 107),Z6430,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z307,Z3436,Z307,Z307⟩,⟨Z1100,Z4772,Z1100,Z1100⟩,⟨Z1744,(R (R Z5581 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u49 Z2491 49),Z6888,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z402,Z3615,Z402,Z402⟩,⟨Z1187,(R Z5002 u96 96),Z1187,Z1187⟩,⟨Z1972,Z5738,Z1972,Z1972⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7193 u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z608 92),Z3817,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1342,(R (R Z5152 u78 78) u96 96),Z1342,Z1342⟩,⟨Z2093,(R Z5860 u126 126),Z2093,Z2093⟩,⟨(R u113 Z2928 113),Z7489,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2949,(R Z7532 u94 94),(R u1 Z4 1)⟩,⟨(R u45 Z625 45),Z3825,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1353,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨Z2102,Z5867,Z2102,Z2102⟩⟩,⟨⟨Z159,Z3237,Z159,Z159⟩,⟨Z926,(R (R Z4455 u56 56) u120 120),Z926,Z926⟩,⟨Z1533,(R Z5433 u96 96),Z1533,Z1533⟩,⟨(R u107 Z2277 107),(R Z6458 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z320,Z3454,Z320,Z320⟩,⟨Z1105,Z4813,Z1105,Z1105⟩,⟨Z1771,Z5595,Z1771,Z1771⟩,⟨(R u49 Z2500 49),Z6906,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1192,(R Z5010 u126 126),Z1192,Z1192⟩,⟨Z1980,Z5744,Z1980,Z1980⟩,⟨(R u84 Z2670 84),(R Z7218 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2994 u126 126),Z7623,(R u65 Z27 65)⟩,⟨(R Z697 u16 16),Z3879,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1397,(R (R Z5218 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2200,Z6044,Z2200,Z2200⟩⟩,⟨⟨Z189,(R u64 Z3277 64),Z189,Z189⟩,⟨(R u84 Z1016 84),(R Z4558 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R (R Z5484 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6713,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z345,Z3498,Z345,Z345⟩,⟨Z1131,(R Z4861 u96 96),Z1131,Z1131⟩,⟨Z1833,(R (R Z5643 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6967,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z484,Z3682,Z484,Z484⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5049 u126 126),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1996,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R Z7303 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u107 Z3045 107),(R Z7703 u94 94),(R u1 Z45 1)⟩,⟨Z774,(R Z4122 u78 78),Z774,Z774⟩,⟨Z1471,(R Z5258 u96 96),Z1471,Z1471⟩,⟨(R u43 Z2224 43),(R Z6242 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z247,Z3339,Z247,Z247⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4694 u56 56) u120 120),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1609,(R Z5522 u96 96),Z1609,Z1609⟩,⟨(R u45 Z2336 45),(R Z6773 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z366,Z3550,Z366,Z366⟩,⟨Z1154,(R Z4904 u78 78),Z1154,Z1154⟩,⟨Z1879,(R Z5666 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z7041,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3737,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1286,(R Z5091 u78 78),Z1286,Z1286⟩,⟨Z2041,(R (R Z5803 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2783 u120 120),(R (R Z7366 u16 16) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u109 Z3145 109),(R Z7787 u94 94),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4214 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1514 u94 94),Z5300,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),Z6336,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z286,Z3393,Z286,Z286⟩,⟨Z1083,(R Z4741 u96 96),Z1083,Z1083⟩,⟨Z1627,(R Z5546 u96 96),Z1627,Z1627⟩,⟨Z2435,(R Z6852 u94 94),Z2435,Z2435⟩⟩,⟨⟨Z389,Z3591,Z389,Z389⟩,⟨Z1176,(R Z4969 u96 96),Z1176,Z1176⟩,⟨Z1949,(R Z5708 u96 96),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R Z7139 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3773,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1317,(R (R Z5125 u78 78) u126 126),Z1317,Z1317⟩,⟨(R Z2074 u56 56),(R (R Z5839 u56 56) u120 120),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2833,Z7442,Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2959,(R Z7536 u94 94),(R u1 Z11 1)⟩,⟨(R u109 Z657 109),Z3847,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1378,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1378,Z1378⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3258 u128 128),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z953,Z4496,Z953,Z953⟩,⟨Z1537,(R (R Z5439 u56 56) u120 120),Z1537,Z1537⟩,⟨(R u45 Z2299 45),Z6480,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z328,Z3460,Z328,Z328⟩,⟨Z1109,(R Z4824 u126 126),Z1109,Z1109⟩,⟨Z1778,(R Z5606 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R Z6920 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3641,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1196,(R Z5016 u96 96),Z1196,Z1196⟩,⟨Z1984,(R (R Z5749 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z7246,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2999,(R Z7653 u94 94),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z3885,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1443 92),Z5232,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2204,(R Z6068 u94 94),Z2204,Z2204⟩⟩,⟨⟨(R u1 Z206 1),Z3317,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1582,Z5502,Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z6725,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z349,Z3505,Z349,Z349⟩,⟨Z1140,(R (R Z4872 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1850,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6978,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z499,Z3694,Z499,Z499⟩,⟨Z1230,(R Z5054 u126 126),Z1230,Z1230⟩,⟨Z2018,(R Z5780 u96 96),Z2018,Z2018⟩,⟨Z2742,(R Z7320 u16 16),Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3080,(R Z7772 u94 94),(R u65 Z65 65)⟩,⟨Z810,(R Z4166 u78 78),Z810,Z810⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨(R u107 Z2228 107),(R Z6266 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z261,Z3353,Z261,Z261⟩,⟨Z1042,(R (R Z4710 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1613,(R Z5530 u126 126),Z1613,Z1613⟩,⟨(R u109 Z2356 109),(R Z6797 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3557,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1158,(R Z4916 u78 78),Z1158,Z1158⟩,⟨Z1887,(R (R Z5683 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z7064 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3756,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1299,(R Z5101 u78 78),Z1299,Z1299⟩,⟨Z2048,(R (R Z5813 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2787,(R Z7388 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3160 64),(R Z7794 u94 94),(R u65 Z117 65)⟩,⟨Z883,(R (R Z4239 u56 56) u120 120),Z883,Z883⟩,⟨Z1518,(R (R Z5307 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u43 Z2249 43),(R Z6367 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3412,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1093,(R Z4754 u78 78),Z1093,Z1093⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5557 u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2479,Z6863,Z2479,Z2479⟩⟩,⟨⟨Z393,Z3596,Z393,Z393⟩,⟨Z1180,(R (R Z4987 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1959,(R (R Z5715 u96 96) u126 126),Z1959,Z1959⟩,⟨(R u113 Z2617 113),(R Z7143 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3795,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1327,(R Z5142 u78 78),Z1327,Z1327⟩,⟨Z2079,(R (R Z5849 u56 56) u120 120),Z2079,Z2079⟩,⟨(R Z2837 u120 120),(R Z7456 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2971,(R Z7579 u94 94),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z3861,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1385 u28 28),(R Z5184 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2174,Z5978,Z2174,Z2174⟩⟩,⟨⟨Z176,Z3263,Z176,Z176⟩,⟨(R Z960 u20 20),(R (R Z4500 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1541,(R (R Z5450 u56 56) u120 120),Z1541,Z1541⟩,⟨(R u45 Z2307 45),(R Z6583 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z332,Z3465,Z332,Z332⟩,⟨Z1113,(R Z4836 u126 126),Z1113,Z1113⟩,⟨Z1782,(R (R Z5615 u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6934,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨Z1200,(R (R Z5032 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1988,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1988,Z1988⟩,⟨(R u49 Z2700 49),(R Z7260 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z3019 43),(R Z7657 u94 94),(R u1 Z36 1)⟩,⟨Z753,(R Z4010 u96 96),Z753,Z753⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5243 u56 56) u120 120),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u43 Z2212 43),Z6122,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3321,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1025 84),(R Z4586 u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1586,(R Z5508 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6742,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z353,Z3521,Z353,Z353⟩,⟨(R Z1145 u94 94),(R (R Z4890 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1859,Z5657,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z7003 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3712,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1254,(R Z5064 u78 78),Z1254,Z1254⟩,⟨Z2025,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z2025,Z2025⟩,⟨(R Z2756 u56 56),(R Z7336 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z3098 92),(R Z7777 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R Z4174 u56 56) u78 78) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1503,(R Z5270 u96 96),Z1503,Z1503⟩,⟨(R u107 Z2233 107),(R Z6278 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z267,Z3372,Z267,Z267⟩,⟨Z1065,(R (R (R Z4715 u56 56) u120 120) u126 126),Z1065,Z1065⟩,⟨Z1617,Z5537,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6820 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z381,Z3566,Z381,Z381⟩,⟨Z1162,(R Z4927 u96 96),Z1162,Z1162⟩,⟨(R u45 Z1892 45),(R (R Z5698 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),Z7095,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3761,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1305,(R Z5107 u78 78),Z1305,Z1305⟩,⟨Z2053,(R (R Z5824 u56 56) u120 120),Z2053,Z2053⟩,⟨(R Z2809 u56 56),Z7418,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3171 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z907 u20 20),(R (R Z4355 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1523,(R Z5312 u126 126),Z1523,Z1523⟩,⟨(R u107 Z2269 107),Z6418,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3432,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1097,(R Z4763 u78 78),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u128 128),Z6871,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z397,Z3610,Z397,Z397⟩,⟨Z1184,Z4997,Z1184,Z1184⟩,⟨Z1966,(R (R Z5728 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7179 u16 16) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z603 92),Z3810,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1336 92),(R (R Z5146 u78 78) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2086,(R (R Z5857 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u49 Z2902 49),Z7464,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2987,(R Z7600 u94 94),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z3874,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1390 92),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2178,Z6005,Z2178,Z2178⟩⟩,⟨⟨(R u84 Z184 84),(R u64 Z3270 64),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z969 84),(R (R Z4540 u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1574,Z5463,Z1574,Z1574⟩,⟨(R u45 Z2311 45),(R Z6588 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z336,Z3491,Z336,Z336⟩,⟨Z1124,(R Z4849 u96 96),Z1124,Z1124⟩,⟨(R u107 Z1818 107),(R (R Z5628 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6944,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,Z3674,Z475,Z475⟩,⟨Z1209,Z5044,Z1209,Z1209⟩,⟨Z1992,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1992,Z1992⟩,⟨(R u113 Z2714 113),(R Z7294 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u107 Z3035 107),(R Z7697 u94 94),(R u1 Z40 1)⟩,⟨Z764,(R Z4082 u96 96),Z764,Z764⟩,⟨(R (R u92 Z1462 92) u96 96),(R Z5248 u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u43 Z2217 43),Z6186,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4676,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1591,Z5515,Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R Z6755 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z359,Z3540,Z359,Z359⟩,⟨Z1149,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1149,Z1149⟩,⟨Z1870,Z5662,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R Z7007 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3719,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1275,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1275,Z1275⟩,⟨Z2032,(R (R Z5788 u96 96) u126 126),Z2032,Z2032⟩,⟨Z2770,(R (R Z7362 u16 16) u94 94),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z88,(R u45 Z3115 45),(R Z7782 u94 94),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4184 u78 78) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R (R Z5281 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z6304,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z272,Z3378,Z272,Z272⟩,⟨Z1071,(R (R Z4720 u56 56) u120 120),Z1071,Z1071⟩,⟨(R Z1621 u96 96),Z5541,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6848 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z385,Z3574,Z385,Z385⟩,⟨Z1166,Z4934,Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R (R Z5703 u56 56) u120 120) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),Z7112,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3765,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1313,(R Z5116 u78 78),Z1313,Z1313⟩,⟨Z2060,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2060,Z2060⟩,⟨Z2827,Z7429,Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨(R u84 Z922 84),(R Z4430 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1528,Z5423,Z1528,Z1528⟩,⟨(R u107 Z2273 107),Z6434,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z308,Z3437,Z308,Z308⟩,⟨Z1101,(R Z4774 u96 96),Z1101,Z1101⟩,⟨Z1754,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z6889,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z403,Z3616,Z403,Z403⟩,⟨Z1188,Z5006,Z1188,Z1188⟩,⟨Z1973,(R (R Z5739 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2662,Z7200,Z2662,Z2662⟩⟩,⟨⟨(R u92 Z610 92),Z3818,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1343,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1343,Z1343⟩,⟨(R Z2098 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2934 113),(R Z7492 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2953,(R Z7533 u94 94),(R u1 Z7 1)⟩,⟨(R u45 Z627 45),Z3830,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1358 u94 94),(R Z5165 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5868 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3250,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z927,(R (R Z4456 u56 56) u120 120),Z927,Z927⟩,⟨Z1534,Z5434,Z1534,Z1534⟩,⟨(R u107 Z2278 107),(R Z6460 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z321,Z3455,Z321,Z321⟩,⟨Z1106,Z4815,Z1106,Z1106⟩,⟨Z1772,(R Z5598 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R Z6908 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3632,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1193,(R Z5012 u96 96),Z1193,Z1193⟩,⟨Z1981,(R Z5745 u126 126),Z1981,Z1981⟩,⟨(R u84 Z2674 84),(R Z7229 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2995 u126 126),Z7628,(R u65 Z28 65)⟩,⟨Z724,Z3880,Z724,Z724⟩,⟨Z1412,Z5223,Z1412,Z1412⟩,⟨Z2201,Z6050,Z2201,Z2201⟩⟩,⟨⟨Z194,(R u64 Z3280 64),Z194,Z194⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4568 u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1579,(R (R Z5490 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R Z6715 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z346,Z3500,Z346,Z346⟩,⟨Z1133,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1133,Z1133⟩,⟨Z1837,Z5644,Z1837,Z1837⟩,⟨Z2522,(R Z6973 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z488,Z3683,Z488,Z488⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5051 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2006,(R Z5776 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z7305 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3052,(R Z7769 u94 94),(R u65 Z62 65)⟩,⟨Z775,(R Z4124 u78 78),Z775,Z775⟩,⟨Z1474,Z5262,Z1474,Z1474⟩,⟨(R u43 Z2225 43),(R Z6246 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z249,Z3345,Z249,Z249⟩,⟨(R u84 Z1034 84),(R (R Z4696 u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1610,Z5527,Z1610,Z1610⟩,⟨(R u45 Z2337 45),(R Z6775 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z369,Z3551,Z369,Z369⟩,⟨Z1155,(R Z4908 u78 78),Z1155,Z1155⟩,⟨Z1884,(R Z5667 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z7044 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3738,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1287,(R (R Z5092 u78 78) u96 96),Z1287,Z1287⟩,⟨Z2043,(R Z5809 u126 126),Z2043,Z2043⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7367 u16 16) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z113,(R u109 Z3147 109),(R Z7788 u94 94),Z113⟩,⟨(R u113 (R u65 Z872 65) 113),Z4232,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1515 u94 94),(R Z5301 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2245 43),Z6350,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z289,Z3394,Z289,Z289⟩,⟨Z1089,(R (R Z4747 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u64 Z1629 64),(R (R (R Z5547 u56 56) u96 96) u120 120),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),(R Z6853 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z390,Z3593,Z390,Z390⟩,⟨Z1177,(R (R Z4975 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1950,(R Z5711 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R Z7140 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3774,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1324,(R Z5133 u78 78),Z1324,Z1324⟩,⟨(R Z2075 u56 56),(R (R Z5843 u56 56) u120 120),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z2834 u120 120),(R Z7453 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2962,(R Z7537 u94 94),(R u1 Z12 1)⟩,⟨(R u109 Z659 109),Z3848,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1381 u28 28),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5872 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3260 u128 128),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z957 u20 20),(R (R Z4497 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1538,(R Z5441 u126 126),Z1538,Z1538⟩,⟨(R u45 Z2300 45),Z6486,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z329,Z3462,Z329,Z329⟩,⟨Z1110,(R Z4828 u96 96),Z1110,Z1110⟩,⟨Z1779,(R Z5611 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1197,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1197,Z1197⟩,⟨Z1985,(R Z5750 u126 126),Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R Z7257 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z3009 43),(R Z7654 u94 94),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z3890,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z5233 u126 126),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2205,Z6088,Z2205,Z2205⟩⟩,⟨⟨(R u1 Z213 1),Z3318,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1022 84),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1583,(R (R Z5503 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 Z2324 109),(R Z6732 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z350,Z3506,Z350,Z350⟩,⟨(R Z1142 u94 94),(R (R Z4879 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1852,(R (R Z5649 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z6980,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z500,Z3707,Z500,Z500⟩,⟨(R u84 Z1233 84),(R Z5056 u126 126),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2020,(R (R Z5781 u96 96) u126 126),Z2020,Z2020⟩,⟨Z2751,(R (R Z7323 u16 16) u94 94),Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3092,(R Z7773 u94 94),(R u65 Z66 65)⟩,⟨Z812,(R Z4168 u78 78),Z812,Z812⟩,⟨Z1488,(R Z5266 u126 126),Z1488,Z1488⟩,⟨(R u107 Z2229 107),(R Z6270 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z262,Z3355,Z262,Z262⟩,⟨Z1044,(R (R Z4712 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1614,Z5531,Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6800,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3559,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1159,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1159,Z1159⟩,⟨Z1888,(R (R Z5689 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2575,(R Z7073 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u107 Z542 107),Z3758,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1301,(R Z5103 u78 78),Z1301,Z1301⟩,⟨Z2049,(R Z5814 u126 126),Z2049,Z2049⟩,⟨Z2801,(R Z7402 u94 94),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3163,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z904 u20 20),(R (R Z4240 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1520,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1520,Z1520⟩,⟨(R u43 Z2250 43),Z6402,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z296,Z3413,Z296,Z296⟩,⟨Z1094,(R Z4756 u78 78),Z1094,Z1094⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5570 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),Z6867,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z394,Z3598,Z394,Z394⟩,⟨Z1181,(R Z4989 u126 126),Z1181,Z1181⟩,⟨Z1962,Z5719,Z1962,Z1962⟩,⟨Z2626,Z7149,Z2626,Z2626⟩⟩,⟨⟨(R u92 Z594 92),Z3797,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1330 u28 28),(R Z5143 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2080,(R (R Z5853 u56 56) u120 120),Z2080,Z2080⟩,⟨(R Z2838 u120 120),(R Z7457 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2975,(R Z7597 u94 94),(R u65 Z20 65)⟩,⟨(R Z665 u78 78),Z3866,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1387 92),(R (R Z5185 u78 78) u126 126),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2175,(R Z5993 u94 94),Z2175,Z2175⟩⟩,⟨⟨(R u84 Z177 84),(R u64 Z3265 64),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z962,(R Z4514 u96 96),Z962,Z962⟩,⟨Z1544,Z5458,Z1544,Z1544⟩,⟨(R u45 Z2308 45),(R Z6585 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z333,Z3467,Z333,Z333⟩,⟨Z1114,(R Z4839 u96 96),Z1114,Z1114⟩,⟨Z1784,(R Z5616 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6937 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z462,Z3660,Z462,Z462⟩,⟨Z1201,(R Z5034 u126 126),Z1201,Z1201⟩,⟨Z1989,(R (R Z5759 u96 96) u126 126),Z1989,Z1989⟩,⟨(R u113 Z2708 113),(R Z7261 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3028 107),(R Z7658 u94 94),(R u1 Z37 1)⟩,⟨Z755,(R Z4011 u96 96),Z755,Z755⟩,⟨(R u92 (R u84 Z1454 84) 92),Z5244,(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u43 Z2213 43),(R Z6133 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R Z4588 u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1588,Z5510,Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z6749,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z354,Z3522,Z354,Z354⟩,⟨(R Z1146 u94 94),Z4891,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1862,(R (R Z5659 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z7004 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3713,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1255,(R Z5065 u78 78),Z1255,Z1255⟩,⟨Z2026,(R (R (R Z5785 u56 56) u96 96) u120 120),Z2026,Z2026⟩,⟨(R Z2757 u56 56),(R Z7339 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3099 u128 128),(R Z7778 u94 94),(R u65 Z70 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z4175 u56 56) u78 78) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1504,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1504,Z1504⟩,⟨(R u107 Z2235 107),(R Z6282 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z268,Z3373,Z268,Z268⟩,⟨Z1067,(R (R (R Z4716 u56 56) u120 120) u126 126),Z1067,Z1067⟩,⟨Z1618,(R (R Z5538 u56 56) u120 120),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6823,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z382,Z3569,Z382,Z382⟩,⟨Z1163,Z4931,Z1163,Z1163⟩,⟨(R u45 Z1904 45),Z5699,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R Z7098 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3762,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1306,(R Z5109 u78 78),Z1306,Z1306⟩,⟨Z2054,(R (R Z5828 u56 56) u120 120),Z2054,Z2054⟩,⟨(R Z2810 u56 56),Z7419,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3173 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z908,Z4372,Z908,Z908⟩,⟨Z1525,Z5418,Z1525,Z1525⟩,⟨(R u107 Z2270 107),Z6422,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z300,Z3433,Z300,Z300⟩,⟨Z1098,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1731,Z5578,Z1731,Z1731⟩,⟨(R Z2486 u128 128),Z6872,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z399,Z3613,Z399,Z399⟩,⟨Z1185,(R (R Z4998 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1967,(R Z5730 u126 126),Z1967,Z1967⟩,⟨(R Z2652 u20 20),(R Z7184 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u92 Z605 92),Z3811,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1337 92),(R (R Z5149 u78 78) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2088,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2088,Z2088⟩,⟨Z2916,Z7479,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2988,(R Z7601 u94 94),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),Z3875,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1391 92),(R (R Z5190 u78 78) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2180,Z6006,Z2180,Z2180⟩⟩,⟨⟨Z185,(R u64 Z3271 64),Z185,Z185⟩,⟨(R u84 Z970 84),(R Z4546 u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1575,(R Z5465 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z6590 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z340,Z3493,Z340,Z340⟩,⟨Z1125,(R (R Z4855 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u107 Z1819 107),(R (R Z5634 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6950 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3675,Z478,Z478⟩,⟨Z1215,(R Z5045 u126 126),Z1215,Z1215⟩,⟨Z1993,(R Z5771 u96 96),Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R Z7295 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z3037 107),(R Z7700 u94 94),(R u1 Z41 1)⟩,⟨Z767,(R Z4084 u96 96),Z767,Z767⟩,⟨Z1466,(R (R Z5254 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u43 Z2218 43),(R Z6198 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3327,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R Z4680 u56 56) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1592,(R (R Z5517 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u45 Z2333 45),Z6758,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z360,Z3545,Z360,Z360⟩,⟨Z1151,(R (R Z4900 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1875,(R Z5663 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3724,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1276,(R Z5070 u78 78),Z1276,Z1276⟩,⟨Z2034,(R (R Z5792 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2779,(R (R Z7363 u16 16) u94 94),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3119 45),(R Z7783 u94 94),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4186 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,(R (R Z5288 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R Z6314 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z276,Z3382,Z276,Z276⟩,⟨Z1076,(R Z4730 u126 126),Z1076,Z1076⟩,⟨(R Z1622 u96 96),(R Z5542 u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z386,Z3575,Z386,Z386⟩,⟨Z1167,(R (R Z4962 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z1931 109),(R (R Z5704 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z7119 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3767,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1314,(R (R Z5117 u78 78) u96 96),Z1314,Z1314⟩,⟨Z2062,(R (R Z5834 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2828,Z7430,Z2828,Z2828⟩⟩⟩,⟨⟨⟨Z148,(R u64 Z3216 64),Z148,Z148⟩,⟨(R u84 Z923 84),Z4440,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1529,(R (R Z5427 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u107 Z2274 107),Z6438,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z309,Z3439,Z309,Z309⟩,⟨Z1102,(R Z4782 u126 126),Z1102,Z1102⟩,⟨Z1755,(R (R Z5583 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z6892 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z405,Z3617,Z405,Z405⟩,⟨Z1189,Z5007,Z1189,Z1189⟩,⟨Z1975,Z5740,Z1975,Z1975⟩,⟨(R u84 Z2663 84),Z7203,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z613,Z3820,Z613,Z613⟩,⟨(R u92 Z1347 92),(R (R Z5154 u78 78) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2099 u120 120),(R (R (R Z5864 u56 56) u120 120) u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2937 113),(R Z7503 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2956,(R Z7534 u94 94),(R u1 Z8 1)⟩,⟨(R u45 Z628 45),Z3835,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1360,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5869 u56 56) u120 120) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3252,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z934,(R Z4464 u126 126),Z934,Z934⟩,⟨Z1535,Z5435,Z1535,Z1535⟩,⟨Z2294,Z6466,Z2294,Z2294⟩⟩,⟨⟨Z323,Z3456,Z323,Z323⟩,⟨Z1107,(R Z4816 u96 96),Z1107,Z1107⟩,⟨Z1774,(R (R Z5604 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R Z6917 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3633,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1194,(R Z5014 u96 96),Z1194,Z1194⟩,⟨Z1982,(R (R Z5747 u56 56) u120 120),Z1982,Z1982⟩,⟨(R Z2675 u120 120),Z7230,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2997 u126 126),(R Z7634 u94 94),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z3881,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u84 Z1441 84) 92),Z5224,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2202,Z6054,Z2202,Z2202⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3283 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1018 84),(R Z4570 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1580,(R (R Z5495 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2320 109),Z6719,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z347,Z3501,Z347,Z347⟩,⟨Z1134,(R Z4865 u96 96),Z1134,Z1134⟩,⟨Z1841,(R Z5645 u126 126),Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6976,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3684,Z489,Z489⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (R Z5052 u56 56) u120 120) u126 126),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2012,(R (R Z5777 u96 96) u126 126),Z2012,Z2012⟩,⟨Z2731,(R (R Z7311 u16 16) u94 94),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3063 64),(R Z7770 u94 94),(R u65 Z63 65)⟩,⟨Z776,(R (R Z4150 u78 78) u96 96),Z776,Z776⟩,⟨Z1475,Z5263,Z1475,Z1475⟩,⟨(R u107 Z2226 107),(R (R Z6257 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z256,Z3351,Z256,Z256⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z4704 u126 126),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1611,(R (R Z5528 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 Z2338 45),(R Z6784 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z372,Z3553,Z372,Z372⟩,⟨Z1156,(R Z4910 u78 78),Z1156,Z1156⟩,⟨Z1885,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z7056 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3739,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1292,(R Z5097 u78 78),Z1292,Z1292⟩,⟨Z2044,(R (R Z5811 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2785 u126 126),(R (R Z7368 u16 16) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3150 109),(R Z7791 u94 94),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1516 u94 94),(R (R Z5303 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6365 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z292,Z3395,Z292,Z292⟩,⟨Z1090,(R Z4749 u126 126),Z1090,Z1090⟩,⟨(R u64 Z1634 64),(R Z5548 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2474,(R Z6854 u94 94),Z2474,Z2474⟩⟩,⟨⟨Z391,Z3594,Z391,Z391⟩,⟨Z1178,(R Z4977 u126 126),Z1178,Z1178⟩,⟨Z1955,(R Z5712 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2614 113),(R Z7141 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3793,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1325,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2076,(R (R Z5847 u56 56) u120 120),Z2076,Z2076⟩,⟨(R Z2835 u120 120),(R Z7454 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2965,(R Z7569 u94 94),(R u1 Z14 1)⟩,⟨(R u109 Z660 109),Z3854,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1382 u28 28),(R Z5180 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5903,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z172,(R Z3261 u128 128),Z172,Z172⟩,⟨(R Z958 u20 20),(R (R Z4498 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1539,Z5442,Z1539,Z1539⟩,⟨(R u45 Z2301 45),(R Z6574 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z330,Z3463,Z330,Z330⟩,⟨Z1111,(R (R Z4834 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1780,(R (R (R Z5613 u56 56) u96 96) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6928 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3653,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1198,(R (R Z5019 u96 96) u126 126),Z1198,Z1198⟩,⟨Z1986,(R Z5752 u126 126),Z1986,Z1986⟩,⟨(R u49 Z2693 49),(R Z7258 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3015 43),(R Z7655 u94 94),(R u65 Z34 65)⟩,⟨Z750,(R Z3979 u78 78),Z750,Z750⟩,⟨(R u92 (R u84 Z1448 84) 92),Z5236,(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2206,(R Z6106 u16 16),Z2206,Z2206⟩⟩,⟨⟨(R u65 Z221 65),Z3319,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z4582 u96 96) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1584,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6736,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z351,Z3517,Z351,Z351⟩,⟨(R Z1143 u94 94),(R (R Z4885 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1853,(R Z5652 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z7001 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,⟨(R u84 Z1239 84),(R Z5059 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2021,(R Z5782 u96 96),Z2021,Z2021⟩,⟨Z2754,(R Z7328 u16 16),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z3093 92),(R Z7774 u94 94),(R u65 Z67 65)⟩,⟨Z821,(R Z4172 u78 78),Z821,Z821⟩,⟨Z1489,Z5267,Z1489,Z1489⟩,⟨(R u107 Z2230 107),(R Z6272 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z263,Z3357,Z263,Z263⟩,⟨Z1063,(R (R (R Z4713 u56 56) u120 120) u126 126),Z1063,Z1063⟩,⟨Z1615,Z5534,Z1615,Z1615⟩,⟨(R u109 Z2360 109),(R Z6809 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3563,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1160,Z4923,Z1160,Z1160⟩,⟨Z1889,(R (R Z5694 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R Z7086 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3759,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1302,(R Z5104 u78 78),Z1302,Z1302⟩,⟨Z2050,(R Z5816 u126 126),Z2050,Z2050⟩,⟨Z2807,Z7411,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3165,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z905 u20 20),(R Z4248 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1521,(R (R Z5309 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u43 Z2251 43),Z6406,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z297 u78 78),Z3417,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1095,(R Z4757 u78 78),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z6869,Z2483,Z2483⟩⟩,⟨⟨Z395,Z3601,Z395,Z395⟩,⟨Z1182,(R Z4992 u96 96),Z1182,Z1182⟩,⟨Z1964,(R (R Z5721 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2628,(R Z7173 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u92 Z597 92),Z3799,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1333 u28 28),(R (R (R Z5144 u56 56) u78 78) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2082,Z5854,Z2082,Z2082⟩,⟨Z2839,(R Z7458 u94 94),Z2839,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2976,(R Z7598 u94 94),(R u65 Z21 65)⟩,⟨Z676,Z3868,Z676,Z676⟩,⟨(R u92 Z1388 92),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2176,(R Z5994 u94 94),Z2176,Z2176⟩⟩,⟨⟨Z178,(R u64 Z3267 64),Z178,Z178⟩,⟨(R u84 Z967 84),Z4536,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1572,Z5459,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R Z6586 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z334,Z3488,Z334,Z334⟩,⟨Z1115,(R (R Z4845 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u43 Z1789 43),(R (R Z5621 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),Z6941,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3671,Z471,Z471⟩,⟨Z1203,(R (R Z5038 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1990,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R Z7262 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3031 107),Z7663,(R u1 Z38 1)⟩,⟨Z756,Z4054,Z756,Z756⟩,⟨(R u92 Z1455 92),(R Z5245 u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2214 43),(R Z6134 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3324,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1027 84),(R Z4644 u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1589,(R Z5511 u96 96),Z1589,Z1589⟩,⟨Z2329,Z6752,Z2329,Z2329⟩⟩,⟨⟨Z356,Z3524,Z356,Z356⟩,⟨(R Z1147 u94 94),(R (R Z4894 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1864,Z5660,Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z7005 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3715,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1258,(R Z5067 u78 78),Z1258,Z1258⟩,⟨Z2028,(R (R Z5786 u96 96) u126 126),Z2028,Z2028⟩,⟨Z2759,(R (R Z7344 u16 16) u94 94),Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3105,(R Z7779 u94 94),(R u65 Z71 65)⟩,⟨(R Z828 u96 96),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1505,(R Z5274 u96 96),Z1505,Z1505⟩,⟨(R u107 Z2238 107),Z6298,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z269,Z3375,Z269,Z269⟩,⟨Z1068,(R (R Z4717 u56 56) u120 120),Z1068,Z1068⟩,⟨(R Z1619 u96 96),Z5539,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6830 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z383,Z3570,Z383,Z383⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5700 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),Z7099,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3763,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1307,(R Z5110 u78 78),Z1307,Z1307⟩,⟨Z2056,(R Z5830 u126 126),Z2056,Z2056⟩,⟨(R Z2811 u56 56),(R Z7425 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z920 84),(R Z4382 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1526,Z5420,Z1526,Z1526⟩,⟨(R u107 Z2271 107),Z6426,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z305,Z3434,Z305,Z305⟩,⟨Z1099,(R (R Z4766 u78 78) u126 126),Z1099,Z1099⟩,⟨Z1742,(R Z5579 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z6885 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z400,Z3614,Z400,Z400⟩,⟨Z1186,(R Z5000 u126 126),Z1186,Z1186⟩,⟨Z1969,(R (R Z5734 u56 56) u120 120),Z1969,Z1969⟩,⟨(R (R Z2653 u20 20) u56 56),Z7191,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z607 92),Z3813,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1341,(R (R Z5151 u78 78) u96 96),Z1341,Z1341⟩,⟨Z2090,(R (R Z5859 u56 56) u120 120),Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z7484,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2992,(R Z7602 u94 94),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z3876,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1392 92),Z5209,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2196,Z6007,Z2196,Z2196⟩⟩,⟨⟨(R u84 Z186 84),(R u64 Z3274 64),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z971 84),(R Z4548 u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1576,(R (R (R Z5469 u56 56) u96 96) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2314 109),(R Z6592 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z342,Z3495,Z342,Z342⟩,⟨Z1127,(R Z4857 u126 126),Z1127,Z1127⟩,⟨(R u107 Z1827 107),(R (R Z5639 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),Z6959,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z480,Z3677,Z480,Z480⟩,⟨(R Z1222 u20 20),(R (R Z5047 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1994,(R (R Z5772 u96 96) u126 126),Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z7296 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3042 107),(R Z7701 u94 94),(R u1 Z43 1)⟩,⟨Z772,Z4104,Z772,Z772⟩,⟨Z1467,(R Z5256 u126 126),Z1467,Z1467⟩,⟨(R u43 Z2221 43),(R Z6234 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1031 84),(R Z4688 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1594,(R Z5519 u126 126),Z1594,Z1594⟩,⟨(R u45 Z2334 45),(R Z6767 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z363,Z3546,Z363,Z363⟩,⟨Z1152,(R Z4901 u126 126),Z1152,Z1152⟩,⟨Z1876,(R Z5664 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z7027,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1279,(R (R Z5071 u78 78) u126 126),Z1279,Z1279⟩,⟨Z2035,(R Z5794 u126 126),Z2035,Z2035⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7364 u16 16) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3121 45),(R Z7784 u94 94),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4210,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,(R (R Z5294 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2242,(R Z6316 u94 94),Z2242,Z2242⟩⟩,⟨⟨Z277,Z3388,Z277,Z277⟩,⟨Z1077,(R Z4732 u126 126),Z1077,Z1077⟩,⟨(R Z1623 u96 96),(R Z5543 u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z387,Z3578,Z387,Z387⟩,⟨Z1172,Z4965,Z1172,Z1172⟩,⟨Z1939,(R Z5705 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R Z7137 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,Z3769,Z559,Z559⟩,⟨Z1315,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2064,(R Z5835 u126 126),Z2064,Z2064⟩,⟨Z2830,Z7432,Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z150,(R u64 Z3218 64),Z150,Z150⟩,⟨(R u84 Z924 84),Z4448,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1531,(R Z5429 u126 126),Z1531,Z1531⟩,⟨(R u107 Z2275 107),Z6442,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z310,Z3451,Z310,Z310⟩,⟨Z1103,Z4800,Z1103,Z1103⟩,⟨Z1756,(R Z5584 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6895,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z406,Z3618,Z406,Z406⟩,⟨Z1190,(R (R Z5008 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1976,(R Z5741 u126 126),Z1976,Z1976⟩,⟨Z2668,(R Z7206 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z618,Z3821,Z618,Z618⟩,⟨(R u92 Z1348 92),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2100 u120 120),(R (R Z5865 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2942,(R Z7513 u94 94),Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33977 ok33977)
