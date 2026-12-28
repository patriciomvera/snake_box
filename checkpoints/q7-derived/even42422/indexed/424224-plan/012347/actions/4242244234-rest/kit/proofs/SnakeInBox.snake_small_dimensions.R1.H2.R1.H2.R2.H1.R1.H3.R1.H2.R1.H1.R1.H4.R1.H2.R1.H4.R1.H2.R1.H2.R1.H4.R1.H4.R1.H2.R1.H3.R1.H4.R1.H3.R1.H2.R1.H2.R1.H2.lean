import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30987 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347441249) (lf 8315766725174314) (lf 3589)) (node (lf 44387977) (lf 26894727240) (lf 44387977) (lf 44387977)) (node (lf 6768549873409182) (lf 7050091661656108) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 115297) (lf 16236078462984) (lf 115297) (lf 115297))) (node (node (lf 27022135941) (lf 208171) (lf 16380765699132) (lf 27022135941)) (node (lf 14911036971) (lf 8948670694709272) (lf 14911036971) (lf 14911036971)) (node (lf 31329718981) (lf 7895480012938294) (lf 31329718981) (lf 31329718981)) (node (lf 60657319) (lf 13080339177484) (lf 60657319) (lf 60657319))) (node (node (lf 39660179) (lf 207213) (lf 39660179) (lf 39660179)) (node (lf 91699) (lf 6133921711937566) (lf 91699) (lf 91699)) (node (lf 8389164252630158) (lf 14311926571016) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288279215) (lf 9019312975142926) (lf 34288279215) (lf 34288279215))) (node (node (lf 7824008685366414) (lf 15419376713758) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8202769947) (lf 6767241756432424) (lf 8202769947) (lf 8202769947)) (node (lf 102039) (lf 11700575672328) (lf 102039) (lf 102039)) (node (lf 66973367) (lf 13078728570916) (lf 66973367) (lf 66973367)))) (node (node (node (lf 99975) (lf 34560930497) (lf 8317828309491754) (lf 99975)) (node (lf 5372024291182269986) (lf 15421668114516) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34410429616) (lf 8951422158153772) (lf 34410429616) (lf 34410429616)) (node (lf 118501) (lf 8389841758244872) (lf 118501) (lf 118501))) (node (node (lf 53302923) (lf 213313) (lf 17624163474492) (lf 53302923)) (node (lf 14914706959) (lf 6768201681630232) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 17479744682042) (lf 61709003) (lf 61709003)) (node (lf 33481396905) (lf 34393323532) (lf 33481396905) (lf 33481396905))) (node (node (lf 109205) (lf 215971) (lf 109205) (lf 109205)) (node (lf 84629) (lf 7471065300229150) (lf 84629) (lf 84629)) (node (lf 25469517) (lf 28357195790) (lf 25469517) (lf 25469517)) (node (lf 29139505) (lf 9020687364687886) (lf 29139505) (lf 29139505))) (node (node (lf 85667) (lf 13426112888876) (lf 85667) (lf 85667)) (node (lf 16793237037) (lf 12529525877800) (lf 16793237037) (lf 16793237037)) (node (lf 65385173) (lf 6905913366551560) (lf 65385173) (lf 65385173)) (node (lf 65399529) (lf 9021514951204900) (lf 65399529) (lf 65399529)))) (node (node (node (lf 39129733) (lf 206093) (lf 7331429738380336) (lf 39129733)) (node (lf 6588487205) (lf 6555171302161432) (lf 6588487205) (lf 6588487205)) (node (lf 8036632798268098) (lf 7261198164197422) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117349) (lf 17611278523404) (lf 117349) (lf 117349))) (node (node (lf 27824823943) (lf 216397) (lf 9023993147353156) (lf 27824823943)) (node (lf 25681548943) (lf 8739488605966360) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113484) (lf 15418965147712) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65920747) (lf 16799258171404) (lf 65920747) (lf 65920747))) (node (node (lf 9857674860046344) (lf 217471) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48058007) (lf 12803061609502) (lf 48058007) (lf 48058007)) (node (lf 108227) (lf 15348110221354) (lf 108227) (lf 108227)) (node (lf 124531) (lf 11702191019028) (lf 124531) (lf 124531))) (node (node (lf 5298136284355380230) (lf 13426115510326) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17062723103) (lf 7895340694935592) (lf 17062723103) (lf 17062723103)) (node (lf 113307) (lf 8314800089090056) (lf 113307) (lf 113307)) (node (lf 17346914877) (lf 7330466323521574) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 39657095) (lf 220447) (lf 8601228238968880) (lf 39657095)) (node (lf 8199096845) (lf 7470652178059288) (lf 8199096845) (lf 8199096845)) (node (lf 10890807817) (lf 17065816682542) (lf 10890807817) (lf 10890807817)) (node (lf 62245573) (lf 13078996995084) (lf 62245573) (lf 62245573))) (node (node (lf 25103) (lf 218455) (lf 9023998516062316) (lf 25103)) (node (lf 17064495) (lf 8952244107526168) (lf 17064495) (lf 17064495)) (node (lf 14919441935) (lf 15420575760460) (lf 14919441935) (lf 14919441935)) (node (lf 31871060172) (lf 7329775907523598) (lf 31871060172) (lf 31871060172))) (node (node (lf 49100427) (lf 17064347627544) (lf 49100427) (lf 49100427)) (node (lf 98985) (lf 14040012199966) (lf 98985) (lf 98985)) (node (lf 61017) (lf 31730751548) (lf 61017) (lf 61017)) (node (lf 65399539) (lf 6696735035905060) (lf 65399539) (lf 65399539))) (node (node (lf 8104935922943110) (lf 17480968371258) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25954184879) (lf 7471067179277356) (lf 25954184879) (lf 25954184879)) (node (lf 32815701) (lf 7330049980126216) (lf 32815701) (lf 32815701)) (node (lf 34560931519) (lf 9021515219640358) (lf 34560931519) (lf 34560931519))))) (node (node (node (node (lf 34311) (lf 17347428929) (lf 14316489177130) (lf 34311)) (node (lf 23800924809) (lf 14595960645708) (lf 23800924809) (lf 23800924809)) (node (lf 8950050333482142) (lf 13217257521196) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 9022690991124688) (lf 7331424369671176) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 13766479907972) (lf 202035) (lf 17618526308412) (lf 13766479907972)) (node (lf 8468585999) (lf 7471064494922776) (lf 8468585999) (lf 8468585999)) (node (lf 29180138121) (lf 7190831030108218) (lf 29180138121) (lf 29180138121)) (node (lf 27576905) (lf 16241447165964) (lf 27576905) (lf 27576905))) (node (node (lf 76309) (lf 213361) (lf 76309) (lf 76309)) (node (lf 49114803) (lf 7048715393062942) (lf 49114803) (lf 49114803)) (node (lf 13040393805) (lf 15972884860936) (lf 13040393805) (lf 13040393805)) (node (lf 17486886575278) (lf 15962004813838) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 33311) (lf 17480961031198) (lf 33311) (lf 33311)) (node (lf 25684698779) (lf 7893141671663656) (lf 25684698779) (lf 25684698779)) (node (lf 25473621) (lf 13487288883208) (lf 25473621) (lf 25473621)) (node (lf 17345867369) (lf 16239836559396) (lf 17345867369) (lf 17345867369)))) (node (node (node (lf 99987) (lf 34560667840) (lf 8601227433662506) (lf 99987)) (node (lf 25144679083) (lf 17072537792608) (lf 25144679083) (lf 25144679083)) (node (lf 102083) (lf 17065548247084) (lf 102083) (lf 102083)) (node (lf 117411) (lf 9023435338471432) (lf 117411) (lf 117411))) (node (node (lf 20208141) (lf 198981) (lf 8317830993846334) (lf 20208141)) (node (lf 25682075307) (lf 12802256303128) (lf 25682075307) (lf 25682075307)) (node (lf 8247326714725514) (lf 7895343916161088) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8741766846058664) (lf 16380765699084) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 14433815) (lf 201607) (lf 14433815) (lf 14433815)) (node (lf 32795871380) (lf 8948808938970142) (lf 32795871380) (lf 32795871380)) (node (lf 49745) (lf 16385203297294) (lf 49745) (lf 49745)) (node (lf 33872465) (lf 8599299530203150) (lf 33872465) (lf 33872465))) (node (node (lf 13566757381) (lf 17068647837740) (lf 13566757381) (lf 13566757381)) (node (lf 21732013667372) (lf 12804403786792) (lf 21732013667372) (lf 21732013667372)) (node (lf 59093657) (lf 8383657005292552) (lf 59093657) (lf 59093657)) (node (lf 9024343486091480) (lf 8390120394250276) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 51718789) (lf 213265) (lf 9020279611227184) (lf 51718789)) (node (lf 8199099941) (lf 7258858749180952) (lf 8199099941) (lf 8199099941)) (node (lf 8036632797480068) (lf 13217525956654) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576869) (lf 11704333781004) (lf 27576869) (lf 27576869))) (node (node (lf 14177456166022) (lf 215375) (lf 8390126299830352) (lf 14177456166022)) (node (lf 32128196263) (lf 8739763483875352) (lf 32128196263) (lf 32128196263)) (node (lf 31863445189) (lf 17480549988416) (lf 31863445189) (lf 31863445189)) (node (lf 61707947) (lf 8384070127462414) (lf 61707947) (lf 61707947))) (node (node (lf 14863981684872) (lf 13421544225816) (lf 14863981684872) (lf 14863981684872)) (node (lf 25683644055) (lf 7261196016713758) (lf 25683644055) (lf 25683644055)) (node (lf 15727897109) (lf 23647254576) (lf 15727897109) (lf 15727897109)) (node (lf 64874163) (lf 9023162071175188) (lf 64874163) (lf 64874163))) (node (node (lf 5299825684776764422) (lf 14594749278262) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471207455) (lf 7895890450753576) (lf 8471207455) (lf 8471207455)) (node (lf 108235) (lf 6203875186985992) (lf 108235) (lf 108235)) (node (lf 6849983639570143324) (lf 9019453635322918) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 52252295) (lf 204069) (lf 16241715607602) (lf 52252295)) (node (lf 23801976485) (lf 8948395816800280) (lf 23801976485) (lf 23801976485)) (node (lf 5911824443228325896) (lf 7894105623393334) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 60132005) (lf 12254897001484) (lf 60132005) (lf 60132005))) (node (node (lf 12851721) (lf 207763) (lf 12851721) (lf 12851721)) (node (lf 17064489) (lf 6063278089326622) (lf 17064489) (lf 17064489)) (node (lf 6020685853485732878) (lf 15420844195918) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16317982808236) (lf 6907838317220878) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 112794) (lf 13422887981086) (lf 112794) (lf 112794)) (node (lf 127657) (lf 14177451154462) (lf 127657) (lf 127657)) (node (lf 6165082517612825622) (lf 16385215880254) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17075377129684) (lf 8385584908751908) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 14103629349) (lf 14594751899712) (lf 14103629349) (lf 14103629349)) (node (lf 34276212399) (lf 8948810818018348) (lf 34276212399) (lf 34276212399)) (node (lf 115421) (lf 6697143594672136) (lf 115421) (lf 115421)) (node (lf 34290392767) (lf 8601226896791590) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 69253) (lf 33880673) (lf 16790399776810) (lf 69253)) (node (lf 31317117577) (lf 27431598156) (lf 31317117577) (lf 31317117577)) (node (lf 17071677) (lf 8739766168229932) (lf 17071677) (lf 17071677)) (node (lf 17622443339984) (lf 7331836686534664) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 71179) (lf 214327) (lf 17620136927292) (lf 71179)) (node (lf 6319525391) (lf 8948808133663768) (lf 6319525391) (lf 6319525391)) (node (lf 7614145052117128) (lf 7895068232945722) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 17616110380044) (lf 16267907625) (lf 16267907625))) (node (node (lf 40184467) (lf 219505) (lf 40184467) (lf 40184467)) (node (lf 63796915) (lf 7893140329486366) (lf 63796915) (lf 63796915)) (node (lf 21274185) (lf 28366102540) (lf 21274185) (lf 21274185)) (node (lf 33873517) (lf 17611278546958) (lf 33873517) (lf 33873517))) (node (node (lf 49689) (lf 13216730873896) (lf 49689) (lf 49689)) (node (lf 33737762475) (lf 6415535471877160) (lf 33737762475) (lf 33737762475)) (node (lf 25473609) (lf 16373517916168) (lf 25473609) (lf 25473609)) (node (lf 13238136269760600) (lf 8175853064191012) (lf 13238136269760600) (lf 13238136269760600)))) (node (node (node (lf 9703941) (lf 34559082688) (lf 13080339183664) (lf 9703941)) (node (lf 31590275755) (lf 17484863044704) (lf 31590275755) (lf 31590275755)) (node (lf 5840188786643076100) (lf 7893829671742510) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118435) (lf 11701380979724) (lf 118435) (lf 118435))) (node (node (lf 20725263) (lf 206149) (lf 8389849006002238) (lf 20725263)) (node (lf 23802498703) (lf 7261195211407384) (lf 23802498703) (lf 23802498703)) (node (lf 10354461197) (lf 7895481355115584) (lf 10354461197) (lf 10354461197)) (node (lf 29153899) (lf 17618526308364) (lf 29153899) (lf 29153899))) (node (node (lf 48050839) (lf 215421) (lf 48050839) (lf 48050839)) (node (lf 10915272581729302) (lf 7893827524258846) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 30253882057) (lf 28362962980) (lf 30253882057) (lf 30253882057)) (node (lf 33870385) (lf 8600948797657102) (lf 33870385) (lf 33870385))) (node (node (lf 10280713976038404) (lf 13770113454126) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740697647) (lf 7894516061208616) (lf 8740697647) (lf 8740697647)) (node (lf 47691) (lf 5992631513925640) (lf 47691) (lf 47691)) (node (lf 33355323) (lf 9023988852385828) (lf 33355323) (lf 33355323)))) (node (node (node (lf 3936775) (lf 214297) (lf 8177091625394224) (lf 3936775)) (node (lf 14645746219) (lf 10878110940184) (lf 14645746219) (lf 14645746219)) (node (lf 60658375) (lf 14179598638126) (lf 60658375) (lf 60658375)) (node (lf 30722629) (lf 13491046991884) (lf 30722629) (lf 30722629))) (node (node (lf 7259959083209862) (lf 211285) (lf 8390129521055848) (lf 7259959083209862)) (node (lf 8386960926004390) (lf 8739900922829848) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31867640517) (lf 8950876160432200) (lf 31867640517) (lf 31867640517)) (node (lf 28625453) (lf 6907426000357390) (lf 28625453) (lf 28625453))) (node (node (lf 81563) (lf 13424765463576) (lf 81563) (lf 81563)) (node (lf 93849) (lf 13215378472990) (lf 93849) (lf 93849)) (node (lf 6128983214411523092) (lf 15971284734000) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271074901) (lf 11429460593700) (lf 16271074901) (lf 16271074901))) (node (node (lf 31052354215) (lf 13426116558906) (lf 31052354215) (lf 31052354215)) (node (lf 17062194735) (lf 8952246255009832) (lf 17062194735) (lf 17062194735)) (node (lf 104091) (lf 7329775102217224) (lf 104091) (lf 104091)) (node (lf 6849983638762731580) (lf 16240104994854) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 19149321) (lf 200999) (lf 9020279879662642) (lf 19149321)) (node (lf 23667758244) (lf 6767239608948760) (lf 23667758244) (lf 23667758244)) (node (lf 31325523653) (lf 7472305472045110) (lf 31325523653) (lf 31325523653)) (node (lf 29150759) (lf 14316489167884) (lf 29150759) (lf 29150759))) (node (node (lf 21258765) (lf 217441) (lf 21258765) (lf 21258765)) (node (lf 25950510765) (lf 6766965536346142) (lf 25950510765) (lf 25950510765)) (node (lf 32132931271) (lf 17070916956244) (lf 32132931271) (lf 32132931271)) (node (lf 33349167) (lf 9018900658279438) (lf 33349167) (lf 33349167))) (node (node (lf 16530959) (lf 13424767036446) (lf 16530959) (lf 16530959)) (node (lf 65360537) (lf 8741138678726686) (lf 65360537) (lf 65360537)) (node (lf 111255) (lf 17622171189328) (lf 111255) (lf 111255)) (node (lf 33353271) (lf 6697147352768548) (lf 33353271) (lf 33353271))) (node (node (lf 6587435529) (lf 25812596800) (lf 6587435529) (lf 6587435529)) (node (lf 34275686071) (lf 7893829403307052) (lf 34275686071) (lf 34275686071)) (node (lf 49759) (lf 8315624722817032) (lf 49759) (lf 49759)) (node (lf 9024755801373886) (lf 12117460672554) (lf 9024755801373886) (lf 9024755801373886))))) (node (node (node (node (lf 99973) (lf 33878593) (lf 9020278805920810) (lf 99973)) (node (lf 61166217) (lf 15420862808142) (lf 61166217) (lf 61166217)) (node (lf 50691761) (lf 8951009841290284) (lf 50691761) (lf 50691761)) (node (lf 54887) (lf 8388192490790920) (lf 54887) (lf 54887))) (node (node (lf 40705675) (lf 205117) (lf 17623358165052) (lf 40705675)) (node (lf 14910510607) (lf 7893826718952472) (lf 14910510607) (lf 14910510607)) (node (lf 8177645701662856) (lf 8741142436823098) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31333388969) (lf 31165806604) (lf 31333388969) (lf 31333388969))) (node (node (lf 78485) (lf 203659) (lf 78485) (lf 78485)) (node (lf 91797) (lf 6415534129699870) (lf 91797) (lf 91797)) (node (lf 41551) (lf 31730751500) (lf 41551) (lf 41551)) (node (lf 29151825) (lf 8386956345506830) (lf 29151825) (lf 29151825))) (node (node (lf 20003) (lf 17068646789160) (lf 20003) (lf 20003)) (node (lf 17205419660442) (lf 11979770059816) (lf 17205419660442) (lf 17205419660442)) (node (lf 23368217) (lf 5991119685426184) (lf 23368217) (lf 23368217)) (node (lf 67498743) (lf 7331840444631076) (lf 67498743) (lf 67498743)))) (node (node (node (lf 18094597) (lf 220075) (lf 16241447172144) (lf 18094597)) (node (lf 8245123388097674) (lf 5921852599843864) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 30789702341) (lf 6768204634420270) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 14312731057164) (lf 124611) (lf 124611))) (node (node (lf 23529856651) (lf 214345) (lf 9023442586228798) (lf 23529856651)) (node (lf 32124526223) (lf 13214573166616) (lf 32124526223) (lf 32124526223)) (node (lf 14649952781) (lf 8740318608402496) (lf 14649952781) (lf 14649952781)) (node (lf 62773995) (lf 17620136927244) (lf 62773995) (lf 62773995))) (node (node (lf 48053911) (lf 210303) (lf 48053911) (lf 48053911)) (node (lf 64843443) (lf 6768202486936606) (lf 64843443) (lf 64843443)) (node (lf 30119664840) (lf 17622159654948) (lf 30119664840) (lf 30119664840)) (node (lf 12956659814027312) (lf 9023436143777806) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 45435525) (lf 17068648362030) (lf 45435525) (lf 45435525)) (node (lf 8740695583) (lf 7191378370007080) (lf 8740695583) (lf 8740695583)) (node (lf 114397) (lf 6696318960945160) (lf 114397) (lf 114397)) (node (lf 65922747) (lf 9018903879504934) (lf 65922747) (lf 65922747)))) (node (node (node (lf 37556871) (lf 213279) (lf 8319478382252080) (lf 37556871)) (node (lf 14642600485) (lf 6415121007530008) (lf 14642600485) (lf 14642600485)) (node (lf 8106588688450694) (lf 14591915501614) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64344805) (lf 16377276024844) (lf 64344805) (lf 64344805))) (node (node (lf 21241357) (lf 218453) (lf 9023585662327912) (lf 21241357)) (node (lf 90673) (lf 14588962711576) (lf 90673) (lf 90673)) (node (lf 16247379040970) (lf 8952250549977160) (lf 16247379040970) (lf 16247379040970)) (node (lf 16805829165) (lf 8385169639098382) (lf 16805829165) (lf 16805829165))) (node (node (lf 41760403) (lf 14044985595928) (lf 41760403) (lf 41760403)) (node (lf 65372855) (lf 8739489411272734) (lf 65372855) (lf 65372855)) (node (lf 7755433910044820) (lf 16385212210224) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13097123769017444) (lf 8385310030842916) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 6415535501558918) (lf 14594750326842) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25954186935) (lf 6556273498151980) (lf 25954186935) (lf 25954186935)) (node (lf 25475669) (lf 9018624975064072) (lf 25475669) (lf 25475669)) (node (lf 6886012574026480702) (lf 9020278269049894) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 22722974343) (lf 199979) (lf 9023166097707058) (lf 22722974343)) (node (lf 31721609892) (lf 7470927055968280) (lf 31721609892) (lf 31721609892)) (node (lf 31325523593) (lf 8950049110786102) (lf 31325523593) (lf 31325523593)) (node (lf 61197991) (lf 16790399767564) (lf 61197991) (lf 61197991))) (node (node (lf 41521) (lf 202083) (lf 41521) (lf 41521)) (node (lf 23802239144) (lf 7892865451577374) (lf 23802239144) (lf 23802239144)) (node (lf 32132402831) (lf 17488066181240) (lf 32132402831) (lf 32132402831)) (node (lf 34288293583) (lf 7330463102296078) (lf 34288293583) (lf 34288293583))) (node (node (lf 15277104901262) (lf 13770109259806) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471737899) (lf 8953894180286494) (lf 8471737899) (lf 8471737899)) (node (lf 114375) (lf 17624188387438) (lf 114375) (lf 114375)) (node (lf 65400503) (lf 9019315927932964) (lf 65400503) (lf 65400503))) (node (node (lf 23800925861) (lf 14045667956808) (lf 23800925861) (lf 23800925861)) (node (lf 25683648159) (lf 7190416834196524) (lf 25683648159) (lf 25683648159)) (node (lf 115423) (lf 8175024672367624) (lf 115423) (lf 115423)) (node (lf 33881725) (lf 8174891796815914) (lf 33881725) (lf 33881725)))))) (node (node (node (node (node (lf 9733) (lf 17347441217) (lf 9019454172193834) (lf 9733)) (node (lf 61166247) (lf 17481641819208) (lf 61166247) (lf 61166247)) (node (lf 8950050334534830) (lf 7472304129867820) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 6345578553394901072) (lf 16373517940744) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 27022144137) (lf 220463) (lf 17617720998972) (lf 27022144137)) (node (lf 8468586023) (lf 6415533324393496) (lf 8468586023) (lf 8468586023)) (node (lf 29178038921) (lf 8741141899952182) (lf 29178038921) (lf 29178038921)) (node (lf 8671741968485542) (lf 13492657610764) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 47000211) (lf 205711) (lf 47000211) (lf 47000211)) (node (lf 10770410849977362) (lf 6415396690745374) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8389164117101710) (lf 14527762571272) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17486886587598) (lf 9019450414097422) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 15897) (lf 17068644167710) (lf 15897) (lf 15897)) (node (lf 16524801579) (lf 7048716735240232) (lf 16524801579) (lf 16524801579)) (node (lf 126615) (lf 12112894105608) (lf 126615) (lf 126615)) (node (lf 64868023) (lf 13491047004196) (lf 64868023) (lf 64868023)))) (node (node (node (lf 75403) (lf 34560918209) (lf 8388197054193706) (lf 75403)) (node (lf 5372023466279846922) (lf 17070935568468) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 99907) (lf 8741140557774892) (lf 99907) (lf 99907)) (node (lf 120549) (lf 8600947992350728) (lf 120549) (lf 120549))) (node (node (lf 13904191757451) (lf 215361) (lf 17624968783932) (lf 13904191757451)) (node (lf 5444222897855681550) (lf 7471889128649752) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 53843595) (lf 7895069038252096) (lf 53843595) (lf 53843595)) (node (lf 17073763371208) (lf 14319173532684) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 55913093) (lf 217465) (lf 55913093) (lf 55913093)) (node (lf 125605) (lf 7893277768440862) (lf 125605) (lf 125605)) (node (lf 41549) (lf 29967808526) (lf 41549) (lf 41549)) (node (lf 33872489) (lf 8177087061991438) (lf 33872489) (lf 33872489))) (node (node (lf 87715) (lf 14044990838828) (lf 87715) (lf 87715)) (node (lf 16794286637) (lf 8949360036965416) (lf 16794286637) (lf 16794286637)) (node (lf 56994457) (lf 7328125834763272) (lf 56994457) (lf 56994457)) (node (lf 34559349465) (lf 8319476771639332) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 43324037) (lf 208141) (lf 8175854674803760) (lf 43324037)) (node (lf 8200149547) (lf 6766277536267288) (lf 8200149547) (lf 8200149547)) (node (lf 7473132551373956) (lf 7472304398303278) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 28627557) (lf 11702186289164) (lf 28627557) (lf 28627557))) (node (node (lf 27829018247) (lf 218445) (lf 8319482677219408) (lf 27829018247)) (node (lf 32128196267) (lf 13764328984600) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283110412) (lf 8952249476235328) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 17623895037964) (lf 62772939) (lf 62772939))) (node (node (lf 20574972553) (lf 219519) (lf 20574972553) (lf 20574972553)) (node (lf 64843431) (lf 8949633572697118) (lf 64843431) (lf 64843431)) (node (lf 124627) (lf 29975148586) (lf 124627) (lf 124627)) (node (lf 30729779) (lf 12114507882516) (lf 30729779) (lf 30729779))) (node (node (lf 5299825684777029154) (lf 13770115551286) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8471211567) (lf 14041354377256) (lf 8471211567) (lf 8471211567)) (node (lf 114379) (lf 8385168833792008) (lf 114379) (lf 114379)) (node (lf 17346910781) (lf 8174891259944998) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 43851399) (lf 198949) (lf 9023440707180592) (lf 43851399)) (node (lf 14645746213) (lf 7892864646271000) (lf 14645746213) (lf 14645746213)) (node (lf 14112033289) (lf 8953896327770158) (lf 14112033289) (lf 14112033289)) (node (lf 62245541) (lf 14315952294924) (lf 62245541) (lf 62245541))) (node (node (lf 41487) (lf 210267) (lf 9023998784497774) (lf 41487)) (node (lf 25135) (lf 17062863892504) (lf 25135) (lf 25135)) (node (lf 14918915599) (lf 8952251086848076) (lf 14918915599) (lf 14918915599)) (node (lf 31871060140) (lf 8174200843947022) (lf 31871060140) (lf 31871060140))) (node (node (lf 78996) (lf 17068642594840) (lf 78996) (lf 78996)) (node (lf 98969) (lf 8950870523287582) (lf 98969) (lf 98969)) (node (lf 42567) (lf 34393335356) (lf 42567) (lf 42567)) (node (lf 65399525) (lf 7330053738222628) (lf 65399525) (lf 65399525))) (node (node (lf 86569) (lf 13770118172736) (lf 86569) (lf 86569)) (node (lf 25954184863) (lf 7893279647489068) (lf 25954184863) (lf 25954184863)) (node (lf 32815693) (lf 8174474916549640) (lf 32815693) (lf 32815693)) (node (lf 34560929471) (lf 8319477040074790) (lf 34560929471) (lf 34560929471))))) (node (node (node (node (lf 9739) (lf 33880697) (lf 15965762910250) (lf 9739)) (node (lf 31319216805) (lf 15420585984076) (lf 31319216805) (lf 31319216805)) (node (lf 8949980942916766) (lf 8739491290320940) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 15491736383696) (lf 8175849306094600) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 7048439726935172) (lf 205107) (lf 15970863194172) (lf 7048439726935172)) (node (lf 14914708015) (lf 7893276963134488) (lf 14914708015) (lf 14914708015)) (node (lf 31327621769) (lf 7894518477127738) (lf 31327621769) (lf 31327621769)) (node (lf 31773257) (lf 16378886643724) (lf 31773257) (lf 31773257))) (node (node (lf 18969802318852) (lf 215409) (lf 18969802318852) (lf 18969802318852)) (node (lf 48064147) (lf 7189452882466846) (lf 48064147) (lf 48064147)) (node (lf 21274189) (lf 17620541702152) (lf 21274189) (lf 21274189)) (node (lf 17486885526702) (lf 16236883769358) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 49695) (lf 11979780283432) (lf 49695) (lf 49695)) (node (lf 33738815155) (lf 8737566608087080) (lf 33738815155) (lf 33738815155)) (node (lf 23374409) (lf 14311925749768) (lf 23374409) (lf 23374409)) (node (lf 17345866345) (lf 16377276037156) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 6836920372497540) (lf 17695061950656) (lf 9023439901874218) (lf 6836920372497540)) (node (lf 23533541003) (lf 17072546181216) (lf 23533541003) (lf 23533541003)) (node (lf 104131) (lf 17477865633836) (lf 104131) (lf 104131)) (node (lf 120551) (lf 9023985094289416) (lf 120551) (lf 120551))) (node (node (lf 9434640309031940) (lf 200005) (lf 8388199738548286) (lf 9434640309031940)) (node (lf 23802500751) (lf 8949632767390744) (lf 23802500751) (lf 23802500751)) (node (lf 105037) (lf 8739768852584512) (lf 105037) (lf 105037)) (node (lf 17073763356840) (lf 17617720998924) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 40185491) (lf 211325) (lf 40185491) (lf 40185491)) (node (lf 93751) (lf 6556821374921758) (lf 93751) (lf 93751)) (node (lf 28105874121) (lf 17620543275022) (lf 28105874121) (lf 28105874121)) (node (lf 33872433) (lf 9021511998414862) (lf 33872433) (lf 33872433))) (node (node (lf 10276865685341188) (lf 26217609260) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 21732014455340) (lf 8949634914874408) (lf 21732014455340) (lf 21732014455340)) (node (lf 65385161) (lf 9016975707610120) (lf 65385161) (lf 65385161)) (node (lf 128635) (lf 9023439096567844) (lf 128635) (lf 128635)))) (node (node (node (lf 51726981) (lf 198933) (lf 7331842055243824) (lf 51726981)) (node (lf 6051088909) (lf 7469964983286808) (lf 6051088909) (lf 6051088909)) (node (lf 101959) (lf 8950048037044270) (lf 101959) (lf 101959)) (node (lf 30726757) (lf 12116652214284) (lf 30726757) (lf 30726757))) (node (node (lf 14179603649670) (lf 216399) (lf 9023445002147920) (lf 14179603649670)) (node (lf 32123997839) (lf 14039206893592) (lf 32123997839) (lf 32123997839)) (node (lf 29717011141) (lf 7262026287585352) (lf 29717011141) (lf 29717011141)) (node (lf 121453) (lf 6203738553337870) (lf 121453) (lf 121453))) (node (node (lf 79387) (lf 11566789447704) (lf 79387) (lf 79387)) (node (lf 8668436843023510) (lf 7472302250819614) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 15725791765) (lf 29976721456) (lf 15725791765) (lf 15725791765)) (node (lf 65922739) (lf 5992772710976548) (lf 65922739) (lf 65922739))) (node (node (lf 23532490375) (lf 15419383005238) (lf 23532490375) (lf 23532490375)) (node (lf 17062196783) (lf 14591110195240) (lf 17062196783) (lf 17062196783)) (node (lf 128723) (lf 6274243931687944) (lf 128723) (lf 128723)) (node (lf 6849983639570143292) (lf 13078997006374) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 6977933276680327) (lf 207141) (lf 17616110385202) (lf 6977933276680327)) (node (lf 31856089771) (lf 6133920906631192) (lf 31856089771) (lf 31856089771)) (node (lf 5912387943877872648) (lf 8738530559816758) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 118375) (lf 22832763916) (lf 118375) (lf 118375))) (node (node (lf 21240329) (lf 211297) (lf 21240329) (lf 21240329)) (node (lf 25129) (lf 6133646834028574) (lf 25129) (lf 25129)) (node (lf 6020685853485730830) (lf 17482429036622) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 31869474988) (lf 7330050785432590) (lf 31869474988) (lf 31869474988))) (node (node (lf 57750676) (lf 13423424854046) (lf 57750676) (lf 57750676)) (node (lf 127641) (lf 8951007962242078) (lf 127641) (lf 127641)) (node (lf 111315) (lf 15971293122640) (lf 111315) (lf 111315)) (node (lf 126583) (lf 9018903611069476) (lf 126583) (lf 126583))) (node (node (lf 6587436553) (lf 15418975371328) (lf 6587436553) (lf 6587436553)) (node (lf 34276212383) (lf 6556823253969964) (lf 34276212383) (lf 34276212383)) (node (lf 58043085) (lf 6908249828777992) (lf 58043085) (lf 58043085)) (node (lf 9024756340350174) (lf 9023439365003302) (lf 9024756340350174) (lf 9024756340350174))))) (node (node (node (node (lf 71301) (lf 33880641) (lf 17615036643370) (lf 71301)) (node (lf 46486153) (lf 17482178690124) (lf 46486153) (lf 46486153)) (node (lf 17331158589) (lf 14041891248172) (lf 17331158589) (lf 17331158589)) (node (lf 52837) (lf 8176261622958088) (lf 52837) (lf 52837))) (node (node (lf 3938827) (lf 219447) (lf 16248963387452) (lf 3938827)) (node (lf 14910510631) (lf 6556820569615384) (lf 14910510631) (lf 14910510631)) (node (lf 8177095005538440) (lf 7895343110854714) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489412817325690920) (lf 25517651980) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 76435) (lf 199029) (lf 76435) (lf 76435)) (node (lf 32664022707) (lf 8737565265909790) (lf 32664022707) (lf 32664022707)) (node (lf 21274185) (lf 29976715276) (lf 21274185) (lf 21274185)) (node (lf 29153873) (lf 7331425174977550) (lf 29153873) (lf 29153873))) (node (node (lf 25461273) (lf 13770111881256) (lf 25461273) (lf 25461273)) (node (lf 13081846043802) (lf 6767379195386920) (lf 13081846043802) (lf 13081846043802)) (node (lf 31769177) (lf 17610473216008) (lf 31769177) (lf 31769177)) (node (lf 13238136269754456) (lf 8316590553594916) (lf 13238136269754456) (lf 13238136269754456)))) (node (node (node (lf 18092549) (lf 199555) (lf 13492657616944) (lf 18092549)) (node (lf 31590276779) (lf 33337178232) (lf 31590276779) (lf 31590276779)) (node (lf 5840189336398889988) (lf 8738254608165934) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 12113699413004) (lf 124651) (lf 124651))) (node (node (lf 20733455) (lf 209221) (lf 9023167708319806) (lf 20733455)) (node (lf 32124526247) (lf 7472301445513240) (lf 32124526247) (lf 32124526247)) (node (lf 14651005509) (lf 14182014557248) (lf 14651005509) (lf 14651005509)) (node (lf 28628523) (lf 15970863194124) (lf 28628523) (lf 28628523))) (node (node (lf 41758355) (lf 217469) (lf 41758355) (lf 41758355)) (node (lf 50163379) (lf 8738252460682270) (lf 50163379) (lf 50163379)) (node (lf 15421268400328) (lf 14527769911332) (lf 15421268400328) (lf 15421268400328)) (node (lf 27566641) (lf 9023161265868814) (lf 27566641) (lf 27566641))) (node (node (lf 10280714512909316) (lf 14044991363118) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740697631) (lf 8738940997632040) (lf 8740697631) (lf 8740697631)) (node (lf 63069) (lf 6203737748031496) (lf 63069) (lf 63069)) (node (lf 66975475) (lf 6204154091426854) (lf 66975475) (lf 66975475)))) (node (node (node (lf 10228231) (lf 217369) (lf 8317829114798128) (lf 10228231)) (node (lf 14641550861) (lf 8947708622027800) (lf 14641550861) (lf 14641550861)) (node (lf 52792967) (lf 8951010109725742) (lf 52792967) (lf 52792967)) (node (lf 30722597) (lf 14315683858444) (lf 30722597) (lf 30722597))) (node (node (lf 3938825) (lf 212309) (lf 8601235755161704) (lf 3938825)) (node (lf 8385998717799566) (lf 14176645848088) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8318658068976836) (lf 7895894745720904) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32823885) (lf 7329638468569102) (lf 32823885) (lf 32823885))) (node (node (lf 79507) (lf 13425302336536) (lf 79507) (lf 79507)) (node (lf 127671) (lf 8950045889560606) (lf 127671) (lf 127671)) (node (lf 29181184661) (lf 15972895346736) (lf 29181184661) (lf 29181184661)) (node (lf 16807945813) (lf 6696460157996068) (lf 16807945813) (lf 16807945813))) (node (node (lf 31048683143) (lf 13770116599866) (lf 31048683143) (lf 31048683143)) (node (lf 17062194719) (lf 17065011376168) (lf 17062194719) (lf 17062194719)) (node (lf 128667) (lf 8174200038640648) (lf 128667) (lf 128667)) (node (lf 130687) (lf 16377544472614) (lf 130687) (lf 130687)))) (node (node (node (lf 19157513) (lf 202023) (lf 9020692196526130) (lf 19157513)) (node (lf 16241464267940) (lf 7048714587756568) (lf 16241464267940) (lf 16241464267940)) (node (lf 27030030985) (lf 7894517940256822) (lf 27030030985) (lf 27030030985)) (node (lf 62771943) (lf 15965762901004) (lf 62771943) (lf 62771943))) (node (node (lf 25097) (lf 218465) (lf 25097) (lf 25097)) (node (lf 25950510761) (lf 7048440515153950) (lf 25950510761) (lf 25950510761)) (node (lf 28105870991) (lf 17072527568992) (lf 28105870991) (lf 28105870991)) (node (lf 29138479) (lf 12113702576142) (lf 29138479) (lf 29138479))) (node (node (lf 5155429569463331854) (lf 13425303909406) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17068247830680) (lf 15414401744926) (lf 17068247830680) (lf 17068247830680)) (node (lf 108231) (lf 16248990390376) (lf 108231) (lf 108231)) (node (lf 65400563) (lf 7330466055086116) (lf 65400563) (lf 65400563))) (node (node (lf 14105727525) (lf 26222852160) (lf 14105727525) (lf 14105727525)) (node (lf 25684696735) (lf 8738254339730476) (lf 25684696735) (lf 25684696735)) (node (lf 48719) (lf 8385993467518984) (lf 48719) (lf 48719)) (node (lf 8989227831901374) (lf 6697148158074922) (lf 8989227831901374) (lf 8989227831901374))))) (node (node (node (node (lf 71303) (lf 17345856065) (lf 7331841249937450) (lf 71303)) (node (lf 8174891678910600) (lf 17070130262094) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 67470015) (lf 7895890987624492) (lf 67470015) (lf 67470015)) (node (lf 58983) (lf 8599298724896776) (lf 58983) (lf 58983))) (node (node (lf 44899979) (lf 197951) (lf 16386939738172) (lf 44899979)) (node (lf 8468057615) (lf 8738251655375896) (lf 8468057615) (lf 8468057615)) (node (lf 104011) (lf 15418159841338) (lf 104011) (lf 104011)) (node (lf 33481411273) (lf 31703726092) (lf 33481411273) (lf 33481411273))) (node (node (lf 55915157) (lf 211321) (lf 55915157) (lf 55915157)) (node (lf 125619) (lf 6556271619103774) (lf 125619) (lf 125619)) (node (lf 21273161) (lf 34415116300) (lf 21273161) (lf 21273161)) (node (lf 29151793) (lf 9020275047824398) (lf 29151793) (lf 29151793))) (node (node (lf 22051) (lf 22591371304) (lf 22051) (lf 22051)) (node (lf 17205014647962) (lf 8948810281147432) (lf 17205014647962) (lf 17205014647962)) (node (lf 31765017) (lf 6202225919532040) (lf 31765017) (lf 31765017)) (node (lf 65400553) (lf 8177090014781476) (lf 65400553) (lf 65400553)))) (node (node (node (lf 9710085) (lf 206089) (lf 16378886649904) (lf 9710085)) (node (lf 8245948021818506) (lf 6062590089247768) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27567426181) (lf 7894104549651502) (lf 27567426181) (lf 27567426181)) (node (lf 124579) (lf 15962004790284) (lf 124579) (lf 124579))) (node (node (lf 27824823947) (lf 216393) (lf 9023580025183294) (lf 27824823947)) (node (lf 25681548967) (lf 8950045084254232) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113540) (lf 14594331420736) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65919723) (lf 16248963387404) (lf 65919723) (lf 65919723))) (node (node (lf 48049799) (lf 211867) (lf 48049799) (lf 48049799)) (node (lf 50163367) (lf 7471889933956126) (lf 50163367) (lf 50163367)) (node (lf 30119663816) (lf 15348109172774) (lf 30119663816) (lf 30119663816)) (node (lf 12956659814015024) (lf 8601361114520590) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 60119717) (lf 26218133550) (lf 60119717) (lf 60119717)) (node (lf 17062723127) (lf 7472853348814888) (lf 17062723127) (lf 17062723127)) (node (lf 113363) (lf 6907425195051016) (lf 113363) (lf 113363)) (node (lf 65918651) (lf 6274935152992294) (lf 65918651) (lf 65918651)))) (node (node (node (lf 39654023) (lf 215327) (lf 8389847126954032) (lf 39654023)) (node (lf 8200149517) (lf 6555858496933912) (lf 8200149517) (lf 8200149517)) (node (lf 102985) (lf 8741140826210350) (lf 102985) (lf 102985)) (node (lf 61196997) (lf 17614231324684) (lf 61196997) (lf 61196997))) (node (node (lf 7689) (lf 210263) (lf 9023997979191400) (lf 7689)) (node (lf 12869165) (lf 8951419473799192) (lf 12869165) (lf 12869165)) (node (lf 16247378252996) (lf 7895482965728332) (lf 16247378252996) (lf 16247378252996)) (node (lf 6561611424266754092) (lf 9018488341415950) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 41760395) (lf 14182424550424) (lf 41760395) (lf 41760395)) (node (lf 48059033) (lf 7473126884546590) (lf 48059033) (lf 48059033)) (node (lf 8600134121530516) (lf 17620552187952) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13096848487663700) (lf 9018628733160484) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 8104935923207842) (lf 15419384053818) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25954186927) (lf 7048854711065644) (lf 25954186927) (lf 25954186927)) (node (lf 25475661) (lf 6204150064894984) (lf 25475661) (lf 25475661)) (node (lf 6886012573489609790) (lf 8177090283216934) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 27017941639) (lf 203051) (lf 9023578414570546) (lf 27017941639)) (node (lf 89647) (lf 7893139524179992) (lf 89647) (lf 89647)) (node (lf 29180138181) (lf 7895067696074806) (lf 29180138181) (lf 29180138181)) (node (lf 64872167) (lf 17615036634124) (lf 64872167) (lf 64872167))) (node (node (lf 9575653212428296) (lf 201065) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 25816292524) (lf 8737290388000798) (lf 25816292524) (lf 25816292524)) (node (lf 8389164252632262) (lf 15346490689544) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288293551) (lf 8174888038719502) (lf 34288293551) (lf 34288293551))) (node (node (lf 15281266963606) (lf 14044987168798) (lf 15281266963606) (lf 15281266963606)) (node (lf 8471737883) (lf 17475986585630) (lf 8471737883) (lf 8471737883)) (node (lf 126687) (lf 9776422983688) (lf 126687) (lf 126687)) (node (lf 66973427) (lf 8175028430464036) (lf 66973427) (lf 66973427))) (node (node (lf 46486183) (lf 14595423774792) (lf 46486183) (lf 46486183)) (node (lf 34275684015) (lf 7260785578898476) (lf 34275684015) (lf 34275684015)) (node (lf 114383) (lf 9019449608791048) (lf 114383) (lf 114383)) (node (lf 17347443297) (lf 8315629286219818) (lf 17347443297) (lf 17347443297)))))) (node (node (node (node (node (lf 5639) (lf 33881697) (lf 13079533877290) (lf 5639)) (node (lf 31317118601) (lf 14183643782220) (lf 31317118601) (lf 31317118601)) (node (lf 8950050334534814) (lf 7894516598079532) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 34553051857) (lf 16785836374024) (lf 34553051857) (lf 34553051857))) (node (node (lf 11565309168772) (lf 197939) (lf 14319978842172) (lf 11565309168772)) (node (lf 6589009423) (lf 6767377047903256) (lf 6589009423) (lf 6589009423)) (node (lf 31325522569) (lf 15417622970422) (lf 31325522569) (lf 31325522569)) (node (lf 119401) (lf 14317294477324) (lf 119401) (lf 119401))) (node (node (lf 47001235) (lf 209263) (lf 47001235) (lf 47001235)) (node (lf 10774259678340642) (lf 6556134180149278) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 107089) (lf 14311929716744) (lf 107089) (lf 107089)) (node (lf 17486886587566) (lf 13075775780878) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 17055257) (lf 21918971934) (lf 17055257) (lf 17055257)) (node (lf 8471209515) (lf 7189454224644136) (lf 8471209515) (lf 8471209515)) (node (lf 8670640303869078) (lf 18269345800) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8953906156129462) (lf 14315683870756) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 83595) (lf 34559345345) (lf 9021515756511274) (lf 83595)) (node (lf 5372024290913567754) (lf 28505339988) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 35395) (lf 15416280793132) (lf 35395) (lf 35395)) (node (lf 124645) (lf 9023160460562440) (lf 124645) (lf 124645))) (node (node (lf 20191755) (lf 220481) (lf 9020693807138878) (lf 20191755)) (node (lf 5444222897855679502) (lf 7894101596861464) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 61710027) (lf 8739493974675520) (lf 61710027) (lf 61710027)) (node (lf 17073763371176) (lf 15968447265804) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 8139287) (lf 219513) (lf 8139287) (lf 8139287)) (node (lf 125589) (lf 8737702704864286) (lf 125589) (lf 125589)) (node (lf 25469513) (lf 15349981936654) (lf 25469513) (lf 25469513)) (node (lf 28627537) (lf 8317824551395342) (lf 28627537) (lf 28627537))) (node (node (lf 91811) (lf 14594746656812) (lf 91811) (lf 91811)) (node (lf 21723960603692) (lf 6768203829113896) (lf 21723960603692) (lf 21723960603692)) (node (lf 59093705) (lf 8172550771186696) (lf 59093705) (lf 59093705)) (node (lf 67498729) (lf 8389845516341284) (lf 67498729) (lf 67498729)))) (node (node (node (lf 51712645) (lf 197903) (lf 8316592164207664) (lf 51712645)) (node (lf 6588487181) (lf 7047752515075096) (lf 6588487181) (lf 6588487181)) (node (lf 8036082504795268) (lf 7894516866514990) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30724709) (lf 12114504722444) (lf 30724709) (lf 30724709))) (node (node (lf 27829026447) (lf 210255) (lf 8389851421921360) (lf 27829026447)) (node (lf 32123999887) (lf 7473126079240216) (lf 32123999887) (lf 32123999887)) (node (lf 28105348805) (lf 17068232601664) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 17624163474444) (lf 62772907) (lf 62772907))) (node (node (lf 40185481) (lf 221567) (lf 40185481) (lf 40185481)) (node (lf 25683650215) (lf 7050089782607902) (lf 25683650215) (lf 25683650215)) (node (lf 108179) (lf 23644108848) (lf 108179) (lf 108179)) (node (lf 65923827) (lf 9019313780449300) (lf 65923827) (lf 65923827))) (node (node (lf 5299825134215644166) (lf 14044993460278) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471211551) (lf 8950871865464872) (lf 8471211551) (lf 8471211551)) (node (lf 128735) (lf 9018487536109576) (lf 128735) (lf 128735)) (node (lf 17346902589) (lf 9019316196368422) (lf 17346902589) (lf 17346902589)))) (node (node (node (lf 52240007) (lf 199973) (lf 9023578146135088) (lf 52240007)) (node (lf 14641547789) (lf 8737289582694424) (lf 14641547789) (lf 14641547789)) (node (lf 14114132489) (lf 17478134069294) (lf 14114132489) (lf 14114132489)) (node (lf 64342725) (lf 17614499761164) (lf 64342725) (lf 64342725))) (node (node (lf 21258767) (lf 212315) (lf 21258767) (lf 21258767)) (node (lf 17064493) (lf 8953893374980120) (lf 17064493) (lf 17064493)) (node (lf 6020685853485732934) (lf 8953900354302028) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16317982808236) (lf 6204150870201358) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 57750676) (lf 26212366360) (lf 57750676) (lf 57750676)) (node (lf 127681) (lf 7895476791712798) (lf 127681) (lf 127681)) (node (lf 60999) (lf 34415116348) (lf 60999) (lf 60999)) (node (lf 65399509) (lf 8174478674646052) (lf 65399509) (lf 65399509))) (node (node (lf 6587436581) (lf 14044996081728) (lf 6587436581) (lf 6587436581)) (node (lf 34276212407) (lf 8737704583912492) (lf 34276212407) (lf 34276212407)) (node (lf 59095765) (lf 9018899852973064) (lf 59095765) (lf 59095765)) (node (lf 34560925375) (lf 8389845784776742) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 34315) (lf 17346916961) (lf 16240641865770) (lf 34315)) (node (lf 44386953) (lf 15420594372684) (lf 44386953) (lf 44386953)) (node (lf 98881) (lf 13767013339180) (lf 98881) (lf 98881)) (node (lf 17622443342040) (lf 8386955540200456) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 13766483841670) (lf 210231) (lf 16245742149692) (lf 13766483841670)) (node (lf 14911036943) (lf 8737701899557912) (lf 14911036943) (lf 14911036943)) (node (lf 31329718921) (lf 8738943413551162) (lf 31329718921) (lf 31329718921)) (node (lf 31773225) (lf 16791205077004) (lf 31773225) (lf 31773225))) (node (node (lf 18977855382532) (lf 216433) (lf 18977855382532) (lf 18977855382532)) (node (lf 63794867) (lf 7259821627168798) (lf 63794867) (lf 63794867)) (node (lf 21274189) (lf 28362950668) (lf 21274189) (lf 21274189)) (node (lf 8953285932850350) (lf 16374323247118) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 25461279) (lf 12804414010408) (lf 25461279) (lf 25461279)) (node (lf 25684694683) (lf 11842331105320) (lf 25684694683) (lf 25684694683)) (node (lf 31765077) (lf 15961199482888) (lf 31765077) (lf 31765077)) (node (lf 6777925770117435480) (lf 17614231336996) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 68101) (lf 34560655552) (lf 9023989657692202) (lf 68101)) (node (lf 31587130027) (lf 30107564128) (lf 31587130027) (lf 31587130027)) (node (lf 100933) (lf 6556823522405422) (lf 100933) (lf 100933)) (node (lf 124647) (lf 11289062546444) (lf 124647) (lf 124647))) (node (node (lf 73231) (lf 202053) (lf 9021518440865854) (lf 73231)) (node (lf 32124526251) (lf 7050088977301528) (lf 32124526251) (lf 32124526251)) (node (lf 10891859525) (lf 14044575602752) (lf 10891859525) (lf 10891859525)) (node (lf 17073762832552) (lf 14319978842124) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 41759383) (lf 212349) (lf 41759383) (lf 41759383)) (node (lf 8470160935) (lf 6767927609027614) (lf 8470160935) (lf 8470160935)) (node (lf 30253883085) (lf 14523474927652) (lf 30253883085) (lf 30253883085)) (node (lf 28615217) (lf 8319473818849294) (lf 28615217) (lf 28615217))) (node (node (lf 10280714513697314) (lf 13425308103726) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 97855) (lf 7190828614189096) (lf 97855) (lf 97855)) (node (lf 56988313) (lf 7328538151626760) (lf 56988313) (lf 56988313)) (node (lf 33356411) (lf 8601364067310628) (lf 33356411) (lf 33356411)))) (node (node (node (lf 13491068014725) (lf 205077) (lf 8176266991667248) (lf 13491068014725)) (node (lf 14641550885) (lf 7892177451498520) (lf 14641550885) (lf 14641550885)) (node (lf 20746823) (lf 7895341500241966) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 22027454476) (lf 28625477) (lf 28625477))) (node (node (lf 14179607584394) (lf 218447) (lf 9023582441102416) (lf 14179607584394)) (node (lf 32128196239) (lf 8950869717981208) (lf 32128196239) (lf 32128196239)) (node (lf 31864494789) (lf 7895344989902920) (lf 31864494789) (lf 31864494789)) (node (lf 32823915) (lf 11289068849166) (lf 32823915) (lf 32823915))) (node (node (lf 15482395) (lf 13422886408216) (lf 15482395) (lf 15482395)) (node (lf 98999) (lf 7894514719031326) (lf 98999) (lf 98999)) (node (lf 6128983214411523140) (lf 15349990849584) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8813030826419378) (lf 6203878945082404) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 31050257063) (lf 17068650459190) (lf 31050257063) (lf 31050257063)) (node (lf 17062196767) (lf 8741140020903976) (lf 17062196767) (lf 17062196767)) (node (lf 108187) (lf 11425702497288) (lf 108187) (lf 108187)) (node (lf 6849983639570135100) (lf 14315952306214) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 70153) (lf 208165) (lf 7331430006815794) (lf 70153)) (node (lf 31855040165) (lf 6415395885439000) (lf 31855040165) (lf 31855040165)) (node (lf 5912387943877871624) (lf 8949636793922614) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29151847) (lf 13079533868044) (lf 29151847) (lf 29151847))) (node (node (lf 25101) (lf 213345) (lf 25101) (lf 25101)) (node (lf 33329) (lf 6415121812836382) (lf 33329) (lf 33329)) (node (lf 32132931275) (lf 8741145926484052) (lf 32132931275) (lf 32132931275)) (node (lf 122479) (lf 8174475721856014) (lf 122479) (lf 122479))) (node (node (lf 112788) (lf 13423693290526) (lf 112788) (lf 112788)) (node (lf 65372841) (lf 7895889108576286) (lf 65372841) (lf 65372841)) (node (lf 111303) (lf 16246171031632) (lf 111303) (lf 111303)) (node (lf 33354359) (lf 6274934884556836) (lf 33354359) (lf 33354359))) (node (node (lf 14105727527) (lf 15419385626688) (lf 14105727527) (lf 14105727527)) (node (lf 25684700847) (lf 6767929488075820) (lf 25684700847) (lf 25684700847)) (node (lf 113365) (lf 7330462296989704) (lf 113365) (lf 113365)) (node (lf 9024756340341950) (lf 9023989120821286) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 75397) (lf 17346904641) (lf 7331428933073962) (lf 75397)) (node (lf 61170345) (lf 14596229081166) (lf 61170345) (lf 61170345)) (node (lf 33849917) (lf 7473266202549292) (lf 33849917) (lf 33849917)) (node (lf 54885) (lf 8177086256685064) (lf 54885) (lf 54885))) (node (node (lf 11278859) (lf 220471) (lf 16386402865212) (lf 11278859)) (node (lf 8468059663) (lf 6767926803721240) (lf 8468059663) (lf 8468059663)) (node (lf 8177644761352328) (lf 8950874281383994) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481412297) (lf 26324531212) (lf 33481412297) (lf 33481412297))) (node (node (lf 55913107) (lf 202101) (lf 55913107) (lf 55913107)) (node (lf 8527424342803602) (lf 11840988928030) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25469519) (lf 55343116) (lf 25469519) (lf 25469519)) (node (lf 29153841) (lf 8175850111400974) (lf 29153841) (lf 29153841))) (node (node (lf 49729) (lf 15415754145832) (lf 49729) (lf 49729)) (node (lf 17205419664554) (lf 7893279110618152) (lf 17205419664554) (lf 17205419664554)) (node (lf 25473561) (lf 5780013451320328) (lf 25473561) (lf 25473561)) (node (lf 13238136269230168) (lf 8386959298296868) (lf 13238136269230168) (lf 13238136269230168)))) (node (node (node (lf 5511685) (lf 203659) (lf 14317294483504) (lf 5511685)) (node (lf 6556273527833738) (lf 17488084270200) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5840189336935760900) (lf 12530331184174) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 19074653196) (lf 120515) (lf 120515))) (node (node (lf 10615537167) (lf 211273) (lf 8390123883911230) (lf 10615537167)) (node (lf 25682075279) (lf 7894513913724952) (lf 25682075279) (lf 25682075279)) (node (lf 10891856397) (lf 8951012525644864) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 16245742149644) (lf 29152811) (lf 29152811))) (node (node (lf 48049811) (lf 219517) (lf 48049811) (lf 48049811)) (node (lf 48064167) (lf 12528183700510) (lf 48064167) (lf 48064167)) (node (lf 28105611464) (lf 15972892200996) (lf 28105611464) (lf 28105611464)) (node (lf 33858097) (lf 8390117441460238) (lf 33858097) (lf 33858097))) (node (node (lf 45437605) (lf 14594747181102) (lf 45437605) (lf 45437605)) (node (lf 17062723131) (lf 13216720650280) (lf 17062723131) (lf 17062723131)) (node (lf 63051) (lf 6274106492733448) (lf 63051) (lf 63051)) (node (lf 66975467) (lf 11704606938150) (lf 66975467) (lf 66975467)))) (node (node (node (lf 10231303) (lf 218393) (lf 8388197859500080) (lf 10231303)) (node (lf 8200149541) (lf 6063277284020248) (lf 8200149541) (lf 8200149541)) (node (lf 60661447) (lf 7895891256059950) (lf 60661447) (lf 60661447)) (node (lf 26511909) (lf 15964957591564) (lf 26511909) (lf 26511909))) (node (node (lf 7693) (lf 214357) (lf 9023448223373416) (lf 7693)) (node (lf 8386960926002318) (lf 7895888303269912) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 15146256012484) (lf 8741144315871304) (lf 15146256012484) (lf 15146256012484)) (node (lf 32823853) (lf 8174063404992526) (lf 32823853) (lf 32823853))) (node (node (lf 79499) (lf 13426107645976) (lf 79499) (lf 79499)) (node (lf 50687657) (lf 7472852006637598) (lf 50687657) (lf 50687657)) (node (lf 32939281045) (lf 16246162642992) (lf 32939281045) (lf 32939281045)) (node (lf 16808995413) (lf 7329778860313636) (lf 16808995413) (lf 16808995413))) (node (node (lf 24607805063) (lf 14044994508858) (lf 24607805063) (lf 24607805063)) (node (lf 17062190623) (lf 17477328762920) (lf 17062190623) (lf 17062190623)) (node (lf 8811378329097370) (lf 8385306272746504) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012574028586078) (lf 17614499772454) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 9808654857) (lf 204071) (lf 8177091893829682) (lf 9808654857)) (node (lf 31721609898) (lf 7189452077160472) (lf 31721609898) (lf 31721609898)) (node (lf 31327621831) (lf 8738942876680246) (lf 31327621831) (lf 31327621831)) (node (lf 64869095) (lf 16240641856524) (lf 64869095) (lf 64869095))) (node (node (lf 41481) (lf 220075) (lf 41481) (lf 41481)) (node (lf 25950509737) (lf 7189178004557854) (lf 25950509737) (lf 25950509737)) (node (lf 32132931215) (lf 8953903038656608) (lf 32132931215) (lf 32132931215)) (node (lf 17074789935) (lf 6697144399978510) (lf 17074789935) (lf 17074789935))) (node (node (lf 25677346447) (lf 13216058474526) (lf 25677346447) (lf 25677346447)) (node (lf 95803) (lf 8952244912832542) (lf 95803) (lf 95803)) (node (lf 126675) (lf 16386429344872) (lf 126675) (lf 126675)) (node (lf 66974455) (lf 8174890991509540) (lf 66974455) (lf 66974455))) (node (node (lf 14103628297) (lf 17480559688768) (lf 14103628297) (lf 14103628297)) (node (lf 34275686063) (lf 12530062748716) (lf 34275686063) (lf 34275686063)) (node (lf 65119) (lf 9019312169836552) (lf 65119) (lf 65119)) (node (lf 131713) (lf 6908254392180778) (lf 131713) (lf 131713))))) (node (node (node (node (lf 75399) (lf 33866305) (lf 9020691122784298) (lf 75399)) (node (lf 87595) (lf 27700033614) (lf 87595) (lf 87595)) (node (lf 34544647857) (lf 8740315924047916) (lf 34544647857) (lf 34544647857)) (node (lf 58987) (lf 9021511193108488) (lf 58987) (lf 58987))) (node (node (lf 53288587) (lf 209815) (lf 16799258171452) (lf 53288587)) (node (lf 14914706983) (lf 12527378394136) (lf 14914706983) (lf 14914706983)) (node (lf 20748875) (lf 8952248670928954) (lf 20748875) (lf 20748875)) (node (lf 33481411241) (lf 31972685836) (lf 33481411241) (lf 33481411241))) (node (node (lf 76421) (lf 213369) (lf 76421) (lf 76421)) (node (lf 47008405) (lf 6767377853209630) (lf 47008405) (lf 47008405)) (node (lf 21273161) (lf 14523469160462) (lf 21273161) (lf 21273161)) (node (lf 33873489) (lf 7331837491841038) (lf 33873489) (lf 33873489))) (node (node (lf 26147) (lf 26216560680) (lf 26147) (lf 26147)) (node (lf 8740173357) (lf 6767928951204904) (lf 8740173357) (lf 8740173357)) (node (lf 59093717) (lf 9776435043336) (lf 59093717) (lf 59093717)) (node (lf 34559355625) (lf 8317827504185380) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 18098693) (lf 198925) (lf 16791205083184) (lf 18098693)) (node (lf 8245948290253962) (lf 6132958833949720) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28641168005) (lf 12805209093166) (lf 28641168005) (lf 28641168005)) (node (lf 100003) (lf 16236883745804) (lf 100003) (lf 100003))) (node (node (lf 27829018251) (lf 211277) (lf 8600956045414468) (lf 27829018251)) (node (lf 23533014671) (lf 7472851201331224) (lf 23533014671) (lf 23533014671)) (node (lf 5984022775292528652) (lf 8951424842508352) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62248651) (lf 17623358165004) (lf 62248651) (lf 62248651))) (node (node (lf 6414433838244998) (lf 213375) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50163351) (lf 7894102402167838) (lf 50163351) (lf 50163351)) (node (lf 43603) (lf 15349988228134) (lf 43603) (lf 43603)) (node (lf 12956659812966448) (lf 9023985899595790) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 8033879178167428) (lf 17480965225518) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 8740691487) (lf 7895065817026600) (lf 8740691487) (lf 8740691487)) (node (lf 113355) (lf 7329637663262728) (lf 113355) (lf 113355)) (node (lf 17488499299514) (lf 12116923801638) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 43848327) (lf 217375) (lf 9023165829271600) (lf 43848327)) (node (lf 14645748269) (lf 6766964731039768) (lf 14645748269) (lf 14645748269)) (node (lf 9816541705) (lf 15416549228590) (lf 9816541705) (lf 9816541705)) (node (lf 61196965) (lf 12116920650764) (lf 61196965) (lf 61196965))) (node (node (lf 12852745) (lf 214359) (lf 8601373730987116) (lf 12852745)) (node (lf 12869161) (lf 8741137873420312) (lf 12869161) (lf 12869161)) (node (lf 16247379040964) (lf 7895895282591820) (lf 16247379040964) (lf 16247379040964)) (node (lf 31871310509) (lf 11426507803662) (lf 31871310509) (lf 31871310509))) (node (node (lf 49102491) (lf 14594741413912) (lf 49102491) (lf 49102491)) (node (lf 65367721) (lf 7895339352758302) (lf 65367721) (lf 65367721)) (node (lf 8600133718083732) (lf 17622162800688) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 13097123365570644) (lf 6204153822991396) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 8104385361822854) (lf 17068651507770) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25954186911) (lf 7189592200469548) (lf 25954186911) (lf 25954186911)) (node (lf 32817757) (lf 11700580406280) (lf 32817757) (lf 32817757)) (node (lf 6885977045520137278) (lf 8317827772620838) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 27022135943) (lf 204075) (lf 14319173532732) (lf 27022135943)) (node (lf 6589011495) (lf 8737564460603416) (lf 6589011495) (lf 6589011495)) (node (lf 31327621829) (lf 7895342573983798) (lf 31327621829) (lf 31327621829)) (node (lf 62770855) (lf 12255702310924) (lf 62770855) (lf 62770855))) (node (node (lf 75283) (lf 209257) (lf 75283) (lf 75283)) (node (lf 25816292520) (lf 11566111019038) (lf 25816292520) (lf 25816292520)) (node (lf 7825252091006094) (lf 14523467587592) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288291535) (lf 8315625528123406) (lf 34288291535) (lf 34288291535))) (node (node (lf 15281266963598) (lf 14182426123294) (lf 15281266963598) (lf 15281266963598)) (node (lf 8202774059) (lf 6415398032922664) (lf 8202774059) (lf 8202774059)) (node (lf 114327) (lf 11288257239048) (lf 114327) (lf 114327)) (node (lf 64874167) (lf 8386134664569892) (lf 64874167) (lf 64874167))) (node (node (lf 23800925833) (lf 15420057501768) (lf 23800925833) (lf 23800925833)) (node (lf 34275683999) (lf 7894104281216044) (lf 34275683999) (lf 34275683999)) (node (lf 130783) (lf 14311925774344) (lf 130783) (lf 130783)) (node (lf 17347443265) (lf 8597104265027626) (lf 17347443265) (lf 17347443265)))))) (node (node (node (node (node (lf 9735) (lf 33881665) (lf 13491852310570) (lf 9735)) (node (lf 46486181) (lf 14595952257100) (lf 46486181) (lf 46486181)) (node (lf 8950050334530718) (lf 8738941534502956) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 34553049809) (lf 17610473240584) (lf 34553049809) (lf 34553049809))) (node (node (lf 13764332424324) (lf 199987) (lf 16244131530812) (lf 13764332424324)) (node (lf 14911036967) (lf 7259958260816920) (lf 14911036967) (lf 14911036967)) (node (lf 31329723081) (lf 8952248134058038) (lf 31329723081) (lf 31329723081)) (node (lf 27577929) (lf 15966568210444) (lf 27577929) (lf 27577929))) (node (node (lf 7400970914441363) (lf 211313) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10774259677545490) (lf 6767240414255134) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 10892384841) (lf 15352396292104) (lf 10892384841) (lf 10892384841)) (node (lf 16455422287022) (lf 14312731080718) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 25443865) (lf 26213939230) (lf 25443865) (lf 25443865)) (node (lf 25684698795) (lf 7470929203451944) (lf 25684698795) (lf 25684698795)) (node (lf 111193) (lf 13074970449928) (lf 111193) (lf 111193)) (node (lf 127609) (lf 15964957603876) (lf 127609) (lf 127609)))) (node (node (node (lf 99979) (lf 34560667872) (lf 9023165023965226) (lf 99979)) (node (lf 5372024291182003210) (lf 17483252431956) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 101059) (lf 8952246791880748) (lf 101059) (lf 101059)) (node (lf 117443) (lf 8601222870259720) (lf 117443) (lf 117443))) (node (node (lf 11803141) (lf 222127) (lf 8177093504442430) (lf 11803141)) (node (lf 23802500775) (lf 8738526533284888) (lf 23802500775) (lf 23802500775)) (node (lf 54367883) (lf 7473131447949376) (lf 54367883) (lf 54367883)) (node (lf 16042568028328) (lf 16243326221324) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14430743) (lf 199555) (lf 14430743) (lf 14430743)) (node (lf 64309909) (lf 11978427882526) (lf 64309909) (lf 64309909)) (node (lf 41545) (lf 14527764144142) (lf 41545) (lf 41545)) (node (lf 28627505) (lf 8388193296097294) (lf 28627505) (lf 28627505))) (node (node (lf 84517) (lf 15419380383788) (lf 84517) (lf 84517)) (node (lf 11126791401141292) (lf 7894103744345128) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 65389273) (lf 8313288260590600) (lf 65389273) (lf 65389273)) (node (lf 65393369) (lf 9023164218658852) (lf 65393369) (lf 65393369)))) (node (node (node (lf 43330181) (lf 206095) (lf 8386960908909616) (lf 43330181)) (node (lf 14642600491) (lf 7188490004479000) (lf 14642600491) (lf 14642600491)) (node (lf 8036632260609156) (lf 8738941802938414) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576901) (lf 19879962636) (lf 27576901) (lf 27576901))) (node (node (lf 11978432910470) (lf 213327) (lf 9023170124238928) (lf 11978432910470)) (node (lf 25681546895) (lf 7895338547451928) (lf 25681546895) (lf 25681546895)) (node (lf 31864494795) (lf 8953898743689280) (lf 31864494795) (lf 31864494795)) (node (lf 65918635) (lf 17624968783884) (lf 65918635) (lf 65918635))) (node (node (lf 40184457) (lf 33337176099) (lf 40184457) (lf 40184457)) (node (lf 33199842983) (lf 7190827272011806) (lf 33199842983) (lf 33199842983)) (node (lf 109141) (lf 28366108720) (lf 109141) (lf 109141)) (node (lf 64349875) (lf 17612083853332) (lf 64349875) (lf 64349875))) (node (node (lf 5299825683971458054) (lf 14182432414774) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196791) (lf 7895478133890088) (lf 17062196791) (lf 17062196791)) (node (lf 114331) (lf 5992768952880136) (lf 114331) (lf 114331)) (node (lf 16807942717) (lf 8175028698899494) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 43855495) (lf 202021) (lf 9023990462998576) (lf 43855495)) (node (lf 14645746189) (lf 11565305712664) (lf 14645746189) (lf 14645746189)) (node (lf 5912387943877872708) (lf 6768205708162102) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342693) (lf 12117457523724) (lf 64342693) (lf 64342693))) (node (node (lf 6665) (lf 215387) (lf 6665) (lf 6665)) (node (lf 25133) (lf 17475181279256) (lf 25133) (lf 25133)) (node (lf 6020121941324106766) (lf 17482160601164) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31871047852) (lf 11701385712654) (lf 31871047852) (lf 31871047852))) (node (node (lf 57750676) (lf 17480959458328) (lf 57750676) (lf 57750676)) (node (lf 86681) (lf 8739901728136222) (lf 86681) (lf 86681)) (node (lf 36375) (lf 34418262076) (lf 36375) (lf 36375)) (node (lf 64342741) (lf 8315216164049956) (lf 64342741) (lf 64342741))) (node (node (lf 5513169417) (lf 14182435036224) (lf 5513169417) (lf 5513169417)) (node (lf 25954180767) (lf 11980306930732) (lf 25954180767) (lf 25954180767)) (node (lf 59095757) (lf 12112897269768) (lf 59095757) (lf 59095757)) (node (lf 34291441343) (lf 9023164487094310) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 34323) (lf 17346916929) (lf 16378081343530) (lf 34323)) (node (lf 61166245) (lf 17069861826636) (lf 61166245) (lf 61166245)) (node (lf 8740698673) (lf 7895341231806508) (lf 8740698673) (lf 8740698673)) (node (lf 17622443342032) (lf 9020274242518024) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 13766483841668) (lf 213303) (lf 16383181627452) (lf 13766483841668)) (node (lf 8468059687) (lf 11977622576152) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663940) (lf 8950049647657018) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 27562537) (lf 17615841943564) (lf 27562537) (lf 27562537))) (node (node (lf 18977856170500) (lf 218023) (lf 18977856170500) (lf 18977856170500)) (node (lf 49112723) (lf 7470927861274654) (lf 49112723) (lf 49112723)) (node (lf 13040393801) (lf 29975139340) (lf 13040393801) (lf 13040393801)) (node (lf 29153897) (lf 16786641680398) (lf 29153897) (lf 29153897))) (node (node (lf 33305) (lf 13425306530856) (lf 33305) (lf 33305)) (node (lf 33738815147) (lf 8948672842192936) (lf 33738815147) (lf 33738815147)) (node (lf 23374361) (lf 16236078438408) (lf 23374361) (lf 23374361)) (node (lf 13238136269760616) (lf 7331428127767588) (lf 13238136269760616) (lf 13238136269760616)))) (node (node (node (lf 3412485) (lf 17695061950656) (lf 9019454977500208) (lf 3412485)) (node (lf 25144153739) (lf 30115952736) (lf 25144153739) (lf 25144153739)) (node (lf 11428729413) (lf 6767929756511278) (lf 11428729413) (lf 11428729413)) (node (lf 118467) (lf 11426502024204) (lf 118467) (lf 118467))) (node (node (lf 12336655) (lf 204101) (lf 8319480261300286) (lf 12336655)) (node (lf 25682075303) (lf 7190826466705432) (lf 25682075303) (lf 25682075303)) (node (lf 14649955909) (lf 8950875086690368) (lf 14649955909) (lf 14649955909)) (node (lf 120427) (lf 16244131530764) (lf 120427) (lf 120427))) (node (node (lf 40185479) (lf 213919) (lf 40185479) (lf 40185479)) (node (lf 10915272581735446) (lf 7471615056047134) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 30253883081) (lf 15348108648484) (lf 30253883081) (lf 30253883081)) (node (lf 33870417) (lf 8389842563551246) (lf 33870417) (lf 33870417))) (node (node (lf 5263725831013024772) (lf 13426113413166) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740697655) (lf 7472303592996904) (lf 8740697655) (lf 8740697655)) (node (lf 65385113) (lf 5851894024521736) (lf 65385113) (lf 65385113)) (node (lf 32831035) (lf 9023576535522340) (lf 32831035) (lf 32831035)))) (node (node (node (lf 69127) (lf 213273) (lf 9020691928090672) (lf 69127)) (node (lf 8199099917) (lf 8736602387921944) (lf 8199099917) (lf 8199099917)) (node (lf 54366919) (lf 8739903875619886) (lf 54366919) (lf 54366919)) (node (lf 28625445) (lf 13078728558604) (lf 28625445) (lf 28625445))) (node (node (lf 14179607584390) (lf 221519) (lf 9023994757965904) (lf 14179607584390)) (node (lf 6697148857535630) (lf 7895475986406424) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31867642573) (lf 8739769926326344) (lf 31867642573) (lf 31867642573)) (node (lf 28628557) (lf 6696319766251534) (lf 28628557) (lf 28628557))) (node (node (lf 15480339) (lf 13423691717656) (lf 15480339) (lf 15480339)) (node (lf 93865) (lf 8738939655454750) (lf 93865) (lf 93865)) (node (lf 6128138514200037396) (lf 15352406777904) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125557) (lf 6274247689784356) (lf 125557) (lf 125557))) (node (node (lf 24606232199) (lf 17480967322678) (lf 24606232199) (lf 24606232199)) (node (lf 8470158879) (lf 15415743922216) (lf 8470158879) (lf 8470158879)) (node (lf 128715) (lf 6696456399899656) (lf 128715) (lf 128715)) (node (lf 6849983639568037948) (lf 15965226039334) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 10760713) (lf 197927) (lf 8316592432643122) (lf 10760713)) (node (lf 31856089765) (lf 6556133374842904) (lf 31856089765) (lf 31856089765)) (node (lf 28104298181) (lf 7190830493237302) (lf 28104298181) (lf 28104298181)) (node (lf 27577895) (lf 13491852301324) (lf 27577895) (lf 27577895))) (node (node (lf 41485) (lf 215393) (lf 41485) (lf 41485)) (node (lf 23802501801) (lf 6555859302240286) (lf 23802501801) (lf 23802501801)) (node (lf 28105873039) (lf 8952252160589908) (lf 28105873039) (lf 28105873039)) (node (lf 33349199) (lf 8385581955961870) (lf 33349199) (lf 33349199))) (node (node (lf 81439) (lf 12528863702046) (lf 81439) (lf 81439)) (node (lf 65372825) (lf 8951420279105566) (lf 65372825) (lf 65372825)) (node (lf 126681) (lf 17620136928848) (lf 126681) (lf 126681)) (node (lf 31780407) (lf 12116655366180) (lf 31780407) (lf 31780407))) (node (node (lf 14103629321) (lf 17068653080640) (lf 14103629321) (lf 14103629321)) (node (lf 25684700831) (lf 7260510700989484) (lf 25684700831) (lf 25684700831)) (node (lf 113357) (lf 8174887233413128) (lf 113357) (lf 113357)) (node (lf 9024756338244798) (lf 6274935689863210) (lf 9024756338244798) (lf 9024756338244798))))) (node (node (node (node (lf 83589) (lf 33878625) (lf 8316591358901290) (lf 83589)) (node (lf 31319216777) (lf 15420854419534) (lf 31319216777) (lf 31319216777)) (node (lf 11267803901884464) (lf 8739903607184428) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 58981) (lf 8317823746088968) (lf 58981) (lf 58981))) (node (node (lf 11279883) (lf 203069) (lf 16798721298492) (lf 11279883)) (node (lf 14914706987) (lf 7471614250740760) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701663880) (lf 7895892866672698) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412265) (lf 27938289676) (lf 33481412265) (lf 33481412265))) (node (node (lf 40184453) (lf 205173) (lf 40184453) (lf 40184453)) (node (lf 91813) (lf 8948671500015646) (lf 91813) (lf 91813)) (node (lf 25469519) (lf 58488844) (lf 25469519) (lf 25469519)) (node (lf 33873513) (lf 8316587600804878) (lf 33873513) (lf 33873513))) (node (node (lf 18979) (lf 15419379335208) (lf 18979) (lf 18979)) (node (lf 17205419664538) (lf 8737704047041576) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765065) (lf 5850382196022280) (lf 31765065) (lf 31765065)) (node (lf 34559356649) (lf 9020278000614436) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 9705989) (lf 218023) (lf 15966568216624) (lf 9705989)) (node (lf 8245948290520738) (lf 34142485628) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28642218693) (lf 8949360842271790) (lf 28642218693) (lf 28642218693)) (node (lf 120483) (lf 13075775757324) (lf 120483) (lf 120483))) (node (node (lf 4866635143709463558) (lf 213321) (lf 8601230118017086) (lf 4866635143709463558)) (node (lf 32128197295) (lf 8738938850148376) (lf 32128197295) (lf 32128197295)) (node (lf 14651005453) (lf 7895893671979072) (lf 14651005453) (lf 14651005453)) (node (lf 28087851) (lf 16383181627404) (lf 28087851) (lf 28087851))) (node (node (lf 41758343) (lf 221565) (lf 41758343) (lf 41758343)) (node (lf 48064151) (lf 8949358694788126) (lf 48064151) (lf 48064151)) (node (lf 30119664844) (lf 17620549042212) (lf 30119664844) (lf 30119664844)) (node (lf 12956659814027344) (lf 8601223675566094) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 60117669) (lf 15419380908078) (lf 60117669) (lf 60117669)) (node (lf 8740695599) (lf 8950047231737896) (lf 8740695599) (lf 8740695599)) (node (lf 6237280849675981850) (lf 11288263542792) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975419) (lf 8174478943081510) (lf 66975419) (lf 66975419)))) (node (node (node (lf 10235399) (lf 210207) (lf 9021516561817648) (lf 10235399)) (node (lf 6588484109) (lf 6133646028722200) (lf 6588484109) (lf 6588484109)) (node (lf 54365831) (lf 8740316192483374) (lf 54365831) (lf 54365831)) (node (lf 62247653) (lf 16239836547084) (lf 62247653) (lf 62247653))) (node (node (lf 12852749) (lf 217429) (lf 8601373194116200) (lf 12852749)) (node (lf 8386960790473870) (lf 8740313239693336) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 16245767640260) (lf 15420038889544) (lf 16245767640260) (lf 16245767640260)) (node (lf 28613165) (lf 8314800894396430) (lf 28613165) (lf 28613165))) (node (node (lf 95899) (lf 13770107686936) (lf 95899) (lf 95899)) (node (lf 50687641) (lf 7895064474849310) (lf 50687641) (lf 50687641)) (node (lf 8600134121530564) (lf 16383601597488) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16807938645) (lf 8174203796737060) (lf 16807938645) (lf 16807938645))) (node (node (lf 31050256007) (lf 14182433463354) (lf 31050256007) (lf 31050256007)) (node (lf 5733016363415923758) (lf 6415536008748076) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 113245) (lf 8596412506852360) (lf 113245) (lf 113245)) (node (lf 6886012574028577854) (lf 8175853332626470) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 4758337233296296964) (lf 197931) (lf 9021516830253106) (lf 4758337233296296964)) (node (lf 31720821924) (lf 7259820821862424) (lf 31720821924) (lf 31720821924)) (node (lf 28104298121) (lf 13218599698486) (lf 28104298121) (lf 28104298121)) (node (lf 61198023) (lf 16378081334284) (lf 61198023) (lf 61198023))) (node (node (lf 21258761) (lf 197987) (lf 21258761) (lf 21258761)) (node (lf 13217941772456) (lf 7470652983365662) (lf 13217941772456) (lf 13217941772456)) (node (lf 32132404879) (lf 17484844955744) (lf 32132404879) (lf 32132404879)) (node (lf 6597710727469374510) (lf 6908250634084366) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 25677344399) (lf 13426109218846) (lf 25677344399) (lf 25677344399)) (node (lf 8471737907) (lf 17063669198878) (lf 8471737907) (lf 8471737907)) (node (lf 108183) (lf 16386966215788) (lf 108183) (lf 108183)) (node (lf 65400551) (lf 8315628480913444) (lf 65400551) (lf 65400551))) (node (node (lf 14105727497) (lf 17480969944128) (lf 14105727497) (lf 14105727497)) (node (lf 34275686047) (lf 8949360573836332) (lf 34275686047) (lf 34275686047)) (node (lf 48671) (lf 7330599735944200) (lf 48671) (lf 48671)) (node (lf 17347443321) (lf 7330466860392490) (lf 17347443321) (lf 17347443321))))) (node (node (node (node (lf 83591) (lf 34560930529) (lf 8177090820087850) (lf 83591)) (node (lf 5370334616419582986) (lf 17482447125582) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 67470001) (lf 14591647066156) (lf 67470001) (lf 67470001)) (node (lf 6381115388755739682) (lf 8319473013542920) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 44906123) (lf 211265) (lf 17623895038012) (lf 44906123)) (node (lf 14910508559) (lf 8949357889481752) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 17067427295290) (lf 54368971) (lf 54368971)) (node (lf 31332864681) (lf 32779565068) (lf 31332864681) (lf 31332864681))) (node (node (lf 55913093) (lf 214393) (lf 55913093) (lf 55913093)) (node (lf 64317093) (lf 7189590321421342) (lf 64317093) (lf 64317093)) (node (lf 25469517) (lf 15348102881294) (lf 25469517) (lf 25469517)) (node (lf 33873457) (lf 8387368662370318) (lf 33873457) (lf 33873457))) (node (node (lf 84643) (lf 13217267744812) (lf 84643) (lf 84643)) (node (lf 16794286651) (lf 7893828866436136) (lf 16794286651) (lf 16794286651)) (node (lf 56994505) (lf 6694807132445704) (lf 56994505) (lf 56994505)) (node (lf 67498741) (lf 8388196248887332) (lf 67498741) (lf 67498741)))) (node (node (node (lf 18106885) (lf 203021) (lf 17615841949744) (lf 18106885)) (node (lf 88621) (lf 6414433812757528) (lf 88621) (lf 88621)) (node (lf 30788651653) (lf 8949635720180782) (lf 30788651653) (lf 30788651653)) (node (lf 8530729332999330) (lf 16374323223564) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23529856647) (lf 212301) (lf 9023168513626180) (lf 23529856647)) (node (lf 32123999911) (lf 7895063669542936) (lf 32123999911) (lf 32123999911)) (node (lf 5984585725245949964) (lf 8741143242129472) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248619) (lf 16386939738124) (lf 62248619) (lf 62248619))) (node (node (lf 78361) (lf 215423) (lf 78361) (lf 78361)) (node (lf 64847543) (lf 8738527338591262) (lf 64847543) (lf 64847543)) (node (lf 109267) (lf 14527770435622) (lf 109267) (lf 109267)) (node (lf 12956659544530992) (lf 6204151675507732) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 7394316839) (lf 13425310200886) (lf 7394316839) (lf 7394316839)) (node (lf 17062723119) (lf 8739490753450024) (lf 17062723119) (lf 17062723119)) (node (lf 128733) (lf 8174062599686152) (lf 128733) (lf 128733)) (node (lf 17346914925) (lf 6697147621204006) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 52236935) (lf 218399) (lf 8390122004863024) (lf 52236935)) (node (lf 14642600461) (lf 7048439709847576) (lf 14642600461) (lf 14642600461)) (node (lf 14114132549) (lf 8952247060316206) (lf 14114132549) (lf 14114132549)) (node (lf 64346853) (lf 22295890956) (lf 64346853) (lf 64346853))) (node (node (lf 21241353) (lf 217431) (lf 9023586199198828) (lf 21241353)) (node (lf 12869161) (lf 15413596438552) (lf 12869161) (lf 12869161)) (node (lf 106063) (lf 8951426453121100) (lf 106063) (lf 106063)) (node (lf 31869737645) (lf 6696457205206030) (lf 31869737645) (lf 31869737645))) (node (node (lf 49100435) (lf 15419375140888) (lf 49100435) (lf 49100435)) (node (lf 65367705) (lf 8739764289181726) (lf 65367705) (lf 65367705)) (node (lf 45639) (lf 31193878588) (lf 45639) (lf 45639)) (node (lf 13097123769010260) (lf 11704338502692) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 8104935117636742) (lf 26221279290) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34276212411) (lf 7259960945171500) (lf 34276212411) (lf 34276212411)) (node (lf 24422989) (lf 6907837511914504) (lf 24422989) (lf 24422989)) (node (lf 34560931575) (lf 8388196517322790) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 27017941637) (lf 207147) (lf 16243326221372) (lf 27017941637)) (node (lf 6589011471) (lf 11840183621656) (lf 6589011471) (lf 6589011471)) (node (lf 28104297097) (lf 8950873744513078) (lf 28104297097) (lf 28104297097)) (node (lf 64868007) (lf 23638073356) (lf 64868007) (lf 64868007))) (node (node (lf 13380115) (lf 203117) (lf 13380115) (lf 13380115)) (node (lf 25816291496) (lf 8948396622106654) (lf 25816291496) (lf 25816291496)) (node (lf 8389164252632206) (lf 15348101308424) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288291503) (lf 8385994272825358) (lf 34288291503) (lf 34288291503))) (node (node (lf 15281266961550) (lf 14594742986782) (lf 15281266961550) (lf 15281266961550)) (node (lf 8202774043) (lf 6556135522326568) (lf 8202774043) (lf 8202774043)) (node (lf 126663) (lf 11425696716808) (lf 126663) (lf 126663)) (node (lf 66973415) (lf 9019453366887460) (lf 66973415) (lf 66973415))) (node (node (lf 31319216807) (lf 17069324955720) (lf 31319216807) (lf 31319216807)) (node (lf 34275679903) (lf 8738529217639468) (lf 34275679903) (lf 34275679903)) (node (lf 114335) (lf 15961199507464) (lf 114335) (lf 114335)) (node (lf 33881721) (lf 9019316733239338) (lf 33881721) (lf 33881721)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7049a0b35aa1c9680dc2a6f6a2e6141513719a86660d28036011812218a8c5a6fe83c21c090c649390ee35b911f6f0857a8934d6f0ce9b7a12a832e111a32635a86f28b09c31199c34a13d866600d80460f08c5a18a466713d834a19983c200e80c618a9b4631984fe8c8466713d8c5633e847a70c85026f045076f6834a6e8866613d850a88e850e1419b4670c9c1204d8d8a1c38479199dbda199924e4319bfa1c0c33a6de84aa1c0863670d4a930ce9b7a1ebc06e6c547030cb8ca60d646676e89bda180834a0ce9b7a0cb90de43b866618c86366d69bfa70d84aa1eb91366f0a33a1c186f21c09c1202b8f8270e8a9270c8ce235aa2fd2a4c8363f28806414859a3d29b4670a8cde42b40af0ce9b7a0cb80760d590d2481922e3299a0a680a2621118c3230e8d6e0e1838a3ac8eba02b8ede2a4865e2db911e49791c944de2ee0ce9b7a0cb9bda6fe84aa01d8356433923241f9b1606b9b4604d847611e84f21629c32338838a38d800a70a8cae8c747af0ce9b7a0cb9bda12a9b5a01d8356433923244b9ba21baa33a8cd9bc1199d13643b90de0d2833a6de832e195a31a19983823358c323389c1200280aa70c9b468d084466f08d8a162813611e86ea6fe881e1eb8fa638263430ce9b7a8cfc4ae6c5633b43b90de110843e30c800a0e263371ba870e704881e1d2474f1ba833a6de832e8a69bc21c39c126fe881e3e3874d8ccc33a6de847e12084766f0632f433a32b48c912e1d263270cb848210f632311e9bc18c7c33a6de807611d847e6c581562558dc18c6c33a6de832e195866a6e883ca0e163173d08d498c4c32e32483658c3c0d20ef630b024a2198c1c4460068c3d8c0cd7237142bf0b082be01562ff0cd90de43b838a002844536ddc2e3e38db58becc6637162f743d906a42b62f335a9c318bbcd7e8bb62e715fa2e58bbcd8a87362eb339a2b58b9ce3670c62e33318dc58b7d23244b62db0bb818d8b5c33213d83860e2865a02a9c121609b458b4cd8e2ea62cf2128ca22a588698b2c9a22648ba98b1cb9e26c62c31649c113d1ccf20ef8d4a03380d23d18f2e2c2433b6c5833a0769bd98afc0ca2c262bb21388918adcfca38262b33398d498abd20648b62ab03183b98a9c3b20ed80363158479489d22611162a349390dd8a7c38a02a9b4541ad06a439629b35984418a5cdc28a4cd7635e8ba98a3d0e249490f18a2c6fa6fe50670fc833e153a28a0de8c4231190658a2c02200983ba31584718a1c2ae1cb628389d907989fc84e0258cd2222627b2138096334888d89dd24e43b626f35f8dc518fcd7e372433b18f8339480d0e2494910d419c3ba26ec03611c49af26e8b7a26b4c9788482d518fe26e7088cd21379c2e6fe9b161349bc20dc8d6611f86426d690666fb863e70d8c9670d8f8e6d6806a04a8d6611f9a0689d8db60559202420d1d242062772138956222889289ccb3e425cbda2ad506701a884e04a83361be81fe11290ee419907a425815608689562a3889189bdb161349bc204a84de70b8d660cd9bfa11f8c9a25c807289b9bee1be844a489d22643b626f01c884a18e863e6d69c362a5815621aa25341f915b48c9159489d066894433b103833e8999c224898026016808e6d6862e1919bee70d9bfa0ce81fe3a18a960869096419910a18386ea1be86ee6f09c12154846989ac12a1298155489c40e8999c220cf837a190862e1918c463208cc66d69bee70d9bfa70b81fe2a5833a3a18f8e3ae9226419910a18386ea1be86ee6f09c12154846d899c33e0258cd20de626304a9b15897d232433625b32780760d96257364814211d625341e8155893db1606b9b45375cbca2ce8c15373cdce3118dd542bc33602a85220e2419f49d90ad066c19a00d819d665ca4e2918a3266561bb893a1ba8698e2286d624f86ea1ad892c0a63378389891d716347981586ee1ba3918e1e87161bb86e8e2e87062430d2a21201582060b26237351841632b84ed579c2aa491c1422ea517704d8d7e11e507348f9242451506f88d95e634696b12b3d246492906e41c917642a88d62b3828188fd21e45d623b6e89bda13e9bc188dcd1e34595f5356cd5a3108d5588ccbf229f8b3a2c25b7f0f683ca6df622f0a882f188ac57e888622724088e22c262233628e0d3dccf763dc8c7d887c2b60154933337838d249c9322b68925886c84e2aa8cca22462173f1905d322cc8a3c58d25361c4f6057a215360cd863608ba9885d47a0599491884c2a60aa8055883d1da882d25e46962070ad8145880d25e476497b24e897987fc94e28161fb2fe8b0a3ef8ba9466d07246661f72fd889e24f8a5627e61f32278bf229789f987bcf6e3f74e173628479384ce163158e111cac46a11c82ae3638d922ea47271ca8ba61c961eb09982b20c061e716583c1878c2ba0bd61df2cd8f21876ce32389a125875c3125b861d30a882f5873dc3270b8e2a6f661cb0cd852e1bc8441728c32e0d75b776dd806e0189b116dddca20179b75) (ReplayFast.packedGroup 6 0x1ba809e0ce9b7a0cb8dce11f84d66fe87326f09b1601b812a3558c8a1128d5e35a9c323679c2a22490ce48c912e1d48dc23108cbe3829c363f2866536dc5fa0274d9f32b8dc1355c33a6de806e027883243d9232433889270a842a17e856a06a9b45349e2a24314c8b0ce9b7a0cb84f615ba2f211049333528f4270d8ca60d948930cea3126de48670cb83651d3c36617bd0ce48c912e1d4429f0f49ba1082c4f61479ba20fd83b107ec3f60ef40af3378d25004c33a6de9bfa00480471309b15006c0aa0e4401302b833a6de832e18d9c3632986326d680760d990d64749162434920642690ce48c907e47f90c649390ee6fe834a6819a0e6c580120a79ba201183d270a85ee18a802a01481fa082821a2a38a96708801a32d888e889870733a8c7d006cc46006895622445ef0ce9b7a18d9c3632986326d680766819a0e1a9866e19c8d5a22da2261d3429f027834a19a862a00e83b2159855e1539c327049a0a6f040476c5801218c9b5a02b833a6de832e18d9c3632980760d990c649390de027834a683829e17b87063358cde3389c2a70c855a888847a253804604d89fa18a889e1a98d551c1c34a0ce9b7a0cb870611e804604d862a6d1865602a838d1c1c33a6de832e13d85568a745ef6c590ee4379bfa0ce9b7a0cb9bc204a85ee111a33a30c86f242b9c126d1861b20c856a17e45ef6f084f61479c1220c85f90a7db1600486326d69bfa02b833a6de832e18d9c3632980760d990d2481909a433923244b907e47f90c649390ee437809e357801a255829e1869bc211184f6149851e70c9c1235c883213b85ed186cd7e70b8f8e1d5881a17f845a17e429f31a8c460ce9b7a01d834a0cb800a005812a0869bc22a38a963629c2270c8892338802a0e3865618a401b357833a6de8ca6055812a6f08d7e36d401318c9b5a6fe80ae0ce9b7a0cb863670d8ca601d8366434920642690ce48c907e432925247d90c649391ee027834a0f1842a0fd869e70a9ba218a8cde00a805207e821a2a38a9670880123118d5e224888e25588b60558d260068ea230f40132a59c222a38cde0ce9b7a0cb8ca601d8366433923241f90ca49491f6431924e437861a055895622488863108cc222d9c2e3498c8a3e38ea20049c3902bc33a6de832e18d9c3632986326d680760d990ce48c907e6fe809e3128c5a3198e8242280ae0f1842a0fd9c2a6e88f1670e829e3d1461b0ce9b7a0cb8122002812a0e29bc213d84790a7c33a6de8ca63e39b16004c33a6de832e01d836643392323879c32337912e41f90c649391ee43787521d5829e004800a30f8d9e055429f337833a6de832e24c838a1d784f68ad9c1102bc09e18c9b5a6fe863670d908a0ce9b7a0cb8ca601d8366434920648b886670a8f1670e883e02b9c2e17f85fa13b855a3879c31085c8a601540af6c586326d6863670d833a6de832e32980760d990d2481922e3a0809e6fe909a3128c664228f0e18690ce48c886670a8f1670e883e1b9827e44d8eba2a59c222a38c72316912e41f90c649390ee43786020d2875208580160a781562558dca22485fa135802213d9bc20ef87061bc9ba20f480ad44dc33a6de80763aa821d422ce823198c4a0ce9b7a0cb8ca601d8366434920648b90ce48c907e3ac8f8e3d1dc2e3708dc625584d66c59bc235bc12a05548673a08c5a312833a6de8ca63528f0e3d28eb2199cf8270e409f0d2833a6de832e6819a0e6f6809e0f183ca0f99ba270a866a33c83be00d803a03480ce199862a18c86363128c663a49b5a70da3322c2807632983663d390d635491d222da226458874f70887032128a9621946676f6833a6de809e0f29ba20f1866a0d283e670a8cf20ef80c66d180420ed84f60cb86ea188863218d9b5a6fe9c3601d8ca619984aa6f0836611990c64338c7e493923232b90ee44b874e70b46670cb848204b843e43d850748c90ce0d9409f6f6850602786ea35b84f63d19bc21c0a1ca0ce9b7a33e8cf270c9c2a32486653d1dbda141809e35b866a0d29a06683857e70ca1ce38d8e3e70a9c3a32b84063d14d6f19a834a1c0a239199c33a6de832e120850235a866611047031ba833a6de80c66d19bfa1c090c6433924e48c90ee44b8d6e6f084fe04ba32535bc33a6de84aa8cd466743d92324338359027c50619a9bda0d2833a6de832e199913635b9a028cc847a6f0a2623168e823a383c20ed9c3602780c61018ca66d19c2a1b0812e0d69bfa431924e43b908a47ba32687986f270c9c122008e0e0b789be05b62630d2866a18a803a88ec3b20f0840633ea261680c34a3158c660f0803a18a4d6f6f6850619a86660d29a06683a2c288e803a03480ce031839618a9b463128e926fe8b0a1c090c649390ee35b9bc26808f4e35262c36f6850633e8cf2898dc3238d9c2935bc12e35b623b6f6850619a86660d283be1019a026f0a1cb8729bf9879cd6a336a305872c33a6de848219a834a1c090c649390ee35b812e6d1a1e61639c32)) (q (ReplayFast.packedGroup 6 0xd740773408cfe2c2401f3628e09006cf6e005cf023f6400f0d08d028c340070ce9b7a0069bda8cf801e0069bda13d80126fb833a6de832e0039ba20019c2a0f98892431924e43b910a01d860e005a32644740770069bda0ce9b7a0019c2a0f98892431924e43b800e6e8801e13d832e30e844244740070ce9b7a0cb83620018c8232d836601f9c21001c36200780766d6809e0049bee0ce9b7a0cb838618380060d98ca60e043870049bee3a183831929c35027c01a6f6809e7049bfa207801e8ca911101dc3620039ba21018cf20ce9b7a0cb807624c43630279c120069bda6fe881e007a32d0d4d24a47a90a9003c01a6f6833a6de83ca0049bee0279c12196801e13d832e22490c649390de4428382003860507eccae352401f0279c120049bee1c29bc2007857a006a24e6f6401f0279c120049bee1c29bc20069bda13d833a6de832e6e8865a0f2801e6d1858a70c8ce20e190de49390c66c5833a6de83ca12b8891007c01a6f6833a6de9ba20f280126fb809e704865a13d832e02a8382437924e431a342224401b0279c120049bee14180126fb801a70d8e860ce9b7a32984f60cb9a0668383626f083526e8834215985621eb9c326d1812e11390f648c90ce44491f2182860e1958006007836630f849a3358cda70b81fa70a8f4603480ce3cd8f4e2c243530d89bc20049bee0069c363a1833a6de809e70484f60cb865a182911648190ea43e83a66d1857270c8d6a33883510e9c12e02a83a611343630049bee0069c363a1833a6de809e70484f60cb8556153855a6d19ba270c865a02a8ce218292020e4401b0ce9b7a0d8801a3208c9e70b8a92135a26d2a4c362006809e70480126fb833a6de9bc21c28c266d185626e88c2e19690f648c8a9130bc09e70480126fb870a0ce9b7a0d884f60cb91321104a9330b832e2a44c270278c260ce9b7a0d8801a3249c2a3279c2e05685ae3d08f45309c3620068c260279c1213d80126fb833a6de832e156856615c9bc26e89b461c2865a02a812e0e4a28e11343630279c1213d80126fb833a6de832e3578c321eb9ba21968c3670c855a15c83626f09b4670b870a02a812e32f8392438925243c843e3a0c47e3714c370049bee0279c1214184f60ce9b7a0cb87ae6e88c320049bee0279c121968d6a6f085566d180aa0e490e2494910e30e86091ebc54e159a2f26f0401b0279c1213d80126fb833a6de832e0068c361969ba215385661589bc270c9b461c28cda04b9c2a1138f4243d8f4648c9c2e433849a1eb4c37335809e70484f60049bee0ce9b7a0cb8c3670c855a15985726f09ba26d1870a33780aa04b9c2a1138cb243d923243983820f1a31530dcc360279c1213d80126fb833a6de832e3389ba215385626f09b461c2812e11390f648c8a9344486090d8c09e70484f60049bee0ce9b7a0cb855a15985726f09ba26d1836219680aa43d906a0e445071bb9bf90d8c32e1c2849a8a640470cb8361006ca920ce9b7a6fe80460049bee0ce9b7a0279c121bb84f60cb8366431924e43790ee11085066f09ba2155865a0069b450d4c392002844d027c33a6de809e6f091320d4409f027833a6de855215d9bda0f29ba10d4c09e0ce9b7a0cb835248c90f647d9bda0f29ba2164858e3a047af0ce9b7a0cb92250d4c35243387ad489c64a8969b591ebc33a6de832e1eb435344480126fb833a6de832e30b83526d681fe8a2860d0d4c33a6de8ca670d8caa708809e0d48c2a13d832e024a21a2559b1604a9225027c33a6de832e0279ba21578576164858e6f69bc270c9b461208db643d92324338891027da0248b9bc20ce9b7a2248c8a4319b46493859a0279c31680d22e6f0833a44c9b7948bc0126fb833a6de85521619bda70c8ce28b590de49390c68cf889147fc13e2ea51f715ba2f20ce9b7a0cb84f615a844604b9b45141c4f615385066f051638b790cd44dcb562c249bb33e8d8a26e83c144cc4966c5508b2f789a93d1ccae33c83fe35247af1eb8365027cd6a0274ebb35c84ed3a8d0161d54e8370c9b4636dcd6a14c812e1114d571588cf20ffa2a9224c33a6de832e2244c8b02a85220cb8c8a0e28c2630c835a0828715322c32e43790e2493925243190f20d68c2a1c548932a483551d3c0c22c2472348191311c5c12e1488445027c526338a2fd004c012184809d199c13622445070ce9b7a124832e682843e70c812e15c9b450e9cc320e4409f0ce9b7a0279c2e0e984c66fe43a76fe833a6de9b1601b809e70b863670d8ca600486ea0cb8f8e1d3420b89d90c5027c01202782ae141409f00486ea027834a0ce9b7a0cb8d763db87221c59bfa6f09c1218c86361249b5a70d8076329836643190ce493923243b912e6829c326c58c8a10f874a13d851e082881a36d8e0a0e99ba1141c09e0d2833a6de9a066838666255a2ca7089b1632a807e32285060ce9b7a1309bf9141c33a6de832e055850641f4c8b048812a0499bc26d184d635f88931558471199c012) (ReplayFast.packedGroup 6 0x2234e9b2a18e99083ca8a083437b0cf83790efc3420ef43c30d083c111ac34611a4c1f2fc8c1d305cbf23054c132fc8c110eec3420ee43b70d083b50ecc3420ec4abb29f8ab92acca7e2ac49532158951221c84e221488b213888927ecbf627e4c232fc8c2122cc85222c447b0d1847911bc34611b44770d1847511cc34611c49ff2fd89fd27dcbf627d4a032fd8a01281cbf62814fe72fe8fe53f5cbfa3f54fdf2fe8fdd6dec33a6de522f0049bed18ac34a18a42ff2ff82fd0bccbfe0bc42f72ff82f53f6cbfa3f64fe32fe8fe1485cb4a4854ef73bd922d355c34235562570d1a255419c4d241961eb2ffa1e9538d4e28cb635f2f48c1b2fc8b4a306560f2fc8b4e30654e32f494e20c190ee583635b00981918d5c2a28d4c2721fc83032ff83018d3c75a874cbfe8744ab72d08bda29f82422ad634b2df82cd234c85e23463472f782c98d0ca3e369a1952adceca2ad633f0a882c98cec2ba1f982fb2ff82f98cde2d63c863332fea331442c7fa4424cb332c8ed23168d498ccc2721fea1d1198c24e198444f3bf844d8cbd80a0c894e18c8cbf62278b09485cbf28c8517348591718cad26a461d1ea46151b346c9269207c81e45f632732e8d4d8c8cbce2988c158c7cede3c8631b2f3a31729689a541cd07220b630f49091718c1cf2648d927349d8bea49c8fad8bfcf622fa878e3b88fad8bcca8a2c262ef3b78f25005cbfe1fe80158b9c93e26c4a9f29e8a9d8b7cbf230662b7217a17d89cc89a235626f39f923e485d24248561e332b8c7d006cbfa00657db3b58ede2c282625f650a788f90a546cd1ea46c5bab03281956e1dc426e183d26ea518b49d918970ccce63815c2f03780e653950cf0d190cd5c0c7a25c05ba342a920d486d21e48643671fb8bfa0d95b5b6f49f7e0f39ee1683cbfe878514f3778e79441d14e44157030df8661496d702496514330b91415c7d2323c842470919ba15c6c93e2ea57172e889b55c4ca7e2f6824289b570f2f091a55c0d25e48e51a73d68eda29e8b1a3aa91a55bedc2e3c655d32df8b821cb54ab29e8eaa2a8465b2ff8659006c7e2006511f27a8199442cb822dc9109183d11e57494aa18396fa1ab9701469caa246991b249791ea48e927a49a8f1a3ea8e1e3e456fb4479b5948ce20a48e511f183910e5c0923244797122f4a2dd447c60e443911d0e0ceda0e050df29fa271183c60e57490de52ac30652a51a32f482d1446cf5a33550df43797122f4a2e543cd27644650df18395d20c394aa08c82da18395d20c394aa2e090dd183c60e2ff90f25c7970a2b891a25c48bd24118c19468c60e43c971e5c2825a70c50f343ca29e5c450f370c971a2ee9a0e5c58b263d68bea2ffa2b65be8ede096a1d21d68fae49c927646891d630182a243c970e336cbda33650f35c68bba68397163aa90f137dcdf68b062e708c82d98b7c2a23d162d742a923546dd27646d8ad18b0cef63bf8c7d8adda0e5c590165c6629f2f490ed8a2cbfa5c287d62c18fd9425ca7e425626f2d18ab5872ce363c9514b45391495bfc2120b3460f5c09b5a89b96fa68397165c08ede2ff911e5c48bd28a2831e52a8b52096a1d2305875a5c69052176a24e5bf873e20b9142451925e490925a48fa1ca4458f222f18b2e18361cb68397163a78eaa872629b4a0919748791958a2d11e5c48bd22ff97023068b5248c626f683971640c9701898cd16369a125893cbfe1fba1e188ecb2e886cd163c951132fa87aa444510f0a8910d880cb222928c05879ca862ea61cf33c8d4d872d70e047ca7e0475c3788482d170cc32252a4c3b2fc8b4e30e5c2f2b288d5708cbfe7084af72bd8b06708c7ba87850c345390c1683c6ca68351234909121428d2424284eef369a1c13b9ceee3b98c7d6e8c22a0155b5b0c495d1683d7021b592330c794a948ad272176927644f882d3acceb244b923248a5a032fe87d63f68ba60bd570b2fe87d687457073da8f6631f522f2a18f663a6522714ca075480cbfa3db87ee3f951f729f8bd62ad51f329f8ab5479ccae3714aaf29f8aad46ad1ea479411f08d8ab5046c11a008811d44ccce632b8d4d3b1cdf637f8c7d3b0cec23b18c7d44ac6121c9511f0ca9701445cf5e1cf8f99444cde23ec50f32c48a7a2a8821243c510f2ff87c6442c2720bd50f30a882ce2f78a425c250ef0a882d143acbd20b350e74539129437c2320b1460b18291a52a4cbf22d38a91433cd7e11c50bf47590ab49d9271427cbea3b887763eb4f4708c82cd375c2120b14cdb08d82cd335cbea3b887a63eb422308b82220154c3b2f48c1930dc89e24b4c2f4979259309d1aa3e692424984a932f4904a30649332368893469881f497916d1ebd24246a465b1f78272878460f5c18a625c243832fa8f5a3fe83823eb925a182d25e49e4607469925e42745073db8eea2fe90421ef8fd9113cce63f5440788092590e9d1ea42f438747991ea49243833fe8f5a3e64367096a1e10d8cbf2375435f0ad82f5027c07e))) (q (q (ReplayFast.packedGroup 6 0x2b78ae268051c34708f258eecb822df87d68eea5331f58fd994bc7ce0bf4ad32f9889a2b4652b3d78da63e7652706282f98e9e3a60b965230ab82cd8dfcbbe217a37d947c322528651b3b7a4a1945e25e41f651336c8f9d942e50a945a5127f884c2733651712084ae12a9cd5944c4921259cfd942e50a7b79c961279eb9942e50a72484b67af650f124849a81c650b1228486726427b08082797fee07a746849e7fe65073ff8de285d650357083065ba64f72c9a4f593fc0928ae64fb3b89535924cffe92450bf3ed90be2f864f72c68b3656a48eb24388ea2c264f333b8cea2c264ef56b8b2a67664eb93496dd939d6660c19535458ca5626a47570d691621d564e32eca4df294927349c8be1936d5320c19661935d67a0c195492a7c85e2a764d30c195b5933c5e611c63373d6a3363eb64cb46a8be1931cf220e1c3862f864c33b68ede54f64bf3b68ede64364bb92e949e0c595b992ec32292dc3065b864b362d87a264164af57183065bb64ab1148731929cbde0b450e74399289928cb1a927ceaa2f0a3d18d2cba68d2649b877a4978b5a2fd924e3368bf648f0aba44d91de476247527349c91d5922ceaa3c863832c5a381258c96247164873788fb5920c5c63788e7991fc136015515330f915191ecd7e8b863a78e989d591dc08a8ae64732158ba991bc7d23808fe191acce65c164672c18301918c7968e8643740ba435917ceda3c8645b35c8c7d915c7d23f664530aba451325c0263256453184a44f3db872d912c56638364473468f29910c4661cc643f2f78ba990ed0166126437408985190cc86690bd166436642b8278a967a264273faa3dd908cb528f7641f37e8df231f641b0ad81760bc63df2f4a2dd03fe3de03f57db3d697da905d2563e4637f2a6a37e261497b2ef897a8df8a99904cf5e47140ff03f8bd20b6524b4738f25470d1c2492640f0a582cd538c94626d40ff03f94e208d8bda0b6640b3db8fe5901c89e27d64032da89818ffc58a88863fb24e91c58f8cba226c58132269275603c88e33089b1602c302601c17205f8055325cbde32558033ba8fd503fd80a03f98026018bb22c49812408a20247791ce8f8980e3458eaa3ca63f72f7a33d8fcc9d606e8e798fbcee28db63eb34e8c7d4d0c93e281533f334a2b9375c25a88a4afb46591e103fd80a6018b122948bb28f8980e40b8be247694e22d6933e4d098123aa8afa03f80f68848dd58f9c89e29b63e31b594e15f6d0aa4628f5a3778faa2b289d52beceaa2ec8b125388be288391de08491ce0a48aee2be8b025f68f218f7c23253863db2168e9e2ab63d72bf8a058ecc7fa0bd4897225a3b124cc85e2ef89322a763d35c78aa18f3c2420b263cb0908ab18f1c24289251b346c8f918f0cbea0938ee247092863ea4dd78828dd5236c8da4a063bf060a2298eecb060bd4dd72f08dd62a863b719282cd3c1cb9e26d43a30e88f0634163b303689298e6d0163d68eda8e663af1fba3ab3db8fd98e9d19642e63a33788fb18e7cf5a3ea639b3778fa98e5c08a26b523f2da8fa92b4cad288f88d5360cb3a48f48db46589d1224c2ba0c0426b23688922a6420f09a820d27bcd8227b89518e4cde60599e4d5becd165be638f32f8dc58e2c9422ea521f09d921d8e1cf5a3e463832178a9e25da37f46091ad466d19a488637b0908ed1207c8ce20789758ddc26601563733b6a36f3d68fad8dacda639d46172b8a229083c616083636724f89f58a9cbd2305625b090a259883cbb24068eaa2f8a20e2a8625b0a8a24b2f682c988dc266083621b40ba2196dfcf023f6570f6df8f195c0d1ce5c0970e2168e9e2ae5b7f2b288cd5c3cd1640b8f295c0e30e4738d1640b88ce2b28f2549dc93a272525f37887a23ed52532638ba9493c0be2c2524332f8cc23d48afe247523f2f28c11487c26a015520b88d8d59372cd7237251a73ff91a52b3cb322b3472b0d18729481cee25c051fb3ff970d027ccaa02751ef0d1a2a51c5c3321c549bb0d189b947ac3d66df51d30f7a249301c32e896438b0cc83890e4c3320e444470cd844510fc33610f444b0cd8449110c3361104863212886121ac84a21a435b0cb8359273cbe62734aa329e8aa12a6ca7a2a64be32f88c053ebcbea3eb42e72fb82e53eccbea3ec4fab2fa8fa93eecbea3ee49d72f989d5272cbe627249d32f989d10d5c32e0d551c347a91c1455d25245550cb49490c9460d21e46051bb49091b9473d24248f51bf49791bd45fd25e45f51c749d91c544ed13a48251cb44e91f9459d13a459508f474908d41dd1d241d509b481909930fd24e47b8c3d2dbd1ce2db51c74718b6d46fd1ca2db4ad346f8ad146ed1ba2b451c34708ad18d8ccde0e3c3320e362032f8a2018cbc2a28b3c25a0bd4fb72fa8fb5877cede877444f2fe844d0d7cbfe0d762ab01ea2cd36dc33636d46670d1866588bc3428aa622b2ffa22d45dc34645d61ff33ea22987bcbfa87b5bef2fda1fd385c34638548832138881223c84e) (ReplayFast.packedGroup 6 0x6e183de0fa9eb19cdcbce8b767332138ab17bacc5e31a8e0601382de01081923138d467ba672f3de8ba97d2cc4e31a8dc27abc84e2158c5e2f782c60b489aa2e9a72e2a492162969f4a411a2de2b79ead7d2c30608c9f497bad46651b943a5008d167ba51b33aa91b19cbc2c608c9fc99cac47a1386727213885626d6723041a6019c7e1868288e2a86265eb3828a05915c4120de5fcb0c583064af5f4b3178c6a381804e0b780420648c4e35192ce71092b67bacdde0589e5d7abe4563f55c434b18d164ab537b3798dde4de5ba77109fca0f39f496d7cbb697a51eb6d79eea47a9eae0f89ba5980c84e2148b5a24a65ff980a5fd9c6e59260067130d3a5c2131a5f51c6c71a2ea67073c0a7052accb462ac5f877e1903640494697e1d3de40093ed7badb5e6f79eea0f39f859c0cc7e9bea702408903a9c467172e982d19c4d4661b293e59c3c30e4b2670b2d78a822148ef29c1c2622c2670331fa7024f69026517670331fa6fa1b294559bfc7b621066fb40b901651754075099406217944d45cca2289c917239f66f79818dc235d8fd59bccb122f851b32f091b22a8636b291a3692aacaaa223509f3fe909d9bbc7ea8ea63eb34ba3e93e8c5ce9bb4f973e58b663e866ef36a8e75883cb26883664304d8d8a99064972cda4968bb66eb5d9975e3aa97699b9c74293566a39a8900a3ff98b59b8c63a1cb56d305996d19b7c34a0d187359b6ce9a31f51d30cc91d19b5cd2601159ff02e810967dd9f667f66d30d1847631a8055615d84a40498559b3ccba108a6cb02183799aec40a9ae507741d90d59b1c42e17f5a6b2fe8bf24165a132e38b8a92a59f767d9a120f89a6967dc3e667d5aa733e83bd697cc5e0eb805567fda5e67f83ea6a945a702e80b216966c35a5885e5a2454315096a59afc79a633420b08288659aeccf29adc0ba0ef66b3359844567dc3ee67d66af66083165a866ab37798a19a9ccfa0ed66a3631902e62f669f03183b1647c7aa647669b1e087a66175ad340a8ffa62f5ab36228ff66255a9b02e83b9692c0ba0ec55ff33c83b9145c51657f879e5d145171ea87a25764513349a681068c51269285160685a4b6929a99144da526b485126ac66971e087761da96559a4c79a5db66771da95fd69ec7a61e3967169dc0a699d45431e2991d068c4f6150853a68f81a269d5a4b13d851a1439a4a0689a799a3ccfa0ee668b40e900e40999ed0e3c0a60e3668735a84459a0c0aa14fa6755d5c7825d5667f3398bf62fea67b35c8e0599dcce20e2667336e8c7d99bccde0e2666b04d8e1557ce66657c832251c66670c58306531666308c82c5997ccfa88b665b01b8355082c20a11166572e38b720b441a32fd8bfe04d80c606866532d58b5e045664f0189ca1992cd7e1358665991c06e7286643162847198fc89a28789cd98ec30e0c69565503d412503805598dceda3ff8fa9915cc6a964a456381660735c8dc18d0d0228d0428702d8286981663305da2058dccfee8dc662f2428cb6022888d8dfcb168df662b32b8cbe3d466272c88a1e2f866232c88bba2f864633d8a461987ca2a3778abe3ea8ac22b28be22be89c92afd2824a1919646a89ca2af8be1986dcfe7b784ca81c66170228cb624288890b6ceda0b6661315684712acc2362ac660f4cba60b0c892997a6d21a4785b9322d8d456d9c4e21835b5f6d983e60f683ee6d75b676d983ea0f49b916d9de9a6d962477bc84c27475f8f1838d1a8915b977e383ea0f49b957e3df8e0f39bf1981c08204566039809f0a1259d2d980c49e1249ca597fe01273884c27b165fb0818629970e5fa9709cd61269c99970c4a697065fb74d9f12125a01997de5f612784c27b365f773a849272b65f3129a11997bc5e20ed65eb2c98a3e97465e70f483da7b753fb5158d164fe65e3342804200c884e4cc810a24a8d164c965df00f80428b065db802849674965d74c1a5d340ba4c5973c57e0ed65cb2968c11954dd42125a025935e4d60c8a551971df0a74b84ae81a65c31329ebd96fc33e0d19ed596ec55a96c65b70e18f2596ccd8a11b5e9b0f79e9996bcbca2cea2dd96accea3c264fb3e9a4c293e65a73f78fe23bf9705965cb02099826e96589f9968cbb62f8659f2ed8a3e2f8659b060a59705d8055964cc5e31a8e0d963cc46383658b2f68aad961c2ae0b4657b2f1a579960cb6a272657f0bf8ba22c08a0595ecf5a3698b3a2f2a2de3fa8362282893a8e6927a45f8c2e25da3da3e465772df8b821cc42db3c8a2d63ea423f2f6823e0b6621f95382fe0be826e88765738b08fe10b1c2c62e082d995bd70637dcfda37d8fdd900cf92054a40195ae0ae0749d71959d1ca43665631ee8841957c2ba0be655b2b88b0224a65573249ca23498389954c316520654f0ac82660bd642f90b886188dc2b288d654b1ee82f9951cf224968fa12bdcf6e2bd8fd9950c9ea29b653f24e89d194ec4521c965372e78fdd8ddc26e8dd5a034119a01924cede9245a038eea2de)) (q (ReplayFast.packedGroup 6 0x1758d1a4469ba239f571f5c79265999d1fa3aaa84a934c30656a64bfa118cc22ea8f7637052330ea869547ec2c6a1292325d391f9555c6321cd51fb19286c22f48f0e47e90463068d5a86d83069d551fb2f1821236995562fb8eda3d691fa503879a3c88b365515557369821255554ab2c694a95d3cbd296155575558f5e46ca4d148ce84a0b18da60848bc63c386c2a13a6663d7923292fa1c241388365d364bf2f182c6084a84a1b08da69998f5e48c895692f992f1ef974f18ca48d48ce4f664b954a5d394aa48ca219999d1b23e495aa5e49262473a21992fcf0e413a666a17875a1ec940e92fa4a2677685f0ab8dce21082d2135a575a16cf5e46c685732ba83a07e68530ab8f6e1cc684f19282c5a12c2420b168473308d7a370684335f8dc1a0fccae351a83b3158dc1a0dc162273683302c8109503cf5a50357473b78eda5d1682f1378dcda0acd1a86a55570c19555a09c5c654568233c08fe1905cf5e4b8a415503d40e8dc66670b7a4d69998f5e346a7b23e4681f3128c66370681b1d095494b8cbee4b84fb72c68b2e6694abf24e8a1237a8abe3ed6817229892da04cd7e11b680f284a5a1a02e4f652a95a93c8e79e3c86807a01879a1ea9875a01d93a1e498bda00c8ae28167ff2f68ba99fec45216867f704d85a99fcc18601567ef1efa1ed9facba20b367e72b189cd9f8c79649c67db3d7a7d9083c2a608367df0c894959f6c74294467d73aaa4018e1ceaa36ca38551fc3160c8947d9f4c7be8ea67cf36c815226063e724aa3e624967cb3d692719f1cade8ea67c3330a4fd257cc2e8828bc62c68eaa2a6895e9e067bf27f8a062278a759eecbfa3db92461cc4f9736c8f95257c95e3e4640330b917e2f18db290067b73a797119ecd25a3c7674b9e58885636c7721d998d99a5e6969d296859ebc82e4508f959eacde69e8919b4668e759e9ca46379a7a2466a3699e8cde694f626f00880260634c372d28a5e30d4f2789b8f25461d186488679f4968f91943deee9439ff56bbc7ea3dba7996b9daaa6b98e366bb679b0aba4a99e5c23a0b160d30aa82d180bc3064bb6003800a02e83786fa83f6003834a01a1bba001834c70a1bca0d19e4c8522a08b09746cdae39d5c8b7468a96722678f09780d581ec2aa25381457a1e06681e8a967a1674b1d9a7499e2c92e2488cb68ae6787812a0ee1bea1219e0ca7a2ef91bd3c7cf1e2b08f299dfceda904cdde3eda29a94f52e30a6a41146ccb1a46c52df4b792e2015530b4c2930e0154f470ab8f459dec7e668367773aa8b1a3b687828cd6773883a76f08482c58f3cbda0aba3cd9dacb4a2978c159d9ce9e47ccbd247c67630c494a147ccb3a09091f19d7c2721fca1d19d6c31251d4a9f2ef8a9d080c26e08080559d5cd1a34594bd9d2c75e1da966d9d0c3120ca9499987c85a2f2652b402a61d911cbc694a621b2cda4452c8cb22886413b2de813924ccb1624c524332b9241697c3426975a7b1dd9a799a6c7aa9a6525f3b8925d099c2660bc4af71fb8af5943c48294364ef93da4ed401d0069d063172fea3159bccbb29bc4aab3328aa9427cf5a427663333981f9973ccfa97365cb2f3a5c9984cd8a9846453253a6318ecc7e2914432f09ca3b1027c32e02749bb15f89b92facbea47e67470969c219d0cf621da8fad188c6223bd64cb377a5823ec4faf3b68fad880e20229291e25c7d21a39f49ef3aa971e2a649cb287889a272413b04e89ed22cc0be23988b1913c2ba0bc63cb2138bda8f2631b8c6902a40693dd8c6d3e640d94658c5ca822148b5e3ba8b09869c73e94a53574d1935636b942185ecc5e3138d4985bcc6a3138dc679d5f4b93292697bacb4296253473698daa4d15e772f7a72579bc2ae1efa44d794cd464fea1a5764cbde26d540f49e91a730b8f912accbda2ac42e32138c723138a929d091a62a49f4a31a8c5e2f4940e764a7463698c1a4118e06411804e0b7804206482e29d2943651a816279442e379b82e2070a16e20ea0c1764c04e0b7804246981922138bca31a8c5e512943a0c181624b2a422411946e3818dde79d9e3e2a58232764540f4698a9250394220c192164b29eea411a421503cbd201382de01091a60648c6a317a17a9d2940e4858c1a502904605894263818dde79d617b2f48a927d2884e21589b65075e533779e69503cbd24699f4a21388569d289b601382de010819229a9996502816279451a72a49f4a3178c4e9d38d46501940e508a7569d291a5503e74e9d183061b192c9501c84e215a319469d0162138bca00c805201380422fb8bd28c5940e4fc8bc22c68d1686da17a41194063b691a63c6821248da52242a93aa1e6a3718c5c84e215a3159d5c84e215a31a50767472a4a7460c1a75399892c59d1e74a9d1674f2d28a5e8a9674b2138bca3aa83061b192b99d1ca923138c5e3518da67d2a1a63458d1a1b093252f2cb3a2f28aad9d0e73a3b4673f213a73b2ce8bca8f25eb33aaa1b56e9c85e36c9d5d6e1dba6) (ReplayFast.packedGroup 6 0xaccb162a742670ac82659f5cd92a18524b2cb92498fcca328fc57032cb9701978c85297865d32c9a5d1869cbc686963d79f589a9855e3d63f84fbb2b28fb9627c162057989d854e1568548e1e853692f33e801da4ac2ae8d169271dc877a61b692340e9975902c7ea902691f347a201a46c4be72669170398d1e71257770389775a44cf5a3e7690f71c81d277c690b2fe8f6e91c89b226a8cc287969073d68fb1a40d02266268ff402902266468fb6638ff666268f7402902257368f340295c9a3bd02240299f1a3ac93ea0068e72ee8bb267851f72d091f5a38c042013885206389f99eaca129ea42d708e82d5a37c1a670758cf1e498cda36ceaa3e468d79e680fda34c94605164732a0a471a33c49e7ff49ff24f89fd3c8cf5e36a8f215c6cbf65c667f305ea7f1746c5ce746420f089820d5bec0e25be68cb0388005a31ceaa3c668c324f8a5690161e731f8f7287968bf3c087ca3f868bb9fa89a970adc2a7cd83ce7ed68b7345a2012afcbb62af68b3330a2b99b7c2ae9b768af1ca813e11c68ab32783592aac0922aa439f0e780d58dfc7728df57571d997558c1ceda8c158db1e098d9604c61260468a70f59a7543ac27643a50df09190dda28c34a0d18725a21cb7e3f667e71faa1ed2abccc232f8aad429c282429a2719f5ccc237167bb1e498959d9cc56371674f2c0a789182e37218294a99afcba20b44f231d08f9d1d3c0ca1d349673b68f5a25949ef28fa771259c9ee45089663c8661f8f8a4a5944ca3e9bc648b2c6a489233ceaa23364c72c6a4173aaa31d603d80e26a640305898a18f6ceaa445637f1de98593d1cbd23d162ef32a886589fcbd294858131f6a5395f6c0c60634a9b2178a9a5dcca0e60454ab2f094a9470cb2e345889a29e91c15c3d0723c7550f2f0911548ccd1a345977147ecb5230551830aba4a5450cb2693150eb3c092313cacd162cb91ce3ca8aca88e48cf28d88cd424c45295d4db31e9a6bd2a6e8862a648cf2ef885e2334a9b2c68bbe2a6485b2168ba9309dd1e6fa81a678041f799881f5233cd1623347e33c087e290249cf3308881233cb2e233497f346a2ed25ed14220b495f3b7a545254cbc61d1a51124dc15e058950d07dd1fa07d8c25236cb4a2978c11233ca9a46ba20a88f923a5c341f70c481f5225cd1a3c7485b3dba7ba1cc8d92254426b8c388cd07dc3062f495722f18a46369826a236956629e8eaa07d80fe36c956224e8162905a3da550950a6bb97da55d41f73aa8b1a2d28a4605485ce25fa27e46390924848d0a3e88dda24da76a558816225e89ce07d885a22548db09a830655c8da62918bc625780fe36c956224e81628f6950a43a95426bb95768e68dde23650eb9d99256462a7e64b84db39d38269257ca462f1830625f92123e88dda24da77646092669f6a8a124dc93624e9562297a40509ac30655c8da62918bc65568b2e345895e559885e3aa826a073a37d257c30636c830655c955a345a27e03f8da62918bc60a6a7664959266067921a39b8e7e37685b2171895e542957643a952a094878a07082e543ae80a2e990e989fcda629185ce25f921239f4db355082ae43a497f45f815236ca4029f5897e3a7a61e559495f2f18306255879a8dc927a30b895e559a7669ce8d9689f84f1a28e3ce55067673d7a7663e4466f19b8b099eacaca49d64772d2889e2978921085c8520854f971d18f958f6ca46171a7a943ac24243a4c37297889e2d2a47630d4f2b473a30e3caa3da233680b3c087f63f96777291815236b89818eccf023f55247414a5ad1cad2461ca4c270c195be0c191fa309a3ce56a956a9dd82c657082128eca51a54c4c270c195be0c1954a47e956a2f1873e3d782c6084824256aa80a3aa8c25a27c93a9e067db2f1a7d9a26c7821dc990da25e5160d545d317085d25ca4ecf0908ece42568934188fe1a23ce16a18a88b0aa8ba9a21d19646b683b310a839a20cc5e31c8f0a9e4672f31c8c6a215a72da1fcc4e3178d45253c856253822197acc5e2148c6a215a5e9a1dc0e628e8d2224c677f3148c6235263d32c6a3d147ee66247e495f2fb829a3d7895d8adc4d63735c2703994c147ed1faa12a8760c18bd22558f0e56c9c264118c1a561a74a1b08d5a8ad5c2747ea8760c18bd25739c269da95a629181629df879a9619551709d1faa12830656c89563c39586345885e9d286c25338d5a04680e6709533f025933d8adcd168ad687b35f84792dbd1ba2db687747ea5eda1cc5c662f686f2458d59a1ac58245d68670ec83b60338075a18c14211e685f35f8475261c33e0d184e11eac7aa1e9986125fc97e2d88985a0ac36a1386667345a18d97bc30656f51fb0b191faa12a5ee99967c741187be9f1a2dd97bcbd23aa8da63c386c297b869aa1790463068d5aa0aa86197bc6c22f48eaa2558f0e37386421a6a85e411a2de3068ade356811a9bd8c42a188d1a7d39c4a0f883ce82ea5ee7f368630c194c1a17ceaa369830653095b654b8a46)))) (q (q (q (ReplayFast.packedGroup 6 0x909095a40d03e9bb68872d5892d9ebc9ea38467672f7a6be26d670795da5858efceeaa21a4918dfd00a3fc979d8a0cc8ea5050af0ae8f6e1fb8731002cce235a85260024c338a8a27642b8c321c548f32bc8ada2c08ae693c842e23c8d4d894c42a353608b8059f9e1489e11821e0867aa83de70a60870d383ea70a5e3b7919b462319e3980de0362319bc16ddc0666dd599f850a0261499fa9652c7fe0628fe62e78ba62818b020c043832f08eaa0e058d740ba901097c25e8ef57d38958d7e47f84751dcc7721d998d55f3e28211157cb88294a90a4c25a10982915f1e76e92856571ffa32d503d40e5f196561d896315f1c75e1db96355f0e0868238e1e82257bf89481555eec1b606a9b055edcbfa9c152eb0a892ee4baa211580d972217994948cd232a678d1e667540f1d9a37d45ac4a67ae5147310a7653cadb360739c653c6d87258e878a617435f0d797c51cac2ae1c787290d7c35e5358f1a5f2831e0c180fea4e96013c6d24a9eb8a9203f435f0d797ca49297d29eb8f1a03f435f2f4835e5eb8b528b7916a03f8fea3058a0a3c397ce41497ba503831248597c258097b63ca836617691465ec873e1d7882d0d7cbd25ef92160d797b61ad80e618357bf2d4a2de45a86be5f297ba5f3516b3c690465f4435f2d4a2de3058a0a1af97ca4858a5a5ed97be2cb8d1622688d645a90aa5f386be5f2a39a5f490460d780fe0c49601a7ac01aa58a5b23f54ceb33aa4f2889888e2d08d5944dcd4e3528ef244d61dba7aa1da8458e1e84669eb847a12a392a135a79c0de0a069e3127849272a69df3398d729c0643301fa43221869db3fc98b9a75d01662e69d36db9bba1259b09a73c41635363a72268a26058a3a5349c28ea73438f018838e3499ca1a73c082109a831a72cc9e132a645913c25a91369c73778a323d6a36a483a94f46290aa49d8aca3ea42030ae82f6a46823a08082d204da575968cade8b763a38ee90ed8e2cbde43b5bab101a5a1442cf5a8e840170058ba60cb49e78e28c7d0d7cb5209c8bf23c087fa0cb910aa53835e2e68c162c289e66ea62a72d4a2a5a70e95647569bf1f7a32da6ee13e7c6849a80964679198fe5a6dcf5a3fc8fa9a57c2720bd68ff284a5a2a5791d58bde2f61c55c273ba8fe15dde8fe6618ff2660557b55e80de5dd557b709957923ac8ea35668fba3e903240b8ffe661444b35984498c6e31aa6cd3da517901e5154513144a9b262d901e62269b340a901a623451363098ba40d9891011c51201169af00d802604469ab00d802604265f70a382c5970e5c297d84ce1289c91243e83202ca32e064421b434909a086438b3d3890e356400b0e2800a11169a73fea911a68cb4a30465271f3a525a67e662532a99e5e683068a795f5a67e6620c894c98d5c18a8d5699b08882c9904ca1690469970c7a759a64c3ce0f89f898f9e98a8f98a759d0e742521831655a698f70388c6844698b2d58b4e29d494b2528a05a61ce36393a1bda3ee8fa403903a67a68fba3e997da60d02ea6055eb57e8da657a698340897a5a5fd6f23fd96ed96dcb2696d697b04d8479a5dc25a5c267f704d8469986e61a82e8e3282b661b3908e3686342e70a682521e282e5455cc8e474886245590e17bbe61a7bb485b3db8bfa2164b4711ba7f611d411f2d1811da4eda025f4a93a5f0a9762fa97cda5dc212a5ccbd28cf693b3c38fa696b97ce4148f1a535a93a0c19601a4ee5ae3ff8b363c38fa63d69052a4e97b6345a3ce44397b25eb878e8c1693b0d89216297a939a5bcbfe0a8a471a5ac0e62b4422f08b82c5a55d18a42aa955a59d04696b67ab42a918a37aa7aa3ea4c232d38c21a46c2a20be661ba46a61a12a84ae74d661ba469d12130a619a46c4c613284b273f5eef7bba91a72584ce986691b12ea9197bbdeee72b84b67c46963363846da57cbe62eda3f9a56cf023f9695727589d22b2923da54c01a3c0847a3638fd5a53c25a0bf694b3db8fd5a51cd6a14b8441a50c8c6218693f04b843d1c3c70e38567b70c780fd9ebc81a0c4831e58094d68cb8f461a88805924cb4e40fa2dd364cd9211c540f40583125808eaa2c6940e5ec865a0d997ae5f4a31e6d7e2d6427540f2c68eaa2f090164459262473940d5eed01603f831258097ba2f18da66d797c23aaa49248e8c2e4458f925ec8f5a0d997d16d7d7ba1a897ae9ed8ede03f8da640583125808f0e6d797c696b90520d997b21cf875e176a7ad924d0163aa8b1a503e31e22597ae1ad860d492cb4e40fa3dd3c6cf1a2a497c93c6d7ce3fc8eda3c697c20d8940e4858a5a5ed97be345a39a492927d503d7ce3fc8c025ee81f68a796013c6d7ce2f08eaa2c686ae5eb8f1a580a74692497b13c6ceda3fc87a6446940e49f8da647397ba3c6921634597b5a4ed7ba95e97bda4dd022624693340898eda18c186a3a684734d8d2a5c167a32ee90223c86697285a7a1636d8da9a561a7409a1a504ecba204e52432d592413edcb263ed4a9f264a845) (ReplayFast.packedGroup 6 0x4af940b2d38bfe2a08bd20a8a3de40fa72d4f3c31e99892914ebc76a4be538f096a31546fc27201380429d7819688a4ac72f991be2b1a8354becf623778fb1269c84e2158bde26952b7502943e50c92b649294354add40a50f943290e996a4f3884e4ad92fa8ce93ae50ea3324e38ede9cea22d8ced40a50f9432629cf6e50acbf22f482ae91c540b50294394ade6624ad996a0c293cd502d43290ea6624ad996a4f3a33a50a940a495926242a91ce427a4564e394363bc8b4e629540b65a93ce50c940a1cf974e4eb540b8ce942a2f0996a4f3a9a650c8bd23658da69c994098cec84e9ce9431629d8a68ce543399892b665a94324f364573b6a48990ee6624ad996a4f3a43a50cc32650c643b65a93ce90e900e50f643b65a93ce492943640794398cec30a4be62830ab880988bd42a9228eaa48e8c2e5435f8f2ff82ba91c49673aa8bba4068b26259596b50e86ca50d996a4e38ede7e3a22e4bea25a5f1942988bc6c64ad82e20c394317e3d43a1b294364068fee50c943e0b89a024be596b99892b665a9432443830e4be596b44382e24be58c78cba22a62cc7ce06558af3bc98a72ff82729e4587b2e58b8a2c2586f05898a561ad8be1d89939463d96a379989545fd02e5e84a172f38c11274c56288b49833698bc624e8a1661a89d2463918a45f920e26081da39d586b3698bc606a81c28da9186260586725c9d41616c4d25e24def35a8ded1f1c7c61f3985a61b986a61986d68ce586b1f587ce61b985a61a98c61b5a28161ac75a1f3986a61ba25a6168ff68fb928646a9f8e62c86d661e98ad7e3c32261b58b3544987b294a6f161bc7ce8a7985a1b298b5616e29e3c3985a9989f8d616c7d661a90161ee87c61f3875a2c98bba61b985a61f8a523b8a7c961bd86a2ee8b261f590161f187ce3d7987a61b8a522f891de473897e1b0973561ecbba2c9875a3b6a4dd61ae25a1f387d663287ba1f187ce1d6a43a402987a61a98b23d88ee22c4a4e190ee29e1f398b990dd01623363f32c58d16a3162738fca271903c6463d463b76f3a38f0709b397e3c7ce1f5875a62f98b65459f8e62e633b0c895058a0c3225485f8f2cd8fee6baa25a62a5f773fb9ae97d9db6e0f59ea1612c33e0d29efe0cf9f1a1bea5bd605c3ce0f898152d9ca2a3778b6558ac89a2888dde960a635471e40e47154ff99894fe612830658a584b7d9a29e6125f67998832253f562f15c85f5586cf5a2f18da6291893a377a9c6a5381da45e8981539c25a9de51a799891a65395613062a339469d1a65849619257cb1a3aa895d586d21653a80fe24c8bd2306a76a53b85da53fa9c6540903e53ea75a8cc94da3b797c689694f1584e7b6469d4e68a78b4a4858932584962a5858bd22a4a3de2f1a76a5898da6411961a58ba57a8e68f5a587927a3aa91a5584d2160c18c0224c94ea2a481f653e54e75398bd20c190ee5845c2f3faa2dd614c7faa08584f0c1962560fcade3f5583309392055ecc7a21e397b160bc3163c5c32251d426b4648f1609a5827019a281606ceea709a46a3f657e77de9de61489fe124cc9325f9924a60658232e9a3b5606c9321b2a43a03f58177d99f7a1be9f755fac6769a957e73fa97e630e89315f9d7e661380fd5f9c6ca24cc93290d50a70bf82fa2c18ba694c43b70eda69e0ec8c5e008a21d348d4da094947524cd8528e38fea24c881a90886e524ccfea96b98528e3860e03fa4222f4a3de3068c1e2c38a0a7e397e6605981a29e893229690a660c9a02348901653f4d233b7824e037830634850a753e982e09380de42982120c1a3f658949333faa5ae6068bd230698167e38c1e908860e5fa901653e982203a8931606d83a405983d605d81640598195fadc2e60957e75f990165fa4d23584961a3488ad160ccede3ff950260c80de0938ad170bc60e70b8933282a76e24c5853614869a03f46071818281614d02640c985190ed02640e98498e3c6c28e3643790da43a611638f1b480fe40c80fe4099851615cbd2307584f615902a3fe984d673cd728e359bf159a68d668c6ea18a470301e870164ac0b60a28109243c56a24358ff0ffa1cd5e2c086915559b22d810d491ce3620b4f47673901e49199be566832a3d199c5566c3125b182a256683266718bd25bf924666f83125b18bc23aa901e8f494aa3b787ae63f9262196950e64a52473c3881a5e29246671578b0c9a6625664f473d1978a0ca99c55e2d9ce64a881a9f399ca2c68eaa5438c2e48ea31e3c798fe1a7978a348a63e66867cf1b5959a0c2a29e5b1663f2d290528f7653717784e18cfe3762c24a272268a262754faf24ea7cd2d9e9c29bc4b634008b262878b6298f918a46591d64a08be22d98fad2d8cb263b68b6a2d892718cdd10646761572f682368cf5aeb3aa8eda8cd523f38a8e4e6ba49cb9898dea475918a42a923e27251f794da1553b2ceca47d69ef1f98891a50cbce29689a9a21cd42a21504b412960d94bc25a94b4abf404877e2af693b)) (q (ReplayFast.packedGroup 6 0x2b194663d78f7a51592b62ee92d2507893a94a946a3698c4e31a8dc231c8c7a317a70206786ea2f980524c1910e99887d65c2862a4b18ae22caa3caa0394464768c2e9e0a4461bd86fe83752d307f8ac60679eae8e293053dec19e07f8ac64bc8ac607f819e2f486ea31a8c723dea96e4b452f368092d30b893054a3ceaa510517f3b6917d496cf621e3927145fcb263d890029f8500719082c507fd0069989fca07f4a678639eae29951177ab9419401c1fe0b8819d3eecd1634693253edd2ba3aa92c93c8d44e3aa946d3abceaa5004b230c89301211da029cb41ff06786ea2a081fe2fc8bd22119a0250e48472b1819e07fa73e4ad8c6a31c8c5e31392fe4c38ed24058eaa21192f2a1f8d1686d90463819312377a1ad211d30e4058bd2306921641192f6586931107fd2b607f93022c9902e28a88464b4a6624a48b223ee8be12c8d02e47791ce886930e3aaa84a4bf495f40b8b262ee8be247791ce213a5d62c8a48a3a792f234392fd07fc19e99886c22b18c4e3178d4a067895e3ab87d65c281fe1ba805231c910e18a884e00c8042042a55a29c89a66658f22853a0ea1bba1153c8cd1a9784eaf31a8c4e3a9e38a3704d9b3ff917d257c19e4438ac61ba805231c862a0a88bfe31a8a820138c4e010904e9cb8bde370895ea46884206585e21559356800495f31a8a821ba82a22ffa72e2f7819e44388462b18c7241381fea20805218a804e1f3847a2b18c4e3178d4a2138032010810a29ba55a665a6fa9e148471b0819d07fc19e01380422b8a22a62ca1d1067cac606781fe36683120c788464c092be46f8b5a30f484707f8bd23068fea485819e0c788460c4a6624a492ca4aca73e46f873e2f18da64ae895e4a84d9b0ca819d30fc04e0108bfe096a32e88a8c3ea204a8f2a3a3d9343cb3e9624c3f1ff81952a3d25a92248672d697b5211cac69d4831e067421b31a8c7231e8c5e313a70107fd0062b1a87e06792b62118c6a31c8c7a3178c4e41881fe9c08866515928e4ffa8e6519944628aa6223d7873e4768c2e4458f9e3c88eae3a98d9a4d4821a3478d0e3938e1e4cc8c3e0da90c60d69f5e7bc85de964486731c8c7a313900631a8c5e2b1819e41881fe9c08ed2a1f88664fe945e7ac9441219cc7231e8c4e4018c6a3178ac6067906207fa7023b4a87e2138866500944a345a17e86d8a967a4823250d48674ad8ac6067900641881fe28a8fb631c8c7a3138c6a317a702a1f873e2ee8be24768c2e4458eaa4fd8d1684c41ff2f681fe31c8c7a3138c6a317a7022b1a87e9cc9c424b2821b1cfa13107fcc7231e8c4e31a8c5e9c08a8e2b1a87e2138bda0908aba07f83264fe41ff4e1884e85f8c72313a37a18d86467a4a0f284c9f4e01e81fe1ce821a2195387213a17e3288caa86d86467d350072fc86ea2a08bd24e1900650ec2a29cb53af0c792cd401d3860678ac64ad90064ff946a4c1889a288900e4eb8dde4a0919605889d5401d38606792b640c950e4bc93124018dde49f92828c391964869439543c31206753870678ac65c393fe40ca6624ab93fe2cda73e50093f60c28eaa54392f2498a332473a31e4e1570f5c3819d798d032519570f9988bd22b1804e0109e6246fa96e9cfa22e06587fe8748ae28f78fea0c792ca4b192ba4a8873e1769c423aa875e5c3622f88aa91a2b88fc28f75e639988032010810e2b1a87e4ad8c720138c4e064a73e3b49e620c293064c392fe0388d163aa9c45798cc723138ed2a1f92ca4b192924ae81627108eaa798596b0c4929150fc3064c154370c992c950cc75a8cb419f998943e0678ac650ca3321b954334bb830699892a94e0cb3e8f252eb3aa93d139bc84e9bc8ab24f4419f2b1819e99892aa4f7884e00c885201093e63d790162f4a73e4f48e6e3428d164f18b4a2478a624f28da64ba96fe46c4e6f9cf8bd24f793e64f48eaa2f090163d78e6e3e48d96369a7264f24e6f3aaa7b1067cac64f6943e4ad884e39b8de64d794364f7a6fa4f68a329bc91d6067928a1ad96564e092ee05882e539bd3de9be93da4ad8a32213885250c93d29bc91d647791e2462a30e486943a4f198c64aa81062d6a6022488d0a29b8e6e2f78d969c958c70c893d950cd3da213943150fd2b628c8ac64f7884e4fb8f623ff8dde98d928646a943e4f6a6f250d543f4ad8ac64f793ee3ff8dde3d8a63649fa30e4a09196486943a98f93c550eca322cb8d16226a27150dd3d250ccab24a252eb0c192e94f3c2720bf4ac74f3a6622b186ca4a2c3224aa4ac72b193ce1b293d9430c3224b24fbb2ee8fb942ee71297050b3096804e01098c5410d0427094fbb00c805201380424c24ac74f392b64308a921ba928a4f98bf29c2938205882e642e919642c829a3d78fba4f2893a2868bc62b14fbb3d78bf29c2938205882e62f38a323eea4924fb50c34f390c22a486ea4a2d40a4bb50c34f38a920c192a93eed0c24a290ba4658dde1e68fba27553cf50c83124f354330ca831e1ba86d6) (ReplayFast.packedGroup 6 0x7f87e20b6816a2c992b6213825a0a88ab28cba22a4ec875a0568bb225493a69898b6247793c2473832e4efa4164df495307f8b5a05a8f0e46f8c3d1f8c2da05a92b61f889520ca93ee3b693e62eea3ca2b88b3e4f189ca9de935d254c32a25449674609411254c16a2548c723c38c4e3b48c021f890560b693d24f98eaa260935e1f9a32e4a2495325487e24fb944e05a89664608f45259d46e05a92b6284a20e084a521254c7e22f7896639b82da4ad816a2c98abea0391d642a89522b8a34e8dc4abf2f7832a4f249834ad8c6a31784f637a8e1a87149531f88bde254896750982da4ad816a2c9a80e47791ce3c8a31e196939d254cbde2eb8b7e1f882da05a8b264ad8eda25493ca4f493e6284a80e3d691d647692729ea8c2e1d6935e8e1a8d5254c16a3b68bae2df82da2c992b6259944a5048f5a284a80e2af9272476936a1d68c2e9e689524d2496705a865a2ff8f0ea20825a0c992ca25992b1257ceae4fd47e3300816a3c3a24e2c190628eb46ff1bf92010b6c16a3c3819e3fa90360b693a27e187b38eb86ff2c1a24d0b6c16a406819e4ef816a400901a51b8fea2bd41ff0b692b607f930228a816a9be8b2606792e63c38032014804e010930e2ee8be247590aa8e6931200686fe4b742db06792e64ad81fe4c08a2a05a8f0e0b6904e3c38032014804e01087e24b7930e1bfcede25742db4ad81fe4c08a2a31a816a9be819e4b98f0e3178dda3818ac64bd930e2be895d07fd30e9cf816a07f92ee06792e64ad92fe3aa8bc22c6901e00c8052013804250a8f563db93123b6a48a0b69aea48e8dea1dd8c2e4b692de3e6874660492d507fc19e4b9816a9cf8bd24bfa5229f1930e0848bea4c4416b1bf816a2a4898207f819e4b992b61ec93124c392ee40385daa7191824bd498305a83123e8898240f98a64fb503f05a8a921bf498305a8bd23e883124ad903e4128fea26093e5412c6fe583816940fc6fe41281693e8c3121bf816a0678a924e84a2f0c292a51ecc16a1bf8c6a3178eea40fa94aa408e0d05ac1fe28b86fe06793b605a94624c085060c493d905aca2e07f93021bf92b631a804e31780423e9914e381816a05881926949e321e993969c29fc905acc7231e8c4e31a8c5e28ba7023e893da07f930206793b64ad875a1ed87b24db939605a8ee29049115453cdde4ad4fa328b81fe0c4930107fca2e067914e4ed8fa207f92bd3e8c31e3e852770549d69453cfa21bf819e45392764f081fe4eb527740fa4928ef8b7e1ffa719453d40a4ad81fe453831e4b2514f40385daa7191820c792b13e8c6fe3e88a9245351973fc9619453cb4e06792b64e893e650aa3de3db8fea4fb8983377918226093c93e8ca2e4f68a2e06793b61bf850651887ba0ae92b601380420be81964538dde3e8514f0678a2e4ed86fe1418c6a3178e053e8c7ba0ae82fa056865a1419462453934e31a8c7231e8c5e3138a329c0a9564838fa2517514f317804217891969fe50430c992a52beca122ed8ac22b28be22be92752cac30e4ae4a2f41086fe2ca8a2d430dd7206ba0ad28bd0c23008a6e010804e06492b628b8c6a3138dc24539e4a0c592f6369930d453c1620ca92ed430cc0229b804201381924ad8a2e0678c6a31790c21418e0645381624bd931242c930d453cc4e31a8dc228b9e4a79393564de8e2a1789df1430cc4e31a8dc24ea93be4b981623699e492cac6fe41092d22ca914e9d190c1453c6fe41092d239bc32a4f94b2b4ad8a2e300819e213803231a8c7231e88523178c4e0108a6e2caa70239b93a64788b56248891e4868d0a350810a4c7938e175914e4f052d3300819e4ad884e00c88520108a6e4b493aa2ca90b24e993c22d58922247938e35081094b4d2b607f83220ca92b24aa90b214192cd465c6da0ef50b32ed893a3d6a529410d18242c4f7b3778ee23ea4e6f31c8c7a3138c0231a8c5e9c0884e0c8a6f24a98ab24ec4b2b31c8c7a3138c0231a8c5e067a7024ad8a2e22d8a720c892a64658b2a475832a4108e6d2cac89a31c8c7a3138c0231a8c5e9c08a2e4628b2a2758f7a0ca93a12cad0aa4628b5e05681624b9938e62ba52e4f0937e2ca93a1465c19e4ad804e010935a065a5928e450b3067832a4e890420c892a5410c19e42c83164b94f7b3768de6377935a4f087d24104b2b1dda4c92b1cf6e2fe88562a082ae90f46ff06793ba4ad82ae2ca86fe056816295293051bfc19e4ee8b2a4b487b62b1942a3db946a9cf86fe0ab8bd21a6939a3b892c65118b1e29e94663d592b601380423de81928748ae28f78c163fa8a0a377a9b68f0928222691964ffa53e485941d4b4cb2a06793ba0ab86fe4b1804e01081963dee54a50f4b2b1bf92c60c793dd2b1c6fe4b1832251546ff1bf93062b183165154ac71bf93060c482e24f746ff06793ba07fc04e010a44e5398195067c1fe2b18f7a51594663d792b62138c6a31c8c7a3178c4e9c092d2507819e0a6830e4b18ab25118a7a2c4a8fd067c1fe))) (q (q (ReplayFast.packedGroup 6 0x273cb422c241333398d723828fd23f3a67e32d89ce4dd81328b2a605273ccb68898b0a3518b4222389ce89b82ea8b2537f2f5a2e519ec67a2c2537b32ea9cd4ddc0c28b6537332e8416352536f75c81ce70e49232d589214dad03aa4d536705a8e0e95b8e054d8e4ee93d8b122c795b94d2d0224d2535f3d98f6a3b1a5713dfdc0a7038f7e70053538419352835535b0d0834616853531c2a0254d2ca3e6eaa4454bbd2ee6e644071018f914c9cb262c499e14c7c4e24c4e50a24c52ef4bb9f9d4c3c52214c9fa54c1df7a14fa0754bde3d637352f36f383de81b52ef0fa9ea14b9ca5a8b952df369971e86952db160a7f54b5d7361e995d54adc4be6b04a830d18a862a092b54b4da620f99abd4adcd7e87852b319d858e9a7459333e85920f052a7022a8b14a7c8b6046528f143a8a5480cce6480528b3d29061019c8c601952032a18a8232ba45947dcd7238351bf2e68b760b251932e68b760b451572e48a7e2dd980e221514f2f789b1450c48674d5117445914273384a273f514313384a67f851177449ff6127a07112cc4b212b84be1229ecd12cc4b272b848273a44b312384b27244f473d1995d40dd036885510b3108c4638250eb29fa7fd429c3125ae509f403902667c504b2918a526664f473d199c9410c8028ec880d3aece0a0078eb9110cd6a149844140fcbce9814efb35a85263be50373bc8eea2044efb69da28e111471b1c7871928ac3fa28a47073be87053efdc8a7414faf3eba0b6391a0bd3ebce2238ba0b1364c15e9004b5305a8fae3648fbe4d98a5a2f38c1e30590462d4935e0c7929d3efcfae05a93763ef93722f4a73e9da936a90d93613efcd924928fad364cfae010804e364a29e0634faf4db8fae0c883164a792da1f1a32d3ebd36e0ca935d3eac5da171935d3e8cff2a714f1b5038f19019c0664554c9f3fb8c9d325c5c63254a2f01f8a2d254cbc62544f9b1f590a53e5cf02a7a4f23398a9852bec04e2be4f1f136a4793abc5925fa4e6f35c91e5386c0da6dd470332887011c3c5861c34abf2158abd37ac7f643a4d9397a816904ecb9204e41430508d9136cd40605a4d532cb96f9343cd8aa234a4b2929701327cbc68e14c97059a7a530fca467464baf40ba8b52d8ca829cb4b2b2efa3812bec04a3254abfa3881692aec78236c4ab33eaa29a2894a672f78bda8ae4a2f32aa42e0274a2b02e99bd165c5969974a235e0973e5e397a25ca8ee21e8a411287e42a8334a1b2868a1e7b983da7cd4a1f0f483ca8284a1b7ed9f820f99ea9284c34695389829b4846a010817e88749cb2948a4656349830d1802601381368874967327a64d254ca1a3eb4847162a669197d6da5b98eaa5b84603409877e442432f38099490b8c7fe380818a47d994a3efa4650b6d28e51741ff863a196387a19905ac16a0b8419f3aa8f1d05ac1fe7ab819e8f3816a07f82da99892b60cba70e3aa8b290cbe70e2c9901a0cb94124aea80e47791ce877869a4e4432f9dba20e284830e4ac42db0b681fe05a8c6a31c8c7a3178c4e9c081f650642e306781fe0b7816a3c392b631c804e31380420b8865e4f993da50aa73e3db8ed24f493ee3aa8fee06481624149e790b8c31607f419f07f816a0cb88460678f0e0b8904d067c8460cb81fe06790464eda662180484706793a2197c31207f432f067865e0cb81fe4ed93a29088a2d197c19e0cb93a20c681fd180c30e4a9432f07f82e205a819e0cb93a634592b62888f0ea1f81fe9be8a650cbc2c6084819e05a8f0e4ad884e31c8c4e8d793b628a93be8dea20e34393b10b6c2e207fc16a998819e18092a62cd82da4ed81fe0a88bd219793a2211832e4efa73e4df901e4ec8ede5bfa49d211c1fe0a8819e0b686024ed8bd22a08bfe9cb465f07f819e0b686024ed8bd20a88bfe2a08845180c2da07f816a254945e180910e70893962b88ede8f294420b182129288fea3fb8af6518460325482da07f945e05aa6624af8b363c393daa6c89664e58ede093898227294423aaa48a48d923a43c90aa30b909e51887ee9238ac6180941a1978f961db934e6bb936d272d45e2138bda2ae9f8e3a78f6e8c79b5e51849834e58ede3c3a9b251782129288242510496719681fd254c1fe0ae91a11f8d19249f96290b6c1fe1f8a6620b6816a06792b625489664e9910e4df8ede28793be2ee8d1696d49671eea55e1968952013804206580320438c0205a8f0e4ad8c5e313896617985621788d529828fba29c8a2a0de9c29259c032010810e3c38c5e31386c20ef8d5298291ea18ba53a0de49530c8896605a89523ed49674e0898205a92b625992ca4ae91824ac8a129dc4967260910e0b6816a4ad89ca4e4944a3b78bba4508a1225949cb260816a44382da4ad8bb22c9a76e2a8a20a48e91da877a80e4609389260c2da05a819e4ad89824ef8bba4e093b20a8910e4df8ede450a3d228482128d193a9260c19e05a89524ec8eaa4ef49533a7884e34347e307f819e1f893a2410819e) (ReplayFast.packedGroup 6 0x30b83a620581c20b948175b9a4465ae46ab20586aa17595f1510d44237341f34eda13e07c981d7aee7d68b441f307ca07e510c5e25109eb320ca10507cc1f20708e2a8489eaf788a542850583f36996b9607d81e60f99c17a4cda6654581f36a8da66075463312a2f94bee6c25a34f633d8946249e92f9634c3d67ad463f11f863d626c7a28fb586f36a8dae5654aaf7c59d3a125a01d18fdeee9428aae18f4e7b057986d2cbcde237798812acd27e4489205235c7961e898d11f8cd162cb8a4e3b68ab21f8889a39ea30e06e88d55dcc7ce949818a95f5077170989941cceda921a2d625f40ef01880ee41d938d2a6cb1a20699eea3e8eaa41c426b2a6826a5dc5d771df876a58d4e7b3458e7958accc6981507341ca31d2a3cede2a34e7b3778e7a483918a42a96292a3cbc22a3438f0f3838d4a2c83e4a257772c69f754e8e68a5dd538f018938d2e1c9724e84afb00d8af904ecb8604e5d1b15c911d407d0165f14ceb3108ce9080e8a20804d532938d512a3d01e2a35abf32ba9dd61adabe61a5cf3405a3f10edc3420ed5ceb036a0850b0c2c2251a1e5733c1ae6d55cab1ff8df5627d89e59281665b35c975c18fe54d7c852215972137dd35e37d5a9758c9a965945c93520876251e5c8b293a8c9710cef63b149e73dc89e5702d0ba24c5bef27e8169633cda66335bab36ea7296dde2923715b672f9a3f958cc77e58c5b5f1dd876a6345aeb64397a20df98bd6b0e1167c283d27e65abf1df876a61d5a971de876e59b563320687769a696316a1ca5a8d95a83177a829694c36a114a53568bc2ba1f9a4a9461c18a4615a1f1fca95d541c77e1dd950567ccdbe99c52e72f392e5678c47200983790cbc7fe0cb818a2c182fd675cce6963a2b1672d4b681f522777992267f859bf1fba1ed4c1d30677959bb8eb87ee2c18891319cc5a3194ec7380816a3b159975c19801653df9e3919fa1652cb563d44c673198e0d642d03a4099909633ca3e39d4e733698e7162cce0290258af2dfa5a1289cde60598a25461c25aa7b4c3f30f91869dd583f36b94fd12cd1aa12c57eb3188c6e38357b73ba979b98aa6f55e0c30653c4ab33778ab15d1cb7e2e789a95cdd00a497572328181695c7cdba5c3c45a13a57033ba8fe55add022a48558b5c096b61b195895add6b60c899b95c0d70e65356b75c0a29e5ad57030c197015c3c31e5c0e66256256ff5bf97027c384ce72a570313184ca74c56ff75d9f46130a1255bec4f21388aaea1052fb1e692f959fd67e6758de6632567f378a6a9586cc6e3148dc5583e50a6d955db7039f1a0faa1313fdd76e3fd9761575cb821cd550f3b7a5b5534e01e1469dcd52fe066741849e7fa54b752da02612d9cf552dc48a1219d4152bc85221589f605a546b51aa24612a84b672d546b7509f1a12ba07d510d442a0196461e596e9518cbe6a2751437fe914274f848a808514312d848673c51174459a96689849e6a051174459a8612d9a1d445c48a1219a2d123d11612394621229141518c48e80684b673a448f12e84be1239cd5513c50a7da470b7ae870a7b65443a01967950fd80688744b3402a59d126c4b212653bf2c98be1120c48212b9cf545adef27ff8496747449b4ef849a1329169126dc961269ccd50edcb67bc848a7b5543795a9c3950ac5b207b81baa4351fb60fa8650adcbce47e419702c819a06582b68b3a9a9509c1f6a67541399895f1366cd9aa67540f05d9bed502ca527d2532b3ba8fd94c5cde249792d76e8a3694a5d3164a54af740897a9288ca22a609799288e982405979d145c83220f85e217a86ca1b1869a5028af62888516a67932a4b5830652b532b57ca35e356906e85952d757c830605794d278da50644798554a6d4b20c195d9145c5164b59721288caf617a85e220f88321b1869a50286ca995a99e5d18a224a5929a52b94b25348de21e8925e85d927e38491ce88e94be8e2a1d29e5a91a8d7a54204ea595288c69a17a8af650286c620c883e178a38a874a796a468ae28f7a60e0c8815a288932a05da3752bdc83e8e88af54c5c3224ca4af71b185ea57c85e220f88321b2869a5028af68f7a35e2f4a7968348ada2b78ae24fda7c63078fe23f6a6a64478ba603582ce089940e2d49316015540f50383065768786577540f356a16678d815e41b4af7a6794ae52c8af68e895f28d78d5a9d5a1652bdc7861e794b62bd9471502c5ea1b186caa678ffe40b90165ea94ce5e7830668095f9501cc42315a5714fdc6c61b081194fbcc163078b4e41453c32968bce30753bf12ca50d1dcc772599875e59f53b79d093b60c883065a653b70c7a7413c6d40e3c693b61e1879e59c53b763396594ebc58a02c89ea4e753a33268072218539f04d81954e6c9ea29a539333184de5e2899a137a27a899841624b538f32483ea728538b35a8526111538704a83ce1258ef94e0cbfa2fd8e114ddccb68898b0a3518b432d0888d4dad36a622902662e470f0d1870e9b64fd32f7a2e5)) (q (ReplayFast.packedGroup 6 0x32490c60e3a2a2474876e20b913e42a876e8f390764978a9a67742e31639952639988a0b885c684886b66618de24979282486a36a66046b766fa54266e45d317e87aa81f458f4b8910e1eea56217aa106a28a1d2953a55e1ec85161788f4609b81769a79faa6ba86ca92ca796346805685ea131110e64a788418327aa3fd04ec5d25d885be62240f700592e204e9aee03da07e1e993b61ea8816110a1061ad8181110e07e1ea80164b88452809847e1ba894e788859a163a1427ea844243d906a4a38e421e3494f81f87aa07281ba1e3481717696991eac5da17597611e9c0f69bf813903dd2e204e84528099aee13d8f4626f847e0ab86ea17893b603da106a28a5761e9817a0618572158a1427ea8ce2a51910244e8dee1ea81821e086be5df47ab4c0a9991e9d2e203da79a2e7845284185e28099aee13d8f4626f847e1ba9e229ef812ea4f856643f9faa42380aa05b9812060e89a66187a663940f73d182ae15a856e788a7be2e7a6de2de8f460b381b62539c0e03d818104ec13a1eaa07e17685c662247ab04e85fa1b393b51e3e122703810629d413b3d192e21b1813a81f895a0c1a82504edace17a85161e3889e20ca1060a49e2289ba832703813a94087aa1ac881603794991eae4da1ea87a2591413b0aba7d29fb8f6e2b79d1a04e90ea9e2418329d818284850df79b88eb18c82c51e3c78e0469c0e037963d1e3c11a531961670341f311f85fd005c1f20a891a200545930838055088cd8ea5e40173d181f2005a356088a12200585920b885da81f85fa1ad831e27241831e388e9005c0161648222848818206288d70719e211e3ca3641242e32919951097db5e1e39939088c5920058222097818a375a3560a882e11e3c75e64342e30be875a0c7954a54c95c248aa2fd097e356654991663999868bf927a30ba446660422300585920a8818209c82220bc825e950a14237899860c795c1088c592005818209c8a766b2a32e2d6867e8c84183201a10661a986e2359889005c59208881820058eea29d9acaa62a3220b8a91a9509c250b8c2ee0f040170888592005818384889ca60f831e654401708882a20b8859200583c2060a5424379951060c5920a882e2088801629d83c205da54243781821e350df850825e1b985da81f842a0fda1326678e1e45da13d41dc31e56e478f4f593da639997e660956a3b78b367a48bc6951901e3a790de65b43c3788829306a9d41097d88a0c79515088c2a20b885926b2825a097a41a08882922d78eea8c88a7660f429316482a20b8825e096a41a08883c260f42236549416506907623a822281f8b5a0a485f90f0c25a906a32e1fe825e0a88cda37582e21649aca29da5422d6a3223b58efe0f0878e7eaa142375999e1438346a5ea07e31a85fa08882911e3d8b662e901e62a45933d1859284881de75045938e882a2949910e61d859284188d61e345931f18de285089ea78882f209b85927ea850a6195877a1c986e7aca07d1e3d8761e3986161bd93a643878662f4f4729ba1222918f45619c83281f583f291a1215e6d9c607d99e95dfd95207d997d5decb7e9c5567b81f81da750563f0389779585c0e655f56031f48841510d55e07d956d509cec615b89854e6c496750523328a9fa9256c5c659148cf35fa7d647f8479205d23207da4b907ce66207c43a72d797b507cc1f2233895a0e9967a205926249991ce48696e660fa13e4b896ba5268a468488a6e4bea4ba2cd939a59185c681f8e7e34685154e6c5e291b8e0281f8ed6872a141256c8ce07c83a625652e3373981e84f495b935923207da4ba97b9ac62f18da6911a13e495895a4b852330c1958d0e9e35e8f78a922b783a684fa83e9bd92321b08cc65095233a0f86c248c52fb3baa98a5e6495b3baa6f698a8cc2a62a112256a1213d1ca6e66d8a3284848eb29d999a293a121233c1f24eda5ae23a83122f4a35e9248f460c794a2527949623394893d1c31e52348eb4eda5ae3d1a35e9d288e93d1cf4696b8bd28d7a74a924a11207d96013d1c30655748eb4bea1111f0cbc6a4446ab5a38da65a841f307c87c281f8bd28d78c1e8b78b4e1aaa83e84c8e36850939a0709e211aacbd28b78b4e8d7a13e1aaa13e81f8e4e38aa1328508ce63518cba13c47c307c87c296b8bd28d7a74a307a2de8448ade2b88b4e3d1a13e373a83aa0ba2b6a0f847e23a9d427c6a02604a94260f185de027880e3ae90c6841a14289d852e9a1542784c811a41b95da5094f472f4a2de2d38ae22b7a5ae8d7a74a8448c1e1aa986623acf4623a85de203a106510968e1df963d510c7821e6991123adaca6b388ea48cd23284c47c307c83a684f87c281fa5ae1b0a35e2a4a74aa0f811a84c9c0e41b9232a6383ee07d977d1f0cdce1b0a82e145a35e2a4a83e04695d91aac6aa53f986e36b83065b046ab3698daa53a830658543a796b86c28d78a929d28d5a844a132619923107cd3b607ca502935944281f88421aa87c2936a2fe49e9286) (ReplayFast.packedGroup 6 0x6b29ace017a26a41f907a3cd915a89d8b861c5844a9aca11278886ea13d851e889a1061b286a60bb8801007c0d20f1800259e9d4284f89567c684ca007a02613b812a0cc907a89da6b213d85f1007c06a7ea80d27c683ce703800259e8016750806e84f84ca0f18ce6255855a888801e788a1f60498d4e0558cb641f80ce844401f156a22224f801e02c818204d85fa063a3ba26c40d3000967a0059d42339a13e0349f1a32e84164de858e8098336174dc0e1ad890a26b43370008956017833641fa269163c4d21568d8a678433722d915a2e181d684488fa84840d3000967a0059d42339a13e25584ca01ba9ca43590820cc81568098126156a22278889ea4dfa12226b81d698b9c0d033c07e1e3406b0058ce659e9aca6b385660ffa6a60ee803603480ce44d8cba442801a38584ee17c401759e8002255801601a89be703833684c858e7ea9d420699e22992999e019a11226685d1163d67a005806a26f9c0e13783f275081a6788856217c433759e801601a8cc6137a1420008956105837a899808e8449e8e2128666809833635a858e7ea8ce2191862e851a0d632889d1163d67a7508d56163466701a8f1e005406b005967a7c6806a0a49e22992a551186c13e92944430699c0d01adf1a0008956186a132324806a80984427ea83d2750864f0cca5169914443005864e703a14235a967a00089560fe9d42110833241ea27636d844678884f614b86669a7464f00089564e3864e435406b7c6861a84c8c9201a8016850967a9929e222539faa0f4a68243890ca9919d41253df1a84c967a000895615390ce750812201b815641fa25e8c4461b7c68016850967a0008956186a02635a894e6679d4211097ce0cc494f59ea14200089563559e2236d90fe193d082193478f897a2ed186c0167c6806a35f91e501ac016850967a000895611f84d6750a0261108d6a0cc907e41ea25e89d844636d999e14b9e228418d5684c8c9299183c61864017850806a005847e84f894e9b3878d290c07e011401701a847e850a13e2908016703a13e1e3967a1059d421ec855617c4a4301a894f84f9f1a205c4ca750406b850a13e01a878f387a131193dd420ccc06e35b406b84fa14259e8002255881632e84167508332703985a809812a1e39faa4e290fe420815601a80727a3a112193a62e2428bd604781191e3e1421e38e26848433359e9d428508002255805e253841632e8d6241984d27ea837a8998332338808e8449e8e2128c9a191862e851a0d6274e2aa3a19151205e13e850967a00089567c69d4201b8816253e02604a815641ea27636da6b27888d5666748177c6800259ea14284f88167039d4201b842e255894e78881263898156848907e245a25e046828e3019e8d253c42e02c85564e7a8c2044811a8e5a86e1b785f91ecc1a6788478f245a1cd1adc9161ec469304480b216346877a6a59d199c67684143c31a18b090e3c91629d40031e3838e84483c2330894e23fa616848a13200086661ad40030e3a112253a61684c878e23fa1220f08cc27c6800211f8dca38ca141000c38e844894e985a1321e388fe84883c24a98bda022884e00086921adce6681f46933249d4201b84421a4907e8979ca20f49faa0d080ba70d469329081550f0c38e844878e84f894e23fa6161ada1210e3c78e253838e750a07e0f0891684c800230086910f0e07e75081e2848438f0f0894e0e3a13e26fccc6199c4de5e2438f0f0894e1e388b6750838e199a122245891284c89be11f978a3338ece851958a2a586427a349bf32680023008dee38781267ab466726f847e129978a8098c4619981b278849bf3268dee389812a049a1428099e2225ac4d299043c32539d421e3800230083c281f81e2848891684c869306b8e367ab43c3750878e25389be84f9f1a0f084968ada0250f0dd421e3894e26fa13e1109f1a32a88b60008c0237b896a8488916244a1328ada02630ca1420f09aca6b380b21a483c60f49faa27485620ec868201d469335a9aca6b3809e431a2a289d800a1119faa13d852e0fe89d29a7a1061a4807530ce54228a9e227ea83d230c90c60274def01c97be21849bf7c6807222d838e2e184ca4599086055812a049a02678889be2a6c1de84849bf24593ae25ce132387a14125bc37a256c08e0b1494f70388170739d411eccce6108a3251eacb7a9af47a797d81191e3c0023008a76294a1211dbc47e373444304a8126110a0251adce4a84c45d3075a121163c1aa788438f25b897284882e323fa1110b7dc0e7c695da0f38cae63f9fa9005e0261299d41000c0165d3800105bd632a499a9503dd8e6622837e5d8400303d8016196801603d92e23d180020b8858e1b485d1000c9be11f82de0ab86ea13d9a2e1f9918606284522df8892788a02609ba93e04b82d643d90fe897908e05b800202880aa7039faa9ae810a84c836a8c49f190b8c7b20b885da16385d21b392e20da9f1a81f847e109842a0fd9c0e84c9faa4e38cde))))) (q (q (ReplayFast.packedGroup 6 0x8b0453f00089be00585ea24c85e62ff8c32454913614fa5b29908c99394e5428e2911d0a3d006000915226f80162ff8ec617c9136145908620c8e5233382c60a3a9aa64b8e15394d0862ff8d5a8ac99d62278cb60b190ca9d98e520e38d2627e50cb2dea5869f54e53394a5423d19c6a72f8536749508743291393b1c55a44e90863b18a210eeccfa97391d20ee522b17e93a2159855e70950e32fe86925de90e147eccf24dc4a2b28aa8be69251d300d801a38551875de8fd9142ceea15b8509459d5d2961458fa62858e8f9515b2f791823b3e0d23854c9b1ef8c9a3bd4dcb3ba8ecd14fe7ee37292da14f513f44f994d454d152a3b99ea3fc99e5454cffe40b901667b513b44ea126388a129432d0863b1e86e432412331c88563b1812144fe08a391a01a1489e1544ece2e391a135438e8be47e50135ca90225cc4e534048e5243850134049bf944dd13662d9022630513740ba9d526fc9de26f997e440d02667949bf40c89bd43fdf9a804852684750eb43a902640e945943ad3d640893e1412ca4e41250cb4328e22438df127e883ce70050cb7e99f160f39c05423d08e8468e46845508f3948e5e8495087421a11e388a119421ce3a394a135419cbde9874d576ee8d56701502b76683ce76e50137c283ce7e64ffb6fe9b0a06c9b39147c51e4044c9b14d8c992e1cb8635881b23fdde120f49d99358dc9a0f49d3114acd623fd902a3fe97a1147c52a76e851e773452b14d852a7da50137829f96148a009400debe7a885227664f9706d81c60014f4706a81ce6ce4f3774e9cbe1499cd5333ccce4bb4ef77859c6a1329d99326df0283f8c071329d2514fcc0632684ca84d853e7854ecf3f5a94aa584dcb87ba9623f74c3330c9fa135bc59215794060ef4ccf33383d20f79b6d359cd925934d635e797aa4049769110c4426b498ba40498c9355c5266e64ccf7c39bfe0f39f9d273ca7e273452f333852e7e9851e8074ccf802a1021499f9514ec6922fea8223f88adea19452f14e852e7da4c9b7c5853e7664c3372f84ca7a84c0774e853e71a4bff13b9c092f5e11a7c284ca74b4b8772f81b276e4afb2be9fa67da853276e4afb2be930e1499e192bee01e14f9dcd26ec58637d46b73fc900e55c450f18b8ef5007cdf29c0401726e80020078015060c3ce6f3401f81c8e46394a06e81a8ce600786b66f3850e0608a9b73f81a67794a6b73f81aa77943e70f983ca0f69f0d0f9dea20f99f9d142c50a3f646e31b893b526ec016000801e3958e6a26e9d3684686b60739c01277d03a63549d3635997e26fd01666049bb3958e62849498b2bea92a11e496b1c68d0d253cbfe8cf48d78dda2290c0e3760c044ff3e589b913ec4fe77384fa76e44ff13f944d222c1ee0749d2d218c08667f4017005a0720008e2281d484b6a18ada97247b302589b5112c192112a2bd1e3d8021c5cba692946932ba8b963f5466740096f5174c7d270945931fda821163e30a3d4405f04d805d146d77a600450b190a3490b7c2de7e9850a786450f13a848e24c40170058001140cbf616089de1c6a979129e4228d781190fbc3ee0f59f9d112c0c2064400b89d80090eac3aa16444436ac98910f8c1e68e34337534850213f9e190ccc57621042eb7d983e20f29b990b8c8b629a42df143851a76e41232149721033c8b6222405f15e97d9007deee13c8931005ce5638fa135000d67a005801e35c8002137a2e1000c01659e801e00089567c6805e0f180ce7038a2a7ea83d284c913222d8916242a122844812201f8caa218a026459908675081971258331033df1a35c80da0f395da0b79faa3398d5687da449017df1a007801659e8002255805e70380ce84881228099d4201b84960cc907e8979ca20278c92844a13210b890a44c4123007967a99288d5033c01e005967a00089566b29ace266899e8449d4201aa02601cc4960cca516027406b35c84d6156a812a2b8f6e4428dc5017c05e84881d6750405f0369f1a0078002255899a8449d4232a805e80984960cca516993405f0079d4259ea64a1109e21007e13e007a132033801659e805e7038a2a7ea806a02181960f1800284f9d4225580d20489e22809812614884a69ac90fe420a26a01c82e21a4419701a967a005a13e007a132750805e7038a2a7ea8cde0338a2a7ea84120349e22048a02635984a68bd4123134855a17c40d315c89ea746a7ae17e87d6065405f84f801e84c805e033ce4a848405f0339faa75087b259e8016000a13e007a132750805e01a89566b29ace15c9d1a9eb896a809a26a41f906a45691d2609851e844a10626289960ba8fce2ea40cf59e8016750806a0fc85961ec406b007a132005967a7c6806a57683d248c406b000967a005a13e750806e1328956a7290d64208332055a02604881261568e167888a9a1569d1a060a7ae33da3ad007e13e005967a0008ce601a9faa75080d2007937a174967a00583c632e858e80984a604a8d66339937a22d93720008956) (ReplayFast.packedGroup 6 0x43a818230c80160458d7232b8ce600785fa380856e4d9401f0458016060913235c8ce632b806a26f90ea30c820a0a28e0e27a801e31c8132606420b08289160f842eb30c806a26f8eea06083f243a80160458d720ba83d63318f1e0fb8dc601080b213e936a37f859e5098ec214341330a28eea35c8ce644c92023838b5627ca32204c89220bba26e64a428b3808dfe166858a25b931d060c06a1b489bd034ce0205a834626e406b060828a045801601a85f213584de0e98a2298c91362ff8cce20c80d10e9c016060828a01a85f230c811635c852214184de37083a6367924204686e1148c0160608c324be850720c8eea1c58fd901ac01606085ea37381160a28d723718c4247d893e30c893233186da44d806a2f792f501acbfa27a899e148806a96e8aea9f44183005811606086c240188520a28c324c7888a14186de34b485398c8851060c28a30c801604586ca1b08182210898e26789de1f5911e35582ea5838c9a25a85c66a3496b2fe8fce25a4d573c784fa44d41830a28016045818235ca83a3834183005811630c86ca37e86c2060801658a8115329ccc63704c9b5cb902e5ca49df33986c207e428b30c80160458d721f48e0237f896e27785e615c85e239b8dc60a28c9a3298a21326c5e600586de4908f9a0468cce57c428b30c801627785e204599ce39b857217987d23808dfe25b8a722d1828a2884b473ba9949277d60230c496f35c833e3319365148c522400849606a9dcd148dcbe68a9c6a01a8521214c85239a8e5e81b485381a8e6284546e33338515147e0161259f0d034c51e03481de6b0428b4218289082c20a3268dc9174c48a74b451b2f7a8b911bc2a28a042df21488566fb420b3559c69045c0160828d7e30c86e2146a7ee11b84da045917617487d23f88efe1b0818328881fa0ba4117082801635f8c321b8851a0d1935e0b781162778cae8b0a5a63f587d23d9a3ea44d41171b889de1b882de4d7820a0058d7e30c851a9fb846e136834632b896e60085d2a11847a404803600981821b7811511bcb461f4846d146cc3214689bd38ecd7e0d1a2c2969a94aa1a4dcb77981b281a46e330c80160828d7e13586e29fb847604fa4a68ad46e3005820a30c84d61b8855237289bd355dcfe0729d2d30cd3a22a6c6ca454452f2a68c3214b4ca72e19ac10a1c90a0228d4e455828633a4c9b07881ae7834afb6989a8e12b9a29222cafa326a06a2229bf9326c1d60789bcd30cc1da2a64afb73f888a6c243ef0218f450f5c3d60fb9f79277c9de81d8e2e81b49df38f8e6284a43ef0f583ed25be17a96989be1f491350fbc3ee6e6420b40182091e3dc8e74a8a9674f452f0799b090dbccc625b420b4c7820a0db852e17a89322ab86da2be913514bc9de0db80164da8f3614b89be1e392f9277c36e08293a217a89322ab89de2becf3638b81ce355842e7e7852680549df277900aa7649df62f9022632452f07790fd0dbc20a179836e15a852e1b8dc2626f436f0db85ae08285e614b87fe1b8452f08285e64e8436f08285e626f420b4c7820a14b8c9a082852e28885d20db49d338b891b7c39d32125a01523ce5da7c0452f4c7852e1b2820914bc20a2468cce20c852e23c977a3f748f320ca6a223c85ad246c20a0058cae9dfa17a454883296943e740ba8f10bac3e67dea5e681b420b08284e2246418306082ea7de491b4c4820b17e820a15a891a4e8903270989de440491b082856a4e89c2627448f334982c5082cafa08293690a2cff676e420b2be80160fc88f26919dba6909dce7869d9a40a8d6a0f49b3a784820a35681faa3e891a93c85920a286e5082cf427878ca671a849604a806e08248f3421801634e88f240e81b238e9d3923cccae23c8c31421c1aa2ff4c330e389162638c3140ec1aa74b4ffb7739d9a1259c690cdc3364894e533948ff93d1e65290343e30f8a3b52a6c3da6f343e30f88a993c1e01297c9d2d148c5227354ecf22d8a75394ce523b1dd2e0699e0d394c1d606f9c69358c0b649344fb13e97e50b7c2de4c143db0739cfd0f5d2f20f683d66ff41830ba81827b74d3b3d19c6a06d9b0934be9aa3854c9b14585f130cca0629c4bff3589cbd2bdcb7e8b147cb3ba980215b8fd914fcb7e3c1450b339a2210a3cb828f8401700586ca0a3436f8df8af65e84017005836e103836e14f828e00080164e8850a146458f642a932639436f0008bfe0d187ca0a3836e4e88c320058c9a42384264568eea16382c5326c7ca10a801530cc28e000913a6008d2e34e8f6a3d9a7011f2c36e14fc5fa00544ff9618ecd0fcc3f2409903a5e743f35d890225da436f0008bfe0a38016154855a70993a10a3c00200589be0a3836e0fc91fa454913a159a6a60eec7ca3c091850dbc28e00089be0058bfe153836e0ff85ea44e84fea4b436f0a380160008bfe26f836e15383ba438436f45480010a3c00226f80160a385ea179853e0cf8416423913a4549136394913e96ca612362a7d2013836e)) (q (ReplayFast.packedGroup 4 0x454411700783f601ac01e005806a16581329a78116060c67614e4117007801601a81329a781161a9a8f904cc01e005857a401931d045c01e005806a4ac884101ac01e100852d005c01e0058d3a01a83fa17e8d3a007801601a83fa28a8116454406b34e8016007806a6a69a4a33e8d0204c8182144a8fa0cd8692a54a9aa219a9ad060c1320078d3a005806a6a68cfe3408cfa02e95fe69286be0fb811aa6a8b564c7a95219d852a11081a2060828904cc01e34e801601a9a9a33e9a4aa2f81169a88d9a16e8a69045c6b2692406b34e84020074017045801e159834234e83fa4d780ba35b93a204585e224c85e600785661538132005836e01a4117045820a26f428b1a083c1082c1165809151060d2d26a34117007813206083e208281164e8420b08280ba7098eea15d83ee4c7420b02e857e6a986be218931d045c01e0f880ba06081321ac83be33f83ee045418300784020f8413304c80160078cf207e818248a801604c801e33c81fa34e86b29ae418300581320078cf232b820a3534133007840a0ff83e1045c3324c7406b2748aad007cc32045801601a818243a89be0fc801e0ba85fa17f84de3808dfe1f285722e1816a3d99ac267c92f9007c06a) (ReplayFast.packedGroup 1 0x3000801704c801e005806a15893a20458596060a69d04cc01e005806a1588116165a69ea2f86b2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,67223612),(1,14317174956040),(2,7017952859361398823),(3,26757124263),(4,14317711826952),(5,34418524732),(6,34426681015),(17,2003119425784651268),(23,22995090575),(25,3699591022661129),(28,2678759704513037),(29,8142874722520726),(39,20075359784997),(43,6489412817049899047),(51,15695472822345),(52,9024754859204267),(59,969752651428557492742),(61,2069500516304773218343),(63,25814925356),(70,26887663753),(71,32806906521),(72,8987709141763214),(78,7894516885405745),(80,27291900075),(90,105667),(91,8949360850666047),(101,18427031603725),(102,27694546063),(103,13238136807411797),(124,25816289325),(125,8812358572575),(126,17074301029544),(127,4620076147974144080),(128,13357128957589),(131,93843),(133,7085755747341444),(134,58820225),(136,17273598858895),(139,78469),(143,109189),(145,7507624615810182),(151,4583551327031820863),(153,41756302),(154,159987345389664694688725371972),(158,6414433838246534),(161,2153160792698064546441),(162,7825802248416935),(163,31730014875),(164,34393323535),(167,1921456566119264700936),(172,23376050819604),(173,30253619865),(175,6838640511356036),(176,566865534806482019595142283),(177,148),(181,57750661),(182,7895894081202784),(183,54625934),(184,28105611337),(185,19661703626254),(188,21381065870),(189,25543128214),(190,25543128206),(191,25543126158),(192,1792762621682010100868),(203,34279874207),(206,14315832778760),(212,193305),(213,20072003291652),(214,20079520534565),(215,11980299590700),(216,59091664),(217,34274623129),(222,15691170269828),(224,2292234983697579068),(225,13273317413793872),(226,31329723048),(227,16041757743241),(228,10351222040579590),(231,3573301278731210887),(232,8389854532038313),(234,3501244099297088644),(236,12530342776454),(237,6697561039654559),(238,34426684087),(246,23638073353),(249,8953893375754776),(252,15418976698920),(257,6363594879814129756),(271,10488934797694474),(273,10492233332577802),(274,2272956331818531495562),(275,17626477220583),(282,12805221734026),(283,17480567057563),(284,16103756617354),(285,16105367230090),(286,16105367754378),(288,9018898758523429),(291,31721608237),(294,16241463478317),(297,34418806921),(300,29497726644301),(319,32135797931),(320,2162239627404446094991),(322,16455281761451),(325,25950509608),(326,27971127444),(327,4185333081423501837),(335,33750620868),(336,2346201817042747686455),(355,15418980368950),(356,17626474049199),(361,8385998717784711),(372,7323855018547755),(379,20151465702444),(384,26267918565935),(385,12003921557465096),(386,4477021452532756),(387,23129511976),(389,56966798),(390,53827211),(392,34289608379),(394,16655125669522),(399,3970782161132406829),(403,1804116892665793037),(406,49114783),(407,4475466719465619486),(408,10915272581729305),(409,4581225233685725726),(411,4439367835580985011),(414,4439367835580989111),(417,25374692257869),(420,34426707155),(426,7190827280662558),(429,13214574509592),(447,34288006815),(448,22280832846357),(449,4457805617201508002),(450,1644936749319539417124),(451,310080955790626680631388362378),(453,128717),(454,4006951489216804523),(456,204605),(457,25550480554),(458,2051559161722549393579),(467,8670640303840903),(469,2237308258629996581),(475,62232621),(476,4474127651742712383),(483,8598475693651980),(489,52514953),(490,203),(491,215893),(492,8318657665518213),(496,6849983777409636924),(497,25954172462),(498,9024756341105327),(504,4512343407238729),(517,9016009993247269),(519,261619953289292855430646852),(529,32126883471),(530,17624188952269),(534,2355930439971835049626),(538,11406619798702596),(544,15696548434117),(545,14595962014340),(546,27963494460),(547,15696547383940),(548,13081841052814),(549,25855734900777),(556,15833180768905),(563,2310120247737564355755),(564,3026854291336740506632),(565,6836922118378628),(566,17622442811081),(570,179),(572,6696735035914285),(579,1903209356957479146116),(582,8174478674655277),(585,15970888681608),(588,45154860),(589,7259958248484879),(594,16386830994574),(595,1163698193149439382459524),(596,22831664241197),(598,84613),(599,7472856982415944),(600,1951464305409727229342733),(601,10281332988987913),(602,2356273065661845822635),(604,9023585662327356),(606,13414050599303216),(607,13238136261865001),(608,25546276491),(609,46226083),(610,16107917891220),(617,31730014915),(619,31730014916),(623,33344815233),(626,15420583092760),(627,8777843493670038),(629,11759150178274318),(633,300138674135202012910626620570),(635,8606200408653),(637,16383207118022),(638,14321487285390),(639,16383207119502),(640,16383207115918),(641,16383071587470),(644,6697835649908356),(645,17622441763021),(646,4186670920545378345),(647,2365585662922591349296),(649,44849467951),(651,2678969353654309),(656,2003121418784229903),(658,7591816991495995977),(665,30659676804),(672,16317849118379),(675,4406372993365559),(676,65389249),(678,34150122113),(679,62232261),(680,11970670340647444),(682,32935873173),(683,8385584908761133),(684,13484349277884950),(685,127701),(686,6768205724679711),(687,27968494750),(689,34279360187),(691,6795092920134543368),(692,558200063828146558086152),(701,33750622413),(702,14523474933805),(712,15419376679961),(714,1948551218563944980),(715,7261198177066560),(720,8776605868591748),(721,9024756205605065),(724,51207214),(728,8952115813512346),(729,4512340042358286),(731,295536007888346133676176406),(747,4264743769510448),(754,32808217284),(757,8317827496835117),(760,12393708111573072),(762,8744182524436),(769,6692529457093157),(772,17622442815696),(773,30256771280),(774,34418833609),(775,34418833616),(776,34425127632),(777,9019312977281072),(779,213885),(781,4187377981426866377),(782,67236577),(783,4511171138065453),(793,32677665966),(802,1551072688359951),(805,8812890987055),(807,6849948455055694381),(809,31871047845),(812,17075374762152),(819,8174203805136937),(821,13449243308617247),(822,55915673),(826,2153214836031031946372),(835,2310156276534583319723),(840,3284683118814965783),(841,23795670665),(846,37294140),(852,6784963125974176281),(854,33347178664),(856,8670640303837831),(857,7259959078181903),(864,34418830032),(865,7258858741051407),(868,14179598614031),(870,8953903049671208),(871,31871062732),(876,31734471363),(877,20493313791503),(885,41759374),(890,17548075163271),(891,1804118820301838858),(893,4620673727438872226),(900,34154060974),(901,16448965138058),(902,26349670917),(910,2365785303252466226831),(916,27954581564),(923,32140284588),(924,6633810855842585136),(926,8951010109701647),(928,31871060013),(934,17212950832818),(936,11127142649723436),(937,31871060127),(939,32128192679),(940,11161983304131684),(942,8953285381282468),(945,14312731080713),(946,33476156052),(947,30119663689),(953,8777913827689634),(955,4620287240226269261),(957,8314800881818126),(958,2001149307240846345),(961,8317828302141485),(965,6062590103148574),(966,6768205737049151),(967,62215845),(968,17624191783473),(969,1182775522128650346544),(970,12113722499086),(984,1182882445438931975706),(988,8847113526539938),(990,13449243308629559),(991,4620287241299982344),(997,27963232271),(1000,8744171510320),(1002,26222877745),(1003,8390129538368048),(1004,13449243308645438),(1005,7472507613669912),(1006,13770111906409),(1007,4402421487757451276),(1012,31730015949),(1013,17626477227246),(1014,17626477227198),(1015,17626477223102),(1016,17626476174526),(1017,17557085609150),(1022,5992632323955214),(1025,165),(1031,16808995925),(1037,4638406375825562782),(1039,16455824425693),(1040,2365695228162574212254),(1042,30118350929),(1049,61972685),(1050,203559),(1051,8739490763428382),(1052,1182883712692788157993),(1053,8741137873420353),(1056,207629),(1058,27971130564),(1060,15212554837677),(1061,32805857940),(1062,204565),(1063,17488066965569),(1064,215833),(1065,7895339352758337),(1066,211839),(1067,34274628767),(1068,8744176229965),(1070,31720032301),(1071,605636407631978352910398),(1072,9021516561817615),(1075,16309915047562),(1079,66945723),(1081,196407),(1082,30115186305),(1083,112799),(1084,211767),(1089,221999),(1090,34154072750),(1091,50687647),(1092,13449243308613151),(1093,29976777773),(1094,13449243309403679),(1096,215863),(1098,25550483114),(1102,16386971730492),(1104,16791219267629),(1105,62246572),(1106,222017),(1107,31730014922),(1108,34156429441),(1112,7754814358917828),(1113,49903282),(1114,4617890172271353901),(1116,1182540840989068910600),(1117,16311526184591),(1119,2292092597885236783),(1120,105147),(1122,211791),(1123,4582918419585228352),(1124,211),(1125,17078459981),(1126,11795575535083568),(1128,115354),(1129,30244114476),(1130,220001),(1132,2310249455769659924),(1133,7444104811786046486),(1134,7588219999861902358),(1135,108180),(1136,1182775521164025172502),(1137,3813221034576594379850),(1138,208745),(1139,215929),(1145,31871062700),(1146,8174891275718697),(1147,6556823552086183),(1148,64078549),(1149,16455824940206),(1151,4511425704497862283),(1152,16455825729186),(1153,10915890115400214),(1154,4475784621417913002),(1157,59087561),(1158,217969),(1159,6838365632402564),(1163,14311925769224),(1167,16386429344305),(1169,5769118764633455676),(1170,66974433),(1172,2310120247737570400922),(1174,605636407174237379393079),(1180,605636479971047367548990),(1181,8317819980651053),(1186,34555150513),(1189,15415754174504),(1190,6415121838533672),(1191,22588494409),(1193,16315023723145),(1197,8318019688487437),(1205,13484427409136176),(1207,1182847085213703763504),(1209,31734472397),(1210,3825926647516031552),(1213,8354806125139116),(1218,2851421384130754590),(1221,2310320024752775215),(1225,17070916944473),(1226,17626477228734),(1231,28507736741),(1232,16383072373902),(1233,14044990863981),(1234,4404724131723323),(1236,4618383304041723963),(1237,27431622765),(1238,16380783058595),(1239,62490254),(1240,17072550654041),(1243,17620139049040),(1244,17073763345061),(1245,1163855351607565386853508),(1248,62766766),(1249,3908425483557385),(1251,20080191621641),(1252,2189837756013632381605),(1254,9016003412645413),(1256,34150121601),(1261,30115183768),(1263,12393711334111312),(1264,34418826957),(1267,25549422222),(1275,17485003858112),(1277,52527753),(1278,8741144335536736),(1282,26199325980760),(1283,16383070518923),(1284,30108892200),(1289,4602202692570144429),(1290,27954536969),(1292,41759295),(1293,9021516563939408),(1294,4617890172271352356),(1295,3501490389229839492),(1296,1173031919768537760022040),(1304,63822508),(1306,17615851421741),(1311,12528191062582),(1322,23381431069204),(1323,62496963),(1325,17615036637741),(1327,6908254392180781),(1336,16247378249867),(1337,25144671897),(1343,45152300),(1345,3284753071892364824),(1347,2310107478105301047),(1365,17205012542613),(1374,7472853366646793),(1378,28507678796),(1382,10463783487561),(1396,29712021170),(1397,17209580414122),(1401,8811378329081483),(1402,7189178013208606),(1412,27832180383),(1414,62216355),(1419,16449771231375),(1429,34271477401),(1439,17482441619567),(1453,14594332738132),(1460,7258854982958095),(1470,3970782161132411556),(1471,16248978067501),(1472,17557086395582),(1473,8989294401258658),(1474,34276195990),(1475,16249383902893),(1476,64072345),(1477,16247378249883),(1478,8811239547181722),(1479,16176637894317),(1485,26267911220783),(1489,33743280836),(1491,115387),(1493,4582213068229726239),(1500,16383069216415),(1501,8744182524478),(1502,251),(1504,7470927055968287),(1506,15691842407049),(1510,2347211963526798688287),(1516,3356812040319299116),(1517,9024756203761868),(1518,23657996303),(1520,4295746325535816752),(1521,8812902018133),(1522,28672830777876),(1524,2310120247737564354731),(1530,32132127907),(1536,17626477228782),(1537,3500961729889246852),(1538,917894696594268122326148),(1539,3970641080187719812),(1540,25146777261),(1541,1644936749456436775433),(1542,2365785690005681306786),(1543,15420588350048),(1544,65923804),(1547,11840996295212),(1548,10915890115400217),(1554,17614097118756),(1555,8737565265909785),(1556,17626474049183),(1557,67224272),(1566,17281662946454),(1574,13449243309403695),(1575,8739903885602831),(1577,34284603067),(1579,34425663201),(1580,17556538488495),(1585,15419385610265),(1587,6633810855840750128),(1588,2364179410627099641865),(1590,8949636802314815),(1607,2346201810574659575327),(1610,22588232324),(1626,13421544243736),(1637,2365785690349556040866),(1640,16654587995195),(1646,17626460667534),(1647,17626474051231),(1650,9019316733245485),(1660,4367838968524921506),(1661,8178122433302569),(1663,11567326368388),(1664,34284602015),(1666,10492579216119851),(1667,25550470806),(1668,15349993791149),(1671,24607800986),(1675,17205013863071),(1684,25144679081),(1687,8139638313653380),(1690,67485376),(1693,10351839440555529),(1694,6768202503454263),(1696,23533540521),(1711,4367909822071391361),(1721,8390129547567212),(1723,34274631341),(1750,1755617073034107052073),(1753,7444245411029359130),(1757,4277449768890357914),(1758,14311925762056),(1759,17626477198519),(1761,4295601049061874729),(1764,17073763371081),(1765,4185614698131509797),(1768,196465),(1769,2180251026703606110732),(1770,2189638680840261421194),(1800,25953123990),(1802,2143575159334322085929),(1803,30256771201),(1804,17486886589134),(1808,4602273061310914210),(1826,14317174952473),(1828,1718687273780529347608),(1829,2356399801147989785762),(1832,10280714513697284),(1834,4620673727434933407),(1843,4616691562305559048),(1850,4186670233060135433),(1852,13237930111314505),(1862,16452052925583),(1885,3356811078247153182),(1892,31729226948),(1934,2143576213353649967630),(1940,307600202146726950854716348512),(1944,17068636567617),(1947,34276210354),(1949,61971139),(1953,4402421487757457456),(1966,2171499380147937171098),(1978,33484286660),(1979,31721605165),(2034,30115967007),(2059,13426109218841),(2061,1921998196476869644842),(2078,27827707019),(2100,112779),(2132,4295746327955415102),(2133,55918233),(2139,53839532),(2142,33347176104),(2153,26130198594107),(2158,9023998812868724),(2164,49888918),(2165,8741138678726721),(2166,16386971770940),(2167,13238136269205017),(2169,566865534806481813436712090),(2170,25543124622),(2172,15489718391438),(2174,1216004116748851499054230),(2175,32132126375),(2176,2309650081268142640),(2177,13904193068171),(2178,213845),(2179,4406374609231892),(2180,13353362459780),(2184,16454879108267),(2186,41757838),(2188,16935246204054),(2189,23932512403),(2190,25855734901833),(2191,217929),(2192,7753917499247748),(2194,55915668),(2196,16042568028337),(2197,27295045803),(2198,109215),(2199,203557),(2200,4259569428757516860),(2201,26486067365),(2205,199467),(2206,28506688165),(2207,59078292),(2209,33604335282),(2210,17626477200031),(2212,8354875116201114),(2213,4277449768890374298),(2215,115359),(2216,199463),(2217,59089049),(2219,204661),(2221,31863169707),(2222,15696548432516),(2224,8989020060222626),(2226,4511953607518947994),(2231,34418833624),(2233,16247379041997),(2234,9058839049895598),(2235,20075359783428),(2236,8670640300698771),(2239,26268053304887),(2240,32140282028),(2241,2310319824512790590),(2242,32936921749),(2246,17072546218113),(2247,13238136269221943),(2250,195405),(2251,49888921),(2252,66940575),(2253,171823),(2256,9023445001355853),(2258,128660),(2260,12599194104974),(2262,14177456163973),(2263,67224265),(2264,10351428197436934),(2265,16383207119558),(2266,12956661827803696),(2267,13449243309435966),(2268,26267918594622),(2269,6836922120737924),(2274,105119),(2279,13449243309436014),(2280,34426684063),(2281,1984368426289476630),(2282,17626476149947),(2283,17626476148383),(2289,109210),(2291,109243),(2295,67224280),(2299,13449243309407287),(2301,53821076),(2305,16383207118025),(2306,17556546614959),(2311,4602202692574348450),(2312,67224217),(2313,59093121),(2316,3523669570902053),(2317,8606197258825),(2320,8812267649719962),(2324,27827715723),(2327,13238137075853400),(2328,26268053304879),(2333,15489718126728),(2335,3500820990655270020),(2336,12956662094667823),(2338,13238136807418965),(2339,34275423922),(2340,34290909916),(2341,2310319753499799065),(2342,2310319755110411801),(2344,4512205833284116),(2345,105114),(2347,17063676541048),(2349,8741138678726681),(2350,17072536498296),(2351,2189946124224068679322),(2352,8949357888204312),(2353,13238136807402039),(2355,4222172021509673610),(2356,7895888303269919),(2361,8738252469104694),(2362,8951420285942868),(2366,8738251657244184),(2367,15696548432533),(2370,23666968621),(2372,24206461151821),(2373,150285),(2374,4512205824618004),(2375,10878110974494),(2376,57767572),(2377,14250881662618),(2382,13081846046381),(2384,16454074603663),(2387,49888915),(2389,496790094862269765913604),(2390,15969947823752),(2391,25550470798),(2393,185125),(2397,29712021162),(2401,112827),(2403,16454885153966),(2406,3735817413582200452),(2407,24206461153357),(2409,4620674419198098594),(2410,8953906156130998),(2411,67224277),(2413,2310108441118816336),(2417,7330466055092269),(2420,4265433515735120),(2423,17556679805063),(2429,78473),(2430,16655125669525),(2431,14316511207469),(2433,32140282060),(2436,16447756654218),(2437,31326309001),(2438,9023170136834159),(2439,31733162189),(2443,31328406153),(2446,7472301448931359),(2448,32123213455),(2450,31856088719),(2453,223),(2454,20072003291661),(2456,153),(2457,4619863103614787657),(2459,10351427123695110),(2461,2345768479916733255710),(2462,17486887374030),(2468,2346201177255962234911),(2469,22962928639502),(2471,12530342776463),(2473,16448428265639),(2475,15418974074944),(2477,15829951401609),(2481,16037454370953),(2482,15691170269833),(2485,20285677914628),(2487,65631907),(2488,8809174864835733),(2489,4041780437443705389),(2490,4475043133953179688),(2491,17626476148399),(2492,24206461151824),(2497,49903274),(2503,4295746327951757392),(2504,15969947570841),(2509,34418831565),(2510,59091652),(2513,25953123993),(2515,1996074744839826903172),(2519,48062111),(2520,10878110958104),(2521,61971140),(2522,30256766665),(2523,21),(2527,33347162275),(2529,4619016622739333179),(2530,1996074744839839223940),(2531,6977933679333511),(2533,133),(2534,17205419663021),(2535,6795940444041697372),(2536,26130203833901),(2539,17486880005263),(2541,25814915097),(2542,2346201392622937601567),(2544,16315023723157),(2545,17553723327163),(2546,605636534014242895994942),(2549,27295046827),(2550,13378874284209709),(2551,7469964986722334),(2553,17626474051247),(2554,57775764),(2556,3735818307338051204),(2558,4294124750164023974),(2560,16383071558791),(2562,17557083483823),(2565,8177645701632135),(2566,2069391371005626440216),(2567,63822540),(2572,11565310743172),(2574,62246604),(2576,31869474987),(2578,213),(2579,245),(2580,34275423914),(2581,17074301016232),(2582,2310249385299310100),(2583,16311525660298),(2584,16383072362119),(2585,4006810749039628455),(2586,16312200418959),(2587,17073757835401),(2589,4263160532193812),(2590,16311526184586),(2591,33347178691),(2593,8775229331034760),(2594,8811378329097355),(2596,4602414281189851326),(2597,18491455326724),(2600,49903267),(2602,20080728494117),(2604,16315023723140),(2608,31998188233),(2611,2364359765720039447053),(2612,14110350187659),(2614,3507191623460584470613),(2615,4618380412169231885),(2617,17070915895901),(2618,16383072345223),(2621,17475182051864),(2622,17488091906177),(2625,13449243309431870),(2626,617659327106520988812919962),(2627,7330463102278665),(2629,9023160460546601),(2630,49888910),(2631,2309649599555723305),(2634,53835412),(2638,64073941),(2640,15489719178436),(2642,17626476174523),(2644,4620674413153048202),(2646,17557083487415),(2648,17273598859435),(2649,34284612289),(2650,558200063828146558095894),(2652,59063956),(2653,34276195993),(2654,16105367754383),(2655,4584393820709372446),(2660,4617889892538796553),(2661,11840996278828),(2663,33330098216),(2664,17622442811593),(2666,22588495497),(2669,26267918593134),(2670,4620001234596689965),(2671,25146769049),(2676,5992631518648840),(2680,8174058293451307),(2681,9857677008317460)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30987,get4 s30987 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30987 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8497c90a0d02e1b186c242d86e22b4824e2cd82c608485963e795fa0378281165cede2a8a4a25b6921616596a92a8c3522cd8ede1b0908657b8aa256250873d78ede3aaa48a926923a30b8f9257a8da634696c65ae80de4118bd28b78c1e12990bd2b4c6e25288ffe52546e30c181f642d878a0948ede1b0a7960b182124218a7a2c6a51a1b895be5338bde485a4a634695862e880e62938ad26038a5a56950871b095aa530958a1758d1a48593f6356957a42150bf0e29c4942dcede0f990b65a097c659d50b70c183e65548ffe551502f1b1902e300a4b940bc6c640b947e42d831694750b70c5a7de3ffe76e9464b2f3ff8b2d423cd1e421dc1620c9bdd41ce0e21bea03140ec78659345330f1853132cc3c63aa8d1a8338cb282e45bb3e19c4d14cc5ba0df9f7e47ba6a69a79fe6823853277a501b47ba6a69a7901a7ff502b4059931406e0ca14c9e0130ccba22e089a91eed5c230c95310f2c3ca1eea99263450032a48c021b895965718fea8d7a5ae561a87656c4aa317590010f9d74e0f948938249c1e0749d550f2c7ba6e283ca6ec47bb6faa9927bc47b726684f11e7e2c28ea43e71ed87ba1e786ca1ed910e1ee86c22249c229d183e689684b29e58c4e31c932e4e592be5158b520b68ed20df992a0379bad1efcb1e2a847b71b2901a1ef875a9618bda0f9902a1b183061ed502b5b896ea5b997765b647b756e95be1ed95a9406e58623a95d1400cd1a3698d9b2918f25271c3065b947b75dd95c10f9c3e61ed879f114a705182c72618ca5210f9c3e618283229d192ca12c460b0c883e643786ca18246677618f8e763460b443a74689684b22d492ce4ae92a21e897764b144b31ee82020b143e71a6860a0f989c60f9860a1b090de0c3964e57e96f660c912249f97350f9c60a0f986c654e43e718290de199a5862f682ae92986c209483e61b7951e53395ce56595b24818b1212c91250f9c79e1b183e51e7c6c21e786c6533479f9618bda4c986c654795ce571879e41c4ab30c594a1199c6c6528460b1b2860a199a5868f388ea79b95d21d6830e59b965e5dd9665199c6c218282c68f388ea0849e6e1998d9a0c395f694695ed199cab2400830e19950030c3964a40496f12acd01a0c3a51a5b7900259043872ee901a0e1897d182c6c20b1a5860848bda1b188ea79b95d20f9875a2ac953654f860a54b4ab340aa51a532949e5468ab2572502b52595b65308ab25444fef3b68f5a3fb8eaa9e7a489404d8321e890e68fb4ab30948ab2446500360c87a2448927e8dc496f25b90163ff96f53fdc4be81a43770dd84f13e7d66a5bb897e57e4f9b3b79cf13ddd87a3f943770dd970e31f4f63408900a5bd41233138121067d4b254e8d1a0674667a5f901a1994f4717585c65c94f3737890bd3cae15a1bca0493b0cf4a47a4e6b3cc8f4a2c2800e397db967bd9e9e0f79b69383d02e408993d14ac7ce14a4dcf387a0a9372c7ee14e46ff54d8786546439b0e6857e725453b1bf853a42b49bb26389b909aca0e09a496b16189692d9d00a2d9439f09d839d36bc592a54470f362870d0b0c04a0b04d6f40992dd355d3924cf4d2f062816a6014cff3dda441326e50aa179eed30cc7a241c4bff40898cd224e69e0ec826e2244b6f4029941005c01681f49d73fa8015151c5468cd89d5271c30e59a448345a848250e46771da86750b9c25229e829a2c5889a46e8b6e42d89c60b94b872e097152dac3220ca95712cbcd1a9254b2b36aa2012b3c31e56f4abb0c7954929ac7fa4f34a3b4088bba502a7a128ad01607d4a230c7948909ac85e2c5889a09a44433fc844125dc93a2268a0e46d917a25d49df7339b25274c3d26ec498f40c898d234cb320388a3a23449bb6638ff2662498f4058ffe664486321895c63fc95c925bc8665bb49534059571248d02657345436368541245c6b655d48673fc96f1218d0163ff95cd1f8cffe1f843bf2939c390d4cbc20ef42830d482811b8c6e25714853115a0791f0c78275d47af02d80be88c479b0a68f611e5cbc60ac8b2a1eb8b6a4988f9d1b8d4a207d95951b6c56647d46b3550a2fe54a46831a097ba3ca468307981c20769af519ec57615ea91919dc79a1e596390cdc33666346632cb918d185c1d207b9d45167c59e07681e66c345ff578a6925d245eb17a9b0e06a9b3d17ac1ce06d9c6d167dd020739bd1166d5e20c194b9150c51215098f1144caba14445972938d160388ace88e453b990a55d14bcbe6470452b953943d148c0e25ac451369e9659143cede19845073aa958913ec312523444336987c1102cc2e869440319f86790fbca4636b92750f8c31252043d79f6a32a25443c30c794950efcbc656243a707281e26bd436f0759c650cdd6a607d995d0ccd44252142ef0c7a7610bacbd28748ae2305420b2f4861630541a30c7831251c41830c78312527413303780e6560411776981a6729406b01a81ea793406b06f81a675b401f0079ce206f9c61007c1a60759dd5) (ReplayFast.packedGroup 6 0x949815a2d997dd0eec31604c435f0c881310a6d82e04cd4fe0d78c1e0b182122fa84b20d78c1e53f82c608494aa882923a46ba23e3aa829a03f91a604c89323e68d525fb86ae540435f0b184b20a680fe2a4835e08c94f90d7c4b20a680fe2a4835e613437f084a3f50a6c29a12c435f8a784b104cc4b204c80fe0a6e29e998a99504cc4b253f852e3d7a9661f88bc241198564699a022a4a66224c83ba0d7947634894fa5368bee07d829a1e28ede53a8a5a04c94ed0d7c4b26808a9261384b241183ba680835e0c196050d7c4b253fa9661f88eaa411a3de2b78bd224ca1de946923608490f20b38ba63f6875a1f4850e0d7837e1b0860d14bc4b2998a9664118bd29f198561f891a66808a9224c94de5ff960a09281f60ee97f25f58a5a3b7852e5fd43cb3b083c912cc4b29ed8dcd12ce66253d86ca61189320c1962212c910e89697fa5f887e253f8ede3aa8bc23d7a51a922821248ea3f630b981e3e444b39ed934e12c4dcf99894f532cde7a3e39e71309cbba9f24c1fa1287e33098c1e60d80fe1f8a29e58747e332c984230798362a4983a46994fe3d6893207d958a1f8982a296a2a65e04cb3307983630980fe680a6625e0961d309cc1e60d8bd20c490ee5874c1f998832253c486316c88622194bafa6e8bae7d584a27b54baf12484c68154b2f3888e2e8574ad371283ce7f34ab338c8e267d19fc60f39c3d2a8ce1e389a18d277e61a832a1b2399a199272c9ca828a0b2389a0b5272c9ca3928e3282f49cb373a0a5219e71e3908e5a868486338d8e66864484338f8e56868429f73a9c2a0a79b7920dc83671684ce76b483713184c271e47cf1219c862a59cdd1eec4b61279e7e2a59fe91e6c94226c4787133a0c51c2c55a155935d1bfc5ce2eb46e36ea84f11a6c30621845e30ab873116fe46237885c64b545979db82b114cc5c63788bfd14ac24ea7945239989499145ca523cd44a72949259101cc260f9c9de06e81d272043b7998a4b90e2cda6101a59d0e1deba11e435303ea8150b9cbce30542833fc9939094d79a5ba422381786fa7ff41330b9a3a5036c6ca04ca29e03686c2a6786c603682226798322571422304c828204ca7961b186c289680da0e1910e0f9822220c87c61f385be4069f8a0df99060c89535088e38a0d4936244383e6210a91a178a8320948f5e088838a0c8990667a901262d438b56e95ca27286fe93e9271088e1d22c18b022b8a91a953910e8a28fe23d98222950862a9e2904a9e1438704ca7961b186c2036910e0f9883620fa91aa0c82520e185d603783226f4945651499061e1852a62d438754d92c64b0852a1bf8532546425364c832255340db04ca29e03681328e2910e0f98252145a25a1b0a7965e597425e797524cd933a5e18bb214a8a3e5cc917e1e197aa1f5970a64a859d094c13209482833faa3a2454425304ca38a036a7960f98d1a1b1a25a0f1910e17582520a080de0ed8a5229199c10a0d53a56f95b22728bb2543425309483860a042530e19551036c1328a7901604c86c289680da1b1910e09483225cf97923b7901d094d4b23ff94c1036c1328a780da04ca38a0f1910e0f986c69e59016346825203785d60e183b62948a4663e8b2e8e899c50e1c5d60f1a25a20d8386a46a1d2282904aa0c8ae29d3425334683c603785d60a083b629482510a0c5d603783c620d883e953a91aa0c83220a082532919925036c132443a38a0f986c60f1a25a4d889ca0948f5e40583529e58d1a17583860ed80da1298832178a91a8748ae22c08b060e2a5423f8a4c296d87ba545438b0e2a18d129cd1a2108cb21d687d68c195b50edc3b620ca91a874a8322b88aee2c08b0670e9c4a29ba17a9df817625343b782ba0baa1b9be90e1c3c6896883620f904e953a91a874a8322b88b020a08386828838b9e28d590e1c8368748b06a46a54e20f83c60a8910e29ba5420cb8fe60ed8b7e3d982220b3862a19098161c29b590a0dbde6f6a17a9dfa59a29b4253549838655241331a68131067c19e0c889c5067cab256f4133a12819e1b1a4e692b819e40b86c61b082522f482823faa2de307a35e1298ade0e2813257d949e219852241b85d66ff9bde3e0883271198223f641331b0a35e0f98306553878a04c42831b186c240b819e094828257d949e03785d616593f6356906e712883e6f745972f492168d7a76a5af90465b38fa25bc42830f986c6067902e09483062f486c255395ae1e28132485a35e9da959241195a21e695c904cd4ca17593f604c8d5a4239581094e4b656e419f1b1819e094901654e830659a42530678fea40b86c61b083e609490165b9968257e94a22f4a2de30784a603785d6346838a6f78832178903a70542531b1902e0678ede09483063fa86c20b1821240595be53395b24008bd2307a35e3468a7a2c68a5a2829586a5a95a5067c6c61b08282067966a597a76e165419f0a086c60c1819d165ceaa52a929a882923a225419f1b0953a54b819e0b1923a)) (q (ReplayFast.packedGroup 6 0x3ed92c50b6c05205a8122013a42200c80422f488da0438c6a3139c3a7038a5a3e38dc2714405305a8122013a42200c80422f488da0438c4e317853a351821a31c8ed2213a1b6715a1822318729013c04e0488c4e31a83ba370404f048853a05a8c6a36c804ea1f8a5e11c8abe52ba2ea0ba404f086881a14e90520488db231c8c4e3b4816a30d805201393fe5008da625798a684e873e4e9404f0488db2086881a14e90520148fea629804e086853a21382da1cf8da6898a10e21794450b6c53a4eea4364ec4053313812205a8c360868c7214e8ed250884ee50793f2345a12e1cf98a64ea404f0488c0214e8032014804e010946650881f68a79309086c12205a884e31a8c4e08693e651280da03fa16e37494224d581520fb9d5e297885e500421b08682da0df80da03f8daa31a8c4e371812236c84ee03680fe1de81523e09d350dfc1220368c6a3138dc636c84ee03f853a05a8fea0df870a0fb8a5e4ff437f0488c023aa81f68a792fd0b6c21a14e92ea4f7421b0868c7214e8c4e3b4803231a837e14193ca37080da03f84b20b64507048816a31a8c4e2f38db22968dc603693ed0dfc1220ee837e086812231c853a3138ed231a93ca37080da4119346870437f086853a3fa837e405941d0dfc6ae048421b2558c7214e8c4e3b4803231a8dc20df847208680da03f84b34d1a13a76084b212d837a179a0c111ccc4e31a8dc2048816a2158a5e87c94ae15c858a123437f313895631a8dc20488c7214e8ed205a884e0b6821a369a47630d8faa85e842e83042db3138c6a3708c7214e8ed201380da03f934611ca13a814849e760421b14e93de4f4a4364f1412304882da4f9853a4f793d23aa837e08693c913bc53a141941d134c6862ff42db0ca82d90dfcc6a3139e763718d96255860e13b837e31c853a3138ed23178d4604890628c6a1b67638fba0f1884e8608c8e11f8d164f18dee28b85da04a9f6283384d281644ef3138c5e14e8d4604890620b684ee8c6837e0b7895e75e81da88044ef2ec8bba512437f0b6853a048a31a4f7a8e64ff85da0c9a91e4b186ce4cc42db0df9e7614e81228c693da17694560b68c723138ed2418a0ce0df8c6a3178dc6135860e48293fa86d437f506853a51582da5178122086e31a31c8c4e3b48c6a37090623bb4123048821a14e94560b680da31c8c4e3b4816a31a8c5e0df8dc62698a56794437f048821a14e94560b680da03f8c723138ed231a941a3748152760421b51780da36a80fd048c0da31a8c4e371852e086853a048904e85b93461de42df345895d048c0da31a8c4e371852e08680fe05a81222698ac62828a5636a853a0b794460df93b90b7cbba2c98be24768c2e9e886fe4e941230368c6a3138dc614b821a4d1877a04882de52ba64220f848d048c0da0138c6a3138dc605a8c7a13b848e11c8122062850d13bca7608680da31a8c4e371803214b93461de853a2138c5e20e84b20de93725e2a55a9c8a1d213b477b03680fe313803231a804e761a13e12c849e12d837a815a4ce831470b14e884e511877a507452f086852e51b944a14e946603680fe05a803231a8c5e313904e37187821738a529bc91e2486877e2698a563519402345a48282e8b52179870a0de8bad1e0cc6a3138dc61e0452f03680fe31a8c4e371852e1e0c15279d942114bc0da31a8c4e371853a51980fe05a8032014804e01085ce1df89a62959402345852e0c5a9764c2477f03680fe1738c6a3138dc64d59d8620f9d111dec1526e9472b0c792ad13ac4ea67246df1d69b7e3c646af4f0816914ec6ae14ea6621b292aa8a7832a4af46af14ea6621b2996a4aa453b14e8bd2924853a2f4816a2fd86ae0a8a5862d846af1b2831e80b460f05a884e2158bde458453b1b2831e631452f0c892ba4ab92ca2f08b29143e66213bdfca2c8929113ad4b6a339d1d12cc0fe31a804e0c69eee1c28471123c48e13a80fd0eec16a2138856a50437f2c48a390d7cba22e08a6226a431b13b90ba03f429b0a6963661f878261c429b0a6877a647429b5a1877e59c41331d9876259440ff03f81320c8a6620ee829a0a8a3c61f8835e04c893254094fa1f594fe14e8eaa5378f5e294838a883837e53a40ff99881320d780fe0c8950103fc1322ad87e22c494fe1b280fe0c9831a51d82a2372a4a653794ea1cf9349129cf6e0ab8bfa92387361fa87290d7cc1e0d783bb03f832a04c438b2c48bb20e2435f0ee835e44381321a88f150d7c50e47590aa12c893214b835e14391de47384b23b8813224c94fe0c8947692286de589435f53f84a69d1850e47590aa12c8ee224c989a8e78dda0d794d65dc8dde53b452f44694fd143c93204ca6f2294813112cc4a604c835e536a74614344a704c8b122ec893212997d629483162f8960647582a242aa4625eb87c612c44a753f8f5a1298ee204c8b122ec893229483162f88c2658291d65ec82a242aa5263de97f5129cee204c8b122ec8932129450f0c5960512ce91a) (ReplayFast.packedGroup 6 0x6e2491b72d81aa76d478b8cb856a375477324687725a7878a63a491b1dc99191f4d0061f484f21f480da20c891a1b08ed20c647d33ae80da2f3a2de2b58ade3a08cc61f48fee3f647d30368bfa20c87d239b87d93dadc6671a84867184e833a08c9a3da8fd53fbcba64684f9f27689692becf9e2be84b61309a59080c7ee08082c53f8e3324ed4fdf2e68d621b640d72e68b9205180d53efcfbe68a9a3212e9a213efcfbe4ad9a8d3efc4b61339aa93eec1460154fb72e48b7626a44933ed9ec213084913e7cf9e2be42df0b7849e122a06d3edc8f212784913ead4be12284b68034fa352f84867374e577398e5674c449323c9cda1249c9d3e7da2212a9a192abe06a1309ee5174e012174a069139caae139849e1249cb13e6c0da460876d3dfddde7768e327754f7b9b9819d3dcdf2675384c283f4ec33928e323b0498368389821f14f6335f8e813cdc95a0de4be335f8be1035caee2b98a8a0354f1715383193c4dd6a127a0413bdc2c692980821b64eef3b982c5383cbde3834ee7331808e0de4ed315685f1246cfe262b8fdd010c91aa7880413b0dd7e84d84c27d44e7b39e96d605996513aec76e0364e6f050871a38f4e5b6f889771339b05207c81e3c48975395c4867434e3f0508b6647f8469010c042739483720d8ef51e1c0161e19d1d38ec77e8bc80552ffc1362ff4c2b1258c29193c496193438b4088389134d02213445bf3fc85bd0e9ca0a0e941cb06f81c92a8ce222a84cff2f08fed01fc07e8bb43770d1837503fc17a03f47db94284e1189c7daa2886ae1cb8cfe1898685383c6da0b449772f989750eac3420ea44f37bb84f137dcb7e5754d930f49b9d359cd6636496d1361cd8624d9479035c0d60154ddf1b987da44a45bb3df8dde16e9c55377cf823e39c510cec36e0ce8dde0729b35351c36e00181ca0e99b350dbcd460db465308e8226015404f089823a013462b18a8651136cbae1364def75a84ba74244ff15684fd377c3a650a83390e9d42a0e9437733983750a1ccb60a14daf3858dad374c72aa524dcf1c28fe5072c1ca06c9b05351c1be351436fa4381ee0db4dcb0c795a930ac06e30a4dc700290c530ac12a065907e41ea25e89d9ca230a844536fc99e4944dbb3c0869536ccd2e2354d531caa4090c9d4960c996d9353c0620d54d4750aa90e0699d09348ccc63a049cb3318c99219c7c60bc486327288623938865273c81a27345e7341868511fc47e1794c9b11fa301214c47e58644a711f84a503fc85203f4c8f11f8c991b8c6e203f4c7f94e80fd1edc7b603f40db03680fd31ec47e4514c7311fa6c931ad42603f4c5f11f9461313da5203f4c376a080fd20ec83a03f4c2711f9b75307da2e03f4bff11f90cd2fbd71e03f4beb11f97d12f8c47e4794bd73ae80fd2ecc47e4bd4a1311f8a112ebc47ea174b7311f8e6d2dbc47e58b4b6711fa9612d8e7fa03f414311f81412d4d09203f4b2b60480fd2c8c47e9b14ac768480fd2afc47e9904a9711fa26529dc47e8954a3b36e80fd137c4de03f43730dc80fd136c4da03f44d713580fd116c45a03f446311880fd115c45603f436b0da80fd0dec47e0de45f311f85f111ac47e11a45f711f85f511dc47e11d44f313c80fd279cdbe03f44e313880fd177c5de03f445311480fd117c45e03f463f18f96fa03f403300c80fd091c246425413f04f82d11f3c7ce73e848673447cf12d849e7f747bb1ee84b61219b011eedb061279bb51e3d1421ee9e861e3848a7a08a9680347bb1ee87ce3ef400b8a880090ddcd8a1a1403300c8375269c0329fc498700ca5991e7c0321e7439b00c8399257c03238e43ab00c83a9253c032969493300c894d235c032235430300c8301236c032665485700c89e5213c03272a483b00c99f1206c0323b9470f00c870d205c03260247e300c8df51c1c0321c147d700c98191f1c0328dd420300c82011e0c032879424700c82451dfc03248742bf00c82bd1dec032907472b00ca2c11c2c0325c146ff00ca2411b6c03288446af00c8f711a1c03231f405700c805519dc0da03fa50a20f84b312ca02673d84c27b54597882859511ccbd611c84c61339ca5183d6da07d99d9179c0fe0c6a6127bb42c300c8bde0b0453b22d8d4d14be8fa126450f19da7ba5a942830a090222db450733e86d913be81a56f44e77b484c273b42830a0993512cc4b2124939912cdf1a1279cb5126c49a7c69cb61339f55126c49a205a13d126c4c61309d8511cdf3a1309d690fbcb722e382c90eece0e40a99350dfcf620c3a8f50baca322918a5266d42df7fc9ce612da0150b6cf6e9b7421b0d1833e261a50a03f416b139849a03f41239e680fd043cc4296340536bb80fd013c0320d1a47d010c4c27b24033a12821a00c902600c821a14e9e6100cc16a048804e90880320108bd2236810e3138c5e14e8d4601482ea0df80e20b69c4a0b794650dfc04e05a81222f488da14e895e4ff42db01482ea29380e20b642eb0138122908853a))) (q (q (ReplayFast.packedGroup 6 0x2024a23036998d284c0da65f49d70369895271c0da66149bf03698e525ec2ae2fa4973464a6568b248f32d58b411f7c7460d5478724983811cbc0da41884ea1e18f1e51a41070418381184d2160e042bb0ae87de184872d236c93e20fe4060e048336fe9c121bb922d20ac9d68444777293a6651a6c48e32987d90e0c69a1dda29e0e04817036905a00047bf36983551a6c69a0c488311ddc32a1a6453f20e853d1a6c0da1a683820c8a662556469b036a29e5a2a6620c19559187c7420d542d71f9a8a21f982ae3078c7e2d48b9e18782d61a688150e0c0da65188da0e099220808382648877619698f51ddc0da66c99461dd99ae66c87be20a99a91efc7be1b5957d1efc0da23c4383036994623680da0e099b21efa6623f847bf03699ae1ba994620fa1561b587be66a496f1cfa1a6170897923cc31e651438320f83821b599a90e0c0da20f99460e088db0c496ad0e0c0da651876a3e986ea855838266b483f03699460c7957d20ce662288482b0a897768f199a50e0d9a666c99221cf83811efd92263d8a8e669479f0369062000459b03685991c7c4561f643030a883011b2c57e05a469b05c8456881469303688f119dc0da99894b20c79739133c4ce38a8355191e662547462319187da3c184f103ac0daa1380e9181cbfa1a48fd68a48729163d9be1fb879e42b43f31ea8a0503ac0ea4e8413f03693b503dc0da9ab40eb03689d60fc8f863e08f2219d89be03a8d423fa90ea34d8d2a2368eae20a8f4e1a9902204f87ea18880f66af9fd104fc6a63ab813e23a9c4104fc0da20080f68e2813d0fcc0da0fc89d620a8b6a66043f303686d626f424f888831904fd7b67f440eb03689be1b580da26f86d2036813e03689d620a99823e08f8a55a83f265180ea2cc89be19d8f4e1a9858e093a93a425a76e18187bd19dc0da26f8eea2758fea2d18f522d786d20fc882a19d99466608d1e3e080da55a994603a811a7114677036813f4088b69036d07a036867604f86ca4379151036d006036849a20f867719d80da2f4a4221a6871e3ae87d396182811c7d0063b2469b2a487d21a64677401871e1f48a92908869a19d471f1b18eba2f7813e0aba5225558f6e2a686c63ae8bde04f82ae94895561c786321c9471f04f9006036871e20c848120fcf9a04f46c740183191b0c9720d5469b8a7869a25b461b7619e720699c5113bde3678c8e2e78a43bb37da58504fc6c204f437f3488f1e35d8d7a44591922ea413f284813e331907d04fc13e1f68a123ae80da0a0c61a2eb413f2848eba2f780da0a0813e2eb428320f828212c80d90a0ca123ae82820eea6622f790ee0df43bb998883e8e889d63de80d90a0c9d603684ee1d0828220c83b913bc9d62848eba03686c68e289c613b43bb42483b9284d08699880da37b883240189d60b1831a08e8a123de4def036883e4018499133c4ce3fd9d2d133c4ce37b4e2b82984b675a48432108e293b2c49a0364bbf251a88917fc5fe5d5902d124c54220284912ace9d206f8ff9283c2aaa34489b6e18ab20a74267099856a95340af32483d202b485f242a62e9858eca356481f283893a2268a7a2ef885e207477f1fd877d414cfca349d07a414435774d8356076a0710d5c35674d82c606a8d2678550bb8a781990d5dc020739d35002c06200290c60d54aab22d8aa92abd07a41844ab9718aae12a84b672945e72ba85e542dd97e0c8a66255b50975ad996d2e0cb822e682ae38f5013231a04d3ebe2caa2c4dbb1ca8db93c8d09626f48433eb8e622104e2b3c8a1b286a8e2a82e479f362879d3c8cf228318e1e393a0c93c4e15a208a1213c1ccbe3d847874048785128cf063c484ce1289ce1427dcb60739b89425d3a2424cfea5de932931cc41a31c508f6b9923e6a88e1e6ab507b41e883e421d00613c507f3cd80d925dc4b66c744bb12e897541ec0da3aea4a60ab883e0b182aa1908c8d3dacf6a772849e7794e577fb849e74242df0b78e55136cbde0b4a5860aa84d938dd7c238d8e4e38aa16138dce36857506f0c9a63a65b50577249485413c3220ca94b9179cae62a185e5412dd6a7598e1e75b50470ca96e540ec42607c4e3738da1690c9c3265a5502f99d95dd40ad02a3928e327d4502b7ce8e1e7cf47d341187d1215c2ae2f788550b2c6da0b2501b1ca8fe5404d01212f84b684f501376184ba7505003156970241848171f188153cfcf3e4184dbb0348fd51dfc77e36e4fff160858aa2449bb1df8695263c75aa568f19138c4e223384f1254c95255b48f326e898e427449312488f1371cdc62594d930cf834605a4c073648c053eadd527528e1e7534aaf2ab9d09269c9a6a00805508bc22e3834fa33ea8fa13fbcc4611d4d531faa851119c3461198d510f7c3de7a54f731ca8fd53b4c34269787813a0ce827db83ce6f14e830fa83d26e34d933649fae0f39c15364c3ea3644c077c89ea60f79b71131cf7230184ce1319c9d301cc067c0452f415852d39bdf4e7ad83de) (ReplayFast.packedGroup 6 0x147d07e1d08ec9143d0c279544e73bc8d250a6c2ae1cd413304c850e0a641331f081320a6439b15d83990f2cbfa0f244cb0da805d125c6520b2440f1ea89a9085e096231a0a1079d13a1b040431328041019c99e1f4404317c8042401840e0698ff9010c5f21a5840e010900638681e6992877a13d856245884e607c83c60198496085a00e69d8caa9b540670549f067a8806610a851d1dec5f607945f307985f271a877a15885f51dec1e617c9c6a0109d2a4019c9a32a840e3869cbe0f385f62db84f674ea6d669d469740184ca0c6448b1058489103c4caa7481e610381f117cc15a34e44cb07985f61558d39010c1e607c8042132840e0c644cb07981f20f180420d585f6153855a15584ca17c81a674e9cbe3688e1e74c8416726868b018804517cc1e607c80420d5883678684163879e11132c1e607c80420d59b0a70184ca6db84163879bfd12fcec66fe413f02482c5010e84a330813e89e88822668f620e081e697fa9d22328c7a8948041085df6a1259cbd04fc13e266868904fc68a330813e326a8c104fccc2326868a17c82a60aa8876330813e30084be0cf837a085a8861e744bf17c82aa0ab8bae2e38b9a33089a212f887697f88522ab8eba1b688f23ba874e2ac45f333089a20d4897104fccc21a289a204f83532e58b8a2e98c2504fc3521a289a212f81e625c88763308b9a2e382aa0a982a221486da08592165b28aae3ae88f23baa8865c0813e1d385f2157a78d0d4c68a26884be079835221d89922688cc22ec88523d891462ab8eba35d88f23ba89722e682aa0a986da085874e3558ffa97f89c2139435326888762648cc20798b4a07c8bb22148f6235d83521b689710d4c1e60d4841628ca5fd1a2e7c20b144bfa68800112bc92a0e0448b32e8f350f6ccc23d843cb3db82ae36f41e70f281e60f643cb6f39b0a0f284ae12283566db8f1e6ee43cb6f384be6c2435f6f49d020699de9017c2c60d7808208ca832017413f439830a567405f0b1823201783ca04f459f1de8a050f2c2c608c835e020821aa6a88d50ecde0206a9d1d0d7c35e1a0977a017821a0b1822608c864208e8d2e13c87da45d89820ae83b21b980ea0f2904d11bc4f2a1a87d90eecfe61a585410ecc2c603183b2013868a0ee435f0b18232017813d046d7023ae405f468900613c805e2f4a66208682c602086da02c859e04680ba1f68d7e2e6895a0ab8bf22e984e2a0e87a60d78c1a2978d2638186a611b85a91e9e66249286e623a8de90d7c7a6017411b998899a0d78119167cfee305405f46882aa08682c60178651061c57a1a0405f4688b9a25682ae2f48bf22e9900613887da13ca6628a786820178846160859e0618cae47a85fe492a95a1b9418708691a2256802240187da2e682ae2f48bf22e984e21a0858216788468a7805e13c82aa0b181868b7895e2b7854218c89b9061c7da2fc84e21a08582061884613c8d7e0868ee61128fe62d38d253fbcb4a0464ee7977881a349495b0ab82aa0b18c8e2568ee60de8fee1234cdf33783d29554eaf1ca8ead470cfd63698f89413d04e44d831e53141a3068859946ecf8a1d08f052d1c3062d151b7231838146bc36a1b951a713ca8421f640fb03e8381463c65218c8de9461c47a0c6489f227838145fe6621b947df36a87dd45ecb4a0e0516ba688381458c58a15c87d930ce29e4b981990a3cbfa0a38c3228e8aae1ca88f22c2515b19f8f321b950b70c18be9036c0da42d503b036903941bc0da41b44930368491415c0da41550030369001413c0da413432703683253d1c0da3d1498f036898d1dcc0da1dc4fff0368ffd254c0da2544917036891514bc0da14b4f3f0368f3d377c0da377450f036850d1b7c0da1b7429b0368299144c0da1444543036854117fc0da17f46b303686b1198c0da198433703683350ccc0da0cc446f036846d1aac0da1aa413b03681391adc0da1ad515703693ed3c6c0da3c65043036904140dc0da40d4b6f0368b6d454c0da9ba4b230368b21451c0da69a513f036a63944dc0da5d85133036932107cc0da07c45fb03685f917dc0da17d512b03698f1449c0da63b51230369759447c0da5a3510f0369955440c0da63750ff036995143cc0da62050ef036956143ac0da5a450e70369961438c0da65e50df0369565433c0da63850cb036996d42fc0da65c5097036996541fc0da660507b0369975418c0da662505f0369959416c0da578502f036975d408c0da5d94ff703697693f8c0da5db4fd7036955d3e6c0da55b4f8b03695713e0c0da55a4f5303695293d3c0da55d4f2303694b93c1c0da5504ecb03699153aec0da4164eaf036905d38ac0da4fa4df70369991203c0da2034807036880537bc0da6244d7b0369885348c0da6224ca7036985d31fc0da5424c1f036988d2fac0da5a74b6b03696992d7c0da5964b5303696952d1c0da59c4b4303696392a6c0da5a84a9303696a52a3c0da52146e703686e5204c0da20448030368801202c0da)) (q (ReplayFast.packedGroup 6 0x3909af1355c6da3ee496b22980fa0e58e190e8cbfa200896a0e78d560e8870a579422b3ae8ff900ec03a08a82c93fece1221047ef1fb83e13fbd4ce1cf8f213f7cd1e0399bf26ff86fa6f14e570668e553abc81a3ab4f7f206872a3494f6b34b8eb93d1cf8a0c18a99068e29e0684f3799881a11f1c2429f0426f0208d29013c7c6874826e0134f073d187c53a9c0ea3c180010bec7c609c82a235f82fa062a9791f1e1d208e827291487c60cf831a31b8c523a942738a780ea3da8f468e2a1d209c82ea29b8f3617e85f65dea7060f8836a0c6a83aa0791f697e811a9e14f378e2a29e29b82ea3daa1d209ba32e0a88f360bea29e03a85725de811a4db4f6b3d1a38a1f6848e1db84c93d1e1d209b804ea464f37020810a10485de1db84713c1c8ca1bb9e0674881a66fd4ee720c84be0d78ceb1bc801d2bdc33e2148319228ca32294990114fcb9614fa295046c11a2ab453f2e78b963ae8f662ab8af629c853e2284af72e597462bd8092330883a22388f233a8e393b2c2ea29b8005228caae3ae8ad287e453f23788a214f4ec780e9ed66f29f720f38a2d392c34a0d1a8a20f8935239286f21bba005392c34a0d1a8a20f890724d44d432918a5250546c322486ee1b047733458771322d17a2ce888d306de4e7918e1e7924b8b72b81ce6e04b2b116872a3ff465b2288c1a12b452727a8a7109ec27a2c240333108c4a279803110bc08256643670d983e10ffc65a0f843bf304917a03883bd0e9ca8a2e48b9a3508055072cb2a0f841c717685c643c400b0718a0a00281ca29183a671f81e277f85fa17d84120f1842e76c9e5e3928c9279a864e1358f7d0e9c00a0728e423898e320e99e5a77e83fb10b85f90e9ce323908a0a293800a0728a460e985fa0779c650e9c3c60e99df624284222e29dee1f69d963d88a2d0e9c3c617d83fa10484d610b8f7e76a9c761499dc5002ca0a07581be0db806a17e85f63898e320f19c7a71d84d613783fe0079c5a0029c5d072cec63898e320e981b20729b1e6c685fa17d84d613783fe0f18e6a6be8c8a6bf43a738c8e260e98a466cd9af66d39b4a17e85f613584de0ff83c639a9b2a6cb85271498c293b1db2206c9b5139bd0f21cf98a139adb0206c9b31396c3e212f922e68186fa2eaa7d66f0464701a80e2230873e5698de619148c343b8de631f435f230835d395c92a41088c938fc88e38ec8a20e04ae32b88b022474e1b0e0878610d8b3e4cf4deb339853936fc75a1bc885fa1483e10a1c2862174daf2f4917a3054b471cf83e12aeda3e68e8e3e3da43e30f8831e2ae8b460f84da32dea7e92d1e29e2d14abb0f883222ae4d93249916935dcb3ea4e4d5b45e89263054d573c08bfa38e49fb24f89f90e6c72a0e643e399883e2355a29e2ae4d570ca8f05350c4560514abb3b2a6622ae4d3f2278a0134dcad234cc89e0e04b17062a3512b7cd6204249fb22789f925bcade73a47631d8896d207cb162074d2f154900134acb8e3f74cbb78e8785235c8d63e040ef0fa80ed088c22281f46671999d41309c01a36b418715381850d4cb7e0d44bbf2f78bbd1eec7ba01046df1b781312e0cb8e2e048b71768f45044c8b60444a7322d8a71220c8b6220488f22d888d221c8b6221492f22d8d590e0c92e0e0491f247838121ec87a0e04a57295838123ec8fa0e048ff23f838121bc86e0e0487721d8381240c9020e048ef23b8381239c8e60e048e32388381237c8de0e041030408381306cd320e0487321c838121fc87e0e04b8b34f83812dbcd2a0e04b5734d8381242c90a0e048f723d8381244c9120e0490724183812cfcb3e0e048a72298381228c8a20e04ad32d583811d1c3c639a45174028515183c0ea18340333648031094c0ea09443e30f88f051b8cc8e1b8439b0d08399172c0521fa87462b485ca40ea0612b4c7460104a631f68d7e13c49d339b8ad20fa89d10bcc9860bc49673508381093d1f609349272988381232dd56a379e35230c8c26c381b26cf48c306f81d671b435f7899d460699c11074c35e0699e2e7679dbe78a81d2259435f7279cc2752938e074e56602b41bb0d788c206e81d271b48c36c381ae6cf48bf8c282cd19be30a0b145d340a83d27ee8e1e7ef44b719c866d121c5d239584b61219ce1085c9260e088c222f82166f648bf22f88ca6f548c324988c20e04b5b22f88c600148c38289bde230a09912ec4ba01043270c9913e9344b4b266a8b1127c926127838103cc0f208b4adf2b78f4a7d04adf0f38f4a7f0449f0108ab2260849e80d4ab32aca115297ca5e8454ab3759849e80f4a5f7cd84c275949c31ce804125dcec25bf44bb39684ba25d49bb07181de720498f10481f1260dd5a6c59d6624991b525cca5e0e0495b11687d924ac98e04c48d756f873e55248474378322432483703d831241146c36fda05e0749d21147c6c214747d32d683811f0cbea0c38f991e9c742418477b44c931a1cf93351b0c73a1d199351a5c3c601745f330d805d) (ReplayFast.packedGroup 6 0x18c81d2073a28640d9f4d0fac2f220d43a303a88fe3fe8a5617b819a309435b0d682c640183020c6846213b81760188d8e362892a00a88fe8c28a5606685e90d6d0060c08cca0c680620e8835a11e80260aaa4a68ae435b3a38e8a01890060c084f217e81760d6a2850e8d0060c08cca0c6806205d802a23788fe0e8859e0fa80eaa5e81323ae88c9167c34616ea7d6a5e847a16782aa9298a6d16ec63692343a301890060c084f217e81760d6c35a3cf83a113bc35a05d80622fe802a23788f6200919210043a340183020c68346332806203a802a23e88de23f88f60faa7d613b802604d8a6630983a10fac2ae929866d0d6d0060c0806213c85fa05d869e20441d305d8302018802a23788fe23d90060d681d203a83ea17888021a98aae16e45e303a86ea16e8aae3f28f0e2e28c863879f5a7be9f163e38e863ac875116edf563878e4e7d79ef274683f10fac0ea3ae881269c9a6e10041d30d681760c080620fa80ea00a88fa23f9006074a48e3ae9f563879f5e9eb83f1074c0ea0f881d23c686a62ab879e1bb9efd074c0ea7cb9f266dc8aae3878e4e3c39f2a7b89d1a17e83f6074435b32481cf16e802a05d80620668a560c083ea23f88f6401831a04d818e008a2ba311847a1ba82ae459831a04d818e0668bf603a82d22dd874e40d80020d690d21c881ce1d445bb01885ba17e81760c083ea00a88de23f866629b887640a85ee1788ea61ba8346200839e383466701885ba17e81760c0802a40186660f88a5603a88de23f88f60c6a7d62818e16009a2ba442867217b8ea519ccbf62008fca3098401199c06216e85fa0c083ea00a88fe1ba85e217bc6d22ab45e303a80020bc85ee0d645bb0c0908505dc1768e28a6d05dc02a29581760e643f376d9b8a0699cb50bcc5ba19981a632c41770a8802a314887e05d8aee2a282f105dc3f200a887e3328c8223f80020c080620fa80ea23e88de23d900605d8dd6178910a66e909e07387560c7832a23541cf16e81ce19945e3401802a23d88de23e80620c083f221f817631482a2503886505dcc5227a898605d884224c85fa178867219f8f0688d45e331489323128c4631086d23c299be46143f30c080624018aae13c86d217e439b93f82c50c0c99a079c7c60b141bb35c8949028c3460e6406340180621ed81ba00a80a22d284f1028c87e469406306e806200a88de155855a079887e21d80a21a541e70fa85de018855615484560d187e106ec06211484560fa802a23e88de23f900621e886e06e8a6e07985560fc41e700a88fa40188fe0fa8062115845221e886e06e834629b81e62698bda10d85e1079c02a21b8a6e40188fe23e83ea0188456114887a06e88de15e83f106ec346156857e161858a10d830229b8e0217f81b9018d00607980621f6856e1a247e30c094111a2d006402a54200a88fe17a41e740183ea40e85de0798f6a50441e700a88de401900a40e8a6e2818ba22de83ea17781e602885e322f8c59079c5e216b802a401903a0fa85de03a88fa23f8c823308cca1f881e63ae87fe50441e7079a1ba3e385ba7d59e727f5868a86f47e35e7832a3fd45e300a88de401900a40e8a6e2818b9e01880ea23e855e1788cc2046a16685d8e1e85c45e300a88de401900a40e8a6e2818ba20fa85de0288cda41340a32e88b7a93f82cd018d0061f683ea018900640285de29b88160cb9411018d0061f687e2178900640284f603a802a23e88fe15c856629b8e023ae9ed66f2a04e7789f7201880a233747e31d683ea40e85de1f8a8a21de47e3401900a0c687c63308a6e177875a0fa802a23790068d281223708cc21d6894a0468f6a1f885fd40ed0061f645e31bc83e21d685e22e582ae95d8ac6401900a92f83193a0c3e295da5210f7ce826d883de7b250038d281190fac3ea0b14f6b155818a4028a6d1a5ca0629b43eb0f1802a23e88de23f88f64018f6a175869617e99f60fa90011a5cf6a00a88de1a58562159854e40a83f229b502b401900b26683190fadaa269683ea67e4f6b0f1802a23e88fe40191ea03a89d240285fa5de8f6a0c6500b024a84a2d250030a2a8653ffc4360174ffb29fa4fe46f4faba12888d269cba20a989a5316d7124134b2f2e982ae0a8904100ac02a4018a723b3899a26587b60c683462cb8556156a8ea0b4813e1b64b2f4608b2d309da3668581a66954b2f401831a0b180922cb82422234b2f311823f834847900ac02a330899a033823e2204aab75e9e660699c4900ac02a2aa82c5198dc1a75481a678c462b59f9026198402b00a900647c831a2f4a0d2961a79611e8c4622344ef0d18e16309847a2008c46253402b40191f20c6908699885de00a924a115a7962238c520b1918e1b9402b9989086177929e47c90068a7831a15385521148556156802a17a85421a98d2500ae29e998929e3fe86a615088ca00a8faa13b8b2e0699c1900accb614e888e316802a02486293fec69224b88ca27485fd0bbc2ee3d14e1b6b89aba)))) (q (q (q (ReplayFast.packedGroup 6 0x884d611582be04f85de00aa66205182f6854835e4a789090bdc3e20d1875e17f86761dfa80a18ca349051c0221778599044c02215482be00385de13d802a401814604483927cf9da67aa82f67b1439724b890a3e543930af800e00885de00a839224b890a00183ce3e59dc10e4d00600a8022177800e0af85522fc829e0e48d1e0f4917a2399a7e99884021b94393003802a0af802217784f68629fb6791a03e0bdcce202a8db643d906a0e4865645f4113401802a00885de04f800e0af82f62fc8b4e25b80060e58112998810a0ea83ee6b583ad0fbc3d269f83af3cc8d610eada664568d610e9de4606a9d65044c90a98b8f2e1eb81110e5cd827d09fc28668a1698b83d22a892a686142f73fa8c221a487f645f414700885de3cd400f998800e008856200a81462938d3e153855e04f85de0bd82be0ba8a0e0ea42f767f802a0f881a20afca4e098c02a36b41a32948a3243988a21d7835d01dd0e60c496c9003c022158802a0518a4e153855e0d0813e177a5760038c423158cf234083ae0bd82be67f89061cc8b9e01d400f008855e153802a0518a4e0d0813e177826200382f632d81a10bdc3822b487d2377400f293834240188a600382be18982cb3308319098c7260d080ba67f8906239a6b60af82621a3987a1cc4237876a1521bca04280f8e1e81142073e58c19051d006008854e0c68cc215785620d0813e177802a0b281468ae82060bd83e2095823667f425705a835d081c54e15785620d080ba0eb835e05a81a20f84147401831a330834200a89a22648a3a051835e05a83e22b18726081825600d82ae3b442570af8fb9051c34202e822e67f40770d083a62b182be1e081463b4825601d42cb008856200a854e15782ca04f9006008854e0c68cc20d080ba01342f7330a2ba29f8ac695d82be92f42cb0d7816a3a041d389f83e105ac00633a84bd030cb4e3d28a15029e2ba2238bce2598d26364403b1ca8d0605a4023074803a168802a00880a64d685aa115805e401843602280b22998495013ca660b2402301381d200e85a21158b6216a935a401895a008a84a00a890a22288e2029839640184f20f883ee024a7c28d9819203082f661e8fe612d8b6e2a0a6564dd44b700a888a0f88d261a486321b043ef00a888a02983960fb91be36889f6064874e0bdc81a1ca870696a8d261a482f5008c04e074803a2d883e2168845616a802a029a84a98b888e00880922bf8cee6e4853a8d28fe629386ba20c8542185a0810e5cada24080222a982c5008c882223a3660088191013c1d200e85aa01382c50bdce921b0403b074803a401895a0bd90061f6834600a80a6022a62e223a2ba179890636b886202280a603a89de3df8eba34a8bfa3f0a2c900ec2f60228bda401871e00a80a6256821a1f6803a16080560e5a616033896a0174397086802a029839636083bb3df87ad0e5c0be02d802a02980ea21b821a8f18a4e2e3850e2738aad0bdd0061f6802a1608d45074d00600a81d2022828b1f6857a35141d30d0802a029900629987da15e81d20b280ba35141d3401871e0d0805e0e58651068c6ae048416b1ca8dcd029ccc232d886100ad00607484f202985de018802a99881a100ac1d2029802a23e88fe401828a05a83e20ee91ea15b82f50eec5661b242f747a8cce301855a1bc83dd05ac28a01884e630281d20299006114816a15b86090a2d006074802a23e88fe0a291ea02982f630185520c642f701884e60a28c0a029875a12d8aee2ba8b962e682f604882ce18c83b912dc02a23f88fa01884e6401828a1d68c0a029a66223788f612d845218244b733383c62fc83e21bb84ee12d8e5d13bc6e6492a29e150428b0f1806207480a6998802a2fc88fa23788f640184ee05a908e114857619e828a38d86e6492854113bc1d202990063c544e700a806223da3dd11ed24a16486e5118cff23f843eb40390265ea43a3755a1767079fb27cb938680c418713581863ff439b3308ff9058c1622d0435b04c880e198430335990163fc989e4928e79029c02a0188bd202988f670b423f0ab8859029c0628a781d2029802a0188bd29988972249900613c823e06682ee079830624d91c22309e6909dc2762c28f0213941e72d0911e32590e9074c02a018892607940a700a806224981e640180a613c40ef1cf87bd029c02a018a66225c892623e88fe401a29e0748302029831e36140a706685da0c78312524947a9a58de64679e5e6d49db2786910603b882202985490c0cbd208fc4fe0c641d30c784f9073cc9219341772fd8ba22e982ae3438a05018e84a00a81ce0188a560e6406329b89960188b8e0b440630738a6e265802a018830205d900613c85fa0e8831a23f82d203a8ba60ab8d0e17b8e55073c1ce96181ce01890060c08c4608f8319073c02a01890060c084f217e831a0d6817623f8b762df82c60738d3a03a86d22ab83e9073c02a21c8a6e2fd8c82311835a05d806203a88fa23d9006a5e8136063874e) (ReplayFast.packedGroup 6 0x82c0260119192267805a03a84b23ae83ca08282a21ff82fa0b3420b0168026011885203a84b23ae91920f2822a07c82c63de80423bd808203e80b229c8e02082422b0f881f21e280f201089c21d0851e0c58a9905ec026011822a07a91920f2817908ac0ea2ab84b107acd261a484b1071c1c63d1903292b41c7409901642d895105ec3e28a781f205087421098041011c31a009c05a15680463fa80ea249a29e009a7e6053cc3a1a4402799883e20538bae00d8026566804227087423d1414f9988066053873a3d1414f44e8b22010406736a861d011d1820198046451805a154855a053817a2f7805a249a29e492977aa028fe62ba8efe57984763119b9213187725bf414f4608066011805a15481f23ae8d268a784c61ae8541011c046126414399882ed011c05a153855a15581f20f1899a3d88c82050814e071a1427889f1a0119fa9071c1f213084260fc41430f19d8a7329c827588a4272d405b17d805903fdb262319d61023e03a4049bc9016c1ea05081ea0718042016809602380fe12387ba08a848e331899e3e8895603a84ea3ae83522ab837e27286223c39702450878e328886a457a2ae3ad8ebe3a187421f387120f840ff07a802603f846907ac1c61f684f22ff8681050c2363c78fbe03f846a2d9a6562f795e503fcf1e3ef81422f782ae26d82ce334863a03f84a624988fa07a42371238cc60de81c61ee822a03a822f1b4872d08ac99e0df85ce2498a5a038a29e0aba6620668d862ae420b295a8ea08b959907aca560df8229071cbde929a58601782aa1068c8d06fc7921d98c7d06ccd623bd419f2cb83a1062c2ae13840ff2f7848e0508b8226d87b203f417b5de8119058c08a055cc8a305414733991f504fc10e3198ce60dd91f61b1413712a8f1e121413315c89f904bcf4a349412b1ea8bb1049c9b226b89462a5847e25d8471045cbde10340ff8f1888d032cf6213a407711783e101bc8761e1404f03a8ad21f4a4ba067a85a0c9403b184a29e9988956003802a293804e05689fe361803a03880766f69b7a6c585fa01b81260f1a8960554077184a662022959a00a800e8a7804e05689fe01d81122f780ca330a61d032c03e02283ba223407700ea6623618a4e2f78c2262783020ef87760fea0ad013c612293a29e998800e00a900601d80ca0138d82212888e066808a02480fe78340cb00f8342012802e0d1818e5669dd671c9da67939dc24e19b4501dccc232d8c32306404f1848a4e8a78bf200a81120038022013a79632240232f789fe8d9893e2b980ca22a818e1a181360aa8bbe0b08e963d980220f8813201d41132f78a3a1e6404f8a7800e066802a1848a4e783a662013808a02480ff6d1a27e19183e1013e29e0668a4e7839a4e9988bf22238f7e0139b46191806b8f383e1013cd62566403b17181c61768161008cbaa1e08fc2203400f008813e01a8556003803a013861101de0da83e86fa80a404f401804e0b2888d013c02a0d8403b003813e00a803a0d8888500ec262003c06a01d8a4e2918a5200388720ba90fe06290a5003c07601a813e00382ea350a2ba05e89a68f1400f044802a00880762938a3229480ea01a855615a800e04f85de401886e0c68a9e28e88da5e3942e179804e00e8eba03f89d25b28172243404f29980ea4018b022bc88a623986da01389d214f8ba9044c1120088076293890a01a855615a81220f8811a03a800207a9bca1bc9c1d044c07629388e200a8b9e2e989f692982e901dc112008806a155856a00a80520f880763308cb608d4077044802201a856a0b180ea01d8aae5c082422e9a4a693f411303a8eba01dc02201a855615a802a848a19a8568f2a8129a0a43e87223c4874901ac11201d806a03a802a3ae9e5606a9d71033df427f083d2863406b008811203385de504802a0088112033807601a800e04f85de401a6624a7810a241890a00f83a61748d1a330a4ba2998eea34a82d101dc0ce044802a2938a322948d3e01d40ff2948a320c490e5033c022177813e01aa22a02d825a042406b003802a401806a03f800603381b67709da67939e4a77583ce37140cf00a80fe0338cb604480220d1845a15480ea5de936e4068eb903fc06a044802a2938a4628c8a5234f906666d406b03381120038022177802a401806a2938a322948d3e5e380fe04581d671683ce717411703a928a6d540ff03a81b206f928a6c9406b003802213580ce04480ea177802a401800601a801e0e4811625b83ce0e59da5033c1120038022177802a40180ce13580fe001829e01a801e0e481173be812e04a9c7103fc5ae1d680ea2938a322948d3e5e390e633389d26748eba1728b45033c1120038022177802a401889a03380fe28c8a525e340ff00a8205033c13e00a8a0234f89fe03f8ada22b88860338c523328245044c02a08282be2fc800e00885de00a900604485ae13581460bd828600183920f381150e4ddc20699cc50bdc5d279181aa4124147003811216b8452)) (q (ReplayFast.packedGroup 6 0x249895634e80d60408166065815e06a9af9057c15e01f419706a9b11059c1aa6c0415f4359082431a27634e89561bc819636d85ea15b9b21040db326d09b2a6bd8196945807d035c0e20398fed00cc3c60168002998a29e29689262fc8bde009802a282810200c80d67648b86538831a13c8b9210e85b217783861ba815e0c0816644ba25e0679b2a7669da276b80e23e188ba3888f4654795a62098545067cd4ea2a9b4d059c1660d587524098749059ce463888166786850a78441673e18751057c02600a80d60b18002296a29e016810200c8d3a13c85de2f794e22e1831a2fc9d922e483861ba83c60fc861aa2a90d21c8875219282f1035c0260008a5a8a7805a04080320f1a66200a895603583f21018d3a17784d646083e20269c82790807301c9de1035c0260008a5a8a7805a04080320f1802a255815e0c08166135817aa4a823a0358e1218a9db27779c7e01c9e3d035c0261358a3a279800229682da0f28dd214180d505ee66205e924a071417b384862a0d641670008a5a8a78026016810200c8681057c5de1a0403306691621778c4e1a78c3600c84f211b895e15086d21a48891040c0028a78a5a2fc8bde009802a303a4a69d9a0d22e689e628e8102051c192112803e3df41032f7800296183e2009802a9d98d963fa83c6016a6628a78a5a2498a0a255868234e85b217784d60268102051815e0389b426cc9b2a01c9af5057d5a61cf90ed051cde64668a25040c95639b81022cc80e245c9b326ca808e6bd410331f873e547409b3618d661cf809a0c18b41026c16605790e9016c02600a8059000c02600a8002016e76613784c9000c026040831a28e89e61f6809a0b180020168a5603a8bde8e2a4a65dea0d205e8146244808234a8f7e2464147016809a04087da0098bde83482c600080ea00a909e2ab8ad2051417b03a819a064916215a80b2046909d040c09a000805a03a802600a80a29d984da27984d601780fe061868242789662ca812d03fc0fa3bd40a32f7802600a819d026cbde009802a9d9a586834809a028a879026c02600aa76628e89e6929834e0b180020168a561f6809a04080fe2448ef602c80ba09b85ae33da5de99e40ff0d387da026802600a805a2f7a5860f8895606c80fe05e41b3040834e1f6809a009802a5de805a2558eba046857234e85ea36f80fe6ef81b677441030d387da0268bde96183e2009802a9d98a3a279977a92982c6000805a295895617e83c628b817a2ab8eae0468ad2093826e196409b009802a8e2a76628e89e62f7a0d2961834e0168a5604085fa031880202688a603e839d067e766961a0d2a1e40a3009845a0d382c6000805a03a802a255a4a69d989e6135805e0f18a2e0678eba2ab8eae0288ad2259826e3ff419f82781da758417b03aa14a20a86f280e41032f78026834a4a60b1800201680ea00a856a040817a79081aa758417b2ab8eae2b4826e051c652229928a12b4103009805a25580ff32aa431031e38a066409b00980020168bde00a865212581020264003998803e00b821a000842604240030cf83460d0834a998805a03a802600a895603180fe0008ec627491820f8984a1be8a2e83940ff99583460cf83420d28eba2ab82da2b486d20f884ae2c08ae61a9929633383de1be8745031c21a4a2805a0cf83460c68c760d08c5229580ea009802a25580023928ec603f82da0f880c631a814503fc0ea0008c6e70c80c6032d1820f840c70d0834a61286fa7e49bf6748938683d405b998805a0b18a7224f82122f7a5860f880268e2929e00a89b636580ea0508f5e090832646c86d292e408f344864d016cbde009802a29c893e26d8d9603aa38a96182c60f8808e00080c61a083e613784d605083f21cf805a34282420c98bc28808b6a0c188d5031c08e2f7a586009a4a62e6a0d20b1977a8e2802a29c893e26d8a3a27980ea27a80ca392894e03f84de13580c6a188651031c6de06380c606740ff01788921a78541032c9ea5dea586410850215a85f1023c0262f7977a961a38a2ab808e149811a032805e0da846d032c56a20086ba17e408f2f78a722ab8eba961977a8e2868202385ea0468e0217e86ba3c6408f2f7802600a8a7224f89b61a084d634e8aae3aea5860f8a4a60a9a0d28e289e63f2a8ea4d0a79635586fe22a86a620085de14e8fde1de405b2558aaa0238d12347864e03f4027929802601680ca03a84f22e1822e2a540cb009805a13c8bde249a4a62e88b861ec8cd23ea405b2f7802601680ca03a8bf205e87da2bea4a62e9897905ee6628a7821a3c7837e27282aa0ab817a02185a612540cb2f78026086805a032a29e99891a2961817a0aa82823bd8c8e27285a5032c026032872e3ae802606c87da2be83ca0a041b31b48eed032d46a33180c905ec0420f889c21d08a9a0c191b9009c026263804701091820f8874292982a20504027011899e961820a011a29e05e8b4e4928bf2009919221483e21248ef2050874206c8041) (ReplayFast.packedGroup 6 0x135a6628a781d23b9809a05e9052795401301080a600089ae5d189aa32e89822e881ae06982ea0858012135808504bc00204b808a0b6412f000812e2f3840d04bc08e0438bce000815503fc08e42e40e3023810e401824e02980023228e3d023cbce010800224f92e626a89e605880022f3808e37e9155023c0424b98a3a4e08e0a49280fe13580e2023885d038c0024149855023e29e998938201092e628e8e0a03f85fa0f184d604b8a4e000808e20c80e206f82ad04bc0a6000917a34c408f0009006029835e02389f245e8381023c0a60008956293a14e751a02a0239f1d03fc0422f390064b989e6086883a1c28a860629719030cfca3ae409715c800d011c00204c88d9010c0c2010809621481f203f8045025c0c207c8046104812e029800211c96fe0c6855a3b04043030812e07c80a60008a4e04d841201085561568f1e0814043030813e34581f204d84120108a4e0298002128849e3318096223806a2ad873a1e9413f29380a60008ab203081f204d841204b8a4e02980021558f96791413729380a60008a5e030812e07c800204d84262d64137293813604f80c204b855a029800284283da876413f2938136000813e0f6847104fc0027cc84c27564137000a5fd04bc5f6030412b0c18b69049c3160c88a8d040c32231f40d30c88f89030c5ce02980022f780c204d80d21f682de2728cc638c9d1631c81d66f940d30008bde0308d7e04a40c3029800204984ce13c848e1068325029c002030812e03484ce453830204080a504bc0c200090060c6908626b842a17e855a00340d310a81f1030c0d204b81ee0309006034812e000811232b813e10a85fa045800e3398e0637a916227e413f045813e06dc432242a5f64a7413f03a8002101943607882a9045c00204540c30348cae2f780021738c7a2f88b722148c5e03080ea3ae813e07c8e1a07a81b60b4413f10a841e12040c30348cae2f780020308d266e48d91034ccae0348f4a2ab813e31e82f904fc13e0348f4a2ab8bde00081fb00e840d04fc0d23d28aae32b8ce60be40d32fe8cae2f7834a3398c9a0d3821a480870a07e841e1f680d2098813d07ec34a35c8cae326834e086872a339870a3f68bfa4808bbe20e81fa3d08e9a1c3862e1f6434f3398cae10a85fa07e856e0d1434b000834a3188852086842a17e81fa0039746600434b1c58bde32b834a1138f726009b9228e8d4a364842a07a434b02880720a486050d1cf4a4248e4a1f54343833a07e3e3a0c50cfc08200981090cec00272242db020851907bc00261541e317685c617580ea29481ee0788e4234891366c99d8a10891610aac0ea000a0ae0779d1d07ac5ce00080ea005a0ae29482d906dcad66ad8c1203a413f33980022f7811201c813e382893e0a481b5029c1ea2f88a4e00089ae32d886e98b88760c985f607c855a0aa896610580a614b4327173800213c84ba0ce81d62af9d123899d1507acaf60c08cae3178c7a07a919244582d107aca4e17d81f225984160a981e90c0c31a122848d0becbce6e48d590bdc9660bcc8a612b417b1ba817908fc23e0f842eb1ba8e590a6c29a0f842db1ba851d0b5c6eaa1e42d321583e10aec2ba0f842cb0b583e10b0c58e0f842af1ba90550aac4660f8420308083e10a9cd520f8429f58483e10a4c2da0f8428762c83e10a0c6ea144426f1ba86b1097c6ea09742631ba88cd096d9be0f8424796183e108dc6eaa5e422f1c683e108ad4e60f8420b42b83e1076e3ae0f841c7a6f83e1070e6e20f841b7a4283e106ce8a20f841671ba8d0d048c1220f8405301483e1051e6ee0f8401b00683e1040c6ea29d40b31ab83e1028cf6e0f840871cd83e101cc2ae0f8405b1ba880500fc7ea0f840371f983e100cc6ea202402f21387fe392402700f8f7e3584003009802a0008926998803200b805a00d8a3a2509d91016c02600a89e69d9402f00f802e566403701680022498a5a8a7a66200c80b24a783c62f7802600a810200d84120518b4e96180a20f881c625580867209e4201c9db5021c09a0a44037016803202180320008926998959a00d805a4a78bde009a5860da86e1051c002040a735021c082021898a1f6410300c80023038f7e929826e0b1405b000892699880324a7802600a85de0868bee0168c0e929a7660b189e63df826d016c026000892699880324a785de2fb821a2f7810201684f21f689e68b78b4e5de8dba1a441030098002249a66200c929e1778a5a8a780b2035c3b207681c272040b302ca35a5664033000a6628a78a5a2498026016803204080d6066816605180e2067d4720c48f21051c4f6458a6628a7895611e81466e29b2630a9bca160855611485fe22441678a7819a458a66211e8c3a059419724586b6248416724b8692a45415f057902640c97a5057cff64059021051c3ea1188ff5040c0028a78a5a2fc8bde009802a303a4a69d9a0d22e689e628e8146035c032000805e17e802600aa7661358bde96183e2016a662))) (q (q (ReplayFast.packedGroup 6 0x865809e3ca813666889de162a1e902aca460a88bc63d4826e3e68f4e3b7832e1ffa5d209c8eaa89290dd009cd2202a89be8bf89c600980af2da801e1b583063e040270cb87fe291819e439a15a6b7802502ac6a69d7801d010c0aa0108f5e1cf80ee869832a495926e42a914a02b825e176882d02bceba1a9869e04ca13202b97a234699e902bc76a4918fb1010c0aa0268da60ca80421a886a61a781ca62d813a5ca98be5458eda2cd8d1a36640430ca80aaa13831e01098be618951602ba3ee5c486d649f98aa62d91ce931404302682ca0108da6a1397121b5860e05e8cfe87540af1d6816e8cb950654840ab0ca809a02a80520c4820259140ab176873e869926649b921a452a36a20b8312376875a1d780aa2c18f02874966102ad77a3f9400b0c180e5000cade00280026b6409f85686ee83b405b06a8186035815a1359d1e03a80ba72e83d206184d605680ea02e9cba02a802a7419a26688809e43190d2436a2a21c891ca99ba36213d85361959d0202b8e12442805a276903e08b40af03a81861359a2202b90323a840af02b81a22f48f9d02ec186135802a7419a2287f857e27889722319b062f4a66202e817610b82cd035c15a06184d639880d5074cbd209141cf40985da378a36a6e8860106fccc22a7811220f400700185fa6f64003000839906cc00208f41af00081e5069c0023b341a300082e1067c00229b419b0008ec9063c002470418b0008699061c0021db417b000825105ac0020cd41670008331058c0021aa415f00097b5055c0020e3413f000863d04dc0023674133000a85504bc0028ad4117000a839044c002981410f000912103fc00256340fb00099c103cc00256240e7000911d038c00244340cb0009101031c00243f40c3000905d02fc0023f540b7000959502cc00252340a700096c1026c0021db87dd025e3c64324093896801d023c6520b1408784882363ca406f0008fd63e290de3278f99018cf8a4378f9a3d6a8d9013c0820b1404b2b480fa22982f60188381011cdda3dd40430c4949900ec21207440271bd9b65008c1f62a6401f2da801300080ea43f81f6284400b4a7810a229891d000c00200482b640181160108012008808a000800a007800e15690862798c8a0b94023007800a01080a6000802200389ae1e184d6293833a085828a28685da10d8f21008c00a00091621568d45007c012002804202980020c687da2798026293804645e80221e18e3a003803a025a67a0d78e5236f801d008c012293917a002804217782be008800201080120448bf20134027010800a1f685de008831a279800200481122fc804a4a7917a009804f3ed833e1464027004929e45e802200080420448bf2022810a4648025012c0420c689e61f6801200280a6000804a1e1917a00e809638e825601b8121012c002002800601087da177a38a0ce80e606740230048bce00280a60008d923088a4e4a7833a00180e605787765324013002800203a80122f780221ea80ca26a900600e916203589ba1568f2a848403b010800a003900615b85861f6401300480c2008c042002800e04540133ae8aae3ba91460028042029800200e8dfe38080222f782c601487aa929914e26a8b9a2799006024916223c8012394835e0618dbe05a801f0078e69004c0928e2801222c8d621ae827900ec00a010800200397463f940233ae800a0108052401800a4588eba3808aae000a5f6351835e15686be0688169004d29e2418add002c0020048022293800a23680c5008c00200e88b617e9d0a00881aa77c402300e85fa00080a622da0a2004a0aa38ba61a6a780424218a3a279821a031a38a008403b00480020108bde07e80120f1803a031800a03a85ee01080a6000895627781fe75ca18e40184d67d081ce812403b00080420448bde0f180122fd893e27f88da8d9a2e626aa38a29388ae279803a06380ea0128022013406f06c80b1013ca4e01080a6000895627781fe75ca18e40184d63449f42193a049004c01201380420009086279821a01b80863ae80120b180823bda4a602d80be2e6828d021c01201b80ea0008086023821a82b85c617688b6348a38a03c8125023c04e0044087004806e03a80a60779d7a3999d1e013c42617e401340182c601b80a600080120138aae2b48d3638e824d013c00202980121e1809221b8872084806e4e08bde0138e125fa824e38e8ad60218f060a882c23f38fae0598319021c0ea000819a26e936d013cbde00080a61e1886e8b9889e365a38a0e0804e0914013090800200480868e2908a24f8199021c002021401329393820008012021c0922238cc23f4810d004cbde004406f4e080022f3808e04380fe04b806e0218a4e0558011021c06e04b80a6000878621b80e101bc12e029800201b812e03f808e2f3938229380124018092093812e40180a63158cfa026808616c843622d4087293812e03f8002021836e6f6409b2628319021ca4e03f800204b8e520238e124928042) (ReplayFast.packedGroup 6 0x2fa90ea06b87f62d78ede0f5809e41685de0da802201e8066300a6620598bd204f901e015409f0028b362918d1a1758f25025c07a0198c0299883060594023002807a0198c020089061024e426019407b8a7806501ac69205a406700280ea005907e0028a4603a80162ed806601e832201a8f8a4188dd659593be0568dee475918a9a5406b00280ea005803637d406700280ea0059095018c00a057a34100dc00a01880363e98066291a662a1290de01a8f820c5a6f22a391d60a890aa918826e6878c7d01ae29e0028c029988036a1290de3e98066018816601a859649e86a609b4063998800a00d8fa60198f8a0188f5a0248a8e1a98f52335927a4a18ab646a90de165806a9448f8101ac0363e2804201a90ed018c0620a7a29e02a40930028016300a29e9988165018c00a0188a3600d8fa69988f8a31f81960638f5a37885c639d80a64838ee242a8f5244483fe2a3407b00280ea02440630028fa60188692291809e010809601e801607180f5018c06202740ab00280363e28f8242c90ed027c00a00d8fa69988f8a31f819632590ed018c0420188a0a02586be01ec09603a807a027907d01ec00a2ed807a37b91260c58ee21e88a9a145a1562c4907901ec00a2ed8da63d6807a32980aa49e928630b91aa3e4a6f23a7971235e40ab3b8911a8db94322d040a7002a36a6e8a9b501ec07a002409700280363e28c7e3e0807b37885c614c84d24838ac242aa9b5018c00a3e980423ae80ea2278ad200d806234d891e06f8a46865807a041818d018c00a2598d0a3e980ea3ae806228f807b17e88b682b406300280ea00d8f82348907e04e8de23d68e7248390aa4448fb250c8b69001c00a29183c6175929e0014037018a29e002806201e80360ffa75e16f832234840373e98066025805a01880a600d832226fa2fe49f8ab642890ca2c786d244da76e14a40a701e8fa60198322027c00a26f8d22171931500dc0363c182c5025c00a3e980663c3801601ec32241f40630028fa601980623c38d2601e809300580f501ec00a2f4830696ba2de2a68b5290d9179019cfea05380e9018c062019806a0c190e901ad196002406709f82ed018c3062fa800a2a6802e0108bd22ad8b52165916e49e88d22b2a36e1a98282091405b002801641840570c18b51010c97236b402f0c88129002c02e00280c100bc00a00b832a03e402f8a7800a029830a002a66202d400b002831e010a66203fa29e00b40430ca800900bc00a0c480b1009c0a20a98d2e051401f0618065002c01e99880be8a78009007c0c600780e21b5832202f401f0318a522ee80ea4ef91de00780f22f682422928b3ea13a939007cbba4ef91de4738eaa92288963b7810e1a780c9005c01e0ca80260078042170809a005806201ca84e2ab8da628aa3c6073865e05ea1c283380a213588ea0a6402700580620ed401f0058062007806a00989ee015402700580620094017a13806e005801e00b805a42f97121f0405b01b801600b801ea138092015cb520c3a662437402f0078f5e0098eaa0e24027284a6621f04017009806ea138aae0168056005402701ba84e2ab802601e8eaa2848b124d2a66200ba4b901ee84e2ab806e0098bc601e80924328a3e4ef8b2647791ce02586ce1a8915225f90cd025e84e01b807a02490ca2c9934a00b906d024cbc6a4e8bda0908b3e28d80924ef8a4a477407b28490be2f6811e0c88f99009cf5e2f18da68518f92495926a42a91aa0098a3e967a6f24ef8b0ea4e90bd015cf5e0a8a3c613d85fa1b3884601e838a0158a1101eceaa036406f1d88041018c05a3698aae0a8a3c6018809a01082ca073806e0ca807a3aa99de0d98dc901ed9ea0d9907501be84e870a0ce045812e13785fa763820a8169f6210983f62f59c567f693868714063016a84e3698aae0a8a3c60188a124328eaa33fa1c283389c604b8209018c05a3698aae0a88a468f18bc602a91da47791e230b91ce4868e7639f8dda096806e42f90e22c98d1a91791521b38322018406f01b838a3d58f5a0ae912a9318a2101bceaa2888de230782ca08a832201b405b2ab82a28f185da175807a3d7805a1b39136454838a40b407b17685c61738a462f18da60b28c1e3488d7a33f8eaa275a5d23b581d9016e84e2ab82a28f1936217685c600ba1464d28a123aa90c9005c21aa138aae0a88a468f180160d0a0ae1cf874200a81a6067889e01e8642089823a08c86327bc898600b822278081ba13d82d604d940e016a0b901ee09e8339e8a287870201e90ca457909a0c8821d015c2a20258d221718bc63698eaa3e4a0ce49885fa473869e26f8b1a8c7402f1d08a462ab8da6a13809e3488a123e0805626f86e646b85de298802e2718cfe92590ca3458d75027ca462f180aa47590aa027810102ad3be036409f3698a461d080aa015c2a22aba84e083869e8d48b161fc817e05c819e3928056865a19e0278372a128132454866a03340ab0c880a900bc32e00b87fe0678c4a)) (q (ReplayFast.packedGroup 5 0x8a7806e08040070ca80039988002009802217e4003002802600f801e17780ea29185b2006801200d80463698bc60018f4e3e08f22a478ad2000802e01881261ff8f068d2900234b8572095402f00f80063e0803600b8f4d000c03e0018f8200d8f4e000802f067832e0494003002803e01180060048da63e080ea00985b22f1801e1778f22a478ad200b80363d38eea2fe8a46013800100bc00a3e080363d38da603a8a4600985b20048d0a05581b639f80624888f3a46a9eea9bc90dd001c02600f801e177801200d802e0678322271913603780060c18b6a1ff804a2d58345012c00a00f8322011802e0c18b6a00d89c61ff8f06004819e009801e177913603780062b4819a3ba8bfa3698a46000808a8d28ae21f2811a15c82fd00bc03e00d832200b832e271404700f8065007c01a007806500fc02600d80124928e2a2f4a0d200f8a92099a97208e8db100fc036004924a0c18f4d006c01a009c05e008c6d2004401b0068012008924a009812e08280ad009c02200f802601485f900fc00a009801a0048022492907e36983561d2912e89782920f1836a291831a01d803e0698966012808d00fdd6a9969f39009c2c6002801a0048022492907e03a8eea01190e60098c96348402706180a201c802600f81c213c4047002801a0048022492907e3698eea0a18d2216d815206185f67444023006803607489c5006c0360b1801a08c8055006c2c600687ee3c1401b0b182320494013002a662008801a0048c0207d8306254401300683160044023006a662029401b01180ea016800a011801a03a80162a6401b00280ea005907e2c98a462ed93be47791ce0088aae00d8df6006912625f8ff61b3800a03a8016019c0d241f401b002832e291801a61487fa29a8df227a8085015c3223d340478a7800a2faa6622a380222a6a84a015a436010402300d8066300807a01a802202a809202780b22a681620258046a128b51011c00a2f1893a2f98bd229e8eaa06b80463d791b23e482124719255011c00a028812206c8c3e2bb8aea2b9804502cc00a02a809e0198c022f49c2e07d40ab01ea66202a402301ea662008809e02acbea029c3063e6409f002806645e8b3a01e809e2a6a4362d4409f0028066300807a024917a2cea66207d8a2a254907a092826a388881d024c00a4258a2a43a40230248021025c07a2fa90162a640230198c0200d807a01a802202581ae00f800a0088da601e8066300a662059803601a8096) (ReplayFast.packedGroup 4 0x3873e00580122f48052455400f000801600a8002002801e0059d2e003a10a02684d60528022009402b176a069009c016009a011003c002026800e3308111009c0020029026026843e111a1a63578d6a499818a48685b28da4023000809a43da25e176a06a137807e7c2401700780160048bd2091800a0008012176917a25c8022026802a1cf8d6e342802623b91a2000800a86992563d7873e0048bd28b7809a834a6621768bf20018bc60a58b9a0b1808200b84d617799fe2b7810a24385ae3f1827600c402f002a0666a29a922589cfd009c0122f4a0d245e80060bc819234e4017000800a026802a4098da6009802e006873e005402f998800600083120f040279ce8011008c002026802a04580120018dda0448d7232f8bca009802200ba66293a800a0009026176a36a4848c2e48390aaa418822110402f38081a1009c00a0008dda00490260268972176a36a38180521029211008c00a0008dda0049026176a36a484a20a30b82b28698039007c00299880060c7831251e401b0748011005e76e1e5401300080060ca83120c78521001c00a000902602680060c7a29e005801200682ca1b595c20739515006c00a00090268a7806d004c0020029026))))) (ReplayFast.packedGroup 2 0x68a7a66200040070018141000c002001832a2b3400700280020048bd299890260038c960738a461708006091831235b831e529949249280423458181003c00a291800a000800e03b8019003c002026801e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  intro h8 h16 h56 h70 h78 h90 h92 h94 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30987 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,59,47] (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u92 Z1023 92),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1619,(zp true [21,31,35] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2435,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z183,(zb 20 5 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z183⟩,⟨Z1152,(zp true [11,21,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1877,(zp true [26,38,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 53 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1254,(zp true [14,21,22] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2047,(zp false [3,39] [40] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2833,(zp false [6,23,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z776,(zp true [14,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1474,(zp true [19,21,31] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [62,59,31] (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1064,(zp true [41,47] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [21,41,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.1.1.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 31 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨Z1168,(zp true [11,28,31] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2674,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(m.conC 8 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [14,22,41] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u8 Z2064 8),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2850 56),(zp false [6,33,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1528,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,6,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u92 Z3093 92),(zp false [17,39,63] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 4 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1096,(zp true [11,14,28] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1778,(zp true [22,31,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2522,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨Z344,(zb 37 3 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z344⟩,⟨Z1188,(zp true [11,35,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1967,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1967,Z1967⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z589 u28 28),(zb 62 3 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1394 92),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2893,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z957,(zp true [26,31] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1582,(zp true [19,37,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.2.1.2,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3171,(zp false [18,23,39] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 14 5 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1112,(zp true [11,19,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1850,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zb 42 4 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u56 Z1210 56),(zp true [11,47,62] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2006,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [6,18,39] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,59] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2976 90),(zp false [17,20,30] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z988,(zp true [28,62] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1603,(zp true [21,22,41] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3241,(zp false [18,39,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 63 0 [62,47,31] (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1027,(zp true [37,41] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1623,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1623,Z1623⟩,⟨Z2482,(zp false [3,30,39] [] 0 0 (by decide)),Z2482,Z2482⟩⟩,⟨⟨(R Z190 u72 72),(zb 24 2 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R Z190 u72 72)⟩,⟨Z1156,(zp true [11,22,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1881,(zp true [28,31,37] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u56 Z2640 56),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z459,(zb 55 1 (by decide)),Z459,Z459⟩,⟨(R u90 Z1281 90),(zp true [14,21,35] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,(zp false [3,51] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R Z2837 u120 120),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [14,62] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1504,(zp true [19,21,47] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3057,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1070,(zp true [47,59] [16] 1 0 (by decide)),Z1070,Z1070⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z263 8),(zb 33 0 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),(R u8 Z263 8)⟩,⟨Z1176,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1176,Z1176⟩,⟨Z1939,(zp true [31,37,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2678,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z2678,Z2678⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,22,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u56 (R u8 Z2069 8) 56),(zp false [6,54] [46] 0 1 (by decide)),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u56 Z2854 56),(zp false [6,39,57] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z899,(zp true [21,59] [32] 0 1 (by decide)),Z899,Z899⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,6,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3099,(zp false [17,53,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 1 (by decide)),(zp false [23,30,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1100,(zp true [11,14,38] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1782,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z348 u72 72),(zb 38 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R Z348 u72 72)⟩,⟨Z1192,(zp true [11,37,59] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1975,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,14] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,(zp true [14,31,38] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2174,(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),Z2174,Z2174⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z962,(zp true [26,41] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1586,(zp true [19,41,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3179,(zp false [18,24,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 17 3 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1122,(zp true [11,19,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1859,(zp true [26,28,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z365 8),(m.conC 4 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u56 Z1219 56),(zp true [14,19,21] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R Z2785 u126 126),(zp false [6,20,33] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [14,19] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u43 Z2225 43),(zp false [30,54] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z993,(zp true [31,41] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1607,(zp true [21,22,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,23,30] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3255,(zp false [18,53,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u56 (zu 63 0 [61,55,47] (by decide)) 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1031,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z1031,Z1031⟩,⟨(R u16 Z1628 16),(zp true [21,37,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2486 u80 80),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z194,(zb 26 2 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1160,(zp true [11,22,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1885,(zp true [28,35,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2648,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z486 78),(zb 55 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1287 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u56 Z2055 56),(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2842 56),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [19,31] [16] 1 0 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1510,(zp true [19,22,26] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3075 u28 28),(zp false [17,30,51] [] 0 0 (by decide)),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u126 126),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1077,(zp true [47,62] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1754,(zp true [22,26,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 33 4 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R u8 Z309 8)⟩,⟨Z1180,(zp true [11,31,38] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1950,(zp true [31,38,47] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 61 2 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1385 u28 28),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2086,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2086,Z2086⟩,⟨(R u56 Z2858 56),(zp false [6,51,57] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [22,35] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1574,(zp true [19,31,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,57,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 11 2 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1104,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z352,(zb 41 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z352⟩,⟨Z1196,(zp true [11,38,59] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1986,(zp true [35,37,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2747 56),(zp false [6,17,33] [] 0 0 (by decide)),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,26] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨Z2178,(zp false [23,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2949,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z971,(zp true [28,31] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1590,(zp true [19,47,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3184,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 18 1 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R u8 Z159 8)⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [11,21,31] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1866,(zp true [26,31,41] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z369 8),(zb 47 3 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1229,(zp true [14,19,31] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2028,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨(R u56 Z2796 56),(zp false [6,20,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1459 92),(zp true [14,47,59] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [39,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z1001,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1611,(zp true [21,26,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,23,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3262,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),(zp false [20,30,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [38,47] [32] 0 1 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u92 Z1656 92),(zp true [21,38,62] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 29 3 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1164,(zp true [11,26,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1889,(zp true [28,47,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2664,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(m.conC 2 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [14,22,26] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2846 56),(zp false [6,30,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1516 u94 94),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u92 Z3085 92),(zp false [17,33,39] [] 0 0 (by decide)),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z1091,(zp true [11,14,19] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1769,(zp true [22,28,31] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z340,(zb 35 2 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),Z340⟩,⟨Z1184,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨Z1962,(zp true [31,41,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1390 92),(zp true [14,28,31] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [17,63] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u56 Z2862 56),(zp false [6,53,63] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [22,59] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1578,(zp true [19,35,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 14 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1108,(zp true [11,19,26] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1833,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1833,Z1833⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z357 8),(zb 41 4 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),(R u8 Z357 8)⟩,⟨Z1201,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨(R Z1993 u70 70),(zp true [35,47,62] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2754,(zp false [6,17,54] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1446 92),(zp true [14,35,59] [] 0 0 (by decide)),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2203,(zp false [23,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R Z2968 u26 26),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z983,(zp true [28,41] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1599,(zp true [21,22,28] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3235,(zp false [18,30,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z175,(zb 20 1 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),Z175⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1873,(zp true [26,31,62] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zb 48 2 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2041,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨Z2827,(zp false [6,23,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R Z772 u80 80),(zp true [14,35] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1468,(zp true [14,59,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.1.1.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z1016,(zp true [35,37] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1615,(zp true [21,28,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,24,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u56 Z3266 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [62,59,31] (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u92 Z1024 92),(zp true [35,62] [32] 0 1 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1620,(zp true [21,31,41] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2456,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩⟩,⟨⟨Z187,(zb 22 5 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z187⟩,⟨Z1153,(zp true [11,22,26] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1878,(zp true [26,47,59] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2626,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1275 u26 26),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2048,(zp false [3,39] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2834 u120 120),(zp false [6,24,63] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(zp true [14,59] [32] 0 1 (by decide)),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1475,(zp true [19,21,35] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [62,47,31] (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1065,(zp true [41,59] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1678,(zp true [21,47,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 31 2 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R Z244 u70 70)⟩,⟨Z1172,(zp true [11,28,41] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨bk109.1.1.2.1.2,(zp true [31,35,47] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2675 u120 120),(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),(zb 59 3 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [14,22,47] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R u56 Z2851 56),(zp false [6,39,51] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [21,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1534,(zp true [19,26,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.1.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3095,(zp false [17,51,53] [] 0 0 (by decide)),Z3095,Z3095⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 5 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1097,(zp true [11,14,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1779,(zp true [22,31,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z345,(zb 37 4 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z345⟩,⟨Z1189,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨Z1969,(zp true [31,47,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z593,(zb 62 4 (by decide)),Z593,Z593⟩,⟨(R u92 Z1395 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z958,(zp true [26,35] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1583,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1583,Z1583⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3173,(zp false [18,23,51] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 0 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1113,(zp true [11,19,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1853,(zp true [22,59,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zb 44 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2012,(zp true [37,47,62] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [6,18,51] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [11,59] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1451 90) 92),(zp true [14,37,62] [] 0 0 (by decide)),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u90 Z2987 90),(zp false [17,20,39] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z989,(zp true [31,35] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1604,(zp true [21,22,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3244,(zp false [18,51,53] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u56 (zu 63 0 [61,59,55] (by decide)) 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1028,(zp true [37,47] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨Z1624,(zp true [21,35,59] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R Z2483 u80 80),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z191,(zb 24 3 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1157,(zp true [11,22,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1882,(zp true [28,31,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2645 56),(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 55 2 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),(zp true [14,21,37] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2052 56),(zp false [3,63] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2838 u120 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [19,22] [16] 1 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1505,(zp true [19,21,59] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3063,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zl 63 1 [62,61,59,47,31] (by decide)) u126 126),(zp false [20,53,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1071,(zp true [47,59] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 33 1 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1177,(zp true [11,28,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1943,(zp true [31,37,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2679 u120 120),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 61 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1360,(zp true [14,26,28] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2076,(zp false [6,63] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨(R u56 Z2855 56),(zp false [6,39,63] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [19,28,62] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,6,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3105,(zp false [17,53,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 9 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1101,(zp true [11,14,41] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1784,(zp true [22,31,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 38 3 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1193,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1193,Z1193⟩,⟨Z1980,(zp true [35,37,38] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2734,(zp false [6,17,23] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z618,(zp true [11,19] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1412,(zp true [14,31,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2175,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2175,Z2175⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z968,(zp true [26,47] [32] 0 1 (by decide)),Z968,Z968⟩,⟨Z1587,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨bk109.1.2.2.1.1,(zp false [3,18,24] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3180,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,(zb 17 4 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z139⟩,⟨Z1125,(zp true [11,21,22] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1862,(zp true [26,28,59] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2575,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z366 8),(zb 47 0 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),(zp true [14,19,22] [] 0 0 (by decide)),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2021,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2021,Z2021⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [6,20,39] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [14,21] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp true [14,38,62] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2999,(zp false [17,20,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z995,(zp true [31,47] [16] 1 0 (by decide)),Z995,Z995⟩,⟨Z1608,(zp true [21,26,28] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk109.2.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3258,(zp false [18,53,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u56 (zu 63 0 [61,55,31] (by decide)) 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u92 Z1032 92),(zp true [37,62] [32] 0 1 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1629,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1629,Z1629⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 4 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1161,(zp true [11,26,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1886,(zp true [28,37,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2652,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 57 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1293,(zp true [14,21,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u8 Z2056 8),(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2843 56),(zp false [6,30,39] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [19,35] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1513 u94 94),(zp true [19,22,31] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3077 u28 28),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1083,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z1083,Z1083⟩,⟨Z1755,(zp true [22,26,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u8 Z310 8),(zb 33 5 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),(R u8 Z310 8)⟩,⟨Z1181,(zp true [11,31,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1955,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 61 3 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1387 92),(zp true [14,26,59] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2096 u120 120),(zp false [17,39] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2859 56),(zp false [6,51,63] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [22,37] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1575,(zp true [19,31,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 11 3 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1105,(zp true [11,14,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,38,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z354 8),(zb 41 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),(R u8 Z354 8)⟩,⟨Z1197,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1197,Z1197⟩,⟨Z1990,(zp true [35,41,47] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2748 56),(zp false [6,17,39] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,28] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [14,31,62] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨Z2196,(zp false [23,51] [46] 0 1 (by decide)),Z2196,Z2196⟩,⟨Z2952,(zp false [17,18,30] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z972,(zp true [28,35] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1591,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3211,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 18 2 (by decide)),(zp false [24,33,63] [] 0 0 (by decide)),(R u8 Z160 8)⟩,⟨(R Z1143 u94 94),(zp true [11,21,35] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1867,(zp true [26,31,47] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zb 47 4 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1232,(zp true [14,19,35] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2029,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2029,Z2029⟩,⟨(R u56 Z2797 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z750,(zp true [14,28] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u92 Z1464 92),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z1002,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z1002,Z1002⟩,⟨Z1612,(zp true [21,26,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,23,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3263,(zp false [20,23,30] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 0 [59,47,31] (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1038,(zp true [38,59] [32] 0 1 (by decide)),Z1038,Z1038⟩,⟨(R u92 Z1658 92),(zp true [21,41,47] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 30 0 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1165,(zp true [11,26,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1890,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨Z2668,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z498 78),(zb 59 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp true [14,22,28] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u56 Z2061 56),(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2847 56),(zp false [6,30,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1517 u94 94),(zp true [19,22,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.2.1.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u92 Z3087 92),(zp false [17,39,51] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1093,(zp true [11,14,21] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1770,(zp true [22,28,47] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z341,(zb 35 3 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z341⟩,⟨Z1185,(zp true [11,31,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1964,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 6 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1391 92),(zp true [14,28,41] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [18,23] [46] 0 1 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u56 Z2864 56),(zp false [6,54,57] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 Z927 90),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1579,(zp true [19,35,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 14 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1109,(zp true [11,19,28] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1837,(zp true [22,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zb 42 0 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u56 Z1205 56),(zp true [11,41,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1994 u70 70),(zp true [37,38,47] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2759,(zp false [6,17,63] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,38] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1447 92),(zp true [14,37,41] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2204,(zp false [23,63] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R Z2970 u26 26),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z984,(zp true [28,47] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1600,(zp true [21,22,35] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3236,(zp false [18,39,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z176,(zb 20 2 (by decide)),(zp false [24,54,63] [] 0 0 (by decide)),Z176⟩,⟨Z1148,(zp true [11,21,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1874,(zp true [26,35,47] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u8 Z376 8),(zb 51 1 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(zp true [14,19,59] [] 0 0 (by decide)),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2043,(zp false [3,17] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2828,(zp false [6,23,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,37] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1469,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1469,Z1469⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,24,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z1020 92),(zp true [35,41] [32] 0 1 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1616,(zp true [21,28,38] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,24,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3267,(zp false [20,23,53] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u56 (zu 63 0 [62,55,47] (by decide)) 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1025,(zp true [37,38] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1621,(zp true [21,31,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨Z2475,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2475,Z2475⟩⟩,⟨⟨(R Z188 u72 72),(zb 24 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z188 u72 72)⟩,⟨Z1154,(zp true [11,22,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1879,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨Z2628,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 54 5 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1276 u26 26),(zp true [14,21,28] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2049,(zp false [3,39] [46] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2835 u120 120),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1477,(zp true [19,21,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3047,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zu 63 1 [59,47,31] (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1067,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1067,Z1067⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z251 8),(zb 31 5 (by decide)),(zp false [30,33,63] [] 0 0 (by decide)),(R u8 Z251 8)⟩,⟨Z1173,(zp true [11,28,47] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,35,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2676 u120 120),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 59 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [14,22,59] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u56 Z2066 56),(zp false [6,30] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2852 56),(zp false [6,39,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [19,28,31] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u92 Z3096 92),(zp false [17,51,54] [] 0 0 (by decide)),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 0 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1098,(zp true [11,14,35] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1780,(zp true [22,31,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z346,(zb 38 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z346⟩,⟨Z1190,(zp true [11,37,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1970,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u92 Z599 92),(zb 62 5 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1397,(zp true [14,31,35] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,23,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z959,(zp true [26,37] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1584,(zp true [19,37,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,17,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3174,(zp false [18,23,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 1 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1114,(zp true [11,19,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1856,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z363 8),(zb 44 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),(zp true [11,59,62] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2017,(zp true [37,59,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u92 (R u90 Z1452 90) 92),(zp true [14,38,47] [] 0 0 (by decide)),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u90 Z2988 90),(zp false [17,20,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z990,(zp true [31,37] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1605,(zp true [21,22,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk109.2.2.1.1.1,(zp false [3,20,63] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3246,(zp false [18,51,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 63 0 [61,59,47] (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨(R u92 Z1029 92),(zp true [37,47] [32] 0 1 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1625,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1625,Z1625⟩,⟨(R Z2484 u80 80),(zp false [3,30,54] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z192 u72 72),(zb 26 0 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z192 u72 72)⟩,⟨Z1158,(zp true [11,22,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1883,(zp true [28,31,59] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R u56 Z2646 56),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 55 3 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1284 90),(zp true [14,21,38] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2053 8),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2839,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z787 16),(zp true [19,28] [16] 1 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1506,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1506,Z1506⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3073,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z35,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120) u126 126),(zp false [20,57,63] [] 0 0 (by decide)),Z35⟩,⟨Z1072,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1072,Z1072⟩,⟨Z1731,(zp true [22,26,28] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z300,(zb 33 2 (by decide)),(zp false [30,39,63] [] 0 0 (by decide)),Z300⟩,⟨Z1178,(zp true [11,31,35] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1944,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1944,Z1944⟩,⟨(R Z2680 u120 120),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 61 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1371,(zp true [14,26,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2077,(zp false [17,23] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨(R u56 Z2856 56),(zp false [6,51,53] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [22,28] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1572,(zp true [19,31,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,54,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 9 3 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1102,(zp true [11,14,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,37,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z350 u72 72),(zb 38 4 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R Z350 u72 72)⟩,⟨Z1194,(zp true [11,37,62] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1981,(zp true [35,37,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u56 Z2736 56),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,19] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [14,31,47] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨Z2176,(zp false [23,30] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2942,(zp false [17,18,23] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z969,(zp true [26,59] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1588,(zp true [19,47,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3181,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,(zb 17 5 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z141⟩,⟨Z1128,(zp true [11,21,26] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1863,(zp true [26,28,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zb 47 1 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u56 (R u8 Z1221 8) 56),(zp true [14,19,26] [] 0 0 (by decide)),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2025,(zp true [41,47,59] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2787,(zp false [6,20,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [14,22] [32] 0 1 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u92 Z1457 92),(zp true [14,41,47] [] 0 0 (by decide)),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [39,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,23,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z996,(zp true [31,47] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1609,(zp true [21,26,31] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,23,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,(zp false [18,57,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [61,47,31] (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u92 Z1033 92),(zp true [38,41] [32] 0 1 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u16 Z1641 16),(zp true [21,38,41] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 5 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1162,(zp true [11,26,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1887,(zp true [28,37,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2662,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z492 78),(zb 57 2 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨(R u56 Z2057 56),(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),(zp false [6,30,51] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [19,47] [16] 1 0 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1514 u94 94),(zp true [19,22,47] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3078 u28 28),(zp false [17,30,54] [] 0 0 (by decide)),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 2 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1089,(zp true [59,62] [32] 0 1 (by decide)),Z1089,Z1089⟩,⟨Z1756,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z320,(zb 35 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z320⟩,⟨Z1182,(zp true [11,31,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1956,(zp true [31,38,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1388 92),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [17,51] [46] 0 1 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2860 56),(zp false [6,53,54] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [22,41] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1576,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1576,Z1576⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 4 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1106,(zp true [11,19,21] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.2.2.2,(zp true [22,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zb 41 2 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1199,(zp true [11,41,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨(R Z1991 u70 70),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2749 56),(zp false [6,17,51] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,31] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u92 Z1444 92),(zp true [14,35,41] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2201,(zp false [23,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2958,(zp false [17,18,39] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z979,(zp true [28,37] [32] 0 1 (by decide)),Z979,Z979⟩,⟨Z1592,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2328 109),(zp false [3,18,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z161,(zb 18 3 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z161⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [11,21,37] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1869,(zp true [26,31,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(m.conC 10 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1238,(zp true [14,19,37] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2032,(zp true [47,59,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2807,(zp false [6,23,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z764,(zp true [14,31] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1466,(zp true [14,47,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.2,(zp false [51,54] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z1005,(zp true [31,62] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨Z1613,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1613,Z1613⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,23,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3264,(zp false [20,23,33] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u56 (zu 63 0 [55,47,31] (by decide)) 56),(zp false [20,33,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1042,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1042,Z1042⟩,⟨Z1660,(zp true [21,41,59] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨Z1166,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1166,Z1166⟩,⟨bk45.1.1.2.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2669,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 59 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1341 90),(zp true [14,22,31] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2062 8),(zp false [6,23] [40] 1 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2848 56),(zp false [6,33,39] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1521,(zp true [19,26,31] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3089,(zp false [17,39,53] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z1094,(zp true [11,14,22] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1772,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1772,Z1772⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z342,(zb 37 0 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),Z342⟩,⟨Z1186,(zp true [11,35,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1965,(zp true [31,41,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z559,(zb 62 1 (by decide)),Z559,Z559⟩,⟨(R u92 Z1392 92),(zp true [14,28,47] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u56 Z2865 56),(zp false [6,57,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z932,(zp true [22,62] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1580,(zp true [19,35,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 14 3 (by decide)),(zp false [23,51,63] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1110,(zp true [11,19,31] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1841,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z359 8),(zb 42 2 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),(R u8 Z359 8)⟩,⟨(R u8 Z1207 8),(zp true [11,47,59] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1995 u70 70),(zp true [37,41,47] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2770,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,41] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1448 92),(zp true [14,37,47] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2206,(zp false [23,63] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R Z2971 u26 26),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z985,(zp true [28,59] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1601,(zp true [21,22,37] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3237,(zp false [18,39,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z177,(zb 20 3 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z177⟩,⟨Z1149,(zp true [11,21,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1875,(zp true [26,37,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z406,(zb 51 5 (by decide)),Z406,Z406⟩,⟨(R (R Z1252 u72 72) u120 120),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2044,(zp false [3,23] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2830,(zp false [6,23,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z774 u80 80),(zp true [14,38] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1471,(zp true [19,21,26] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,24,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1021,(zp true [35,47] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1617,(zp true [21,28,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3268,(zp false [20,23,57] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u92 Z1026 92),(zp true [37,41] [16] 1 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1622,(zp true [21,31,59] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2478,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩⟩,⟨⟨(R Z189 u72 72),(zb 24 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z189 u72 72)⟩,⟨Z1155,(zp true [11,22,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1880,(zp true [26,47,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2634 56),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z455,(zb 55 0 (by decide)),Z455,Z455⟩,⟨(R Z1279 u26 26),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,(zp false [3,39] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R Z2836 u120 120),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1503,(zp true [19,21,41] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨Z2242,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3052,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u126 126),(zp false [20,51,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1068,(zp true [41,62] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z259 8),(m.conC 11 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u8 Z259 8)⟩,⟨Z1175,(zp true [11,28,59] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨bk109.1.1.2.2.2.1,(zp true [31,37,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2677 u120 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1353 90),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u56 (R u8 Z2068 8) 56),(zp false [6,39] [40] 1 0 (by decide)),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u56 Z2853 56),(zp false [6,39,54] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z883,(zp true [21,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R Z1541 u26 26),(zp true [19,28,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u92 Z3098 92),(zp false [17,51,63] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 6 4 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1099,(zp true [11,14,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1781,(zp true [22,31,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 38 1 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1191,(zp true [11,37,47] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1972,(zp true [31,59,62] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u92 Z605 92),(zp true [59] [16,32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1401,(zp true [14,31,37] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2155,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z960,(zp true [26,38] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1585,(zp true [19,38,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.1.2,(zp false [3,18,20] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3176,(zp false [18,24,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 2 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1115,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨Z1858,(zp true [26,28,31] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zb 44 2 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2018,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨(R (R Z2784 u120 120) u126 126),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [11,62] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp true [14,38,59] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u90 Z2992 90),(zp false [17,20,53] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z992,(zp true [31,38] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1606,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1606,Z1606⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3252,(zp false [18,51,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zu 63 0 [61,59,31] (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.1⟩,⟨(R u92 Z1030 92),(zp true [37,59] [32] 0 1 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1627,(zp true [21,37,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2485 u80 80),(zp false [3,30,63] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z193 u72 72),(zb 26 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z193 u72 72)⟩,⟨Z1159,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1159,Z1159⟩,⟨Z1884,(zp true [28,31,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2647 56),(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 9 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1286 90),(zp true [14,21,41] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2054,Z2054⟩,⟨(R u56 Z2841 56),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [19,28] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1507,(zp true [19,21,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3074 u28 28),(zp false [17,30,39] [] 0 0 (by decide)),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120),(zp false [23,24,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1076,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1076,Z1076⟩,⟨Z1742,(zp true [22,26,31] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 33 3 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R u8 Z308 8)⟩,⟨Z1179,(zp true [11,31,37] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1949,(zp true [31,37,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2681,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 7 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1383 u28 28),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2080,(zp false [17,23] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R u56 Z2857 56),(zp false [6,51,54] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z906,(zp true [22,31] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1573,(zp true [19,31,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,54,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z88,(zb 11 1 (by decide)),(zp false [23,33,63] [] 0 0 (by decide)),Z88⟩,⟨Z1103,(zp true [11,14,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zb 38 5 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),(R Z351 u72 72)⟩,⟨Z1195,(zp true [11,38,47] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z1983,(zp true [35,37,59] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u56 Z2737 56),(zp false [6,17,30] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp true [14,31,59] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨Z2177,(zp false [23,39] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2946,(zp false [17,18,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z970,(zp true [26,62] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1589,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3182,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 18 0 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),(R u8 Z158 8)⟩,⟨Z1134,(zp true [11,21,28] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1864,(zp true [26,31,37] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zb 47 2 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1228,(zp true [14,19,28] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z2026,(zp true [41,47,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2795 56),(zp false [6,20,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z724,(zp true [14,26] [16] 1 0 (by decide)),Z724,Z724⟩,⟨(R u92 Z1458 92),(zp true [14,41,62] [] 0 0 (by decide)),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨bk107.2.1.1.1.1,(zp false [39,63] [40] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z999,(zp true [31,59] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1610,(zp true [21,26,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3261,(zp false [20,23,24] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u56 (zu 63 0 [59,55,47] (by decide)) 56),(zp false [20,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1034,(zp true [38,47] [16] 1 0 (by decide)),Z1034,Z1034⟩,⟨(R Z1647 u28 28),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 29 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1163,(zp true [11,26,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1888,(zp true [28,41,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2663,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z496 78),(zb 57 3 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [14,21,62] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u8 Z2058 8),(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2845 56),(zp false [6,30,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [19,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1515 u94 94),(zp true [19,22,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3083,(zp false [17,30,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 9 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z1090,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1090,Z1090⟩,⟨Z1768,(zp true [22,26,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z326,(zb 35 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z326⟩,⟨Z1183,(zp true [11,31,59] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1959,(zp true [31,41,47] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 61 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1389 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [17,63] [40] 1 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u56 Z2861 56),(zp false [6,53,57] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [22,47] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1577,(zp true [19,31,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 Z2312 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 14 0 (by decide)),(zp false [23,39,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1107,(zp true [11,19,22] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,41,59] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u8 Z356 8),(zb 41 3 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),(R u8 Z356 8)⟩,⟨Z1200,(zp true [11,41,59] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨(R Z1992 u70 70),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2750 56),(zp false [6,17,53] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,35] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u92 Z1445 92),(zp true [14,35,47] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2202,(zp false [23,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2963,(zp false [17,18,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z981,(zp true [28,38] [32] 0 1 (by decide)),Z981,Z981⟩,⟨Z1594,(zp true [21,22,26] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨Z2329,(zp false [3,18,57] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3234,(zp false [18,30,51] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z165,(zb 20 0 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),Z165⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1870,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z372 8),(zb 48 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1248 u72 72),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2038,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2038,Z2038⟩,⟨Z2813,(zp false [6,23,33] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z767,(zp true [14,31] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1467,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨bk107.1.2.2.1.1,(zp false [53,54] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z1008,(zp true [31,62] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1614,(zp true [21,26,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3265,(zp false [20,23,39] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zu 63 1 [62,59,47] (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1063,(zp true [38,62] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨(R u92 Z1669 92),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u49 Z2505 49),(zp false [3,51,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 31 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1167,(zp true [11,26,62] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2670,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z503 78),(zb 59 2 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1342 90),(zp true [14,22,37] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u56 Z2063 56),(zp false [6,23] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2849 56),(zp false [6,33,54] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1523,(zp true [19,26,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u92 Z3091 92),(zp false [17,39,54] [] 0 0 (by decide)),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 2 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1095,(zp true [11,14,26] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1773,(zp true [22,28,62] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨(R u113 Z2521 113),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,(zb 37 1 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),Z343⟩,⟨Z1187,(zp true [11,35,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1966,(zp true [31,47,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z565,(zb 62 2 (by decide)),Z565,Z565⟩,⟨(R u92 Z1393 92),(zp true [14,28,59] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u56 Z2866 56),(zp false [9,20,23] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z941,(zp true [26,28] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1581,(zp true [19,35,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3169,(zp false [18,23,30] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 14 4 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1111,(zp true [11,19,35] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1849,(zp true [22,47,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u8 Z360 8),(zb 42 3 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),(R u8 Z360 8)⟩,⟨(R u56 Z1208 56),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,(zp true [37,41,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2779,(zp false [6,18,30] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1449 92),(zp true [14,37,59] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2972 u26 26),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z986,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z986,Z986⟩,⟨Z1602,(zp true [21,22,38] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3238,(zp false [18,39,54] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z182,(zb 20 4 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z182⟩,⟨Z1151,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1876,(zp true [26,37,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2046,(zp false [3,23] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2831,(zp false [6,23,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z775 u80 80),(zp true [14,41] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1472,(zp true [19,21,28] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,24,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z1022,(zp true [35,59] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1618,(zp true [21,28,59] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3269 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
