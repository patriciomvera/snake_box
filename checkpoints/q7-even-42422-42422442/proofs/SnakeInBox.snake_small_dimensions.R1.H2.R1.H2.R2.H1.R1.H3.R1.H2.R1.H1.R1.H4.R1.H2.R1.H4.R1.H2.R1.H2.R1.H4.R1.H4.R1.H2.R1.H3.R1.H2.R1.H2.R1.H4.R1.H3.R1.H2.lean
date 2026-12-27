import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s40404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 9002857859474782650376) (lf 57349)) (node (lf 1400995) (lf 1116979577059827742) (lf 7010609516003201613862) (lf 1400995)) (node (lf 94905178124558541550665754) (lf 5100797980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 1144016568389730362) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740061028098481635332) (lf 3359023) (lf 9002803818478277361676) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 1008908582051905594) (lf 8781505966376422457404) (lf 32438747504683)) (node (lf 35738356260913) (lf 954849988058808350) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 1004380791356112904) (lf 16443613413) (lf 16443613413))) (node (node (lf 11879440521) (lf 3408215) (lf 1071944682177413140) (lf 11879440521)) (node (lf 34637904994343) (lf 711652308303462424) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 9371900844932887904296) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 116011228725310) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13745439023113) (lf 878296495538143256) (lf 1098981673909780540) (lf 13745439023113)) (node (lf 32439284424723) (lf 9150539907251877609496) (lf 32439284424723) (lf 32439284424723)) (node (lf 778311) (lf 9371783754641110941742) (lf 778311) (lf 778311)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1204363) (lf 3326217) (lf 6936615359831718608908) (lf 1204363)) (node (lf 1368103) (lf 783720904101576748) (lf 7010555475006696325162) (lf 1368103)) (node (lf 1548349) (lf 1117005965339246620) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 927851479636181056) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3424567) (lf 9002947933666353479692) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 136347495432227) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377215173) (lf 9150539910550412492830) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 122606285062156) (lf 16577798375) (lf 16577798375))) (node (node (lf 936836692953890952) (lf 3162467) (lf 846766900637040676) (lf 936836692953890952)) (node (lf 91277957943850287122137102) (lf 6862963498122637312024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 7822239236948668891180) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 1004406082002976804) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969714099905612644488) (lf 954870333587488792) (lf 6272640672762163413028) (lf 7969714099905612644488)) (node (lf 1466533) (lf 774711497837576220) (lf 1466533) (lf 1466533)) (node (lf 1630359) (lf 1116988373153185838) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 738678308946083848) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 1062937482385784844) (lf 4630814725)) (node (lf 1384489) (lf 1144008874291871788) (lf 9002866885365735079978) (lf 1384489)) (node (lf 69823350956091) (lf 6862963501421172195358) (lf 69823350956091) (lf 69823350956091)) (node (lf 942147) (lf 1144030862041055296) (lf 942147) (lf 942147))) (node (node (lf 42333143932939) (lf 3178821) (lf 1071944681774759950) (lf 42333143932939)) (node (lf 33538393350157) (lf 136350381572172) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259987013) (lf 783718698434543656) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 1004384090293698574) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46731190542357) (lf 3211631) (lf 1071947981517602854) (lf 46731190542357)) (node (lf 131404458746027) (lf 8264961083723387158552) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027448521) (lf 1008900880973955116) (lf 14027448521) (lf 14027448521)) (node (lf 16040730801) (lf 1004406082405629994) (lf 16040730801) (lf 16040730801))) (node (node (lf 10478164998020038606868) (lf 107214597963804) (lf 7231916400593078714404) (lf 10478164998020038606868)) (node (lf 11437512784544503578662) (lf 94563100622876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 9371783759039157452854) (lf 16711885013) (lf 16711885013)) (node (lf 2056379) (lf 7231862342004387381256) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 6494019602851450667020) (lf 2617368583)) (node (lf 128104984289447) (lf 107214598045750) (lf 8560145030894435418160) (lf 128104984289447)) (node (lf 69823216607263) (lf 819741997895434270) (lf 69823216607263) (lf 69823216607263)) (node (lf 8929278100447367282850) (lf 1144030862041055308) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480971) (lf 3359055) (lf 7674692289463813898254) (lf 10671480971)) (node (lf 97318390243469) (lf 1144037461594194016) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 9371783751342576058408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1004399483859370004) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3539321) (lf 936845490254381104) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 1143997876692058136) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045589) (lf 9150512896649229615148) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 1004417077924724784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191075032088930599054) (lf 139648916504604) (lf 8707745998485074772004) (lf 8191075032088930599054)) (node (lf 16711606441) (lf 100059853537308) (lf 16711606441) (lf 16711606441)) (node (lf 104576584825608356753915930) (lf 7822347328837284118582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 8707628889501600137224) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 8781505937789120135176) (lf 155659)) (node (lf 55528357437477) (lf 1144003926154002462) (lf 8707709970787567370278) (lf 55528357437477)) (node (lf 103916399648939) (lf 136347495432220) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 1008908577555447866) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205152083657170948) (lf 3178801) (lf 7674692288364302270476) (lf 9740205152083657170948)) (node (lf 90068884478223274941366282) (lf 1144016570873266234) (lf 8781532987974186729532) (lf 90068884478223274941366282)) (node (lf 1441187619047702576) (lf 7822320294045380313118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 950352988990685192) (lf 16443547813) (lf 16443547813))) (node (node (lf 14027202703) (lf 3359067) (lf 6494019607249497178132) (lf 14027202703)) (node (lf 61027123601455) (lf 9371657641756916432920) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 6715398563727063498796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941733) (lf 127558315409512) (lf 1941733) (lf 1941733))) (node (node (lf 1261056275853262856) (lf 878301993096364056) (lf 1098982773421408318) (lf 1261056275853262856)) (node (lf 11289920815357025861650) (lf 9372062965723380514840) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777875) (lf 954858784151830574) (lf 1777875) (lf 1777875)) (node (lf 8523800679) (lf 7674476113383164837896) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3326221) (lf 6493920523659648335884) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 94562295316515) (lf 8707655929791062081578) (lf 88859811084653856798556166)) (node (lf 35738221912093) (lf 1144030862041055260) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714764496) (lf 1144024264971190336) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 3506491) (lf 720657313769357326) (lf 9597722763)) (node (lf 33538393350187) (lf 139648916504640) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 9372062969021915398174) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1004396184787566604) (lf 16040911047) (lf 16040911047))) (node (node (lf 936845490254872712) (lf 3178857) (lf 1044925284241702948) (lf 936845490254872712)) (node (lf 97318524510351) (lf 7822194189957278826520) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 837764092986343468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 1062972118612672548) (lf 17114718383) (lf 17114718383))) (node (node (lf 3959676955) (lf 1116982327987077144) (lf 8560036937906308562980) (lf 3959676955)) (node (lf 16443138213) (lf 900812289282998300) (lf 16443138213) (lf 16443138213)) (node (lf 6510288981) (lf 9371873826633658515502) (lf 6510288981) (lf 6510288981)) (node (lf 16712130805) (lf 801728703729385480) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 6936714439023520940044) (lf 13221568645)) (node (lf 26940786663433) (lf 95668450885678) (lf 8560226092389193351210) (lf 26940786663433)) (node (lf 35738356146207) (lf 8264916051025648255006) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 954873077803089992) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3293509) (lf 6936714440123032567822) (lf 9887797112474035109892)) (node (lf 59927477723173) (lf 1008919579315667022) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 8264925063722461151272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 950352989393338382) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 846770199171924010) (lf 10182981044251920580612)) (node (lf 131403384938639) (lf 7379535382582227583000) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712335) (lf 7600959372857044434988) (lf 1712335) (lf 1712335)) (node (lf 15638077617) (lf 950373881993625642) (lf 15638077617) (lf 15638077617))) (node (node (lf 1302559) (lf 13086752796) (lf 9002803831672416895012) (lf 1302559)) (node (lf 12819292339) (lf 1116987273641295900) (lf 12819292339) (lf 12819292339)) (node (lf 15101272217) (lf 954863182198341686) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 6272640657369000624136) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 7674611223571009454092) (lf 11208302727)) (node (lf 11879653541) (lf 1008906383028650038) (lf 8707746005082144538672) (lf 11879653541)) (node (lf 105015911243935) (lf 8264961087021922041886) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047258181) (lf 8265096221399022469198) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3490127) (lf 8560145012202737745934) (lf 11745222791)) (node (lf 130304812884109) (lf 774702701744455704) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443753096) (lf 954855485616947240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 90170691674148) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563207) (lf 3359103) (lf 1098975076840013872) (lf 2080563207)) (node (lf 1369129474381430824) (lf 8265042148516679974936) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102762974726248130400632852) (lf 9371900847131911159852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932047444) (lf 1071979318672736304) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 8191210140077751713934) (lf 878304192522305566) (lf 6494019617145101828134) (lf 8191210140077751713934)) (node (lf 2039961) (lf 1008906378532012060) (lf 2039961) (lf 2039961)) (node (lf 2056413) (lf 8265096208204882935862) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 7231916385199915925512) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560226073697495678984) (lf 1138821)) (node (lf 10773348921001831055364) (lf 783718705078321192) (lf 8560145025396877279270) (lf 10773348921001831055364)) (node (lf 102816351084699) (lf 1008916274136809500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 9150512904345811009594) (lf 1810645) (lf 1810645))) (node (node (lf 110511187370119) (lf 3162419) (lf 9002857861673805905932) (lf 110511187370119)) (node (lf 96218878664843) (lf 10939367488) (lf 8707908141265799938108) (lf 96218878664843)) (node (lf 1630403) (lf 954849988058906654) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1004407179635572744) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879587981) (lf 3318163) (lf 8560136008302017871892) (lf 11879587981)) (node (lf 34637770743823) (lf 756688305382555672) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028331806735) (lf 783720898263105580) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 134154579869812) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 83567380529176) (lf 1098986071956291652) (lf 10268893321)) (node (lf 16308953267) (lf 86865713807388) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 900815588086579246) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 6272532570977943535624) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 738678309214519308) (lf 1409359877)) (node (lf 127005338443943) (lf 900814494413422636) (lf 7231970447087142141994) (lf 127005338443943)) (node (lf 12685107373) (lf 6346436652957855711262) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976446263456) (lf 136347495530560) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403045515) (lf 3277117) (lf 765699907113009166) (lf 10403045515)) (node (lf 24741897609229) (lf 954873085252239432) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 774711499179786280) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1004406080392364044) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422773267) (lf 3309929) (lf 765703206855852070) (lf 3422773267)) (node (lf 131403519221927) (lf 783709902341521432) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523156041) (lf 7822257251347178405932) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 1004399485067329574) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 1144021517937393688) (lf 7010528450110397169700) (lf 12550627475)) (node (lf 1351829) (lf 1008898681950502940) (lf 1351829) (lf 1351829)) (node (lf 6510288969) (lf 9150593962542034059310) (lf 6510288969) (lf 6510288969)) (node (lf 16712016089) (lf 1044923083607834632) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 8560027917512914272268) (lf 11074183301)) (node (lf 57727649128485) (lf 1008901984982138926) (lf 7010564485504485965872) (lf 57727649128485)) (node (lf 34638576148511) (lf 6862972508620426952734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 9150539933640156676168) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 3424585) (lf 6936741461720796839950) (lf 11610988683)) (node (lf 97318390292645) (lf 1008922875703066708) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 819747496258879528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 1004406080526581774) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295408787) (lf 3309941) (lf 1044928582776586282) (lf 14295408787)) (node (lf 8781442908838841073806) (lf 9150422813661565763608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843409) (lf 9371846803936382615596) (lf 1843409) (lf 1843409)) (node (lf 130857723101360) (lf 1071979318270083114) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10551960982613777399822) (lf 13086851100) (lf 8560136017098110894116) (lf 10551960982613777399822)) (node (lf 12282290327) (lf 95661806960668) (lf 12282290327) (lf 12282290327)) (node (lf 761931) (lf 7822320307239519846454) (lf 761931) (lf 761931)) (node (lf 16443613373) (lf 8560036922513145774088) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 9002776796880513089548) (lf 13355835527)) (node (lf 15637749925) (lf 1144014371850010678) (lf 8707908134668730171440) (lf 15637749925)) (node (lf 140200551833775) (lf 837756397210255390) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693605) (lf 9371954909019137376334) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892968591) (lf 3293521) (lf 765699907515662356) (lf 13892968591)) (node (lf 8707709976289488486540) (lf 83567984214040) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772278987) (lf 900812289551695912) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 122606956314666) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3473791) (lf 1062947379332612146) (lf 10268893319)) (node (lf 11879702701) (lf 1008889885857775640) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 6863008546213539004462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007283) (lf 1004417078730031164) (lf 2007283) (lf 2007283))) (node (node (lf 15100813465) (lf 900827138461597726) (lf 8560054953404329705510) (lf 15100813465)) (node (lf 34638710399027) (lf 900822184887795740) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 9371954895824997842998) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 8781442887394336833544) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 6051171644292049518604) (lf 1138823)) (node (lf 15369314469) (lf 1008913530189774888) (lf 8560226090190170095654) (lf 15369314469)) (node (lf 9224227824150620029082) (lf 123151745384476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778271) (lf 9150593969139103825978) (lf 778271) (lf 778271))) (node (node (lf 13490266249) (lf 3309875) (lf 8560172032700990390284) (lf 13490266249)) (node (lf 129205167022219) (lf 116559171977280) (lf 7674728344649111994430) (lf 129205167022219)) (node (lf 46734412128261) (lf 7822347315643144585246) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 1004417075240370184) (lf 7449927751) (lf 7449927751))) (node (node (lf 14027071625) (lf 3473761) (lf 747687708834709540) (lf 14027071625)) (node (lf 61027123585039) (lf 9150341748868272947224) (lf 61027123585039) (lf 61027123585039)) (node (lf 100948774286038799349235726) (lf 9150368781461153497132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538449985582) (lf 1004396186398179364) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780617) (lf 89620398833688) (lf 1098992669026058320) (lf 10805780617)) (node (lf 133602945163411) (lf 954849988058529820) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827015) (lf 9371846805035894243374) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 8781289765007005958152) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 846764700271607820) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 1008900885470511148) (lf 8781496949281563050026) (lf 8486322024707362447522)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1117005965339246656) (lf 827427) (lf 827427))) (node (node (lf 13624500363) (lf 3440961) (lf 855771899660582926) (lf 13624500363)) (node (lf 59926403964941) (lf 113262784528460) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 7822194198753371848744) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004680) (lf 1044957718492545036) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 15944596496403) (lf 3244397) (lf 855775199403425830) (lf 15944596496403)) (node (lf 105015105904807) (lf 9150368770466037219352) (lf 105015105904807) (lf 105015105904807)) (node (lf 1513254010252525640) (lf 900814488306450476) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040960209) (lf 950356289807319082) (lf 16040960209) (lf 16040960209))) (node (node (lf 33537051025421) (lf 107213926793244) (lf 8707628904894762926116) (lf 33537051025421)) (node (lf 1098981675118133396) (lf 819749693805658140) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5973286937) (lf 7379535399074901999670) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 6125057697579801018376) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1105927) (lf 3490079) (lf 6494001588452941152268) (lf 1105927)) (node (lf 11342766245) (lf 1144009973803499566) (lf 8560136023695180660784) (lf 11342766245)) (node (lf 69823216705567) (lf 8264925058224903012382) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 954876376337989708) (lf 1925283) (lf 1925283))) (node (node (lf 43432789794823) (lf 3375437) (lf 8560081961807954444302) (lf 43432789794823)) (node (lf 130303739125925) (lf 1144030864524427348) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7379535391378320605224) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 1099000914155307022) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295408773) (lf 3408249) (lf 801737501433020464) (lf 14295408773)) (node (lf 26941189365801) (lf 927825091357048856) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 1116987273641558060) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1004407182319927344) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014166282395) (lf 123156241842204) (lf 8560145024297365651492) (lf 105014166282395)) (node (lf 1499305) (lf 1008901980485435420) (lf 1499305) (lf 1499305)) (node (lf 679963) (lf 954863182198439990) (lf 679963) (lf 679963)) (node (lf 137455329837244) (lf 7010528434717234380808) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 1122313) (lf 3260715) (lf 7674638245168773726220) (lf 1122313)) (node (lf 128104984289417) (lf 900827140340645946) (lf 7231979464182001549372) (lf 128104984289417)) (node (lf 1144019321196298414) (lf 9371783745845017919518) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906709733) (lf 9372062998708729348180) (lf 15906709733) (lf 15906709733))) (node (node (lf 10805698701) (lf 3424597) (lf 855771900063236116) (lf 10805698701)) (node (lf 26941189349415) (lf 1143997876691763224) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710733) (lf 1008898681950797864) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 116010423418930) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 734173610880778264) (lf 936852087324147772) (lf 10671546503)) (node (lf 11879686313) (lf 8265069170114444247064) (lf 11879686313) (lf 11879686313)) (node (lf 974937) (lf 9371765740242601426990) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 1062972120357503038) (lf 16712114405) (lf 16712114405))) (node (node (lf 352291) (lf 927848736225869854) (lf 7674638259462424887334) (lf 352291)) (node (lf 67624059232299) (lf 1008908577555300380) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056395) (lf 927843783054721082) (lf 2056395) (lf 2056395)) (node (lf 8523817025) (lf 7674692286165279014920) (lf 8523817025) (lf 8523817025)))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 7231979435594699227144) (lf 155653)) (node (lf 1466531) (lf 1116982328389730334) (lf 7231970444888118886438) (lf 1466531)) (node (lf 94905178124558541550600218) (lf 113254932676636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 7822320309438543102010) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3440943) (lf 8560090967907697573900) (lf 9740205143286557491204)) (node (lf 32438747488267) (lf 1008913531397734458) (lf 7674728343549600366652) (lf 32438747488267)) (node (lf 4362592317) (lf 1008893184392560670) (lf 4362592317) (lf 4362592317)) (node (lf 15906676933) (lf 122606285029384) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026924169) (lf 3424599) (lf 1098966279941685268) (lf 14026924169)) (node (lf 26941189316623) (lf 7822131139562495524888) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9150593959243499175976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194458083372) (lf 122608298491966) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1261021641035644936) (lf 783715955561054232) (lf 882809991307231294) (lf 1261021641035644936)) (node (lf 11289668611578869858322) (lf 9371900836136794882072) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 581655) (lf 900815587818078254) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3195149) (lf 8559928838321111941132) (lf 1335435)) (node (lf 30239724216359) (lf 878297596391964716) (lf 7231916403891613597738) (lf 30239724216359)) (node (lf 35738222026797) (lf 1144027563506122780) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 954873077803057216) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3506487) (lf 8707908114877520871436) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 136350381572160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1026937276696404162) (lf 9371900839435329765406) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 950349690724188172) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489046913160) (lf 3195235) (lf 855774099891798052) (lf 936845489046913160)) (node (lf 91277957943849737030778894) (lf 774702703086764056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 8264961094718503436332) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1004407181514620964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 1008895936929988632) (lf 6494001601647080685604) (lf 1269787)) (node (lf 1466517) (lf 783718697226534940) (lf 1466517) (lf 1466517)) (node (lf 2023575) (lf 1144009971320061998) (lf 2023575) (lf 2023575)) (node (lf 8121147509) (lf 747685508200841224) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 6125057699778824273932) (lf 9463472261)) (node (lf 26940786663461) (lf 1144021519279570988) (lf 7674728333653995716650) (lf 26940786663461)) (node (lf 35738356211759) (lf 774706001621647390) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 1117015860944044096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217674763) (lf 3195205) (lf 1098966279539032078) (lf 42334217674763)) (node (lf 59927477755949) (lf 136352529055820) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 783718699239850024) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 122606285078542) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 46730922074117) (lf 3244399) (lf 1098969579281874982) (lf 46730922074117)) (node (lf 131403384971407) (lf 9150404799263056248856) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 1116987273641459756) (lf 14027448521) (lf 14027448521)) (node (lf 15906709713) (lf 950363986388828202) (lf 15906709713) (lf 15906709713))) (node (node (lf 10478164998020038606860) (lf 102265520603164) (lf 7674638258362913259556) (lf 10478164998020038606860)) (node (lf 11437512784544503578646) (lf 927836086473162780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368537) (lf 900819985864589366) (lf 14564368537) (lf 14564368537)) (node (lf 17114816755) (lf 7674584199774221926408) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 6936741460621285212172) (lf 2617434119)) (node (lf 11342766217) (lf 927848737836482614) (lf 9002866888664269963312) (lf 11342766217)) (node (lf 105015911309487) (lf 7379517371482252951582) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 1117015860944044108) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3408207) (lf 8560136005003482988558) (lf 11745222795)) (node (lf 130304007577765) (lf 1144037463741677664) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 900812289283194920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 1004407180440879124) (lf 7181262891) (lf 7181262891))) (node (node (lf 1677910023) (lf 3187075) (lf 1044931881311469616) (lf 1677910023)) (node (lf 11215908654132681343016) (lf 900803493458673688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 9371873825534146887724) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1044957720908464176) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 139651063988252) (lf 8560226089090658467876) (lf 8191210140627843104918)) (node (lf 16711606425) (lf 900819985864507420) (lf 16711606425) (lf 16711606425)) (node (lf 1827037) (lf 8265069186607118663734) (lf 1827037) (lf 1827037)) (node (lf 8523833455) (lf 8781415865796572561416) (lf 8523833455) (lf 8523833455))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 7674728314962298044424) (lf 548883)) (node (lf 10773096719422698307588) (lf 1144021518340046878) (lf 8781496947082539794470) (lf 10773096719422698307588)) (node (lf 105015911276715) (lf 139646432968732) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 1116994970222952506) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778631) (lf 3211569) (lf 8560136003903971360780) (lf 10268778631)) (node (lf 90068884532266470469812234) (lf 1144021520219095098) (lf 8560226102284798001212) (lf 90068884532266470469812234)) (node (lf 565315) (lf 8265042151815214858270) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1004396184519131144) (lf 15369543845) (lf 15369543845))) (node (node (lf 10805682313) (lf 3391835) (lf 6936741465019331723284) (lf 10805682313)) (node (lf 61026184060943) (lf 6346436649659320827928) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 6862972516317008347180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676909) (lf 129756533358700) (lf 15906676909) (lf 15906676909))) (node (node (lf 1261056275853246472) (lf 878304192119652376) (lf 1044942876427747396) (lf 1261056275853246472)) (node (lf 92487031319406406267060242) (lf 756691601501437980) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1827033) (lf 1008901980485582894) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 8559919828922833928200) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 6936642381429482881036) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 94568939257900) (lf 9002803834970951778346) (lf 88859811120682653817520134)) (node (lf 1423172670715281452) (lf 1117015860944044060) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8302034753247350751392) (lf 113254932774976) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10403029131) (lf 3522875) (lf 6124985643284297842702) (lf 10403029131)) (node (lf 26941055131661) (lf 139651063988288) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276495052932) (lf 6420241649148895789096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 950356287794053132) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3211625) (lf 1062939682751217700) (lf 1204243)) (node (lf 131403519221931) (lf 8264916047727113371672) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125265038) (lf 7379535393577343860780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 1071979317867429924) (lf 16040714415) (lf 16040714415))) (node (node (lf 10671579283) (lf 1116976278525206552) (lf 8707610890496253411364) (lf 10671579283)) (node (lf 1548453) (lf 92364077334556) (lf 1548453) (lf 1548453)) (node (lf 5973385289) (lf 8265096203806836424750) (lf 5973385289) (lf 5973385289)) (node (lf 16712130793) (lf 846764700003172360) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 7010501415318493364236) (lf 10000375941)) (node (lf 57727649128487) (lf 107214061174830) (lf 8707800044979138199594) (lf 57727649128487)) (node (lf 69823350956079) (lf 9150359766565317345310) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 1008916274136842312) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 6936723447322287325198) (lf 9887797121270128132100)) (node (lf 59926403915789) (lf 1117005968225271886) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 9371729708147047514152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 1004396184921784334) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 855777398426681386) (lf 10182981046450943836164)) (node (lf 131404458745999) (lf 837753098675372056) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206729) (lf 7822320301741961707564) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 1044951123436044330) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 34636696838159) (lf 109962102112284) (lf 7010609514903689986084) (lf 34636696838159)) (node (lf 12282388647) (lf 1144008871808172060) (lf 12282388647) (lf 12282388647)) (node (lf 16711885001) (lf 1008906378532094006) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 6494001586253917896712) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 8560054939110678544396) (lf 13355786375)) (node (lf 97318121808009) (lf 1008913531129298998) (lf 8560226095687728234544) (lf 97318121808009)) (node (lf 140200551866543) (lf 9150404802561591132190) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258149) (lf 9150539936938691559502) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892706439) (lf 3539279) (lf 8781713106670514438158) (lf 13892706439)) (node (lf 6936768500368374268044) (lf 783709901133414424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1008898681950699560) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 122606553661476) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 3383707) (lf 855781796473192498) (lf 3691241495)) (node (lf 1369129474381414440) (lf 9150485864056349065240) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134704470204565) (lf 9150593961442522431532) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114419) (lf 1099000916437008432) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805829785) (lf 89620801388574) (lf 6936741474914936373286) (lf 10805829785)) (node (lf 16711491737) (lf 1116992771199516700) (lf 16711491737) (lf 16711491737)) (node (lf 1810587) (lf 9150539923744552026166) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 7674638242969750470664) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 8707800026287440527368) (lf 1204357)) (node (lf 10773348923200854310916) (lf 92369916002344) (lf 7674728331454972461094) (lf 10773348923200854310916)) (node (lf 138001260109995) (lf 1117002666804314140) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 8265096210403906191418) (lf 794719) (lf 794719))) (node (node (lf 10268778629) (lf 3195187) (lf 8560145011103226118156) (lf 10268778629)) (node (lf 129204361732267) (lf 13086851136) (lf 8781695117560772362300) (lf 129204361732267)) (node (lf 1663171) (lf 1008893184392658974) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 936823494854443016) (lf 7986815079) (lf 7986815079))) (node (node (lf 14027071629) (lf 3375457) (lf 8707709960891962720276) (lf 14027071629)) (node (lf 61027123585067) (lf 7600815246673852039192) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 7600842279266732589100) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 134155385176180) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 88520954912905) (lf 107212584779800) (lf 1044949473497514064) (lf 88520954912905)) (node (lf 12550824083) (lf 900806791724777500) (lf 12550824083) (lf 12550824083)) (node (lf 1728711) (lf 7600959373956556062766) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 6936615357632695353352) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 747685508469276684) (lf 2483101701)) (node (lf 100617059360903) (lf 900827139401121836) (lf 7674692304856976687146) (lf 100617059360903)) (node (lf 1548475) (lf 6715371534432717832222) (lf 1548475) (lf 1548475)) (node (lf 843877) (lf 139646433067072) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3350935) (lf 792721504877281294) (lf 11476787339)) (node (lf 59926403964965) (lf 1008916280780783688) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 7379472340983537303592) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 950363984375562252) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3342697) (lf 792724804620124198) (lf 10403094675)) (node (lf 105015240155279) (lf 783709903146827800) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 8264979109117012951084) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 1004406082137194534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12550627467) (lf 107212987154460) (lf 7231889378995314442276) (lf 12550627467)) (node (lf 2007205) (lf 1116985074618007580) (lf 2007205) (lf 2007205)) (node (lf 8120967257) (lf 9371954891426951331886) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 1062937482117349384) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 8707601870102859120652) (lf 13221666949)) (node (lf 57727112224777) (lf 1008913530592428078) (lf 7010609521500759752752) (lf 57727112224777)) (node (lf 69823216705591) (lf 783713200876404766) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 9371900862525073948744) (lf 1892547) (lf 1892547))) (node (node (lf 11610988677) (lf 3457353) (lf 7010528438015769264142) (lf 11610988677)) (node (lf 97318390292621) (lf 1008922877850550356) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 7600878305864728363048) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 1004407180038225934) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268876933) (lf 3342709) (lf 1062942981286101034) (lf 10268876933)) (node (lf 8781505959783715651726) (lf 9371783742546483036184) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 927836086473424940) (lf 1728595) (lf 1728595)) (node (lf 130857454665904) (lf 1098994318964588586) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10551960982613777367054) (lf 113262784528412) (lf 8707709969688055742500) (lf 10551960982613777367054)) (node (lf 16577388711) (lf 900815587817930780) (lf 16577388711) (lf 16577388711)) (node (lf 761883) (lf 8265042165009354391606) (lf 761883) (lf 761883)) (node (lf 15906611389) (lf 8707610875103090622472) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 6936768482219049484300) (lf 11208417415)) (node (lf 128104447385737) (lf 1144021519950659638) (lf 8781713125362212110384) (lf 128104447385737)) (node (lf 140200551833759) (lf 7822257243650597011486) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 9372062995410194464846) (lf 7852564549) (lf 7852564549))) (node (node (lf 113811198828687) (lf 3342673) (lf 792721505279934484) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 954846689523630104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 7600959370658021179432) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 96767761342512) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 3506559) (lf 1071954578587369522) (lf 12282175639)) (node (lf 11879702697) (lf 1116976278525280280) (lf 11879702697) (lf 11879702697)) (node (lf 9002984002601856041108) (lf 819750793988456494) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114405) (lf 1062965523153518652) (lf 16712114405) (lf 16712114405))) (node (node (lf 123156108132504) (lf 89620801486878) (lf 6567833615037838524454) (lf 123156108132504)) (node (lf 34638710399019) (lf 102259682131996) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 9372062982216054931510) (lf 1728715) (lf 1728715)) (node (lf 1148553160883421374) (lf 7674647250169005228040) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 6124958620587021942796) (lf 1204359)) (node (lf 11611185285) (lf 1116985077504344104) (lf 9002947947960004640806) (lf 11611185285)) (node (lf 9224227824150619963546) (lf 136347495530524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 9371954898024021098554) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3326259) (lf 8707745985290935238668) (lf 110512261243017)) (node (lf 6862972516324592599178) (lf 116561319460928) (lf 8560172060188781084734) (lf 6862972516324592599178)) (node (lf 97926681079912863791333380) (lf 8265069173412979130398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 1044957718224109576) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202697) (lf 3490145) (lf 765702107344224292) (lf 14027202697)) (node (lf 91276186993368266130636814) (lf 9371702677753190219800) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465358) (lf 9371729710346070769708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718443) (lf 950356289404665892) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307817394313) (lf 107212584878104) (lf 1062977066146562152) (lf 119307817394313)) (node (lf 133603213598867) (lf 1008893184392282140) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023647) (lf 927837185985052718) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 720657313366704136) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 855771899526365196) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1008913530458210348) (lf 9002857878166480322602) (lf 8486285992611741450374)) (node (lf 35738356244535) (lf 9371702681051725103134) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 1144027563506122816) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 882793497424855054) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 116559171977292) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 8264916056523206393896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 1062972117002059788) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 46730922074131) (lf 3309933) (lf 882796797167697958) (lf 46730922074131)) (node (lf 96218744414351) (lf 6863008534118911098904) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791076936) (lf 94563100786732) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040960177) (lf 1004399485335765034) (lf 16040960177) (lf 16040960177))) (node (node (lf 33537050976269) (lf 95668450738204) (lf 8781415881189735350308) (lf 33537050976269)) (node (lf 1499191) (lf 837764092583575580) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 837769591349788726) (lf 8120901657) (lf 8120901657)) (node (lf 2089211) (lf 6272631650169745866760) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 6936723446222775697420) (lf 1006706695)) (node (lf 92919941079177) (lf 1144021519413788718) (lf 8707709976285125509168) (lf 92919941079177)) (node (lf 34638307647519) (lf 9150368773764572102686) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 1144027563506122828) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3391821) (lf 8707655914397899292686) (lf 43433863667727)) (node (lf 130304812884139) (lf 1144030866671910996) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595131529) (lf 837761894768394280) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 116009215361044) (lf 7449976939) (lf 7449976939))) (node (node (lf 954846693886673028) (lf 3424633) (lf 846773497706807344) (lf 954846693886673028)) (node (lf 35737416622125) (lf 954846689523925016) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 1144008871808434220) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 950367285326413872) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357582479) (lf 123158389325852) (lf 8707718976887310499876) (lf 88521357582479)) (node (lf 1499289) (lf 1116988373152940060) (lf 1499289) (lf 1499289)) (node (lf 1007691) (lf 1008906378532192310) (lf 1007691) (lf 1007691)) (node (lf 137454792966332) (lf 7231889363602151653384) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 40133852209159) (lf 3309867) (lf 8560081960708442816524) (lf 40133852209159)) (node (lf 15637749897) (lf 107214866579514) (lf 7674701321951836094524) (lf 15637749897)) (node (lf 1144019321196298398) (lf 900806791725056030) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 9372063005305799114848) (lf 16443580645) (lf 16443580645))) (node (node (lf 11879440525) (lf 3473749) (lf 882793497827508244) (lf 11879440525)) (node (lf 34637904994347) (lf 6346391613663047041048) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 1116985074618302504) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860933196) (lf 122607493185586) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12282224791) (lf 878288798956634136) (lf 1044938478381236284) (lf 12282224791)) (node (lf 1450157) (lf 9150512885654113337368) (lf 1450157) (lf 1450157)) (node (lf 729111) (lf 837765192497971246) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 1099000917376532542) (lf 16712114389) (lf 16712114389))) (node (node (lf 417827) (lf 954870333990141982) (lf 8560081975002093977638) (lf 417827)) (node (lf 34638576115755) (lf 1116994970222805020) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 954865381221597242) (lf 1663131) (lf 1663131)) (node (lf 8523620417) (lf 8560136001704948105224) (lf 8523620417) (lf 8523620417)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7674701293364533772296) (lf 548869)) (node (lf 1351717) (lf 1116979577060089886) (lf 7674692302657953431590) (lf 1351717)) (node (lf 105016045559979) (lf 116553870213148) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321693) (lf 927843783054819386) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205152082650513412) (lf 3457327) (lf 7010609501709550452748) (lf 9740205152082650513412)) (node (lf 90067113590792198824411146) (lf 1116994973108994106) (lf 8560172059089269456956) (lf 90067113590792198824411146)) (node (lf 4362592305) (lf 1116979577060065310) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 1004392885984198664) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879587983) (lf 3473751) (lf 6936723450620822208532) (lf 11879587983)) (node (lf 61026184060967) (lf 8264852997332330070040) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 9371954888128416448552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941739) (lf 107762877620292) (lf 1941739) (lf 1941739))) (node (node (lf 10330573011789929414664) (lf 878297595049787416) (lf 936853186835775550) (lf 10330573011789929414664)) (node (lf 11289920815357227327522) (lf 9150593950447406153752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974871) (lf 95662612414510) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 6936606350433440595976) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8781289767206029213708) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 837764099630121004) (lf 7674638261661448142890) (lf 88858040197222780681601030)) (node (lf 35738222026781) (lf 1008922871206674460) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600517712) (lf 1008916274136809536) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3359035) (lf 8781695091172493295628) (lf 2885804043)) (node (lf 1417261) (lf 136347495456832) (lf 1417261) (lf 1417261)) (node (lf 954873085387358340) (lf 9150593953745941037086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 1004392886252634124) (lf 15638257831) (lf 15638257831))) (node (node (lf 936845490254889100) (lf 3228003) (lf 882795697656070180) (lf 936845490254889100)) (node (lf 97318524510375) (lf 7379472332187444281368) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297862) (lf 9150404810258172526636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 1004417077119418404) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080612379) (lf 1008913529116033048) (lf 6936723459416915230756) (lf 2080612379)) (node (lf 2007219) (lf 837761893560287260) (lf 2007219) (lf 2007219)) (node (lf 9076798002143725928598) (lf 7822347324439237607470) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131113) (lf 765699906710355976) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 6272631652368769122316) (lf 10000343173)) (node (lf 22542605918217) (lf 878301994572759086) (lf 8560172049193664806954) (lf 22542605918217)) (node (lf 35738356211743) (lf 7379472335485979164702) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1144037459110920256) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3227973) (lf 6125057700878335901710) (lf 42334217805837)) (node (lf 59926672416781) (lf 139651063988300) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 7600842277067709333544) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1004392886386851854) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190509573) (lf 3285391) (lf 792727003643379754) (lf 46731190509573)) (node (lf 105015105872015) (lf 9371765728147973521432) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206735) (lf 1144008871808335916) (lf 15101206735) (lf 15101206735)) (node (lf 15906709681) (lf 1004407181917274154) (lf 15906709681) (lf 15906709681))) (node (node (lf 85837127663780156267462668) (lf 107214866432028) (lf 8560081973902582349860) (lf 85837127663780156267462668)) (node (lf 11437512780695877238806) (lf 954857684640038940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 100060658925622) (lf 15101272265) (lf 15101272265)) (node (lf 17114816747) (lf 8560027915313891016712) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 7010528436916257636364) (lf 9597689991)) (node (lf 15637749927) (lf 954863187500105782) (lf 7674728336952530599984) (lf 15637749927)) (node (lf 105015911309471) (lf 819741998700740638) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 1144037459110920268) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706443) (lf 3440975) (lf 8707709957593427836942) (lf 13892706443)) (node (lf 130304007577741) (lf 1144050655733727352) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 92364077531176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 90170691575844) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3219847) (lf 1062946279820984368) (lf 3691192343)) (node (lf 1369121227842879528) (lf 7600959361861928157208) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102762974726248130400632900) (lf 8265096202707324796972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675405039932162148) (lf 1062965522348212272) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 8191210140627843104910) (lf 774708756708950046) (lf 8707800041680603316260) (lf 8191210140627843104910)) (node (lf 1384601) (lf 100060658843676) (lf 1384601) (lf 1384601)) (node (lf 1810643) (lf 9150512902146787754038) (lf 1810643) (lf 1810643)) (node (lf 8523735103) (lf 6936768480020026228744) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8560172030501967134728) (lf 77978150488493595035746308)) (node (lf 10773348923201055662114) (lf 774711505823563816) (lf 9002857875967457067046) (lf 10773348923201055662114)) (node (lf 105015911211163) (lf 109956263641116) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 1144016568389828666) (lf 15101305045) (lf 15101305045))) (node (node (lf 11342520455) (lf 3244337) (lf 8707709956493916209164) (lf 11342520455)) (node (lf 90068884532267569981440010) (lf 109962102112320) (lf 8707800054874742849596) (lf 90068884532267569981440010)) (node (lf 614467) (lf 9150485867354883948574) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1004399483054063624) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11879424137) (lf 3440987) (lf 6936768486617095995412) (lf 11879424137)) (node (lf 25841409253391) (lf 756688304577249304) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 783720897457799212) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 129757338665068) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929289) (lf 83567178965016) (lf 1062957274937262148) (lf 88520954929289)) (node (lf 12550856883) (lf 774706000279355420) (lf 12550856883) (lf 12550856883)) (node (lf 1777863) (lf 1116988373153087534) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 8707493781512778776584) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1089541) (lf 3211535) (lf 7010429357724455305228) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 94562496806956) (lf 8707664936990316838954) (lf 88859811120685952352403462)) (node (lf 1423171021246398492) (lf 1144037459110920220) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1013431976714764448) (lf 116553870311488) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476770955) (lf 3178813) (lf 738678309348737038) (lf 11476770955)) (node (lf 59926672416811) (lf 109964249628744) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 6715389554328785485864) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1004399483322499084) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3228009) (lf 1071946882005975076) (lf 1543675923)) (node (lf 105015240155303) (lf 9150359763266782461976) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 837764093791649836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 950352991003951142) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 1116999920173121560) (lf 6494019616045590200356) (lf 10671579275)) (node (lf 1548437) (lf 927833887449874460) (lf 1548437) (lf 1548437)) (node (lf 8120901717) (lf 9150539919346505515054) (lf 8120901717) (lf 8120901717)) (node (lf 16712114409) (lf 855771899257929736) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 7231862344203410636812) (lf 11074117765)) (node (lf 57727112241161) (lf 900827139535339566) (lf 8707908131370195288106) (lf 57727112241161)) (node (lf 69823350956063) (lf 9371720695450234617886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 1144024264971223112) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136196747268) (lf 3375433) (lf 8707610878401625505806) (lf 81000834017453136196747268)) (node (lf 59927477723149) (lf 1117005970372755534) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135164195684672269221896) (lf 819747495453573160) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016101) (lf 1004399483456716814) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268876947) (lf 3228021) (lf 882798996190953514) (lf 10268876947)) (node (lf 7010555477762724118670) (lf 7600896311467144855576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 8265042159511796252716) (lf 15101206729) (lf 15101206729)) (node (lf 130857723297968) (lf 1062965521945559082) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10551960965571011592206) (lf 109964249595932) (lf 7231970443788607258660) (lf 10551960965571011592206)) (node (lf 16577388723) (lf 819750793317302300) (lf 16577388723) (lf 16577388723)) (node (lf 14564270233) (lf 1116992771199598646) (lf 14564270233) (lf 14564270233)) (node (lf 16846266557) (lf 6936723444023752441864) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 8707628891700623392780) (lf 10134610055)) (node (lf 128104984289445) (lf 1116992774085738550) (lf 8707800048277673082928) (lf 128104984289445)) (node (lf 140200551866527) (lf 9371765731446508404766) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 9371900865823608832078) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745353871) (lf 3211601) (lf 738678309751390228) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 837753097467166744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 1116985074618204200) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 122606687879206) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3408255) (lf 882803394237464626) (lf 10268893331)) (node (lf 97318524526761) (lf 9371846792941266337816) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406084) (lf 9371954890327439704108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114419) (lf 1004407182454145074) (lf 16712114419) (lf 16712114419))) (node (node (lf 123705863954585) (lf 107212987432990) (lf 7010528451209908797478) (lf 123705863954585)) (node (lf 136351657033880) (lf 1144014369366392860) (lf 136351657033880) (lf 136351657033880)) (node (lf 1827019) (lf 9371900852629469298742) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 8560081958509419560968) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8781587002582412951560) (lf 1335429)) (node (lf 11611218085) (lf 107213658521640) (lf 8560172046994641551398) (lf 11611218085)) (node (lf 7010609527555859234970) (lf 1144024264971190300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 9150539925943575281722) (lf 778319) (lf 778319))) (node (node (lf 11342520453) (lf 3227955) (lf 8707718963693170966540) (lf 11342520453)) (node (lf 129205167038635) (lf 113260637044800) (lf 8781713131959281877052) (lf 129205167038635)) (node (lf 1613893) (lf 1116979577060163614) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 950373879711924232) (lf 7047274567) (lf 7047274567))) (node (node (lf 14027202701) (lf 3408225) (lf 8560145015501272629268) (lf 14027202701)) (node (lf 61026049810447) (lf 7822176175558769311768) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 7822203208151649861676) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538450182190) (lf 1004393987374891044) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10805780629) (lf 900809545872900120) (lf 1062963872007028816) (lf 10805780629)) (node (lf 16308986035) (lf 86866519113756) (lf 16308986035) (lf 16308986035)) (node (lf 2023635) (lf 7822320302841473335342) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 7010402333927667777544) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 765699906978791436) (lf 4630585349)) (node (lf 127005875364007) (lf 954857689941966892) (lf 8560136020396645777450) (lf 127005875364007)) (node (lf 12685107373) (lf 6862945487022662680606) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 954876376337989696) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3375425) (lf 801728704132038670) (lf 13624270987)) (node (lf 33538124898317) (lf 1117002671837872200) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 774711499985092648) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738633) (lf 1004407179904008204) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 801732003874881574) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 7822203197156533583896) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 9150422824656682041388) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 1004407181648838694) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 837756402512576650) (lf 92369915805724) (lf 7674611236765148987428) (lf 837756402512576650)) (node (lf 2007189) (lf 1144006672784883740) (lf 2007189) (lf 2007189)) (node (lf 6510288921) (lf 9372062977818008420398) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 1071944681372106760) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 8781388846397831544844) (lf 13221798021)) (node (lf 57727649128457) (lf 1116988376039227438) (lf 7231970450385677025328) (lf 57727649128457)) (node (lf 34638576082975) (lf 7379481342685233922078) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 9371954905720602493000) (lf 1990891) (lf 1990891))) (node (node (lf 94567463469188) (lf 3539273) (lf 8560054940210190172174) (lf 94567463469188)) (node (lf 130304007577771) (lf 1117009266760155220) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 8264961092519480180776) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016041) (lf 1044957718626762766) (lf 16712016041) (lf 16712016041))) (node (node (lf 117108257235077) (lf 3252619) (lf 1071950180540858410) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 900803493190172696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 696403) (lf 954857684640301100) (lf 696403) (lf 696403)) (node (lf 129757943038128) (lf 950362887279837232) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 86441664369572064459407374) (lf 116559171977244) (lf 8781496945983028166692) (lf 86441664369572064459407374)) (node (lf 105015642841255) (lf 95662612267036) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 9150485880549023481910) (lf 680011) (lf 680011)) (node (lf 137455329968348) (lf 6494019600652427411464) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 7010555458514021908492) (lf 13356032135)) (node (lf 11879653513) (lf 102265520652346) (lf 8707709977384637136946) (lf 11879653513)) (node (lf 140200551768223) (lf 8264979101420431556638) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564517) (lf 9150593983432754987092) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 801728704534691860) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 1008889885857382424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053955576127045770) (lf 8265042157312772997160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 116010289201200) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 3539327) (lf 855787294031331388) (lf 10671546515)) (node (lf 11879702697) (lf 1143997876692156440) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 8264961095818015064110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 1062972120223285308) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 107212987531294) (lf 6936768496512700645414) (lf 303139)) (node (lf 33539064487979) (lf 927843783054671900) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 900822184887844922) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 7010609499510527197192) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 6272532573176966791180) (lf 1335431)) (node (lf 15369347237) (lf 1116999921246863400) (lf 8781713119864653971494) (lf 15369347237)) (node (lf 9224218816401005428890) (lf 139646433067036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827023) (lf 9372062984415078187066) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 8560226075896518934540) (lf 7379454317793297612932)) (node (lf 8633913991695816810658) (lf 123156241842240) (lf 8560226103384309628990) (lf 8633913991695816810658)) (node (lf 97926681115941660810297348) (lf 9150512888952648220702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1004380791624548364) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202721) (lf 3514795) (lf 792723705108496420) (lf 14027202721)) (node (lf 91277957943850287122169894) (lf 6420241640352802766872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 819749694476828716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 1004399484933111844) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563942553) (lf 927831143637172248) (lf 1071986464424575084) (lf 14563942553)) (node (lf 8929061901273685835922) (lf 1116979577059786780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826967) (lf 954858784151928878) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 882793497290637324) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1116987276527599660) (lf 8560145027595900534826) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 6420241643651337650206) (lf 35738356244527) (lf 35738356244527)) (node (lf 942183) (lf 1008922871206674496) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3522881) (lf 936836692953399310) (lf 1155085)) (node (lf 26941055082509) (lf 116561319460940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9150359772062875484200) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1071979316256817164) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 3342701) (lf 936839992696242214) (lf 46731190509587)) (node (lf 131403384971431) (lf 819738699360550936) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 927836086473326636) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040927441) (lf 950357389318963242) (lf 16040927441) (lf 16040927441))) (node (node (lf 10478020865789331144716) (lf 107214061027356) (lf 6936768495413189017636) (lf 10478020865789331144716)) (node (lf 34638307680295) (lf 94562295316508) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 8264979114614571089974) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 6493992579054663139336) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 8560036924712169029644) (lf 1543577607)) (node (lf 11879653543) (lf 878304194132918326) (lf 8781496952580097933360) (lf 11879653543)) (node (lf 69823216672815) (lf 9371729702649489375262) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 1008922871206674508) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879698046982) (lf 3440973) (lf 7010609502809062080526) (lf 9961448981879698046982)) (node (lf 130303739125901) (lf 1117015863829921888) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 7600896320263237877800) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 122606285127700) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 3449251) (lf 855780696961564720) (lf 1237015)) (node (lf 35737416622121) (lf 1008889885857677336) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 7822347323339725979692) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1004410480854859824) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282391) (lf 136350381572124) (lf 7674728330355460833316) (lf 105014166282391)) (node (lf 2039991) (lf 1144009971319816220) (lf 2039991) (lf 2039991)) (node (lf 614427) (lf 1116992771199696950) (lf 614427) (lf 614427)) (node (lf 1126034063100707004) (lf 7674611221371986198536) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 8707655913298387664908) (lf 40133852209157)) (node (lf 8560081976655523119240) (lf 927848738104918074) (lf 8560145037491505184828) (lf 8560081976655523119240)) (node (lf 1144019321196232862) (lf 86866519392286) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241477) (lf 116009886015530) (lf 15638241477) (lf 15638241477))) (node (node (lf 14026924173) (lf 3539285) (lf 936836693356052500) (lf 14026924173)) (node (lf 26941189349391) (lf 6715326495137909162008) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 8265096200508301541416) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194860933164) (lf 116011094507580) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6715326495144419672198) (lf 878294296514854936) (lf 1062952876890751036) (lf 6715326495144419672198)) (node (lf 1450153) (lf 9371873814539030609944) (lf 1450153) (lf 1450153)) (node (lf 680007) (lf 8264979110216524578862) (lf 680007) (lf 680007)) (node (lf 16443547861) (lf 720652915320127496) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 1008895937332641822) (lf 8707655927592038826022) (lf 1351843)) (node (lf 94902964506261946789871642) (lf 1144016568389681180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056347) (lf 1008908577555349562) (lf 2056347) (lf 2056347)) (node (lf 8120967233) (lf 8707709954294892953608) (lf 8120967233) (lf 8120967233)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 8560145008904202862600) (lf 90119)) (node (lf 24741763391493) (lf 1116999920575774750) (lf 8560136018197622521894) (lf 24741763391493)) (node (lf 105016045559963) (lf 123151745286172) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241820749) (lf 954865381221695546) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205152083657170950) (lf 3522863) (lf 7231970430594467725324) (lf 9740205152083657170950)) (node (lf 90068884532267570048622626) (lf 1116999922454822970) (lf 8707746011679214305340) (lf 90068884532267570048622626)) (node (lf 4362575921) (lf 1144001175226941470) (lf 4362575921) (lf 4362575921)) (node (lf 16443547845) (lf 1004393985495842824) (lf 16443547845) (lf 16443547845))) (node (node (lf 14027071631) (lf 3539287) (lf 7674593213570546450452) (lf 14027071631)) (node (lf 34637904994319) (lf 9150296712871999160344) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 9372062974519473537064) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 127554087092307) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261056275853262868) (lf 819744752580083736) (lf 1062953976402378814) (lf 1261056275853262868)) (node (lf 11289920813158002606098) (lf 9371954879332323426328) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038938879508502) (lf 927837185984954414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3293453) (lf 6272559594774731063308) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 878304193461829676) (lf 8560081977201117233194) (lf 88859811120685952419553314)) (node (lf 33539064438813) (lf 1117009263874179100) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622460577) (lf 1117002666804314176) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5033287691) (lf 3391803) (lf 9003056020057410568204) (lf 5033287691)) (node (lf 26941055131685) (lf 136352529055808) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026930679425286276) (lf 9371954882630858309662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 950352989259120652) (lf 16577847527) (lf 16577847527))) (node (node (lf 936845490254889096) (lf 3342691) (lf 936838893184614436) (lf 936845490254889096)) (node (lf 105015240155307) (lf 7600833261072361553944) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191291231262545068174) (lf 9371765739143089799212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 1044957720103157796) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959660571) (lf 1116976278524944408) (lf 7010510435711887654948) (lf 3959660571)) (node (lf 12013838485) (lf 92363272028188) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 9150512897748741242926) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 792721504474628104) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 6493992581253686394892) (lf 11074084997)) (node (lf 57727112241189) (lf 878304193596047406) (lf 8707746001783609655338) (lf 57727112241189)) (node (lf 69823350956087) (lf 7822194193255813709854) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 1144050653250650176) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3260741) (lf 6272631653468280750094) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 954876383787122766) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 7822203205952626606120) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1004393985898496014) (lf 15638257865) (lf 15638257865))) (node (node (lf 10182728842672787832836) (lf 3342703) (lf 801734202898137130) (lf 10182728842672787832836)) (node (lf 131404458746023) (lf 837753097870065688) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206735) (lf 900814488574951468) (lf 15101206735) (lf 15101206735)) (node (lf 15906513073) (lf 950367284923760682) (lf 15906513073) (lf 15906513073))) (node (node (lf 10478164998020038557708) (lf 10939269148) (lf 8707655926492527198244) (lf 10478164998020038557708)) (node (lf 11437512784544503480342) (lf 1008900880973791260) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950553) (lf 927841584031465526) (lf 16711950553) (lf 16711950553)) (node (lf 17114816699) (lf 8707601867903835865096) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 7231889365801174908940) (lf 10134560903)) (node (lf 128104447402121) (lf 954870335600754742) (lf 8560172052492199690288) (lf 128104447402121)) (node (lf 140200551866551) (lf 7822239229252087496734) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 1144050653250650188) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3457359) (lf 8781496933888400261134) (lf 10671480967)) (node (lf 130303739076749) (lf 1144050657881211000) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 927833887450071080) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 116009483894820) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3416479) (lf 1071953479075741744) (lf 2080563219)) (node (lf 1369129474381430828) (lf 7822320290746845429784) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762089264516544363790356) (lf 9150539918246993887276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675403390463279188) (lf 1062972119417978928) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 8191210140627843072142) (lf 878296495940796446) (lf 8707908128071660404772) (lf 8191210140627843072142)) (node (lf 2039977) (lf 927841584031383580) (lf 2039977) (lf 2039977)) (node (lf 1810635) (lf 9371873831031705026614) (lf 1810635) (lf 1810635)) (node (lf 69827243663423) (lf 7010555456314998652936) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 8707745983091911983112) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 878296496611885096) (lf 7231979452087373643814) (lf 88255274378863047984037892)) (node (lf 138001528610987) (lf 927851479636181020) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 7822347331036307374138) (lf 1843421) (lf 1843421))) (node (node (lf 13490004103) (lf 3309873) (lf 8781496932788888633356) (lf 13490004103)) (node (lf 102816082665643) (lf 109964249595968) (lf 8781587031169715273788) (lf 102816082665643)) (node (lf 1614019) (lf 9371846796239801221150) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1004406080123928584) (lf 1892455) (lf 1892455))) (node (node (lf 14026907785) (lf 3539291) (lf 7010555462912068419604) (lf 14026907785)) (node (lf 61026049810471) (lf 7379454317788934766616) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 7379481350381815316524) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 130856850292846) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 89620398735384) (lf 1071964474192019524) (lf 10805780631)) (node (lf 12282388627) (lf 783713199668314140) (lf 12282388627) (lf 12282388627)) (node (lf 2023641) (lf 1144009971319963694) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 720654014831771656) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 872488965) (lf 3293455) (lf 8559955859918876213260) (lf 872488965)) (node (lf 100617059377319) (lf 107213926957100) (lf 7010609518202224869418) (lf 100617059377319)) (node (lf 1423172670715166748) (lf 1144050653250650140) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1013431976714698912) (lf 123151745384512) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624254603) (lf 3244349) (lf 747685508603494414) (lf 13624254603)) (node (lf 33538124898341) (lf 927851487487967304) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 6862963506918730334248) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 950362884863918092) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3260777) (lf 1098968479770247204) (lf 3422724115)) (node (lf 97318524477583) (lf 9371720692151699734552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 7600896322462261133356) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1004396186532397094) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550660251) (lf 1144003925751349272) (lf 6936741473815424745508) (lf 12550660251)) (node (lf 2007229) (lf 954855485616750620) (lf 2007229) (lf 2007229)) (node (lf 5973385241) (lf 9371900848231422787630) (lf 5973385241) (lf 5973385241)) (node (lf 16712114393) (lf 936836692550746120) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7674584201973245181964) (lf 13221601413)) (node (lf 26940786647049) (lf 107214061273134) (lf 8781695107665167712298) (lf 26940786647049)) (node (lf 34638576148527) (lf 6715398556030482104350) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 8265096218100487585864) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121271134789636) (lf 3408201) (lf 8781397854696597929998) (lf 9887797121271134789636)) (node (lf 90673421238059478307651596) (lf 1144027568137027662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877768) (lf 7379517376979811090472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 1004400582968360974) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235091) (lf 3277173) (lf 936842191719497770) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 8264979098121896673304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 9150485875051465343020) (lf 1712329) (lf 1712329)) (node (lf 1071986469257216176) (lf 1071972721200316458) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10551960982613777399830) (lf 10939367452) (lf 7674692301558441803812) (lf 10551960982613777399830)) (node (lf 12819292327) (lf 837765192095219740) (lf 12819292327) (lf 12819292327)) (node (lf 16711884953) (lf 1144014369366474806) (lf 16711884953) (lf 16711884953)) (node (lf 16443613405) (lf 7674593206973476683784) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 8781415867995595816972) (lf 11208351879)) (node (lf 11342749833) (lf 1116999922186387510) (lf 8781587024572645507120) (lf 11342749833)) (node (lf 105015642808479) (lf 837756396404949022) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315693637) (lf 9150593980134220103758) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892837519) (lf 3244369) (lf 747685509006147604) (lf 13892837519)) (node (lf 8707655931444491223180) (lf 83567178907672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99740291179273090748661770) (lf 1144006672785080360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 116009886548010) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 3441023) (lf 936846589766008882) (lf 10671562903)) (node (lf 11879702701) (lf 954846689524023320) (lf 11879702701) (lf 11879702701)) (node (lf 8117540287063797563540) (lf 9372062976718496792620) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 1004407183125233724) (lf 16443662549) (lf 16443662549))) (node (node (lf 15100813471) (lf 900809546275553310) (lf 7674611237864660615206) (lf 15100813471)) (node (lf 1531963) (lf 102258876825628) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 9150593966940080570422) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 8707655911099364409352) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9002947931467330224136) (lf 1597573)) (node (lf 95119098552453) (lf 1008898686447255592) (lf 8781532975879558823974) (lf 95119098552453)) (node (lf 9224227824150620029098) (lf 116553870311452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1040479) (lf 9371900854828492554298) (lf 1040479) (lf 1040479))) (node (node (lf 13490135177) (lf 3277107) (lf 7674728317161321299980) (lf 13490135177)) (node (lf 129205167055019) (lf 113262784528448) (lf 9003074060844199149628) (lf 129205167055019)) (node (lf 46734412161093) (lf 1144001175227039774) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 936823495659749384) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879587977) (lf 3440993) (lf 7674728321559367811092) (lf 11879587977)) (node (lf 61026049777679) (lf 8264898033328603856920) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 8264925065921484406828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 950352990869733412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268876937) (lf 900827138058944536) (lf 1071971071261786192) (lf 10268876937)) (node (lf 133603213631667) (lf 927828389891653660) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728663) (lf 8265042160611307880494) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 7674485120582419595272) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 792721504743063564) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 954870334929666092) (lf 8707709972986590625834) (lf 6715398561535624495238)) (node (lf 1548461) (lf 756691603112132638) (lf 1548461) (lf 1548461)) (node (lf 942181) (lf 1008919572671742016) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3408193) (lf 846764700405825550) (lf 11476885643)) (node (lf 59927477723179) (lf 1144024269602144328) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 7600833269868454576168) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 1004410478438940684) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3195245) (lf 846768000148668454) (lf 1220629)) (node (lf 131403519221903) (lf 8264925054926368129048) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 9371783753541599313964) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 1044957720237375526) (lf 16040960233) (lf 16040960233))) (node (node (lf 33537051025429) (lf 94568939094044) (lf 8560054952304818077732) (lf 33537051025429)) (node (lf 16443023509) (lf 783720896249823260) (lf 16443023509) (lf 16443023509)) (node (lf 8120901705) (lf 837769590544482358) (lf 8120901705) (lf 8120901705)) (node (lf 8523833451) (lf 1098966279136378888) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 9002749775282748817420) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 1116999921649516590) (lf 7674692308155511570480) (lf 97318121824421)) (node (lf 69823216705583) (lf 7822203200455068467230) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925315) (lf 9372062992111659581512) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3244363) (lf 6936768483318561112078) (lf 1171471)) (node (lf 95119232770189) (lf 1117009268907638868) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 837761893963087912) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638012073) (lf 1062972117136277518) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295441557) (lf 3375481) (lf 1098971778305130538) (lf 14295441557)) (node (lf 1450033) (lf 83567984508952) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1008900880974053420) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 1004406082808283184) (lf 1990771) (lf 1990771))) (node (node (lf 88521357615247) (lf 116561319460892) (lf 9002857874867945439268) (lf 88521357615247)) (node (lf 9076653868811560468630) (lf 927837185984806940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 9371846809433940754486) (lf 1007699) (lf 1007699)) (node (lf 137455329968316) (lf 6936741458422261956616) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7231916387398939181068) (lf 7305658333200028598407)) (node (lf 15637815465) (lf 107214866481210) (lf 8707718984583891894322) (lf 15637815465)) (node (lf 860289795624386718) (lf 9150422816960100646942) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778560549) (lf 9371954912317672259668) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722761) (lf 3391829) (lf 846764700808478740) (lf 9597722761)) (node (lf 1433647) (lf 1116976278524887064) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 9371846801737359360040) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 122607358967856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 107212584484888) (lf 882808891795603516) (lf 12282159251)) (node (lf 1450159) (lf 7822347312344609701912) (lf 1450159) (lf 1450159)) (node (lf 729159) (lf 9150404811357684154414) (lf 729159) (lf 729159)) (node (lf 2040053) (lf 1044957721847988286) (lf 2040053) (lf 2040053))) (node (node (lf 319523) (lf 927831144039825438) (lf 7010555472807673069606) (lf 319523)) (node (lf 33539064422427) (lf 954865381221548060) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728667) (lf 102259682181178) (lf 1728667) (lf 1728667)) (node (lf 8523817057) (lf 7231970428395444469768) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 6493893502061884063756) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1144021519011135528) (lf 6936768498711723900970) (lf 8412490009117514285188)) (node (lf 9224227823600260169882) (lf 1008919572671741980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089183) (lf 109956263641152) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3408183) (lf 8707800028486463782924) (lf 1138699)) (node (lf 8633859947400709554314) (lf 123158389325888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 8265096195010743402526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1004384090159480844) (lf 16040927463) (lf 16040927463))) (node (node (lf 792721504878035080) (lf 3539297) (lf 801730904363253796) (lf 792721504878035080)) (node (lf 91277957943850287122169870) (lf 6715389545532692463640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 7379517379178834346028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 950362886474530852) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563877001) (lf 927848735823216664) (lf 1099008062188847212) (lf 14563877001)) (node (lf 1548467) (lf 1144001175226662940) (lf 1548467) (lf 1548467)) (node (lf 2023623) (lf 1008901980485681198) (lf 2023623) (lf 2023623)) (node (lf 9372063017957968363702) (lf 7674512142180183867400) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 1044923083876270092) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1116999921515298860) (lf 8707718980185845383210) (lf 8486322024707295297670)) (node (lf 35738356244511) (lf 6715389548831227346974) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 1117009263874179136) (lf 942187) (lf 942187))) (node (node (lf 24740957888523) (lf 3547567) (lf 1062937482520002574) (lf 24740957888523)) (node (lf 59926672416805) (lf 123158389325900) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 9371720700947792756776) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 1099000914021089292) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 15944596496389) (lf 3162479) (lf 1062940782262845478) (lf 15944596496389)) (node (lf 105015105904783) (lf 819738700165857304) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573321) (lf 954857684640202796) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040927409) (lf 950362886877184042) (lf 16040927409) (lf 16040927409))) (node (node (lf 10478164980977407000588) (lf 100066497314844) (lf 7010555471708161441828) (lf 10478164980977407000588)) (node (lf 11437260579116744491030) (lf 900814488306286620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564368585) (lf 9150422830154240180278) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 6936714436824497684488) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 8781397853597086302220) (lf 2617319431)) (node (lf 97318121824393) (lf 100066497396790) (lf 9002857881465015205936) (lf 97318121824393)) (node (lf 69823216672799) (lf 6863008537417445982238) (lf 69823216672799) (lf 69823216672799)) (node (lf 1597603) (lf 1117009263874179148) (lf 1597603) (lf 1597603))) (node (node (lf 9961593105863866925062) (lf 3457357) (lf 7231970431693979353102) (lf 9961593105863866925062)) (node (lf 103915728511141) (lf 1117015865977405536) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 8264979106917989695528) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960523) (lf 950352989795991572) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910035) (lf 3506553) (lf 882802294725836848) (lf 1677910035)) (node (lf 35737416605737) (lf 1116976278525181976) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8265069181109560524844) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 950373882396278832) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014166282383) (lf 136352529055772) (lf 8560172045895129923620) (lf 105014166282383)) (node (lf 12282306713) (lf 837769590141796380) (lf 12282306713) (lf 12282306713)) (node (lf 1007643) (lf 1144014369366573110) (lf 1007643) (lf 1007643)) (node (lf 134156258083004) (lf 8560054936911655288840) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 8781442889593360089100) (lf 40134926082057)) (node (lf 1400875) (lf 954870335869190202) (lf 8707718990081450033212) (lf 1400875)) (node (lf 1144019320927797406) (lf 927828389891932190) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638241445) (lf 1004379691844468744) (lf 15638241445) (lf 15638241445))) (node (node (lf 10805698697) (lf 3359063) (lf 1062937482922655764) (lf 10805698697)) (node (lf 61026184060971) (lf 6862900447727854010392) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 9150539916047970631720) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 122608164274236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1253401) (lf 774708756306296856) (lf 1071960076145508412) (lf 1253401)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 9150422825756193669166) (lf 679959) (lf 679959)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269))) (node (node (lf 1368227) (lf 1008913529518686238) (lf 6936777503711955402790) (lf 1368227)) (node (lf 94905178124558541550665770) (lf 109955995140124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956932425629850) (lf 1116994970222854202) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 8781496930589865377800) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p40404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d8c1a0900526cb12041b05363a02640549b0c6db0df94d7e05080c6912303347e181f51fd60aec7cf803d041621844aa88af1f9e0fbc9ae88911fb94d764398869050e0a1431d8007045122461f7840b11224012494c3ef019a3f0c0fa93191fba102c204892920094d6e0668fc3054a0a9c1508fdc86c7217c4b2888b06c54d660fa82a7050910be1518fdc85b70cfc15082dd200a0a9416d8f891ff206ec240842ea6a31d14808534d8b7e169299dd2af20254c3e03a823c92a7014c96840cda61e09640664815902a254a496c88d100b25544964801836606c401540cd87423fcc9878241100a033496e933b10e62004444934d26a14cee7e7930f04e2404434b8805019a4b747ee934d04824cec0fc8287050a18fc003800904524c0c1c4535783f221a44398229000e0a22411c96510454cee1fa933aa6ab1f0420e53538dc240523ffc7ff00194bfe1848362926b18fc37e4805926a1bc44024935a61e09c406688050dd61d3a402c3ab1ff220141d08ff307e24014987821507de03340fe829d05420cfc05681229007200c0064805900a4bfa494cff9112312042154805900a4c3c12c8fcf03ee0ecc1d890171f3e1d640978388900b4c3c12082591f9e09c4808869711262014435934f1122200449a8929269a03347f581fd26a60c0c1828f97202a02cc378829f05b20b5c8098f890cca1af425e87030a0220dc8055353a61e0904448880111124d34066935186ca3faa9a7c1f705ee089c11483bd00c2401419f8f96a69b0a941d58ff9019a3fac1548fdd05823e240569348a6972244400894b0ecd4d2602680d4a68f1f4c3e680aaa68b4c541b453438abe158c999900aa683122c3398563093d4cfe2df8570a6770eac7fc530f87563fe41d99017261e00b40268f8900aa402c028933b1f3d4cf64b18890a677158c33981bb26764c8409792fea6771d6497f53398312205e40b8842a61f0eac1d9930f0fad4c863b3814b12a320444a8530f87623e7c1d58ff90766405c0fe8685043e0b641d08fdd26423fcc0fc83f50eb204bc1c4930f266f22544aa8876a66b0d1c80247d78fae17a43ef5333891e12aa998c0750b494cbe245849f0ece4cb6463932b928a253a994c6fd06c64c9e9918936a5d31b740fc80a30a024ba2992c06f04754c8e4b2888aa5d34ba414453219fba03347f592dd05fa4c840378f96a6433f740668feb03fa0bdc96e82ff04761aac80a5313a6260a2298fc703263b205449e531b92c621a2404c22900c23e5a354c80910d9148e24880710a461aa425d52efa5de3f7298cc6dd050d1b9e37386e90bfd4c3e15280cd261e3faa98bc363262b21a44b18888a62721cc4008935255d4c462438362a61f4bec1438f890dba0b9c80952fb81460aac14240cd819a4bea986c96510e90b7e12b81fd064a4c2c10f86450c8e0b7a985c00f002208ec327829ea6130c9414e5307825e0e0a406c80d112d22b698288ac906f123c02a868b094d20464088836a60b258c439530390d62594449530182223eba16fc23b00320a7a066c0cd20161a2c171901305be3fe41708f8905a23f7410d86dd054a0ec47cf83a725ff0e847f948279222209a1d3c0370376123c05181f907ea04bc1458873100220cc0a5855f095503361708f8905a23f7405182e320261b740fc82df1ff20a943378501019a3fcc1fa92e90515033601d848b074e0ea47cf90170376158c066849f25fb2094462c95511894bee13481fd25f2402c97d8011005a01340288f891f3e0e841d983ab1fe6405c7fc81fb025e1d642b181bb029620cc400889107120fbc1fa83f11fba4014193829aa5f709a497c900b03fa087c1d883a107660eac32386631f3e3fcc80b8ff9025e158c0fd87590ece252c400889107120fbc1fa83f11fba4014193829ca5f307f402a868b043d4bde49c92f592aa2182979c671007a084a978c6f501720a82977c4091ff14bb605992eb8de20a7a974c6ff10e6258c49a52e78c1a16f4315500983f2018418682289fe325ac4284fe78b0e21544ae89029fc7017c34b82289fb33f647f18fe706263fc27f1c2ff05f640227eccfd51fc60c247ec52e5817217fa971c7230cc13e662c58589016202d42ff4f9581661bac1514f919f2a3e447cc83111fc53e4618c83131f213e567ec8f95062a4022970c61b0c4e1fb42fc8524a5bf252446952dd9f9e3fac17c8fdca5b7092c1218fc49ebb187495f44d389b2134c2d24f5b9eba3d6c2d24eb39d663ad42d252d98de60a7a96bc41d0f971f2c3e48660a5ab06b401552d3896612d411f44e98d2e08aa271c4e90b1a138a968c48f0ad61a1c25546bf8cce1e9435f52cf8dde1bb42ff52cd922a1b0e4b388f68d831b0c31986c0a59718242b381bf259323e44ae8848a58f18140df8625258b211c4b38914a58713b428252c18f820a3c21a841aa57f12c429552bd8f8e1fc295dc61f0f361f1c3fa834308354ae637882a2a56f18642dd816103a64ad60c492b390a225ac41c497390b224744b952b1898a126c29e8417918625944764415882e17f420a52af8dba1bf2956c6910dc21c5a955c349047d4aa69548bf908462f1a954c425085234ca953c619034a4a8a383c7070e1e1982952c1af03c5026e04d84e4a5471114057c16b039d02ae05580af0bfd4a860fc831307e60a1a94fc1f5041d) (ReplayFast.packedGroup 6 0x10242058ff9200a120c21548c990c2255449c8063202603347e183a5202e19d49574891a60a21722b0c91111910b96194829e85b70e8c7cf406380120fbc031856105aa3f741728f89014603347e18039054a0b6a2b0c00900c6080c0668fc31d321584204840b0dd63fe48028891053e02b40598f891f2e0b1c39d9015257a0c643f28d1a912300242048ff90816018c192832b11223f3a494d31b10b9224680a9005019a3f0c74c874506ea404495e8247090620263f28cee8ac30e7c2b046bf83ea084a2b0c06300123f741f786bf0ac23e2235fd30100c5158605180cd1f8600e47fc82af05b707d439d90150ac21b8416d828a8ac303347e1866b26a112ae25984e687f31f9438a400980c6080c0668fc3073e3fe400482c7055e0b247c48fdd202602b437585608013018c980800886030184116400987f203347e181f5074a405c33a83a31f3e00f4109886112aa24e442e896310e60e7c7fc80631f121afc2558fcf0012091c18044ab80c6080c1e5839d003608dc198832d064a40548028e971fb900267c483a31f3e0e7c7fc81bb07f203347e181f5074a405c33a803d042621844aa8825127221744b1886900c6002425588090d2e0c0618090109013080c0668fc303ea2024151802101660e747cb83bb00c208aa404c0cd1f8607d417b8329101112ae7c48fdd0146031a004cf8907463e7c1cf8ff903760fe40668fc303ea0e9480b8675007a084c4318945106a21844aa882510ba258c43480c70cae191c0668fc3007a080c0fa80070012028c0a58fdd0abe158c378900b202a12ac34d801304560eec1ce46bf87463e7c1cf8ff903760fe40668fc303ea0e9480b8675007a084c4318945106a018c101824104ee09741ec90111f9e0e7400980290256052c2b1900b0abe1a5c0668fc303ea19d401e821310be259449584a5097a1afa2b0c2d305410fe603183a31f3e0e9480b83f9019a3f0c0fa8675007a084c430895512720c043d29010885f12d401543f98eae03347e181f50cea00f41098863128a253c3b24301819a3f0c33a873f0e8a4d8a031c203019a3f0c0fa8e951d323fac0318241048609447e7901107961a9411e8019003601d40398301073a0e8c1d286490caa1d7c7cf901726b6169401e867504261ec443286d9122212f426988c920160d8e245856309390c067f580cd1f86018c1218fcf04820f2c101825120221a9411e806f1f2e007c11c82f703ea0fbc1ca83a3073e0e947cf8ff9202e00f433a830105763f74109829710ba2184330896312aa19e443988af1252404a180c1f5054e029414282db90ee2554430821280c73fac031830107de0d8c17b85611fba0b6c1fc80cd1f861aac3529015202219ac21745619fd6018c180836305ee03347e1833908122244802436387de0f2c10180cd1f860b6c11b823f04ca1aac80890150cd610bc7ee840908163fe480282bb06120d8a217c0cd1f8607d415382ff0dc20a1c43b895510c2083216dc3ef019a3f0c0378f97073e3fe416d885d10be258c4b28873111610bc7ee82fd014a4d62217c0cd1f860aec2059005060e4d92180c06307963fac10180cd1f8607d41808561085e3a4c9ad92a10eba405c33a839f041a3fe442f896511164c42950c56104060f2c74982a31fba4d6c180839d073e006c7fc823f05b61a3c355885d202a258c370893f06c61c5480287e108f13a4e101864f0caa08fc00d839c885f3fac031856107960c041018e932542006c037839d1f2e0e7c32a8ff926b60b6c42e896310e610bc7ee833906c64012749cfeb00c615841e58301040603347e181f50c9e1a949ad90111d260e7c3358fdd041a3fe41b1885d200a258c1a288731f2e10be052842ea5433fac03183cb06023a4c7ee83f987f203347e182a70796080c16d885d12c621cc21780a51f2e4aac1a29015200a3a5e37092a09d273fac03183cb060203347e18339200a0e7c448cff905760d8e16d848106c515861e58301040603347e180190042027c1ce83a3073e19447cf8ff9047e00f415d82db10ba21844b1895510e620942178fdd067602b47cb8f8903764d7a217c0cd1f860aec0fa828926b21b841f9933520290c0610182f706020064010823f0ca20e72180c2f704060c0411f801b00de0e747cb865505fa10ba180c2f70c9e1aac151901505fe3f72031cfeb04063f3c03182f706064b7418283011f2e405480280b30de2102c15140639fd6018c4b1885d05b60fe61cf8ff885b703347e182bb05b60e9480b43f78d0203347e1802d008200f48058f9f091e15ac25542db83ea19d410640639f9e3fac1bf8203019a3f0c0fa886910e60e8c1cf83a51f3e3fe480b803d0576082c43089551272224416d8fdd26ba0fe41f983f7267603347e181f5007a082c4318945129e19d474b8e9326860a2431d863f0dc6089c11487650ece018c3c385610786178444f896712154d0e0668fc30cea07d400380a304523e2431e86970ece40442b186792016013c9a1533b819a3f0c33a8feb05764cea16dc0cd1f8607d47f58ff9057600f4105886112aa24e433a82db0de21bac9b142db819a3f0c0fa8feb1ff20aec01e820b10c22554457882526ce3e240dd935f1f2e02cc15082a305b60bd29b3c0cd1f8607d47f582bb007a082c43089551272217c4b2888b0cea02b415082a305ba)) (q (ReplayFast.packedGroup 6 0x24dc37e42858cfa134c36c422d90be25944458364844f21844aa89390df9081e0058005200a00247f983fb1fba08041f7935f00c60cf43a84063800a40140048ff307f63f7410083ef00163fac17b80cd1f8607d47e783bd0486018c7cb8343202a1a6c113886912c621741038f8926be404c15f92d0840f03347e18243057a4b42031c00b1fd603347e18fcf048600247f98005200a0ef41fd8fdd07de0bdc0fa80d700c20d5411286f110d2258c42e92d1040203347e182bd26b602b47c4400b800a401417b80091fe603347e181f5040e405c3ac800b07f60fc47ee8ff906520c941958f971f9e405403083bd0d3608b4435896511260e1c09783ad1f3d002e0048ff3040e405c3ac80cd1f8619d417b81f5050a3f740318fcf06620cbc17490151f2e0294146887712aa218444a89250712000c00582130c860acc348830080c70a147ee80091fe6081c80b8759019a3f0c002900505ee07d41de8385112e25144378879066a3e5c19b90150dc21a6c0314335814a0184457828c850b00247f98207202e1d640668fc3000a401417b81f506520c941958f971f9e40541de80610d360e14981822c840f03347e18285040e19c43358301a6a2404a16dc63703ea0b6a142c005200a0bdc0048ff3019a3f0c0fa863b05d23f3c1de83f7202a0cac19b83351fba3e5c80983fb00c208b4435896510ea0a1418043f780123fcc00290050db6404c1fb83f106010fde17b80cd1f8607d41748fcf0c7600247f98005200a0ef43708fdd06523e5c030822d10d62594449863f07090ba6192833126a63f72103c005200a0bdc0048ff3019a3f0c0fa820707ee0ef47e7832506620cbc7ee90151f2e0fec34880a520220a3443b874512aa404c43082b305d10fde1fb901506623f3c34b873f20210fde31e8005200a0bdc0048ff3019a3f0c0fa869b1f9e0c941978fdd1f2e0fec052828d10ee255416dc8950709081e1039013066a0b6c80a4335800a401417b80091fe603347e181f506560cc419b8fdd1f9e3e5c1c083bd00c221dc354822c85b7081c8098005200a0bdc0048ff3019a3f0c0fa833512ca21d41c08fdd06520c947cb8fcf00c20ef416d822c870307d41fd82b326310cd6002900505ee25041fc420787ee1d14808820706031f447fc42db90da1f944aa89430e29081e002900500123fcc0668fc303ea081c1578fdd06520c947cb8fcf00c20ef412384e912520842103c0091fe603347e18005200a0fc417b81f5042621744b1886910e60a1c9a18fdd1f9e0ca41de83011f2d018e11680070519001617b80cd1f8607d449182db1fba001415282a705660abc15882091fd6404c7fc8f89065a0ccc19a8fcf1f2e405405286e10d36081c146887712aa24941d780091fe603347e181f5202e018c3ac8642840f03347e182db1fba00141599013054e3fac491832d1f9e0cd480a869b0dc20ccc7cb80a500c20ac47c482af1ff2082410382a505ee00247f981f50fa2405c3ac80630c86249c4598871102608b41c0800c80c73a5474c848b2016013c03142db924603347e1832706723fac1218fce800b248c0668fc303ea00144aa8877268e3fac1218fcf068e0d14988400580123fcc0668fc303ea218449292a105b60cb419a8fcf202a1b8434d8005202e0ba49a79012800b07d43ac800504250ba60668fc303ea0ba216dd2a1112a218449180cd1f8607d47f582431f9e0d1c1a290151f2e4c0443e88b3127a0b6c9b142e9876a4bcc7cf42db80123fcc0668fc303ea3a5474c9367202e1d641098003007a00e41c48f9f1f120fd47fc82e905b54d9e0668fc303ea4d3e1fb8212a54322540048ff3019a3f0c0fa86370cea405c9508f9f025e0e241fa83af1ff14a860668fc30cea0ed480b4923819a3f0c0fa89231f9e0cb419c8347068a3fac7ee90151f2e0a9c980887712aa21849684923819a3f0c9a78fdd1246404c15992a0a6cb07d4430886d041e00041124923a6ca248c7fc5365a69e3f740668fc3055e4a82491c92325434d3c7ee80cd1f864b44970885d1f2e258c1a592a12029248e9a78fdd00123fcc0668fc303ea0a9c7f58333066a3e5c80a86e10d364024434886b12c6259442e89230fa2405c33a8759042200160028642a69f00247f980cd1f86080419383411fd6405434d934f10d2258c42e92d1057a0aec15f8f891ff2404c202935ea5a303347e181f5041608340168041007a19d48058f9f25a2405a9afc6eb015a0b741505323a646217a9aec0b70bfd4d5e19386eb05394d1e19a9353019a3f0c0fa82f706660a240528f96a6870bdc19282851fb94cee3759308a66b080c1ea86a504c20cb411c52a18dc24a82988d0151f2e4c063708315014a0a22977c32f0d4a098499252e180c20c340fa92e1045218cc31d820d11224aaa970c1f510d221ac4b1896510ba21d4106863525554b7603685a4a55f16342c792e09163251445852ab814a0c3414452a1861e1a6c9ab4e9784060cb41ea82389d2718342b842e581660b924a7c6110fb10a160668fc3055e07d474b8285202a029419b8f968e031b6c38048c98c761bfa457c63b045910262458501093d0b6e0258063a68e0352004c009019a3f0c031901305b60b2415992ee85b703347e18409007a0b6a204c0cd1f860e9480b867500120fbc0fa821310c2255445788c91fba) (q (ReplayFast.packedGroup 6 0x1fe45d04cb18e121982657c223078d32ae2a08f5c98630d7468b4885929222125d0c7f71a812c2e95981ce8cb32e846588cbb0c364ee49738c310cb232bc9d7843f0c1e32fc3cd87bb0fda1fbc2388cab0e22069430c9383084232ec9df8727196632dc25780db03a2214442b896b1292211447393b70a3e16f42e485d119722c2c9eec14103814ea62ab93a4a5cf32c465d861b27724ebc65f879b25cd19666588cbb0c3619629c1cba127be2c2c65893b9275232fc3cd8cbb0c361eec9ee87ef0b7a11cc65c938318614f7e65d85c927bb4ee49d48cbf0f3632ec30d860f0f7618a43f687390fb54bb60278122a5771f1c23381af27b2106c95d92eca7b704dc0c2415982b2054401553d98c4205ec0d781e8a7af18443ee53d582a600aa9e9c6090282058449253d18f364baa7cbc5e90bd6106274ac5570f0215c265ec6211f2d19669dc8659197a1fe474a538382c2069432c8cbd0b7618240a08187124a20e441d876312d6259c4288847127a07049c18caea79f186c9e34cbb9962196465e87fd19754f36049808b0055229e4b388a6a797155424b8564a79325ac44e53c78b9218b2397c72f27854f1625788ff92d623fc2c353c38f2a1e6433053c186fe0f0a9dfc61b0a96171431453bd917e22f24b8c97127772524473494f8f02253a9dcd3b90cb232f465887fd197617241f653b98cb232f465887fd19764ede30d860f27094ed60a08186a767186c38a53b18aae1e049ce53af8cb21fe465e53ad8aa218ba9d5c7090efe1f529d4c659197a1fe465853a78c4211b495253a582ae15c29d1c55b0bfd4e862a4852aa73f1c143df87d487ef155c1fb539d8c2215c29cdc14d00553a4e2ab8e9290b722fc42d53998bfa1f629cbc85507864e564ae88a0a727245c9c8c95d10794e3e3c8938d8f1a198232cccb10cb232fc3fd8cbb2717183c9c4c61b270f171c9c2c5510c514e0e21093818c1e1f043ec494d92aa25329bfc7270a49196632c8cb0a027184c0d48625122625ac0b084552025405680a8850a6fb1f143e18660a6f7008406a53798ab61f0c3b053778c2614dc3125375862a49729b8c61f0f8e11b43fa536f81de149a9b1c5570ae14d1e0b5893c996b22ec43481d0995b02f408f4a0f80f20622506c5570ad921be48e891a8cb31eec6568a0f141a1ddc3c793630f662e844378c31268e196465c93710aae187c3f6869f0f1e1c6c39486cd0cc211dc1e48760995b283c50687770f1e4d8c3d98ba110de30c49a3865919724dc40d286190c3e1f1c233846b0fda32b465587112546215c4a488e70da61c9c6598cb7095e036c28f84ed19694d1e30f8421084a32bc3e393468cb34dbc30481a50cb20704656884707c6259c585883b26e705842d78186a6df05049b7486f90de4dbe1f48b0a90df2e849b78cb926e618445078a0d0eee1e3c9b187b30aae15c42b683a30cfa1d844375373941e28343bb878f26c61ecc2ab85e90f8615b433e886ea6e3155c30f87ef0fe617a43e287c30d3e15b433e8660a6df1e3c30f85af02824dbc42389671076061c0b28cad25cf11cc973536f8282182430f87bb0fde11b4657936d834e10940e053638b4e173c2e085c70b964d8a9b5c1c126d3218441d463b834a058431d81cea6cf4acc0c3536582c224f29b1ccbb197232cc58586130c0215545d08cb5028214dc24b8567259a0ef29adc61f08ea1ca43f9535982f24d4e25a85a4a6a31eec9a7c60f0fb14d1e3f693438e6e1f5a98cc6cd10dd4c4645f891ea61f1cbc3998660a5431e3c30f876b0ee61eec95048938282155444953038f1e4bae30f92e78f761fba968c38d08314a863f690178e361c84330501592d6244a809c851039d40460d680e103c124962d785551249402e48d8ff3923a22ea7e7c6eb053d3f0e4b589689f3f0a5c3304f9788ca05ec9524e99846a0f5a74accbf0603119c18048978c36225a4a1c4b109cd24f630c843f0352073a268c4d1126f23dc493c967119d23e64ae88f8924b15a40c3892391ee259c41d48af91ee259c42948978b8e1c52449c56910eb23e44ae8849038121ce34f87ec90df1e3c30f86c50cc21f1438d87ec90db1dac3b9866090d3247442c486192ce211a38ac60f0c591abe428896b116919660d292a70c77070431bc85112d62112274c16f2549134e30d92e687ef18442e08570877b16d4312420f8082083a1c2c5bb03110d86056833d25d50cde042886912c6206219ac6af0d5a1692180c7c705b71e6c3f7422583fe1abc987400b8cb2193c034823a800b002c7f580cd1f86001415f9013054e3f7415d8ff904020af47c4843326bd084e02580d4840f0a4c3304009923a2102002c00b1fd6001480284850011018e99e885c8013018c0058feb000a401417b80091fe603347e181f5040e3e5c1098fcf06920cec80a8fdd0dc20a1c43a896511160d9a109c3bd04860d84446895505b64d92103c00b1fd6001480282f700123fcc0668fc303ea081c7e783bd048601841b093150449081e031800b1fd6001480282f700123fcc0668fc30426405419e8fdd014a4d6443a89651116081a109c1f50fca0d9c446888912aa258c4308895127e0c041098003071218fc31e8714860318cc31a8714840f002c7f582f706cd018e002900500123fcc1fd8fdd00c60cec005820702450ba61b3888b12ca) (ReplayFast.packedGroup 6 0x19640ed8d431f9e16cc30281a50c321f0430f8301280e3474428885510ae1e1c0b5896b12ba25244ab89131206239c312852f280634e404b85cd27ea1e9c35984e70b3e12b425887ed0b0e34f438887290baa343406d851ea7eb1f049fa4fcf8c0a069430c85e30bce184469d8d3f1f9e34e42a793fb122625ac4288323280f1f041808d1d280318649fe80af1a1a10e49d74883910635029ffc16109d1220e6a181db281216cc0d286190f8219649ff8b2302c213a441c896b10a2073c21c87f71a8a0c044418d1d27fa34329ffd407280218140ed81a50f82503ca0693fea81f025c2e6854f0f8206842d0843309ce1f6c3a293f6a81b025c2e6854f1a764fdc2998d3d0962139c270874512a61f529ffcd430b6618649ff8624a80f350c0ed94092802181430c87c10cb234e4a0594071645502e2d98605034a18640b084e9107220f44b5895d10a2245c0e783bd08721fdc29a8d451a7a1c9c3f854098c3e0c8aa03cd430cb234e435b85b30f825014312891b07b610cc48e8d1d0fb2257c3c393e8a80b34e4a01c5371a7550066a181db0cb2178c2f386111a7e50045918d3b0c0a069430c8fcf1a72153c9fd93ff922625ac42893fea80316cc9fc53ff8a9e4fdc1bb8d0d27fa0f6c68e53fd8c32116c05753fb8b6618943fb85331a8a34f49bfc4b126fd4fe63088d3f0aaa34ec30281a50c3205840a084e9107620f44b3895d108e23dc48b81bf0ace13f41de53f78b9a025c094812701520354027804b09c216840d04fcf8b66186435b8537092e1894489891712d6257442888d1099612b42c184af039a34f406b85490a4d076e0ed860f27da3f3a96fd2df107d3f3e0ed8fcf1896183c9f98afb0cb216ec307861b0f824efc2a88c450c5201fc2de8c470aaa18240a081831076259c47b856927eb1d8c21987d8a7e7186c2e493f183e218b27e7c60f27da3f3a9f7c96b11c14fb63e084330eee1f627e7c1af278e3f3c1f693eb8f8210cc96853e98ec61e9a7e7d3c708ca0fb20c5c2011f9d060e0c5857b03054f9e30786b7277e34e29f2c45d195d4f8e3c2860f0fb21d8c9df87a70d6e34e29e3c60f0c3607b49e353df8f1e4a843d9937926314ebe30f888283b710cc0ed539d82ca4dc61118cbf078e4f2445a533fa72222e2973c55727394aee2bd8579078d358e3d6874a997f0d74221848899731fe46b64cb78ffa27963fd8d6e91d31e4436287b28adb16943d986d309750c8e3fb8d4483b7076c30f8323188631242b681f30602310c3e088e9187e310c32c89e713ca187c3e0846b187a0d7411187fd18961e3c3f68cb3a5421c843eb82390e7644ca474c89d0ffa312a2b6c9e713ca187c3e087fd18961e3c2e787ed254232da250c4a10ad90c8e3e0846d113a06bc20c820306460c6c1f6489d8c3e1e3c3f748838e521fc2274c187031204dc0a0807f1a7e34e4194c5570c221e0499f43238f364aec9b8431b88da187c27441db8f8232cc1918d6f189a29040d781db08ca4f6465e817b083602cc97341db9a8a19646b683e9165e06bc30287c11a4e1ddc474841908360dfc13f831b1a360a5c9ef85910b4605e4441832903b629043eb87b30d8a1d1439b823d06a90ca631081e506524574241915a910705e42d185911482290c1ab80ed19721ecc1aa86c504790c6e0b285b50c260d742218223077e2274450896b12ba20e4489888303120ef418d831d00fe14bc06b87110a2235447ae8d6291d30fa459786591a4e1ddc0d786210f8210e42348d1b11d2088c0ef8d5b02ca16d430286131482290c3eb87d90e121c142f286111ad215540a08187107220ec41e896b12ce257444e88f7122e0f1c1df8567077a1e0c1bf84970a5e14cc3b08d511ac64b8c95f48e98cb2349c68d82231a8a0d745208d5b11d216442d18179046e44cc3bb87b30e8a1f5a474c6591a4e346c11186211482078447480ef01ce04246b182370a6644f2191ccb3064632fc3fd8c48a73b1dd49ce4cbfa75e32fc3e081af0836106410193d9016605ec65e92e7a7be4b9a9f0c6f10dd61d4265fc7c1035e4ebc20d827f08320dfc32c87fb1a4635ac223878b07d22cac0b283c31142257444193e11a2e0a5c9ef817901da168c2c88a3b040632fa9f0c4470c420d74111831d06361c4438980d71abe07a42d093a0a7bf06bc9dcc62101da07a29d7c7c10cb210e423284690ff6348c68b8d6b0f16088c1f48b2b02ca0f1c44e896b10721ddc3ec86111aca4e962d793b4a707482427f905a92df155c30893a4864732cc6218d431a8206bc3e08323083625bc9ec8cbd01da02cc51592e7853e1bc43758105020e1d424b7c7c1035e106c32c8d411a3a25bc59188871a1a0a5c32c8d1d110e343431080ed03d205e42d18591145628bc65fc37719720d5411e86c519771ddc3d94cb98b461644392886d196f1f5c39b87b2910f1e2c22e8223110d25be31084e983d613a2191c6590f8210e423284691a3a34343c58223110e0c8c59148e98c420784899806f046d221e0b285b5078e22744b58839030e04dc0a08d3f07ef1ddc1fb43239a7619642328d1d08d23434111843902de06bc31081eb03c2035c0778d3d0a661c4c3c5861711d20f041e3837f0b06107428e827f11d60c8c45f888691d3185c45188a1123a2574474896f0a36176c3f44cb3996635143fe8d6c9967)))) (q (q (ReplayFast.packedGroup 6 0x16dc5158c490c3210fc7af87ed0f061e6c691934702d621544ae890312de4dbc6b28d5f0aaa12bc2c34f5f8c321ca43938d171abe0d74469c0db11a528ae32c8d6b0d6e1eec7af85950b3e1e6468f8a2b2806357a883c7bb186311d49d74a2b8f760b6c32c8a3b14724aa430f81eb220e484c5158c309ebf1eec0b7861f0cb21fb49ad87271a2e0d740f58f5ea427348c0b78a3b147219645158d170472088c90981e1035606b49ea52138212040c8fa83ad0341441e6918a3b1472196441f8d170472088c90c92050db219f433d83ad0ae6484c90d91070ac635927afd3b31abe1eec16d8d231472187c32c87ed26b61c8468b823904464ffc7af94038a62355aa00c7710efe405a9ffc73d0e8247ea7afcf5f0e7e48629f3c65903b6038427480e112d34edc44a491b9a6a1fe469b4895997235aa274ccb7015f1eec05787fd1a9d02be3fe84e9034e10949f3879b0c26349421d8895189602bc428896b12264dbc4b448958c3e4ffc3f88475112a22ec48e891b1a3e25a29ffc7290e4e22548058968a7cf187c30987ef0fda10e4394872712d2244c48d896b123a214445d889505b61ff4585cc4b1a32358406d81d092d316c430286130ffa189429a8d60912b1ff4443cd19197e34922bcc955112913a63fe8d3481c30384274938b1a8113a632c81db01c22c2c5918d2909d235143dd861f0f1e1fb4394889d0b6a0f74a00847689d313a41ee8d1c89d31ee459185b50c0a184c229878b02ca221c2748d0d107220f44b5895d12d2245c3f483bd0e220ddc2bc4f5f9ebe47e411285a496170fa40704a2b83d605bc310837701da07840d581ad279a0684109811e907f07ac0b7862106ee03b409381e10116024c0d592d481c319640ed8d4301c228ac6a08b0b1a8a1eec41f8c43275b0b6c1f64b0b8cb2076c6a180e1145635043078b230b7634a40d38617145e310c9ff816108b22c2a517c61b03de4eb2515cb230b7634a40d38a2b145e1fdc6a2861f0f76500462193ff281620e469c896b257e21449f38d3ca8031eec302861305b634740b284e9107a257448b86251a7614cc68f8d3c81c303846a181db28022ca46a054019a52069c30287f71a8a16cca0052bf8c3e1c9c25885410fda1fc495f85250f3611dc278833327861b3c3a954018f76310c30c936f1a7a4f9c428896b122618942998d3aa7f30ebc3ea53e78f76187c30c94011a3a1e6c3f7843908e2074406d8d0ca6df187c39387ed0fe2167c3cd847701e24e82070c0e1278e3502180c6210962150c9b740e1860203846a248e18d661e9a070c7bb02de07ac07088e10b9a025c0d083b527c70eb43ec48e18f76347c69e81eb1a860b6c32c85b30c2605bc3108a2b145e34e435b9403095e34ec27693e312d6238428c851701ae1c440f381e10fda11d40d581ad0b1e167c3cc823927ab4f340d0807727a94f8e46684cb092e34fc9cdc5c312dd0b6e310847305b54e262768d3a9a3f188439380ef0fda167c9d040e183d605bc3108d43145628bc32c85eb0c22078469d8d3f01ae039c07780e11a7a347c69c85cd012e06840a9939a9a3f13b429985b30c261adc24b84af099614645d0d3ef1199210631080f3257d0c8e2aa85668603350c9e38ba083b70c8c30793891a3e076c191860f0c361f049c285bd108210cc3ec876327c60c041f653e3965e4f4c6b448418646183c42093858c364e12420c3230b7a183c68f81db10821f0421987d90ec61fe459693d31acd4e1e30493438282249265ac60f27d9257e43088b691a732d424448418646183c30d81db0f82196468f883f270e350a41fcb2302c2069430c85bb27fe20e441d883f108225ac4b38949123a214442388d312be073c21c8b230b764f9c307861b2686163c2de87ef1a7e3514304814127c64fc621081c0a6872c8c30d86290a5e15342a38d391a7a01fc267c4af099d347e1918b298b92183c30d93f08647076c0d287c106464fe4a038b29165605849a1885112d620e44228d1f0b4e16bc6b285570eea355c3058570a687069430c92a7039e348c22688e71ad9347e9da81871aca32ce09b83f69653501c1918cb30b5216d4a048b2899670c8c1ee865903b60c8c9fc9407039207cc3e087770ff6347ca06861f0f1e22743f6934308d6170468a8d21146e28d4659540d9ad2502630893ec9a3f076c9fc94070ff6069419186590eee07240f986190f82502430f878f113a1fb421c846b2686172c68f92a302d621444b58839276a25fc4c08b1d196710cc1ae82231965347e30c8d1f163e01fc0b08b0b03114d0e3e0878f0c3e1fb43d98433268550260d28619165e349c0b0814126ce4a8aa03c3e906454fe66a0832303b619649f686111a7e16a41f493f9164550162e793de8af314bc3a986d328090c8e32c81db034a0c8c2bc8d6b0c321fe46b6861f11060c0468b8d230892088c951878702d6228642a9395078d203e0068911101d15e6a03860503b60c8c0d286190f821964a048d6f0c3e0c0469292a3088a05ac428885512d6257448988a11106346411183c70f0615e43f686251ab21c9c2998d6091071f0444154098ff60c8a4b7c78112dd501e3fe8322a7f719e433053f5817a048a441c46b275d15c630887d90ae2108409b81c08647076c0e48d4111060c8c0f94fcf8c32117c05748e78c3e0c02191cd430646) (q (ReplayFast.packedGroup 6 0x8ee0ff823a847307fc11c423783fe08da2bac5570ae915be2ab856e8ae7155c2b944f5892613d2252c48f0949129e24784a68a4f187429346318c3618c225dc49109750a8e10082a2853b080414e42a184020a8214fc201053d14a630e85288a4b1874292452b8c3a14aa296c61d0a591fd630f87f48fdb187c3f647f18c3e1fc21cec2030739079e31081e683c318840f04cb98c424a920f1c62103c5079631081e48fdf187c3f747f38c3e1fca65bc46527b132c63ca9378988f08049af4c4583fe4bba593c20125e10b7e16882de83d318840f44b25839a177428c4b218962150c2734afb82ca0ef62da861303124e4c1de4a418b9628ce36987b2946305941e344a18aae1df425048738f3221ca513c77d0ede405a512c7bb05b525a638293c2924f1a8436c47df8e121dfc3ef49259f0a416c126908a9237229c42948f78f1e4d6a469c621202122f60b28924913b23dc4b3883b0305214625792c3099a249c46d4843926e132a41ec1ed19791a3630c8161039d13a6304814126d9076e3df87bd0cc102be32c81db01c220f42d380af0b9e17042e585c7123613a43dd858f0b161fb43938729113a10e43028843034e109434682db11a62c8403f88511a2a3574623853520251a36057883d0b4e173c2e080e10b8e19640ed85cb1236181427487bb0b1e162c3f68843084a1c9c39488bd0d1a28d44438a308d1b19642d385c10b96173c3dd858f0b161fb439487270c0a109445e8a33092a1c6c39081a7144a25a42c48a270f620e7c1d58761202e1c243464a33884a18142b38d4b1a4234546ae807f197e12bc29a84cd117223464ae88d08acf15540a0936d2592159a45ec613164a2c7c58e8b27197e14d445e93110c49289e51284250e4e1ca43dd87d70e121cdc39c873b202e1d841d18a331482352c68a8a271ab92906212814110a2444412a910c94672c9458e8b27144f0d7429a925692d31d8c4368a35112625fa48dcd4d1a6635944438b2a89d313a43fd8968907b02bc41e878f12361b4c65d491b815e20f43c78cbb03b602bc41e865901c20fa448d87bb0f1e187c3f686cd0e6e1ddc3eb87d5073e17943088761144a405c51a8a31110e25fa512c981146e221c519491b8f761e3c30f87ed0e421c6c5128a2710da4f7c3d98737073e1f5a41ec0af01c2076c32c883d1456246c5208d6d165634cc9548afb07ba348a57dc441145628ec51c878b02ca4dc468b86d30a9e0ddc3aa87530e121c143928a438cc221b43c687b2948313a421287fb165e0f74693843b1482290c36981650eee23a43d987830f1a4dc457d8d1a9617122499f818895f7153c1bb92190eaa1c7c65848478e122c2a41ec0af01c2076c32c891b107a2bec07080af0cb24edc4234ba18b720622423cd4d165601fc4288d6525ce04dc0c1883b12ce211c9b6860b1aad2bee07080af123619640ed883d276e34ca41ec4e90c0a1fec6a88b2f12d201fc97381371079216642c8ff30911257e1108711069d246e1f480ae8ae3402c24444e98ff634da057c0e103b61964274858b0b1e15c43dd87ef0fda10e439480af0b8a17342df891b1a664aa46b581a7273a0b6c9e3491b8c0a1ff45968d351ace3464212814106ba4db444ac95f091102be32c81db01c213a42b887bb0b1e162c3f687270e521fbc21c85a7015e246c44a85bd1086069c21293ad11a62c8403f885115f6359a590cd4b1a92311430481410c2a18ea57dc851188e34546ae80db256d234e58e8b2715f60d7430a88d290871c9c5908d2b1a6234bc03f8141095e34b40c18531092e210c26688bf11a922563948895255235ac0d3939d1ebe0b6c624491b8f76163c2c587ed0e4e1c442d385c90b8635346b58d651abe1adc30a84af1aae14c427684970a2e2e8426545718ae217144f2484f917e213a44acd350ffa34ca2b8c571196e246c44a85bd12d21fe45968d4f110e359a4b4cb2f1aa235a4443c07f10a318240a0883d83064da49b645718b922792274c0e103b619642748969145632e43dd85711a664aa46b581a7278e0b6c883939c8ae332e43dd86130c0a1ff451f8a3d165a34d42da81a7084a15c495f8851189515c621281a70f760b6c8838d25110e059445b88b912ce2574423883d276a359c2ab87810ae125a632c80e109d2076c90d8969015e4edc6a68d3318922cac2dc807f02c20624959893c92d332dc4b4521b89d2486c9d6c7bb27594e765958d171a4610f43c3939ca437038465b889512df183c51744e981c2076c32c84e9197225bc90d8a2b1a664aa40d393c7945634cc624843f147628e43dd861f1ebe1fc43f6879b0f2a1e6490c8476a4371eec30987fd147e28f469a8c4b257e069c2128851887e28f451f87bb0c3e214439487ed0f2a1e6490cc54f06ee1d4c3a886cf16171c14330485196163464428835d12d622d4244496f83b603842748cb90f7619649e382db220e486c69992a91a46345c65f88b712ce211c4b78d650c12486290dc1db01c213a465c91070f760b6c32c86050ffa34d46928d19084a32fc45b8967108e48669b68137242705bc0f5809703412106395884099732794515c60f277d279651589e51ad528ae3fe8cb889d303840ed865909d24f9c30f8a2b24263532515d3e70c3e28ac909c1f10e2928ae9f387bb0c3e19640ed80e109d234cc9548d6b034e) (ReplayFast.packedGroup 6 0x183c5158d390c5216e42de8d3f02824c2c0c24d3d8b8e18a2070c05d0a5e03846a0837d1a7614dc2998d391a7a026436b8b2109c616fc95e8129009e4ccc3418754a57b01746a08d3b0a6e34e429780e101321b5c27185331a7a0df40f9830101de13cc0918d45809e03526a1c161034a073268ec9710a2d210e24b83230a06141646f88fa8303181c282405d80ba15440c04505892e210c191407b8b7a4eca02ec05d164635046a192e912264fbc03d815d0b0605940b08d1d18861fdc6a284730f36079c0f180d701de17f469e92bd0fe901ee03d8b231a824ba448b93910b6a061a03dc0e116464bcc6a08d43164606045de92e9122e234403d8504a57b1c4428e4d43a57e350a88bc0bb00553a561c78134945b125c88b418180ba060435ac60f0c5d06066a086b503022c8c51681828d6b060495f8d4300ba03841208faf04f609bc13a80992326449c8b08d390d6a00f4694d29f26460daa686c4ed0a31060602e8d41030234346218079164616d40708bbd258e244c48b93ef27220df40c38129024e160c05e80d701de3f8c69e85dd0a31343659185b502c2061c516d391122e4ba20c0d2fb1a7e4afc6a18b231a8206046218611177a4b1c09f89130b1e16fc9f7930683030174591818100f235040708bbd258e0694489837d1fe2049c06b81cc945305d409a4949a5ea4a7a282c5bb026e050469f86110f0204fc2ba85bf092a34e426684af0a9234f202ec05d0a0a2ef42a880e116463504302931080bb14142a8805c8aff1eec3f8413f826e3a5209cc60b02824af202ec505020e2ef459192bf1a8616ec07082411a8207cc3098605258e244c48a88610d8601ec2bf818102ca01740af8d1d196e34a40d38fe30382108409c8d39027e34fc30887810a9234f469d84ed120a1ed43ec413f8c0a16ec9928322827300bc5168a29097a021469d881901821ffa03dd2c7122e4e44468891511b6244c9f786050b7628b451493a5030e34fc09b813f027218443c0854f0a9215d469c8d3d1a76125403d84af258613b406084cb0a06145c407893b129114169898bbd0a0a4afc6a192f103de310c59181610b76062441d86c301c218240a083231a1a026469c9325892e34ea989cd4116462ef4302850501c24c4697983bc8a0b2ef428281ef18864bc4985cb2302c201e40708609028234349d253098f361fba686c1a5107220ec7f888611a1914160708b2325e6038497d8d3f0c222c8c5de8d41258e245c9c8891327de18140f98079257e350c2dd8187026e14143c093630b1e4c1e69c87f71a8a1eec68f87ed1a7a1c4425793890a2d4c0633e84a6a5f72c8c5de8d41258e245c9c88b2301c24e94979c16507b23472978cd3f25df18342de86288a0b0df448a88db12264fbc2df86d71642139c2718d3d1a7612b424a84ed0a32141406b93f4a5d33e543018d3aa5cf17e43ea52e38e4e4b6e3dd87eca5b3289c3f652d389da145a965c7bb24254b1e3028f94a57f0f9c0704185892e06144918322a57b125c19188fd102e4e92686c1cf039a06fc06b80bd02460dcc686845b08c2115468e8d4511ce34a295cc16527494ade3048f95122e4ac69c893a4a55719f425152a58962137a070c0e1177901ae03585a4a547140c28b93ef11b12c9630a8b24a4371b94971521989164ac2909cd1f26dd18ee30c863a9127182444951118ce64cba809c55525953f8e30992c692d71e2c9f249678b6a404a1fcc69107f1259615c92e892c715049bf495d8c3a4e82107c677041d256e310935892ab07fc99d49498cca4d824a3c20126ad25160fb92aa881319bc204493f84924b6a499c1fb260d24861268fe2923b07e497d491184024c2a487c1ff261122fe0fa92f283a318640e8438b83f60e2a1c3c1fb070d0e260fd8388870707ec1c1422983ee08a2144c1f905110a2e0fc828a850f07e4143428d83f20a3224dc48b09351276245849c893f122c24f420d83ea083228cc6150a3115a62aa85688acb15542b241d58c3207520e6c6190399074e30c81d28fd3185c3f4451f8c2a147a28ec6150a39145e30a85168a37185428d421183ea0842105c1f5041522ae45f88aa909b2474426480792aa201a40ec9551039200e4b2880291872594461485f92ca217a46fc94911bd21fe4a4887e91af257446b490d92ba256a481c9671205236e4b388da920b25ac48248a592d62292440c96b110122ce4598946921722cc49948f3916623ca465c8b3119523c648888f0905f2444417481f9222207a41ac9451069190e4b186428fff258c3ff490992c624fa415c9631055190e49086428bc3243c2f04907921a1782482c9090bc1240e48585e08b0f24142c34901920e161a46bc9030b0d204e480858689df235c277400d90260032405c80b0019201e403800ca0230adc36e81f9262508ae0fb822a9fe705ac0e7c619039d3e562da86258c2618927afc6192545128630884a090e7187c4394d5f8b9a484a420c541108135763dd93ae8e2b187c38a4d57807e4d026a8c1f926010b9610082e49a9707fc992436184020d82698c2011f2934be0ff92d29a5b080496c4d2b8c3e4af2690c2012571128e24784a28953123c25447618ab61d8209ac55d0269087e0fe821e847b07fc11e423f83fe08fa14dc201053518be30d862e8c5b186c316462b8c3618aa314c61b0c51))) (q (ReplayFast.packedGroup 6 0xaaa8fc06f298940562bb85830c4a40540e7551d8f0e1adc3d3551ba0e646f4165925aaa330a7415180ad05e9545e024867d09b6129aa8ac2d72691544e195829eaa2329ac4d289db26862b4aa6dc61126653f2e34186870fad237629b88dc9f733f2c128824b04aa3ee27e5d4db04a6091c7e554dba9b63ef2a87d1c9058e4202a86d50d246a47441539258aa1b543415482bb236d54368e282af244d542e378942caa1354248e8908b057a4962a84d50920f60aec8285509858e0b048e2504fa09e473c1589088a09f0ad4157904eaa0f48cc83482c7236953aea8394eb20c60acc82454eb857253aaa83d08d23a60ac491b5505aa0a0ad416391b8aa0b41b41579052aa070ae49465501801e006c0ad54ff848e092c8de54fd804a005c06a54fb836a17faa7cd221237e0abc92941c78d0a071c10f54f78d0a087aa7ac247049646faa79c3b30fad4d4e2d49352a9e30cf411c54458b525112a77c0ab01a953b681a82af206153ae16591aea3db0a048f654e9a6de0732a73c83b29cb21840de54e3a58a070aa70c32b29bf1bc414e54dd856643faa6dc24d2345536622782232271535e1218658838f005400b93c2838b182c06281c4837b06f42e981c6a9ab137c13d84e0a9a71844384877d0fa9534628d85d10c49533e3be868314195336140914aa9971fc43f9879926f9532636b8b20a98f07fc0fe827ca98b08fc3cc86ab0fe9530e06d81d2a5b3289c96c8750a9831eeca5fd2eb0fe21c6c9e143c583ee07ec1e25459a8b22452a5ec0e305414c969928852a97716ec0c354b9851e0bb2a54c54f295152de279802aa96b14ac29485a1296717ec0f454b18f8217faa57c7bb0fb64b643ec54ad8dd213d2a55c5bf09cd52a636b84e6a7c34f8414f54a786064502a52c58f26c5347638984af09da34743f452d98f764ebc96c54a38e4a0d42a50c67904f94b56308856e82eb05d40f381e502f24b52a4fd3c30fe5527607180e90055526e04a808d00551cbe3f7872f0fe152662a087270ea5525e35e890b10cd237624b84af0c022372a4ac6d70ea5524e0d781e4a92317ac960482d918620b2a47c4b901d6149aa37c09928dd05d60d5817503c51cc6398849a945306ac514548d8b5218144298ff110c21b0c48981bf064613f4312548b8d7a52260429487903e24c2621c54f188525261b5867112922232a42c4ed0a35520e38687daa9030a3c20a547f8f821062a27c165289d1ad62a886b4a6cf05042d781a526cd51f62d685b716cd51ee307944ca8f303b40f353c58c2a4f12a3bc7290e992376961850511ba51d646887a509954d0e3048165268551ce0d2868ca8e31c343eb486990d2228a9b3c16b26ce3fca412d2f5104951be36b854f09c551b638682f4a8cf519ca37946d243e0b1c830546f854e0af415d9062a8db0abc1589072a8cf519c8de9047056a46b2a33d467208a0b048d7546b854e0afc15d9236a8d30abc159925aa8cf0aac1549048a457497c84082b5245513762d984dca8cb1c34176546382c24d9c346546182d6059458344dd8b5a16ec5bf44d589ba13542d246a38d461a842d2545f8b5216bc2d58b68a8bb2e042da8e74a8b750ec0ed545991b61422a1dc67b2875515e0b28186a8ab125c19154538f0a1e1c6f854518f821f6ca25841ca89f0584635544d8a8a18baa25c2dd03154c36986888aa8931ca43f9544382c2510c9885447909a22a29c6c5cb148223a49c65445a02a5072a21d2b110a951062e586d309bd50fe276943d920a2112421c5ab108550ee33c87d681e703cc29654398de20cf414f54378a8a1cac3a954358bce18a2a19d3af0ea150c697587f10f2a4ebc80b942f8efe1f5aa16c0ad053d50ae1e19429a79220e2a13d3af284b405c3f6542380924ccaa10c4930bfd507e06d81cc8ebb1d7420c4d498e4e3522a0ec6010c49506e3938524a83316342925417892e4a0a119c233005550569be87eca82706a422a81d0a82306bc9f5540f8dca1982a06d2fd09354c460d493108e63232c433472d8e621cb4330540b8f0e1e9a9ffc7ed0fde1c4421c93ff0a393f3e0d28fcea81306940e7540789761692282c607258614142b253ff91d6216c0e853f5a68207329f3cff103a14f964898624a7b31c2425353d58f8e1fd29e3c59f09cd4ede2588524a76b06940e053af8e1225a29d0c4ed12094e763c68760a713013c252537f895e4b4a9bcc0eb00554dc63e084330fb94dbe80a8624a6bf1eec5dec78f0fd90e5e1cb876080bb2ef402e80aea6b71a2c999535986fa1d5202ec3e500b924669dd8918a6a74d4c2b4535786464d4e36189150c494d062c18518a67714cc96949538da6139c271859f12a62902997c45103523fca97dc60f25f54c9643081bea62711cc0f144d1892e181c2688322a6231164346530b809e129a983c5a303c535062a08d40a5f7171431652f388da4bc63e387eea5d31fbc3f684390e22074c28d92cfa776215a036c06d26a50e463cb83910ec14afe278871d0a49104e20985fe9d2b06bc0f44937926e15920bbc1771d294af69e187ec8a434b3c29084f49a8312c42934d3f91d234ee0ed87d89a7305940c44185895e1462070c0490949017602e852f01c2061435a4c4386fa026436b8129024e138c0278b23815203520c2cd3b01c201742978b2303de310c5de81610c16) (q (ReplayFast.packedGroup 6 0x3a2cadb95bd1d053a2e30f862101fe5794ac6834508fd247601c95730c3e188432c820b07b2217423f847b26364c1417b833f06960d141f7891d1de23cbc7a880ff2a8e3a2a795c61f0c423bac7628f1d2bca11fc23d82f7067e0d2c1a283ef1e323cac78a891d10ee1aa407f8e852b1a551aaf2d573079e0f6432c80ff2b19578eaf295c12bce3b1478e82c505563ca4af18f18abcf0b2c15e82b11ece3b34af18f3aabcb3a747568ea505760afc1538eb11d763aa4af1c6eb067e101414e55e1ab823ab475882bb1d495706af08f1d05823c82ab1c2bd0cb1031eae0861b0c42031caa695730be217bc30f86210bc611fc23d84332ade1f641d983a5083a0c9caef95e32bc2558aaf1cead090e3ac2af0c2bd058e3d5aaefc61f0c3602bc5e395618ff62f2a063d561075e0eacab985ef0b32166c30d859d0c42178c2c581f307b60f9421987d52aca3acc7bd8f23014219d406382bd05623d647a286eb06ee0a72063c039015e031aab0d5730be217bc2cc859b0c36167431085e30b1655840f983db07d21f641d983a5083255947598f6f1e463b8c95482c7037657763fe8bc8abb70f3c13355d98c3e186c310843308f60f74aead5d50ff2575e3fd8d02abab187c30d8d050ffa341aae9c1a90d19574606288dd8b6e2372ae6c67f2b99573e19c847eab9b09ccad2c047043d099e13395a4ab93572416582c71ee9572e042881f10c9572679082cd1e51570675095392b81571e5c6844517715716ab995c38c3e0f741ec80af2b0b2f2c3fc8bc8aa735614a9c85ef0bc63bfc16395c6ab0b17bc2f195bb1dfe120c78195c32b0a5714ae3d57b1dd556162f885ef0bc60c9cac2841cab8b3bfc2418f032ae617bc30f86210bc611fc1e783d91dda19643ed82470e8a3c22ae1c61f0c420ddc23e55bb8c3e18841d583ad073e0ebc7758edd1df63c4c01c86750d7e04bc3ac885d267a0e1c1c483bb07de10ecadd55c19d42187c3108ef7090e121477f8f0307560eb41cf83af1dd63b7477d8f1300720af433a86bf025e1d6442e933d070e0e241dd95bf87de11eaa9cd5bf08663c0cab28c5d2b560c94a9c55bfab7e1014a9c55bf8c3e188423e83272a733bc415895389d1f3a3c1278f20ab37566c74d824f1e4d566e128959aab7b0904775824304a23bb4ad28f08ab7711ec78155b9980e30243fb8c0aab6f56dc1e78f02ab6f3bb41218eea832b06540f940c7818e1afaadacf1d1d1a094c7b1555d874a5572ad9c6a5047956c6034806506a108ce1488232ab5f320424b8c7aaacb187c31095652b5e5564aaad555190d56beab2861f0c4231846e795ad88b236daad5c59b0b3a56a61cf83d6ab4f354443b92f5117d25963378964ab4b1a94ad1c0690479568636e8288ab3f362c6c787f71b19567620c9585874a1f62ac0c2412b0208e411b86a500d25614793959b84aa3a12ac2c24104a2093cac2558184820f3c9688ebf1e4609441278f772b023a42acccebf1e05554e7768eeb048a3a0a75fc61f0c42317475f95532aad565e3558238ab2b0e8420c559380de08da75fd59318bb3afc62e55938c3e1884aab8c6f2b231184700558fab1a3cc474682451e395636ac6824304923a12ac6ce87049e3c52aabc61f0c42363caab92d12b16314c2238c4eab17113422f8d7298bb187c3108c5d1b0211346284c5d8c3e188421f844118b9562630d862103e54b462f885ef25a13cce7908f5704863ccaac3c0690475561611c82370d4a01a474d558380d208daac0c0692aff1a9411d557d8bde178cabdc3b30fb155e602d8084aaef1fdc5d85573886e55caabac9730fd155ce2f785e3290555c649492e0aadf186c310956d87ca07caab5c6752ad31d643b255658c425594ab3c44d088e110462f55658c3e1884ab28dc1087e31b2ab2c61f0c4210ec2228c789d733ae47ac48258c361884aa640c7904a031aab1cf1d090e3c82ab0c3b52ab9557e77f84871ded55762f785e30fb1556e5d887fb176930d630f8621186a187c310955b186e1164677555b8c3e188421f84411875556622f845318dd555e30f86211af6314c22c8d8e87830cec1e0554780be551aaaac4511c01554e22a8457190d5546355823aaa9f0c4405282889d7f187c310844b089210f463c4eb9890e3dba75bd54d08fd3a7e1ec847e9cff0f3c23f456b8d221af2106c20b041a19d475f866b1d7219dc75b8033007a39fc2b58e9ea5c3018418b954699e733cc199832d1d8d33ce769832f1e69338630f862119e611fa003c0071ed20d1c1a58f3125c23b32003c2f70dc235441448ecd000e0d14aa38f30986b335c61a844d19c115ae2b58132aa8f1a6c1144cf3aa8e11f2678ccf519e614cc678554d87b607caaa5c0b31a415526489941caa8f17c42f79546a83b16a4a0e5547871a1072aa2cceb19ce14cc6725543903a2232aa0c6bd2a7f242c438553d8d56352aa9dc3b30fb954e61d58eea8783187431080b300de03d21dfc3c10b0a0efaa9bc5cb0b9e0272a9ac0b306760a7aa99c03b09364bf4064553180664a7aa97c07500de149aa96c6eb05aa0b92a4bc6910cd6525c01c929eaa530184a94552b86860a7aa94c697262b0c0c1b293150451232631988c8aa4f12bc29a8518aa4b2af455d802aaa47170430887751419548639184b70a4904ce26d867d009212a2058c1330162) (ReplayFast.packedGroup 6 0x17bc7428419072a3a1c375829f004a1cec3a28e9110653a6e72387131c713a4637582010b32166c16f86850d621982743d573000e01741d08e869d0b55cc003805d1d7e0a7475a8f6f0dd60b347bc4e83822255cc003805d18820df47428e8305be3a1c4aa86eb25a20a7c00c82369d0b187430f8621020a0df46738c3719de330406d84611da53a0eab9800700ba31042f885ef0482044408b8e832b2a209614d829d00222092741ce870e8a3a12620c61f0c36188475b8c411d053a1eae48eb11d4a0b2475d4e838bc6001cab985ef00ba55ec4194c41aae602b4a25950b1d06001c02e81150e9608346204e838c3e188474f4cf3815a512a620ceff1e1a0b2477543c18be217bc063c20304021072003c3c10c36001c1f2862103e6031caaf49219dee3bfc15d8eea86e7018498a41f783ee2482063c00707b2031c2f885ef0c3e18842f1837308fe56741e0c433018d001e6208cf30782001cab9810d02223bb47419553049a08347844e859d0e3c54793824d1d093a1e7488e87048e3a6a748c24504a63cda679cc41000e0f040638e91021a044467985f11dd63a0c1298f090d4a08e41e793ea9d3b0e3423f4e918be217bc19683251d17106c1cf841e8783031c21983c1018e557469b4e81ab3656d273fc64f053d34de2f885ef0c3e188420c841d079e573a679c0c7000e55cc2f885ef075601341d0821f0832107432380ad06720a7a62ecf6105763dc21e0c0070782010c026958f1883310430d95d487830f04620c0c70bc64fb21e0c3c1018e001c2f885ef0b32187c30d859d0bc610cc3ec955f076a0e9409a8419083a0804056945108c60cfc1f6819900ee00ac50f8a190fee28721e0c3c106be3cc406380070be217bc2f184330fb2557c1d983a51e3a106420e8245015a3a34a28819908c60fb21e0d5732bbd031e310861f078211ec30d83db03e6031a3eec01501a9031e310861f078211f406383772abd12067ba8f57057e3c821e0c4810482031c00383c11e0656240cc8e910fba3c8c12782531eb23ddc2f785e30e8a1f6a3eed5730bde178c02683b3043e1a143ee491d923a3de46238f45055e3c8c61ac04d29ed247615b82c91e8a3c8c05682a1009a2096323821e8783120c24080c7000e55cc7b783c106be3d5c0888efe890320942408f02904b031c003848102223ae2240d56507b230d2202c0ad05350cce5c487fb1709083633f8209809a087a063c61b0c42031cab283dd041208342208c750ffa31da106c61f0c36188465487fd194d082630f861b089a10fc70e87fd1c35031eab9861f0c42031c10495c308f5082606383af073e0eb41d595730c3618847918ee31eda3dec01e812f0cea1afc43188351e0655bc0f9817f015e051a063c3ab000e031c79182091eb204447814209857e0a9c7bc8c471e89031e310861f08f60f641ed83bb075e0eb41cf83ab0c3657640f98eeb0412186c31081f31e263bec76e812f0c3e186c3ac8387113620543b387650ff21ff46168141170d001e063861b0c42001c10683331da63b1474e8ec3104a559420281f32ae618841f280af2b8d101616384331da10f0630f862112390cce10680072ae6187c310833307b2101424083c1123b2474626843f1a6d2476226844118810f06ab98007041a0ccc1ec83db080a120461a8c5d0c3618841af83c12b5607cc419cea11dd60b1c77f43c187820cbc79d8ead05623c72240c5f10bde4b441c695ab0782107a202c5990b3616742c58f031d663c8c07f8e91020a1204ab18f588667083400395730b32166c2ce858b080a03fc1998eb31e463a44ab784810cb20b2c15882bd1ef23d14a968f588903094c12782451eee3d646228f3486670ccc2199564880b0ccc1cf820d000e17c42f78ea11dd63c0cadd956505960af420f8f0d2a5a3bda199c20d000e55cc2f885ef0c420ccc20d841907820e8c2028ea11dd63bfc76e8f03058e20ca202c3a32ae6188407f956f020a10142408ead1eae3b84ae088338376571a240c4812b1a3ac4ae08658880b16642cd859d0b163acc7918f351eb25704a6b4333800e1012106c007018e17c42f783ab074210641068333080b559478181051d710cce0638007075617bc2f883a1083208342cd861b0b3a18841ed83d7066607cc1979598841b186c3108ed31d865534ab24007818e187c30d8621000e0eac1d083b10766083474e8ec31da23b3c7608ed903e600dc0dd812f0eb205fc1ed814708f620cc1f7933d0711083600383b307420eac2f885ef0c3e1884106833308fe11ec19f841c86670eac30d862107b607cc7508ef71dfe0b04ae2420d8bde178c1998ce12a5a1f72003c0c7000e083477581051d8908360638007087255cc30f8621041a3a7476181171d02101448e8659048a33cc73f8ec6923b187c31083d906e611fa202c2c705960ac47688ed71d9610144a3420d818e001c08295391d41001eab9861f0c42578c0038ea11d3a3ab475295e51d1611fc23d820d05ee0cfc1a583ef10ba3aa475e93050dc20a1a003d5732bc63cac01c891d1dee3b3407f8e8d000e0904ada82451e620d147a8c3cf1dab1a9411c4007aae6187c310865904160f6442e847f26364c1419f80071e752476ab9861b0c4224747618ed52ada1962797c75907113b56128824f04863b5474095db1d8d247621c891d049e))))) (q (q (q (ReplayFast.packedGroup 6 0x141a969c71125a51fd63cd84710fe9513647c8564a55f1c9c2a2944d255e18a2ac7ce291a8238eaac6c79b0fd9562e27689c0ab1311342228df0ab0307dc02f8336aafb0854a36556f99920d6c32c4e9d883a3a7420d544b8f76512c4ea556d86ee0d42ab3c77f0ee24c3a3bec77d26c5559622484451ae9558e3dd9482aabf158424e555d8132139a47dd3bb11f555663939498aaaf01fc0c45553866a08f2aa6c1ff040224fca8686588f3f194c32d879f28154d6e02a935aaa731bac151552b8e721fb2a94cfcb0945545611b823900e60cd27adc0b9054512d625a8f5a8ba31bac150450b83fa080417545078a0e17442855513842a0baa980c4d72601541e5c1849716d953de34482e104111a1e34394f1809e4ccaa71c79b0fe5162e2c585fea9af1a043418574a96f1bac14e4f5d81e23d729bcc0e526f152662a48528a57b1c9c95e547d8f761f6aa34c72b01e214a2a2ec0b306a94af64aa94990bf213c436792bca8b31154ae9545589661ac2119c35504660d4aa28c7270f761fb4a25d3af0fb5511625884f2a5cb187c3e392e5083551061408402a59f111421f8dc0a54b559c9528c788a7f171429f8942a5674b3c28c4385887e0584ae992b30709504623893d0a4ef471c7bd9228a45b48b491f927707ea49fa916d411246e0fc4916541187f60fcc93a540b892215642d24393872614cc607508181a2034c01543938a6214dc60f4135872604d24ebc72913ae2752814d0810ac640a20b6c6470c9e1b6209ac16d02694fae92a91c1059249a2794d25524be158c8864f19812e3ca478c52a5887e4a929dac4e709c219f499949d78ea61d4433c892693ab1eec39487ec938315543038902926f27544eb802a811327044df802a810f24dc2654001810e0004044535782e202440d0535388d2524a65cc46919714d36220843b17d94c560bd846f03cd4c4e2a3862b0b1a164429385fb03c14b463039454a54b10ec2208c6ca547092ca9445218bce1482268c5ab09a106062d58180a35316eca05504f888e55627e8c4612b153ee630093529ef70a9ca344f7989ba517269cc5bb1a7113be30293b4891b12342774f318c3e3cc27bbc6ab29e13dc637895129edf02b4a8a4f6d8b7651f27b5c17b2625258e232941092ab187c4b1420f83ea083a16ac2d512a9251e16a8946881300ec2044f698b5218049ab4d378b7a34da7b3c60f1a7912862df84a09ec71f04219894e9ec30e5465844b98a5614a425c94b69eb7155c9a64f598bfe148605a85209e8b13b49514f37835e078279ac4ed2a4d3cc62ac84910b9e1e3c2d24a45887a10ec5224f2b8eee1f5a794c6530c963b0436c4f278b7a18345064f258b5616dc56b4f2384d6087a78ec5fd0fb53b062a78ed6927f3ee4760893f2352093c7e84f19891e12442e684e49e2b413ca834f09840a53ac16495049dff10342ff4eedaa320bb204dc5cd091e124436b809a82e71e6c0b94ee38a5e3afc770cee10a6614dc5574ee1957214d45564ed98c0614cc276945928393b5e2478491012e17342704ed38a923b1a767cecf0ffa3b463fd8ae69d9f2a9c766c7f715553b2e29894169d8f124c248941a9d8b1c3421b87d69d833ee47f691c5048a47ea75fc48f0922510275ec60129c6507275dc26d04193ad62e7855909221e4c0b9c1730b493acea2281ce9d4b123ca914e91818a06f2747ca93092e2a6a279c0e509e6149a746c54125493a0638886b30e9934de306856e87ff11ac97843fd87fe177c1fe48938b5e224a62ec69f0dda1982490c5c90e2920ce05986f12a55167662383528b371aac3a944818d4a08f41e0c00f0032035214bc833000e55cc02e957d2bc212047528eb30782166c2ce89210216563c7408e8f1a6e1a94ac082a905760b0c1ca823d1e323ca400f829727f516764199573000e0174abe8eb30c3633ac30e8ce70c3e33bc2cc858b0b3a317429a8ce31d6a025c27387f70da633b22cec8332ae6001c02e957d2bc2044c490459b906655cc003805d2afa5784759861d1eae3c7415782c91e763d9c056944b05ee166c19c833f06823cc47668f690d3601842ce8e8d2b1e00cc67382290a2221ac62e885f0e8608443358f628b3b20ccab9800700ba55f4af0810b1241166e4199573000e0174abe95e11e3a3d5c1648f6709023a942f885ef08323ad41d18ee1000e16642cd859d0bc6162c1d283e926c63dac74885631eb63ae60278eb78d064cca240c8332ae6001c02e957d2bc212047ab8f1d055e0b2479d8eb71ecd12064199573000e0174abe95e109023c8415482c31e323adc7944481906655cc003805d2afa578415d82a709023d0475bc0ad2896311c23192d09d4b187c310847b2aca3a9275ac61b0c4207cc4904eb3aafa55cc003805d106655bc4904ea59e463dbc15d8f5898bb31747924ea18e4a1c7c3304e9f95562a7c3fb8aa69d23187c30d8e879c8238f43fb8e3e90670ddc4194e8587d21fdc6424e8385623ac248ece011bfa1fdc6ff48338be217bc419891d0872106c75f4ce1801e004407a491d906655cc2f885ef0b32166c2ce858b1d06338420d8f451ede0ad41578eb31e4609a448e4ce190663382741c0072ae60172620c6a504ae19fc10f800f047520ce62095731d0620cca8580fb000e3c0c7878ec30632555a419ce832ae6001c02e8c410be2) (q (ReplayFast.packedGroup 6 0x59f48a143a780aa4be41d583a105c20b4489b913520660e9c89854a7854a4be488c82cb056640cc898804f015a035237fd13d1f4619bc350c4c509f6126c2b0893b0df5136e85791330f561a8426d913b0e8a44fc080810d20661cfc1bd86ff2b9a0b2c88c50c185924d8497b86bea15f09dc132913289b7136cb395045aae20842465c8cb22ce529c86048cb91960c2c18b9132919742cc18290ae906b0acc45f480b807e451cb3891568ebf457c8b4915912a243ca3adc2d92b99127e8ad8243226d07d6aee8bc6829753aca8282cd056e4112061c75b0ebe0ee205fc3d304cd00362b181f50ce6122cb3f86bf017e003440588cb106a355c062814a817f02fc061849f029559fe2b1848b10ba218c43287ff106a15840a580c11aad05260978148acfb1d641c3567b8cea00f41085679814a354406f882f10f559de06d967582d6074ab39c67d0db102462e6842f0056024427056358e561d420d5c1030356078244ec89d25a14c4e2a39312a567036c22481d1202a4aca0b8c17103d6039c0f04951825e158c3ac814912a21d9a24fd635093d59c62b1966f8eb244427acc7bb1eb21fb20a3c12f028d59b625984e4aa730baca9c82f4aadf18043018605182d53a60d285b30c0a53a2a8fd56f06ba0d7c68b54c588da06bc9788d2b0b4620cc0f4505381660a6a823d053208d4b9623681af0f8e187c972545d853a517415053a983de4bea0bcd4c52a3e05e40f4531f8b864ea290bc1bb02951bce37982a0a19f14bc75950c581da32da855c223064120a6393935e8e07006411d46ff8dfe0ecc1d583b121561c0c90646ff8cde140401d88290db61bfc49c893b25ea209c06580a10d7e4312414c66f0a0220a486750ab8cde140401d90ab10534c7c41450ab8196033c05081bb21551c0e337850100761c0c49c893b118a209c6ab80cb014242aa867d217219e00ec28096478142032aa8dc061060608a2829d0532a360aec15e908caa37414c83e82c72a35414e16482cb057e41ca823d0532c8e411c166951aac8f0b0cb235053a38e414c16091d2acd744bc8768563224959a619a9406accf1e2c1e356658de60a72b31c3711d421d32b22c4352c8959869628f94acbf10dc795565d8c2a180c9d0565b8c221eec3ea5507aa0e2dd22bec787195d144e2be851312055966473879b05461bcc3f6531381de4c4c0f785e70bd6149c4b8c5a103c1175e33c86d883ab177c2eb8fe703a917760e981d10b0616142ee85df0a3e25c43f443138f8e1fb2143c6e106260a1ab2bc3cf068a096411b56558e2223ea37ac6f5053d594e68a96518282518ab19c1410c7553460d4843f03a14b3e0e981d10af658ca28ec85729a24eec2bb851ca54b4b3c952531383de4c4aa8ec5b72a3914862fd8520aabb153caae43978f2e0e5a968c5ab25a14d5e2e693569eb71bd47ad456d91d215b21d3c2b5074d34762988d1c92a7172c4a941398b5e04e2428c53110a1486601a9218ac9f11142248d76ac9b106420e833f08fd592e3e38bbc8a37036c28d53d588d64f52b24c7291779591e1629048ac8b0a3c1b782f08c87190c3b2563d81b658f2b21c9190a31590603f8afaac7f05840e954458a865112b1bc6cf2c6d58f622481d2ac7716441eb563988aa36dab1bc6c70cc150862ac9420a9770584a5d5635906a231a9fad3ef1fe2177c2ed93f48ba71874a9093a2863f074418f888510ad146e3f687ef0e2210e4a6881d10ba6177431289190a354e8e33087cb274558ce2e9862490d321a40e956318d6646a2a68c8571fe24eec48994d0a8371524a0d547786ee51dab17c4b712b958b625895faac57109c6fe5629886e0bc2b13c71106a1589622d81a51fe525ce4b981d4ac471eeca698a27196332c480b5621884e017274cc4631d3115a60a08568ac3f02f4b02561d9bf611446e4561b8f76534ca5f5619884e579a27bc4f71381585e9b185750b7e20dab0ac7112b19584e29b8d82ac2333ac3fb8ceeac1f0acc8a4560d892e2afa6b8c4451ae1582e2c68526ac1301fc1c24135829a04d20d8c36f0361581e10181ff07ad581608f812901ae14bc28c52cf889a4b3ab01c7811d2552061c69480aa8f0924aa356018406080420a55ff9f964cca9ebc78127ad57f621495e6abf703c4395895cabf30dec17a55f7895e14c426655f580de08f2af9c7ed1ec2405a657c16b08b632baaf8c16b08b64ff411188a0a5bf4b7c267555d8b3e163c36b955cabdf11546c755ed88c2360a96ec54f09cd4ad629980db290907360b092b5039901c603892dcabd7019401541b1851e0baa09ac1b1026957a6022815a8c87190c4a555e78c1603140e1549188d6524258fc0c5163d35c62248d70a903118c218948091f7125c47d937eabcb4abc39385450bce17a42928b4d8b3e1fb25a4cb4d0a622d229bfc53126fd250646189408feb1ca43fa53e7a7ce22d2af1c54f0ea934362998d0cabb71c9caea55ad88be56b247dc8fb2bb5577e24b95db8b5a181c2b252e5a5ca17fa117c463045e0dd41aa55d9a73639daaeac79b08ce4f52ae7c683094557263dd95c793aa11dc3f755c58df21422ae1c77f2b831dc433055bd8a8a4bbaaddc0db27fd56de3958528a5cb1f1c972841b2b6b1bd427a55aba5061404844559d8b2a1fb2749c5bd1d2510be248842eab371cac25c55998df2) (ReplayFast.packedGroup 6 0x12d40188633074e0c440fd90b122960c648aa41fb825e07ec41a885d267a0e0c1c382830c821ffa188d0ad22460c4488d43a789b20a248569123074e44b226cd0b122960e9c8aa44b59f423e947c8828888130c9c352867b0e7e0f3c3f98c450db232ac3a48325047601a42048fad1f6a3ebc3708f8e88131a9411d807500320f3c3f983d1077619ec36c8cab097a00c4319840909b212d438c8ec30dc23c3a25ac00f07a21a9433d86d9096a4cca319d127232e19c486083af22f110263f984092306463c37090ba881300c433784fb093623144778409215a44b424ec5110a7110262b0886511824cf409788bf07060a941f7829a801b05241938c450d4a04bc0fd800d1e2244bc8618f1310160a1401e86712322122c3a4919909f610247db805b098a126c4608561267a1ffc432809f014a22fc8ab82a5064a0a6c11c83ef077624ca204c6a504ce01a41e7823b05ee0c9437d400d82920c9c62286a5025e1d64336800d047208ec7a883bb07a2003c00c967d1132226c99e8561102a217424e8409007a22fc15282cb053e191c0b684bd06c61d9c2af933301aa40f2204ceeb1dce0a14b359125081240c416980d4893b1d64097837f0c6620d4856912306221272319cef11dde0a143af914c801b19b43ac8327188a1a9409782f7065a0c9424e82891de23bbc4058285229a158c00683bb0dfd00367778ef10d4a202c142914d007a04bcad98059001a40d4b3884fb0c65202e2c883d10c7d1d7e405850109f640d4319c115229d0a2641a86dd0566217498283810512029485c449da15a448c88d86dd09390c9e35287a10f5a1ec42f782f7065a0c9437d863307760894ad98073064d1bee897918922ae20d444883808c6704bc3ac86fb2cf90c9e09787190ebe1d6437d863307f60c9c88d46fb8cda1bea3afcf111e2616922f7c7b10f5a1a9411c823b07a201d437c875f0b4a178e2f185ef0fa91d7e37c85e50bea1f5238ccf031e021692370c319074f144438c414982920e9a319c38907061d641dd8f111e2618fa0a4cc450d4a04bc331867d0cf619e48c6919f225642fc3ac814905ee0cb41928331230e454c8ce86e1093b02941fd828d266e0e220a4c563007e04bc11c823b077601a4b3e8fb311324cf42b0881110ba12740a4807f2cf50e9e62286a50e8a42fc1d386d90e7e1d2497d8cab233a465428886331ea2461c3f983190e331f946d44633865a51248c387e509b739cc71d87fd1ce10e9e7868f0b0d4a1d7a193d1571de23bbcab5863f12960eec99e967c828f13540a3828b8e8a44fa0a3c4d5215e02fc0a3913705160ebc8a1428ba15e135405f802d22321cfc8a086db0ce20c9c433931d0dfa0a9416582b320660a2c8984327805a44643388835117e44c415282cb20660a2e3ac812f05160fbc1c4889b102a1d9c2af8563227619f4a78428b815a0ddc14d4147805a446401e873f22821d1489f80a38ce24302016c0a3028e43bc01684da828f051c26d83a121e9051e16f80a3028e43c41fa8c45215202943a290ff0e7e1d2436e82b7220243f414583150a22404443e863311661c5a0a3c0a3005b0e9c01640a3875644dc3a282df01460dec62040a385ee0dc497c820d07561c62016c02d188a1d241bd95cd041a0482016c12f0cfe0c9c0a383bb12662264406881110f200b415282e105a20b8c8199131227e028c31ac6dd051500b633f821f25f208341d9802d227640cc8a18563242d0fc63ac9320828f0c9c09783ed02fe0ecc8a187590712226440883f105c240cc01b81bb028d0fc610f92f9005a44ec2b18148874f04bc33f87a10f5a1ec41ee83ab052e24d449d91430eb20e9c3b2894b267a0e24193c3ef07e20fd489c9131064e0b4441243a78c6a19cc1d3913a92771a9431f85e50bea1f6249ad1371dfa1a9431f4719a2ee45f48a489652071136e26d87b10e320f7433f86a5047a003c10f957307423be431f44db8cfe136c1d091350d4a08f411c800f06e2087a26dc4db0e330e8489a44db8cfe1a94622874505be0f441e783cb0db2451c8b58efb1df242d48b884bd0e7e1d2418886dd050a45cc8b7916d0fca144427d803f0cde1c644a0849a89ab02fc85790f32266135426d83cb126a456226dc6a5047a003c26d49358cfe1a9449a86d9097a3bdc77a83bb07a20a148af803f025e0ecc8b4967d0ce6158caaf8898926b1a9477b8ef50ebf1ec41ee863e89ab44cc3528ef71dea43cc05f90af223a13543d087ad0f6245a433a863f07760f2c8ac812f0eb259f437dc89b102a1d9231fc225047a01cc2d244d5a1e6447401e91330d4a3bdc77a80bf215e135411e83ed00e605fc9ab82850db2457c331867b0cf245a48b285630c7e45641cf915b059222fc431886726564c7449a87668c7f0dfc3af44d58d4a07fc77b8ef507760f441e783cb050a45748ac915f269645a433d86d9097a13548b0863f22ca1cdc8b387f30fca0ebc8ad848307e22aac70084150dd6570231fc677025e00f427d849b1182158499e893b070e18fc37d534b8cee04bc2b187590dff4d2cb3e44db8cfe0ecc762821e817f136c05f90af07a61eac2c785a303420fb226dc7ab0b46163c85790ef22661d1489f84db03423e8c018873f22821b6c3a486ff227619f4a5383a7223219c41f683bb079a44d486086bf025e44dc42e83af267a))) (q (ReplayFast.packedGroup 6 0x451485a903d075e42a4b3d885d10c64cf4995839f228e04bcb3e83bb2ad61e841f682770f4a40ca797c12f1e5d42d637c83ad202142c61d690b081030acc1659035057e4514338803301020842858c253048a00348a8408190ca207c040805b01f642c27cdcf9b207240d415b9040a15f446c89582b7224142a68ab82b3233d40f6a6e90f0a0674544159919aa0234044164960ea023454c157917c9e47011c7914fdd80924f6235cc6670f4a1ae27dbc59f0f653ed63a3914e9f673ecc88d82c722913ece15a82b122413eb613492f89f53454415a917a9f373e6c8a982b522f93e6e16682b922913e467c89035054e40c27c8c2bd0556446a7bdc2ab2291368e81c82a920690fc62b1803f025e0fc26adc563007e59ba64bcc1d192e2dd43fe8b291cc9325e7cd8c97034a16ec7bd94bb28c620ec2228449087e21846ef8da31c1a52046ad8429038218247b18e609ef73dec7c84f9b92de3e427bdc1411ef53e463fe8e649cb7393429a8e5a9ef7398409b96029e27108ca204f11abae341a76dcedb25a13c3e7b585fd05b53c3607693149e1711149b34f038c12050421f84250c753c0621f8859265d3bf625784ed2c3e4b0a77dc5f517793be63de83909def10a41ad84889deb05041914ef1818a3b6276ec4570bdd3b6e47a93ef26fd3b0e3c792f09d27058409c44138822104a2b4c6090ad106fe3048141037d39c638987e89b53185c3048555034e13a43dc943c9ae318442ff4d1d83e2225a68bc16f03d63cda144c1f10511345623081d0835705bc0f588d303564f32687c60f0c51342e44a81c28ddf1224357936489eb1bbc27a4d0981da4d4a62fd2b11091313e2cf84e0988b115c38987b90fd130f62e584e6883706bc3e3846d083508a6114953f0d752c7692184c71fb9259638680d8928311b4981493d87061d2a49dc537283922760a0807f113924d69e189d492672c9c375935d054124061f380ae917f10cc9c048ab888a10fc6df489b8406080420f489182de0782427c84f1122317c21e8c4e912310ec2218c5082e7187c0b9487da9ea47da427c43f1ae1064611e8191066920d688e9145056240da416c1ff04020d42306cd7b18a611446b945bd9a2e16f45948b1c8b7b345c5db85bd1a3220b402e86b503de30f42de8d190b8e06942228f5f26ce215468a939125de18343bd854d26c6343c09b85b928ad20b61ee8d08904b1dec74945bd9446288402e87f91a3616f4685881588661bea2decbb700ba28ac68787f91a36183c9578d13095e18542dd81a70b7a34243c38165101e3454408c55125dd203e2aa84e9109e24022dec05d0ff2346c3dd860f0b761e6c16d92eb187a4e1421c85bd2ca5203630793ce8fff239cb3294df0fd91f7e6898d0f1a2e34443b6d37f0b62180c2f04769822203ec0f0475f8ebe51ac7bd921e8ebf46f48e982ad235d1c66384942e8e031c749db408b8116025c0c894068dff1db41ca939c831f06740c785a48df71eec30793510fb61f7c3b8942684c30984abf46e184464802320c7872be118ce22a9459123617be0d384272881178e9d7873b25b513560d784d48bc3246431241d58c3212bc06d81d51a39136621b956289ab11a496044b580ea08ea204c47326050e9e7b3860f0f761e3ca9592a10fa90e0e98c87c317790c7e9e192da825b036c18f40d98f8210d43ed40c1887e13b430581a50c3224142f08903108a216c45588e303864db4a68893d08064dfc01b80c1025a03646a8880f10f50e06386965e864f2184af3428b82f64ee2142c4252c410a0e3c787f283f7535c2ba93630b7e4c2a0a4c33b0d4a352a0a3c67303f502fe33e84a881471b74aa7402d89f6131424d400da15e02fc26a802d001a051c0a480a30d4a0a0c1bb823885070a2c1418c450d4a0f2c1e88efb223e42d43a48285007a19c48b7916d09f60c9c11d801900d23ea4262849b0ac2231443288ef117e20d424e82a5228e50e48b94327864a0cc4193428b8506311435287ad0f6217bc1928331051618fc1e5911f216a0c9e8a391730566569a145c6f90bc5028e0a48147226a00b488c873f2282028c1cf91368513172431840a3807a028a0a4c147005a052414541fb8ac60d8c99687688293052414181fb0e8a3c32141c6a50aba156c2fa85f71df20f2c99a8239073a0c941cf841a83f71ec4352863f07961d148b84149988a1a943a2912b22e23c2c78690bf007a0f2c4058267047256cc3a482851f660bdc192833100b246548c69153233a0e942628677014a14448cf80df105a0d8a0a3c02d21da43d487783cb028e07ea006d0af017e1354016800d21da43bc0a481fb8e8a43fa0a4cc4521523b6c76e86a5101619c40a4823b00d201d47cd85a500661ec43a4828521fa43ec26284fb09362314477849d0e7e44020a4c147079e43e43388edb1dba1a9440582f7064a0cc4878910105660e0443b887d129a4c740a487a10f5a55a488141499db63b743a4828521fa43ec27d8700828f311485486a5047256cc17b83250662016487891010e920acc87e85112cf1003685780bf09aa00b40a386a502920c9c006867b0db207ecad9935707d907ee19386a50cf61b6497d873f188a32ac3a483bb079e1fcc20481fb05ee0a0c8569123225a449c3f2851109b50a0e01e86710512455486083af229107ee11d805900d2) (q (ReplayFast.packedGroup 6 0x1ecc0578bbf17722f1c57485c100fe2f1430092e315f614d45e14909833a22cc3c785cb1975231e7b3935f0e7a171c3c78cba916706749c588b2918706942d796509167037c0578bc701be0174057956090f7548c3ba86111f9634fa0fac8a300124e920bac17529b106760ce81f490ef1c9caac895d0bf22d32418c2392b2e1e6496d41758472564c11b8653001e05d20dac025005206d4a10482f8a824eda402c76326a1134603f814109a106760ce857901be20341f6419d83ea2014417857901be1eec30783ed0b7a06744db89b90c524ebca9541f5900a07d402e482f900a561402e480581be02ba2bcc57901be196402e80af0ffa1fe45e38bcb0c1e28ac4738a25177e2eec5c6960927e62ba2350d3e7091115e606f80af1791037e1ec80de83971824b1940df87ca0f9c2bc805d01be204435087f91a4e35a45e58b2f1e16072a350cd25165a059435047dfa6d2515a350c5791456353c4088d671ab204e45e440df8af2183c06f92eb0f76163c3f886290e7216f231ed2b926d213a22ded3f90fb515e606f805d0c7a4c0c3dd87ef0f3615e46b58a3b1472348c6ae94bf2c3616f43688d6508860f9438c8b2b178e0eb40b28141270e1e9488a45798c7a037c3dd87ef0f364c0c1f2857900b918f602e83e713c9143e0d2946281bf037c28783e507b21a8431e4717917e1d8c9a146a185ee25bc23b847f102210cc45f87630e2e1a8451a8a370df51c5e4bf89810df51a869a193d3187d18f617b896f08ee11fc4dc89b71029143e1ec83e700ba27941f28579165628ec51c8d230a1e2f1c6b292b91e1620ec624886108da13a4699457993ca1eec3fe8a3d147e349459681651ab22f242878d671e164adc62585331a3e3582287c7bb0f02253cb2d839f275e588c96d43fb8912402ca0e43f98c2252ba1e9c533258d0e2e1c5853528050e2e6a685331a8d0cc69c99456865b180c31240df87ce037a188c72926bd09de5118a210b7a1fec68d935f0f1e4a8438887271a22290468985330fbd037e06f85bd1a321ff402e40df81be10e41f283d900ba279423a846b04ee28f46b58a3f165a312c69a93651fe20dd439489d512264ebc5e492c7051b14bc3a842778ffa2cac6918c491a6627542dd81a90b1e2f1ca318f0b026e4ec46b240df81be09dc4b78c4a84ef01743fc8275039725bc62640df87b20f9402e81c901be1fe413a847b165e349c7b18d691e162f2a06fc3e500ba2cb40e58d6f0f7611ac69a80df129e0eb4b0142758c1e2754135c58f2709072e1ec8d2507ca2cb40e4805d0fc211ec7b18d671e162f22097c4bd2b9e3b2a06fcd671e062f22041c05b098e0214a4386c08103149c39a40758cfa4c2a006c3312aa1000e135827705720ab415b80810df20a9400190af22ee3eb48ad40038756003488e90310cca1b7408680fb022a3e848569127014a016c001912d062a1444956832d01bd000e7d090ad099209d488c825d00b602947728ee91dd63b9c19886ab2b2e08ec1dd83d307960f441e78075223e448c18885a507f6169c146887710f615e4402881d105e037c06e850f03960fe431e8693071623fc001812f1072061c04143f98d720ebc89742758d2e093435e953f2011003636e82750756447481891290e92449c1d6800d00be03ec85680a5061a1cfc896869b0a22037c38b832d916620c2135c277055a0204463826b065a0eac01a866f0dba447489487490d42449a196c8c704ee0ae4156808104eb0eac88e8275206109ae463827705720ab4040826b098e130c1d5911d2062043408a8fae84d7231c13b82ad010209ac1d5911c84d7231c1d5826b04ee0ae404090311262446407d90ad065a0fe418a8311225a23061e7959687f30cb43598495021a045489384e309f63642196c92b05ee0cb41989123225a0fe427d88c287f319bc24d86dd118224241fc493181021a5c4988f7d1f42093481a4f7d810209dc15c8f8e9263020413b82b9206224ae01a8275821a3e82135c277010209ac01a892b126209d47d0493184d224ae156911d04de3e9a135c277055a020413586971efa09a4040826b0d2e24aa461c115224d09ae13b82ad010209ac46189311efb447412c9132926309a4040826b118624ae12e911884d709044958277010240247be8931103e3e6cabc826a9f37090413b82ad01024474899825b2af23e9a7bec241206509ae1358fa304ae3e82135c25f04d64462495c66f2a81230e12088c31f3609dc15c82ad01023df481e903701ee42ca461c2410cde09dc15c82ad01020c3481a8f7d0d7a24ac461849b09f640f481b810f22c140f61358f8f821a40c27becfa71efa03ec7c7503580be5224819c66f0d79231e13b82ad056e020437c90af22b609a44634f9b8d2e131c337954103ed231e37c8081215e3e6c13b82b7055a456c152820d29ee45ec8c083b121ee1e940a384c7021a3eaa0a3c03f028d0d8e01f836284ef020488d903504d2020488d86f9054a231c8a8820d04ed231e040911b076240cc7d2808122360a9497c914d098e00d481a86f921e209dc97c914d0cde53dc8ab856306c6231c99587670eb20e848a35035810240d488d50338102446c8199035a28a0b0c1d59148a067020488d86f9021a09de1d58f9a81030afc15982cb228a40d4040810d1f49020637c9011057e0acc858808102fe) (ReplayFast.packedGroup 6 0x261618b830b062a47a22eac0db282501f604481d900fa175454f8aa7130a25bc4f649858aa21e9428b92ef14c227249a18a9a8bab2a4c247946f151e14d44c28603091e51bc547853506fa2a9c2dd86111392069c963891510c21e042ba81371fc6070405e84212afa0a1203ec48f28de2a3c04481d900fa17544d08a4b220e25bc74f49a194c2113c55381650f0e12bc4e48a9309da14c44b78a9f258e244c9e493ef078e4cec18b85188bab25bc54f851b944a3b3a03ec08903b227b4247946f151e2a9c2dd807d14c2145c54f8ecf0a6a1e6ca0887bb0a36292a28bc5bb0aa24bbc4e48a9b0282510c555941114961154287407d93da05840d484af0b7605fc30a848f0f0e1144997946300fa215409b89a111ae2a7c2aa8d37153501f6228878702c212bc2dd82410c2a4cbc42a8857121a4e449ca88d7277646a469c83c70baa3c14783867300fa131413885170a3241147724a4f8c1e34d21dbcd37076e3c9a4d0c62303e5266e24792ef1d1e425a4c4c51b149d15ce2478137028215cc56d497b94c62ac2044c3e9271602242478a9f132627247718a632a4625ec547498592f627224bec913065925ee54d81411d1e3da20a5c0df1e12052a49bcd11237e46c4155904a92574dbca0443d3953e14d4aa48a9a8113022449583d307ba26221e9cd1d07a524ae0ec808912f624dc1e98d1d0776171c30d81a90c2a123c49595230f1e26844d8932f0f72214cac5899a87a725ec49b83d3011207644d28985152e25f45714a97933e1ee427681a90c2a27044298f5f07c629aa4c2c3d3157d25ee1e9808907d22e844d2493787a602244ff8d1d12f50f4e1e9893707de26142e7855909221fec505878f02e657224c2c3d3126e10fc0d487fb1dc626144be89d2930b3acc0ae816b1e620f8c539497d892215642e781730f1e0fbcae4493781120f4c4bd81a9087e07642478ee32a461fec4d089b10b523acc3c787bb260605ac28d898908e226121e9c7fb07a6274c4f18ee3034e507448a8861158a57f43bdc38101bd0f4e04481d9091e0f4c4bb95231dc628949af88f7084a26844c48711130a5074489891f27de4ef44cd8cbf26fe25f4a37899687a705bc798408987a62e84310893702ba15ec0b28089152e29ac692877b0b962b4c55986092c1a159a54bc3d3174224dc0b2808902ba1fec54b84e910c22454771941c952f18844e9878f281617045128a66926f2a5c49b8a9707a62e844cf81a7002e00a4012801f1d4a3b8c1c092c701be2454a928aaf90c257f2044c9db0ff602244f14a9783b20f4c5d08a2113b61fec4f1878f26be3b8c388941d12264fbc3bb8a4113a24dfc4e643d3952e0fbc1e98aaf0c36183c0da87bb13a63c0c4f14aaf955e267c78189da955f4d947f88913155e24dc77192c6955f06a421f81611dc63aca196c53306590f4e0ec8a97091e282c3dd95230c3e27ec1f789b3036a13a4307886113fe27d448a83d2952f1fec53e938b13fd29f69c587fb13b62e344cf4a638a9e3afa4fcc3b91476085450c49d3891e548c56d499f891e548c5694937891e005c0148025003e548c49b4089802e00a4012801f08120222406c7c11a7d1dee2e08793281515ce2e0877b0ae507664e98a97101a267c24781d9159216d43fd87fd0c0a2b3c56695231dc62b1c7ca8141122a245c430939126da515c53e88e714c5076654b8a2b155e4e2c56687f9159e2ae42a8861b0926183c2ac87bb0bfe20344cf8d0f0c5e4bbc2c78ac725d63a4c0ec89f8901b351c56481f11a8e20345644d479a8e0fa45664d478ffa2a5a69fc621035e508269ac7bb036934ce80890ae9a4f0694a468fce9a4b1e4c68dc62102f6502a68cc52f1dae3b82689c6db0ce21bf497b95309a23344415e82b12441344683a82a720c932ee3759534997317ac78e4bb78f822eda626cdb3087a386a625d45b0fb52ede7cb87da941b18449cf8a0d091e1982466c6050b6614cc3128327122921ee1d987b290273a9443d45878c2a14c425785550c0e125c40988ff0b0e236c46693bb176d30fe38680de90f7170443d4bcb9f7e09248d24bc58ec622fa5e1c4210df52f063b88ef88c8715a477a86730c852efe0b781eb1971078e0b781e303c203b423c4bbb925254c2025c04b26f6056a5dcc14125a12edeafb80791df92e860f78896971b11344614b2d8892230a183c8ff11ea577a17dc2fb05fa0c1c91e42fba1d20bec86a4afba66259a2043c5ab092e14c4257808689df06942778637039d1bde2f486f695d305944b54a3d9f3e0d4a51cc16b0a663aca51bc3750ea128d630281a526de4ff2511d47511c9288662f84e893cb23ac42d94d093731c6c37b49b78f02596a4c0d4c512ff10cc20d49318d661d8c8d4492b803e00a40be940a9167116cb3b485180fe2e82300d1f521ae0c3490f43a7892e21421c5c61f2b2e3beca8a427784a2469a0ced1e923ea0fd48f940df833a22cc06f8277015e01742e783e326be4c0c3c7865913aa23044db89b9074e1e3c4ea92e326be26dc4dc8bc717722edc950822306ba2f043d98a4107261cf439f91f884ef22cc0ce930308724d7c3c780df0cb2231c30087ad00ba02bc97186d313aa1cdc13b87d72cb60d742108bc7178a0e2c1fd49098352518a1c5c38b1a9214dc6a946019212037c0ce88b3118e1e3c32c877707ba)))) (q (q (ReplayFast.packedGroup 6 0x287c5478a931556298425785b102d6117c3c5832d12263fc447f85d91fe5287e50e8a631dc21fec5628ab714e6180c2d8862512263fc495389e2845f592c5318a450b6a05845268a1f0ff62b1455b832d095e244c7f893ef2c7a2c9452d80d7045d287e0b087fb158a2adc50f8603148d29360b085b5151e2a4c55584af0c060cb42ee891314963fc49f78b2501ae08bc50a8a4780fe0ef2522ca4507c6264a522d64b0ff60f8c4d8498994c629ec53c8a770b620cb448993ef1e6a036c5238311148925ee5318ee100fa07643888ab512f627d43b689f092f7298c4bd8aad0b623b8403e81d9131228b63fd8a9293132b14516878f0f8e26224bdca631dc2076424795230e22298c48c8a4d27de244c196941d0b6225ea526c71114c64dfc95a8a4d0e521fec55b4919951e2a6c9bf891928392ad653d8a7912fb16c49bf93ef12f928b653d8a2d1589177606d871308c214742ee4aa78ff627b2522c7fb151528fe06d8d14945b1e3c1ff418f831e07ca50eca1d145a01f454388831d9e2b7a50ecb29143928b650e8ac300fa2a1c0ec8a3f15be186c2e48ec1156a14c45168a0702de20f418d879e945b07c40ec807d150e295c5168025003e072407a8551217928fe4ef807d150e287451f8a07034a076403e8a871586287452b8a3f140e180c68c84ed25662a9a51fc31b159128b606b80db1a2e281a50ec1d9158613b403e8a870ca6007c4d68a2d15be14cc4ef92c712263fc49f78a45147e295c5638a07197a29bc11f8a1d01ae524c2368ac99da22a9a50ec48f2a4e2ad42a7946f227a088c50e4ac782c20694a0f4a3f958614cc4ef92c7122a236c43089131fe2180c2768d09140e069451f8a6f254e2a9a51fc9df1586005c32583d92902087c51f94fd018a579c28482c9206129164d68ac303b201f45438a2d15be14cc4ef92c7123e4ef448993ef0ab22a9c0f98a4514ae2b1c537816508864adc77b8ad7147e10c43fd8ae70c224b92563ccb701ae521438887132baa2b9a522c1af135a2b7c4ef90c501da11a453781e902ca164495b8a4515ad2ae62b19112945b277c5618a2d0a622ae2516c8110aa228b455cca2b156928b64d6848f002e00a456b815b028228b2558c60527b927962998a34838f1e04762417384460d648f4415da466489415d91b4811334cc06f407d8112071c03e87fd13ca05740b98a2b1d8226920b9c173156229145158ad2956328840b28a2b14d505ce2e685c50b7e1ff44f28a6b134a18f4569415d82e61ff44f28a2b15621e6c30f89a502ba16fc5698f03144a27fa0aec5bb034e123ca058d1b02ba27fc510843f28c62b4c09b92d4956328ac54bc7f915c5279651589da82e7156424885cd02e61fe43fe8a2b15c5146e0f5816f13c902260e3807d01122ac456f89df152e2b5c76089ad1e06281c51081650a3629ba558ca2b038d2a5e2df8a458cb6197c329864b1341279623a9478932f07ac786451991b64b0a0e3c07d0112071c28c899707de275c30d89e493af277c3fc89e2912303b44484997948a154414492ef1e4a2a5c4cb89d70ff226c24ebc7f913ae2b6a54bcac50ff22b0a522c61b07de27964b78a4e93af182c4c249978c163c944d68ad7130b125c2b34579891e1e047934519838e01f44e6855105124bbc4cb8ab11e0625bc4f84517887a3c4a0e3c07d01120fbc0ec8657004a194c00f81c70a2e15e43fe87f915662b8c8838a2513b60a8c529823f034e10943fe837d157e182c28c88e310c2070cafe80bd01be1c34b1445198a6213b4257937f130a14622bcc3ef0cae0094329801f15be2ad4767851b0b6214d488389df14ae0a8c11f86050c4a244c9f78ac31e6a4dfc18a831706160df48f4451780fa02240ec857903b201f430a865b0cbe194c32587fd0ff22acc4ff8ae30b6e12bc0d48abf09da14c428b80db14a650444ea8a6b0b1e1e0c0b58f5f10aa235c2aa8ad313431e04506451793fe07644f28518838f145c03e808903b2071c2bccadf140e2ad476785b1035214d456184ed0c060cb4959891314ae3fc4a088f5f14dd071e28b80890c96194c36c807d07de195c012801f0ffa1fe45598a1915c61adc2bc872928ee0ddca0889d50e1a071c4eb823d054224fc08183508af301f44ff843f143202241f781d90cae009400f82a314a603d41ae80db21b24354874837b050215e423b45178112192c32986d900fa0fbc0ec8657004a007c28b87fd0ff22acc50c8ae3220e289435b82a314a608ec535835d044647c48fd82810ae30dec06f451795be287455a8ecf0a3616c429a91071586277c52b8a450c0610941ae85710c4901f603e8089154e268454f8a9713da2ca44c9851707d92a5e0f78a15154e123c00b86530c96007c59493a900f6264c54786d9013a3a3c35b807f201926860448ecf011201f40ec8aa7134227b454b8a8f095e16cc3dd8a93065a244c7f893ef265e4cecb0a8a60952f26844f68f1913262a4c301853312ce0fb4a088a4a934326845478f19275926863258653097a1b6450a8aa70d6e123c00f8a25220e298411e8a4b04464854747939b07d901f60448aa703b2123c03e899316522a7c2d9946f151e14d47678a930c064f9454987bb091e51bc54784af06fa0fbc7f893ef26763cd4388958d14c22684883932f13d9268632b80250ca6007c52582a3047e) (q (ReplayFast.packedGroup 6 0x19d4533821110c64cac2ab8eb91e8e0e7c1d68f3d1dbe1d642b1876694cf3cfc15d80de94cb156c2ac8679281d00e62ab804100723d1c75c8ea694bb12f426393891e8d296e0858eee8327064c777458b808615642ae80a92bd5064e2ab855d0326056a29cc2c9055e3d3224dc5890b15105e24d84170a71127627d849c94af0aa48464a5394a6295c83082b720e5295e16682b9243d294e83e9229056a496a523ca471c65293e38380d8949b16ac9e547eb8b3e1fac2924a4b8bce1492523cc971ccd29163fc8e52919711dcac6847c881f083c465928684bf103c77f400d84be003224ec02d098a2314477849c9477423c8ea82cb252928b68149076906b3e4441a480b945a295c4058a530ffa292a516ca4b005220a452d880b0ff6294a405c80b005215147b3480b8052579452d8a570ff2292a306c5a310151606427860c8a27160428949e783fa279a398c0410e61287e2dd945687e319cc1f840878c0e021a4dcc7c5137123062d78ef48fff1e6c3ff402d8cde00b241ec2ad10791c061a388c08ad316bc2b444f189e21c021b1c67306c528761328f508a4317cc2904a1985c23aea505c2e7186927ee05c95b48deb02e437a49f99d8e00a24faced3005127c619d8d4b0c9e54d22b6c0290ad927a63e395f2846720b411949e7a98e55321c9c6230725210e3038842939b0264a5449c58f3a3a624dec60f290526ce22695ac9257181449543978f920e5a4cdd04713170bd406f4989890a4bfa398c6770e62083a006c069001925ee0278eb929564f621a4c3492a79232e338929e907b0bf405295a08f3f0afc06f41e581da414a0d6d053053606b40f2476d8ce254c232bc657243a0c2c8664657860a0c0c87545d9858a176418283032049176682f830b2035103682c907f062e407a203d1fd24e60c5c86d43d38686552a183c4bd097508be5328a670ff61ff46f68deb25424d7c3c78dd90e221c9c5208de10a661db46e841d98b3e30f204dc0db0892074203ec5ad0aaa185425783068053026c4e483d3013601f4014822f03b22a7c54985b309da14cc196891327de101c06d8a4b11063b32203d34129d10f4e04d807d03b228ac19880df29fa15444e48a93151e0314298899a81370764117802900fa026c1e9860f145615449f992ef080e1fe464b8ab713623a4c56d440781361544687858f0c1e4fcc014807d14561f042ec81c9002e009400f888325b64bac07a8407081a520c3ed80df29fa1cec091946704de02721e9c7c10bb2068c51589d1139a12bc29885511a1e163c3fc89e311064ffc06d89bc813708bc04d87fd152d026e03e8029045e239c44187fd13b629ac5299565034a1e1c7af95f110a63fc450c86c3116a3bdc51d84350e1a558c3eb8611157e1d8c56995112bbe026c55941ed8b1e4b6a03ec029039208bc03e8a7703da2a0c30d87f9149e2a2a0f6c07d14ee1ff4117402980fa00a453b81ed00fa00a44658a83045e195c1e989c51316188424985590c1e15e43dd82db14fe17fc52e86090282068c95c934310761d8c43093f126a10f4e3fc8a8a8053232c0f683d30cae08bc54f896313b626944068ad30282005c014815b157e16ec53595110f0e0594a2b8763107220ec9c893c910c222e4219879f14a6135451d84291d211e7e22183c707863bdc111837f13f10f4e1e986568e2b168c97941ed8cae188411787a102de07b438a897b0b9220f43cf497b8e2a232c1178a97153d1c5632b831b03db195c465807d150617240f6871500fa2a2c11787f914ed232e465865692331e1c0b288fe901b184440643ff88da06bc1ff85a32771232e11787a100fa076424784910ffa29dc76781af0f82203423692f30fe22a4c308858f0b461c4429993a703d203fc48c810709c1195e117865713fe1ff44f6465780fa27a411781d9178a28ac4f885b70af227d451589f10a6226cc3e0860f13f6125c2198505290603144f345d98c36124c2ac860f296108be117938b1439119e06f83318c1e2592117c331045e287403e8a8313fe195c5718a9f1196119c535899f13b63c2c2ec48cb845e01f45418a1d0cae3b0c571489788be1e2caba8fce8caf08bc54f822f066227fc50e89db112e195c5354897845e0cc44ff8a1d07c629f44d24657957e06947e7885310c257f41c08a3a8ae7000c8b243d38c1e2032198ca1d07a6225c1e9807d143a08bc1988a83197a29ac4ed85730bb30fa44d243d3943a08bc19881ef03d626944ed83d314d615ce0b2899f0272298c55943d387ba2872198c33103de2afa198c897157d08be50e81d90cae194c11785d90c0614cc1e9897b14c6250455b85b10ae61cd41ee86030a6625045318ab70b6215cc329801f14e608fc46581eb0c4a26c419889e291972504301853314c62adc2d8857314b6195c012876d0c4a244c9f78f3501ae0c5418b88cb22620dec14f4573977e43144d88a7313c63e54198c573066125ee03e81d9151625ec5318a7892f714cc3b6871126bd0f4e03e83d30ff629da1e9ca1d045e17640ec87fb07a61fec0d7848f002e00a43898a4b177e11a44c989c92a464b0454d815b00ba53f40a080c50fca40b21e9c623091e548c5318a8f26fe4fbc1e945d980fa29ec5168941158908be50e807d12f608bc4f4964b154e282a117c1d900fa28745318ee112f618544c4964b045e) (ReplayFast.packedGroup 6 0x2b46238b118de61f6a587cb0f162625f45884b3f8e4a1b1c3a94b1f963e2cfa559c0ad156535c605682a09ad335642924d618b1a3eda6acc8330e561bd42934d57973a2f6ca618c209aa7351c3304d4f8d9219826a6c7c1072a1dc406187609a973524ae14cdd99fa30e45d888c3162d336e3038a4c99b3337466f8cdb12fa33626a4c7510d3e1d526a3c6110f7a1dbc3ec4d3fa342468c15491a49a6f34dc8f582a723e934de15d82af23d12b0e2488ac3005134d639580291d41349638694b89a3b06940b08c5f037d1f7601187dc9a371ee44824d199c2a2fec2b48b509a232dcc4498e5e98ab1854ac54c358a6e24aa592d22b164a4244155923a964b0b041549070959f39ac7288e7512fa397a566c5f92a42076a52bca571eae3ab415a8f3a94af295c7a082c11d51295e15582a91d61294e5298acd159e0aac52b4acf959a48dc160906c959b0b0c16282ad20c52b26010801301a91a8e2a786a2956f0c0c8f547978aae35c21ccc65d0f2e00ac1cc87608f9b1f443e68ab6958715242934abf8a9e4fda55bc761108d2ad641881729567010c06a4aad8006454a553c0ef29312a5e14d9053016e07822bac6110ae92a2e22c81ca8d471a8c36c4a7fabce29f6962832c94f71b144364a79892e14dc7b44a6789da210a532d19b231a130c8ca4a5d851e037a399c7330f324f520f6c1ed2765296e0b085b5125528ce1ca876093131f1ca5f49738a4a149c38880d712e61fa2497d2a1113122ae4558c6b087631da0d9c29f0dea0a740d985fe8b03213c2c0892f089e116c637492fac723182478c8f1125e46c415c904a925f0b2c159906491e342548ed82b1247d1df6308877c9133172c3c78a3290cb4b2496844e78e7e1d04273486390c6112c2268c5490c736642248c8e907b19ac129929e904f0ac415a8f1e8f8b387c72587fb1c991dae3b587608f3f00bcac046bf9b1635f46ba8dab166e18f45ec46b9855a0bf441e930d06c913767bc84dd0b5216bc5c246958f861f14987949e8d271f0c3e29017293d19d63b1889287e30fc47e6464d84a64482114cc5f156101860308697060608a21f8c3f1240d17d69e681a0861b0c3418a920a8b1747d418b925c8ac30bac2acd46701bd154e34294a08a730bb43af80de89cb0d5c24444a99fca093492c43f184a646921b1c33f20a50c26185836485df0b6406f42278db6089a173c2010ab6156437593fa8417092c0654205904e22620cbc5570b26162475b95cf0092139a05fc1df03e500f62fa959c8073087406f400180023c5c1d580011e2e0ec401e800100723c5a01ecedf017e3cfc0008f170bee17d42ab82e714163ae47a383a1076609bc1388f3d083a3d4c7448f4b007a0fc42b184c7050a380a05fcf3f00023c5c2ab8ea707620e841d98edf1e7a3d4c0dd80be8267085406f40bf87e24d6c7a3403d8aae164c2c4935b09c900e62fa85e52a75000600081331dbd00067778001022e000401e8f530072081408580be81971a5ca8d40bf85d61f44177403d800200f407f8eee807b00e4152803d01963d2c33586bf10ca158400080bf032e3d1c1b184c31e9204647774197800200e42fb85f30ab2157402481971e5a07fc0349081222d02fe05f8000832f032c7a58697048e000402488671216217498d8039040a155c79c951b1d92065c25484bd0325065e32686830b160bba0c9c66b048e1ae2099c001008a064a065c0010416155c0998f471dde081401c8001032e3b7c7538041054a046408b80ff1e920bbc1758ec909fa1f440508f5301964bf46ab41978aae15740cb95e88417296c00040bf822e3bba000c03900020dec79c40019d1200cc01c82a5049e082c42e886710be4c6c485888b0a723d240008f4f02c60d9479682f706123d0c50e8f4b0cd613242b540019d1214e47a48033049e082c42f888b10ce242c43288f1103e00e41528e7d0aa602fc7a584c900021b043fe836a817f3a2429c8f490066093c1058865103e155c34f867514ca07fc00a8f2d00be021425e84c5017e3d1a33ace890a723d24019824f041621942b08357007208142ab85930b123d34177802d1e8e19f402793b5095114e674483570cea14e47a5873d1d120d5c33a85391e961a4c7a746759d1200cc127820b10ca207c1ab8039040a55e4764879f05de19d439c86948f3f1e7c74446959e963a2434a8f4e8f3f093c019820b10ca207cabc80fd1d911ae634b86bc8ceb00e415282051d4e0bbc39c94971e9d14e601c82050a7219d417746958066093c105885f1116217498d8039054a058c4c48f2d1e860d1450e46938066093c105885f1116217498d8039054a058c79682650d4a0d9417b830b1a963b220b1c3052a8d000612780330cd61324abc86bd0d8214ec04280010a7a1a4434a86930b7613b40b188d711ca147a33ac557097a131c3cf420b80720a9410545398aae297201cc6751e7e14e43b180390bea155c2f287d50e761d1c3a28f4f1e923d2c34887a5073e3cf4ab5932b125e1ae425e84c30f3f573c7a344db89b6399c2998e7a8a733d4c29c87d11e7e19d601c80df058e19d475345399ea6037c29c83af1e7d19d60888eee80733ce453380391ea61f443cf8f4c80733ce406f82bd057e3a9c7a6803904820944121824f1e963cb474481ff0d4a099cac3858b14ca0f3c1a940398072))) (q (ReplayFast.packedGroup 6 0x25d471e83c9065a4b2c71a49758f763204af28a2b04d638d4711879b01b6257e25793ff0a620f221decb5b1902516442d897510a6229c22a87850fee1ee43f48c451c7a17bc3888e3500ba1514386837b0ea10e1654d8a9904ea0e144b78e3d07920ef43e3846d09cb10cca1843bd96b6362471f8a251b9237ec227878702ca18142dd92cb1c6a14cc19683bd1226245448b80792792218448683c71cbe0884111805d19d23b141bd82150ec658c413e438592de3a1a13ac38504ea2f141c28f1715b62e046508e79034a0584226940910a621843078a2b270a39442d384e5112f0cc46b395fd079113966508e79089a0584a048ff1116a385444b842509c9225e73c8ca1089a225c6508161281221549c8818900fe0f6467f48979c2a109473c87b9194211340b0940910a6229c0d2840304fe21549ca8deb08f6599c4af889695b72f1478383850aa23c5c5e2860f1a1e164474c8ca31e5a385c19880df0852069456c8adb138a0f246f68637abce18dc9534f2d994628ac729837726ca58244298d0110c23c9e1e48f258c16397c78880df017a10dcabe4e998ff22f12585c165088e2c2a5e2c38504ea2f12135c60f04d657225e2ce3f15362a645ad83851c821e143078f17270a16445e28f251bf627163e08bc1071a10cc4e28e989e4b32043dc931108b2214c42d886112ea1fa438883c91cbe037c1b8870d0aa21d4278ec3770ea12f165ad8c8102c206945158e230c1e39043c28dc908be3fcc42a9391272a34e41e3807900fe08842a8837719d23c743e08bc50d663c2278ec3771b9232047208dfb08f61ee444b87110ea20d541a7870d0e0a52f278bc96f070b0e1478b8e87070b441c1c28f199d0e3c5e2358efb8ff2176c73b446b9cea1fec73c438583e60ddc235888328220e145c08ad51cea328445583c91cba296a1c2c883282208bc1bb89f50e521ff45688b7f193e384c95383852b924b2c429885700f24ebc1e48e6910c24eec3a8860b1df63c442a780bd1c9e12bcb02446b96b638f464083c911065044965961d1c6a14cc52d40e788d634acab388be80ef039c03b4f11834e10940e14f0d8852037a784c27d075655ea783c7f917053c169bf83c89dff1fe473b4bc5921a2f148d4422f845e37a2684c1ef1a113bf699c88d49c1f0a4cae14e039c0625f47074efb89d613b47348ef98a9251a277ac4b30e693bbe38586cf0ea93bae0788b2706a53ba672f80de9cc3179c2fc87d89cbf069cb0c4e5d95ae14dc2998e51257a39aa4b9c1a90f7211644b94e59843651b2724c293278538b667f835d1b59381e1f780df152e37661408aac8d2711cc34982da9b3b1fe46d7422f845e37226aac7fb185132460f58cbc982f1fec651452d8a5a00a22edcc170ff6176a60bce3f0fee39025b7c1610892502255ec27d0756565255dd38f0bce17a4a90886d1466198220dd4c50835176e72087fd1cf10f261e48e610bb639743fd8e2c87932aec64883c91c592aee2ed8e5d15762af472f4abb9c5a176c72e84091bb22aec60b4abd8ffa38b238ac715274d176e4b78c910bb638b255dc6231dde397c55e8e0708762aec7744abd9cba3ba4775894119212aee72e8eeb19221ff472f8abb11ee367255dce5d0ffa397c3028abd15760fa45b785b5125e20a41c08e491cb2355429a8ef720161892775c5db1cba0f24774c7fb1cc10f262ed8e5d07921ff472f43c99dd22dbc55e8abb0f1e3bac9818829280a275472c83c91b3a22cc6ec4eeb8bb639743c78abd15764d7c414892f13aa1c4472c8e491b3a036c29a851c9dd3176c72e8abd15761ff472f892f1c92176c72e87fd1cbe1e3c0b0935f105227543888e591b3a036c29a851d2c79176e2ed938b1cbd176e2ed8b2916dd176e2ed8ee91b3a220c7754ee99dd23bbe3fe8e5c9dd3176c7748dd911ce3bae3fc8e609dd3112419880df182e4a9c773c6af1ded176e0e487f91cc21eec3fe8e5d0c1e176c13595c68bb74f44a0887bb11ce10e46ce958d1c0e1c440d4936510a6215c45393bb2bca28ac72c8e4901b612bc28f85db1e263b9606f843713793b8e7718ee523a20b348284ee585920b2c8454ee3a146479c16392909dc327ec12f46598e1a0352175d46705d6196276fc7232c5d3b5e0a08a789da7049c02181249da3565c112895c9d873b0c7884ecd9d9a1ff43fd8db49d9b36cc3fc8db09d931ff4542497181de1524294895d0bf625c2763d61119d93b0e3fe87f91a093b0669b8243048a3ab2747c5eb08393a267448e8f05760af48484e8faa1e497a744d1d723920b0482b431f99620c7a0aec15d1d1e0abc7444e8f9d1e473a3afc75f033f519406f408b833e022a75fc7092a464e3c0298a4127b1032e18180ca9d77044c89040cba68a032a758c05f0d2e522a756cfe5055e3f52030c6670f4a0182754d23906164342041c03501052b0e2498ac29d4f489c83d82b524b13a9692a9077056a488a663c92d06d1330e6638ed919853a7e15582c124693a6642387da9d2334d41a74e8f82ba0aa48e14e89a4660a9c92b4e7d9c9a39f415782bb228939f688e82a9223539368909149054e456a725c49109261494014475f8ebe392c72682a9058646e2726d1c7056e46b2725c75f28d60b2493b4de184e20832529ca5301bd37465ec8b9b01b6307a6c8c491092600a42a48d689627) (q (ReplayFast.packedGroup 6 0x29f43cd941116724b8c5b98b7b12d213b49594a7d84ea061c44b8b07170a157c26e8b4328c211144958b7312d326a44d685330a6e2dec95e8b6a830f225c13a855f09ba061c25fc79b11ce12fc9758439118631dc97184e9193a29f464a44bf9c323c0c6524187912e09d45a481871156230c5438c6a830f225c13a87c713ea061c21c88c3140631ac9a184330ec61c643eb896913d1061e13a8b490c26513c0a0855f09ba15543f7858f0b3e1e0c0c38923256e20e41f684950a5e23fca6a84bf191a3c2c6ea4b49969237ba58cc4490395225e13a855f09ba182444b8b85135a26a4512910716862ce45a5846d16a210945b98bc525b64ebc3a8852f0c4a245448f8861277a3c9465f8b18978b09d45a88425034e26a44d68b850abe1374393871b0e422decae18a7f16cf3b1406f4b4b8f7609d44d489ad170a157c26e94310afe13945a584370e4e2d4406f8b7b034e29fc5b9489796ce10e4236847508e609d45bb8a871b7e35dc0d3842509d2224c4308763116e3b1444b4a8784ea05945e28a21256e4b8c3938a85150e14bca194b67944a2d9c62bc27516ee157c26e87bb0afe1c9c0148bc514da36fc6f29431034e1094619cddd086e29fc06f4bc584ea059451092b7170338442998e0a96ef386431e8dee96cf1f1c0d78b0f11361c9c01484e58f8e13925a5c9a9135a1084a184b499e163292491c609274a248c4604b3b853e004410f4b338e2a04145814b1fa1ae4dd490f4b0f88da34aa2c5c58b21ad2c0e979846d0b463a5220fc46d035e107a568d44d109109d61f48274959f32e40634275918e09d244ecc3318c62274632427584ea0f74204cacf0f1e572213ac40904ea2406214838112011afe393802884eb2b3c188930310524d7c3bb838108721c4444c83e7015e09d430486bf161e0d7c1fd8489116a22dc440886115a23c4472f8b3305020c741118b1e95a32d245a546bf969e2dc4a8f81a7018a342a13ad45f0d7e2b44581835f091222dc43086c309d209d46dd4b0399a6333c4be8cd095a30504a2b81652722288445c8cd915330d7c24446bfa8be157c35f8a9919aa36f44438dd2953305040b28a991442337a567d64b0e4e00a43e3878f08661ddc9f687190bd6031c4f44a99a8ae4cfc65f4a45aa3214e24c4d37d177925d62fb81e092bf22e444bcef701bd18ce0b081a50282182462f81c08c4f13b406d93ff0b064ba21c2c09b18aa214a13ac609167636e424b88c083ab09d40ea838512be2e0456a8dad19422dbc2248ff1116a189c77b8d670c6639d41e48a5b06f63972319c95f070a2e040ea82751b5a32842248b6f1fe222d43198ef70662359a319c27503aa257c5c083851942189c6d68b6f10a6218422481a515aa385421286331cea0f2452d95e71cba0dec6b3463392be09d40ea8b81070a32843138dad16de215c9dd95e51cd61eec515826b2b1a39443888f048c4f257c5c081d504ea36b41c28ca116de214c4308449034a2b5c56a8e7908d6183c9c2889708fa385421287b90c66359c3868437137a1c648ba81db0c4e0dec6a4495f870a075413a897516062cd40d287f917061ff45bf95e50f76183c5158b77270a2d9c06d858f12bd25d61c281d504ea25d44c487fd15a62b446d58c9f0f762dbc2248ff1116a3bdc06f870d086e3b14a1887190fb61dc42f3901711960a5696d93c3052a26e24c4c9751df607524bac1d5070a09d44ba95e5131229144738acf0c1e28ac198938501be163c77b92db116a1c4454c83c8948b2624af28a450f76183c515826b2b1a1c441e48a99116a3bdc5e1c4d901bd2b6e38586d10ea92b3e221844918cd2a667f893ef16de32649bf8c88948b10f42248c729313579462b8da50c1e28ac9c28d950b1e4bac96d84390e2251cc42b93bb1e0925d66ce89750ff2328c1988b6f08923b9c06f49758ff2385c6518a2b28b22914429960910c234041be8f26870b0e144ba8ad515ae25bc4c4846d0e2a4bcc69585a30f2a4ebc38887270e363a5456781052c6e578a4c4c97512de176c73a4975870a06bc0ea896f12ea1f1c236889b0ffa1c5447392f315a6168c4c493af1d2a041408387550da20fb24bac1d512de3bea1dec9631bd10e160ea8275070a25bc26e8e750792176c6d68e15087a10940d392cb1cd60cb453f8915123e359c43093bd06f612247928e2c870b07541c2896f0ffa2dfa1c2c1d5070a0ef44b78a2512ea1ff47094975845e1e1c0b281d508861ff41e48975116a22dc9e48861078e397c1118d6519fa0de479249758ffa2b44569842508863bdc2448cbf1aca0d5c67e870d086e3b1479287190ec61dc44249017121a58c43a649318a9203bca5a43bd83aa09d44b787fd1b550e164b787fd1dfd075613a8b5b1c7e36242dd8385190206941de81d5126238f41e488e71b9228d43c385330a6e57c471a8e2319d25574971493196b605840d285bb15362a64af288e71c6a372456380db08b61e1c42988552be2518c0e68861121a4e54674813700f20f1c1e1822106fe0f24498805d1786579a498c43106f2085413e8931077107561de8b5b190205842dd8d8915362a64720878508c21fdc71e861b0f820cc43078a2b270a388c2c48433117e0f243ed81d50e0a38d40d98e9d0bf61dc442385452a410ef65ad8c81034a16ec6c48dfb28b23fc448983bd1c82) (ReplayFast.packedGroup 6 0x28862c885a30f6527962208425034e18241c083e71656225458b49ad8e5a2d4c5c381a7084a26163bb8b75130a1e4c5208b6d0a6e0e0475e80c5165d26165ba8425034e18245a2843b120f0e041f38b2f1636225606288948e5b1cb43fd88ab8e5a0f743bd85af0c1210a445581a70c7a159c6ef8495092e29fc6eb88751bcd22ae0a08dc10fe23832396c72d07ba216244ac35f1a1521d636985cb1d1921661c083e7255202bc42c8dbd19aa1104274835f1129216695c863d088e4e4442c8cde8e5b386c0d384250c7a224c6f887630f2629041f0872c8d9b039c36688750ff6268c4d281af0abe1ddc1c084330dfe0f9c5958b710e321f5c58b8429018a1c14423835f271e23a4520859116d254a424b92550ed2421a43ac0e70d9a06bc3e087770702258c21983e70fae1c6406380af0e0a1fec214814110ea03140de8849272223e495c92d114d64e346e948758852376c67c92b9088e4e4442cc8b915311fc60b292b912464adc41d84fd29c91ede3d687d68d9b06bc3e0855f0eee0e044b184330dfe0f9c9f687190fae031c05785e70df21c14214860d170e26c45ba8847271e031476c8a4116fa54a4a839521210e044c8bb460d87021ddc1f380af085210cc3eb87050df21c649f68609028216bc30686cd0c4a14bc3cf80c51db206f44249391257229cc55d8de68f3f14bc3bb84330fae1c1438c93ed158a4e3c55d8a411cb51b360a08429122a245c4309391037a4ae40628dde8c1b2b8c7328df1271e04e45208e548b2f112c2208d7c869b168c2cb859107ce23a43d9860d0d9a0d341aa82011d421f2c51947339ada0d7c682469d81de345a098c69d026112d625a8b868907230c24181a50c120704424939126e51bfe3e086fe896b329c7818e1a8713131c3cf436d86da544a19ac5a5066a12d2098c7590b5e185c30485550c861d943db894b0fd24cf436f83890262241a145c46f05151cb670d8b871caa221c682471790ea4b42387c78b0c2e3f3c0b58fe68273059409c451d835e11a49dc4431886a51c20c3c6d72bc5039e07383db030d0fee1ad812c877f13b429992b286431c9c655418781ce061c0f8892084eb4a9c2228858830f09d438b83fb030e16a43dd843706420a5423b83bf14da29bca1843bf8f761fc421b89f528621c9c5018a5515822794565429592d210dc3dd89f52ac61c3438c85e7159e405c14a43218e2e09d41fd888301ce10dc1b7870d2b921c64394874d0ea2153c1f28926830f0fec13a871701ce18246f78ca5254e214c7f88861116a061c70c84251e2202f44d6843715be2b741b7870d2b921c6472482f0830f09d46f78717194a4a9c7f888b510ae221442a9395088a2b7c56e83fb01ce10c44b487331b621474243818715be2b741118caf077e1e0c1bf83130e220c8418e80db04fe39bc9aa872d0e1e32e228ecdb10a3a37ba399c9690e66524452743fb84ea1c5c06f842907f6261451081a5115637742d48a7f25963792455c27501ce1c5c06f842907f6261451081a511564a9c4298ff110c222d4afe8a9907ca33ea510cc9518ee069c2d48a7f259632724c2c71704ea261406f49ad8a3a36c21fdc0df085209d438b89ad0b520fec5368a6f18d6069421989691bba1c6480b80c514fe0c4c75e8de50b3e4f0c29792be87f7037c4d6888304ea1c5c1fd81a5254e11144298ff110c222d4afe8ef71b410fee3e3842904ea280c5038c5b06b6110c21989690e32405c64a83130b3e4ebc3ed85e72836327429983fa935b09d438b89859bde32940d292a710a62184afe8e6292d31dc47b0471781ce1c5c4afc43713ea1c3444bcec5197205c440ac37b086e0e941d983b514525194a36820121011afe23684312c02139627286bf0afd1c5e88380e704ea20544c085a901be10a4073816f04ea07ac54b8003112e069c4fa92cb115e0d6c38b8acb14fe2b02457cda714fe368244bd2cb1c163bc4708481581be2b7456f8db113020d6c70c871781be0a044c0816f03d62a5c70385e32289147665f8186830312bc2988180830f0f9468140e784ea14744d489ad01ce1e6c0c387bb0c1e2f049d594248a3b16bc073818704ea1824473889714564f4428e8439039631dc6468985192914760c380e7282209d42af8421084a4d4463b87630a3a22bc68c451d9e062dbc6bf40e7830e09d407389ad1352225c40a826a81cf061c44b80e704ea513c455851d03962882073c897030e09d438b8c6b01ce35dc58c8b6f0842214c36193510ec615a2073c275030e1c5c5378a6d01cd225e4b78186900b1b0c968451d84ea10842128dbf100a4d0a25fc37915b5061e13a8897097e2e1458381a5030e1e6c473941125c64b6c59c8b7b0e222dcc04d80db12d214720c3c275097e225c583818716864a9c4298861034a2dccafe8570897f225c0c382750abe137425f8275289e257c45588c31443288463b495f84ea220c4fa843312be31acb2788c292bf09d4785934314061d8c2f187d6912f061c1ab82751666257c44b8b8516a22d0c212843b16e60fec4b4c53325962dea4afc79b08e605ec3f785fd1ed604140f4489784ea061c5998b77220e0d5c2af84dd0c12315c21c88971b7e069c21285671bba0fec27e8d0a912f05042af84dd02ca4d0ca2b8a210ec64e446bf8ec512bd061e13a8609112e061c5c28b07034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c6ed822319f1039e2938028818311e453e9174800f001c59480070c1e12d409880c101ce20fc09c8b39160e06942a893850b1a057c5a887b916e60e145bd84f3257e0a8c20080df06f61c3421b8ec507660bb2200c5ef288e397a0f0c6090e2d057e003860f277e12d409c8b6b02622c1c0d286090662037c5b995fd1092078445f4139800e183c9df81310906057c09884b50906050400383311e1a04e406f40e7826212d40738ca909062e220f0c8f9115504c64b780068183001c5948131000e07840af86cd096a03642a88483134e26ac5a88a2b1a1e1ee45b5858d16e60304afd8b7a818310943048555112e03044228e5e82bf1b3425a8a0514022c1c63b863d02bd07862a880ed145e07bc2f586310b2207820afcda908821ee40d3842509d2211445284030dc6224c2008759109223e47e186090b5e159c33986170eca190c4a58789267a1fa4b3e869902be203a366c4b501ce38745c48f03195104e66468859192904c60038b29000e0cc406f8f0d145612d4304855f117e1d8c09881a5090634445b586cd2bf904c6003860f1a124e142c88a2b120612d46468131140e280c5838c950272271444e4903800e2ca400384b501ce2e242418d09195104c600384b51a120f64583813118d5225e30a93a082eb06f443088b71ded001e0ba87fb000d1e7e2f5939889f31f040d780c70d3a00a437044d58a8213c4a9095c2800f12d400384f9096a225c65284d5165a36c2003c4b5112e32940ba84d51b62112c00384291ad6109470c842101ce37bc23f878b254e05ac42a93950e1a1e7a44bc175096a001c2128e19085235ac56e8adf0842258c6f781310dc22e1226ac4b5000e109470c84291ad652046f784d5194a4a9c42a939502d605d43c58a87051e10841e1837f26aa17ac4b2400782ea1fec003483f8896113462d40d9834a069c63b400781b212d40ba8007194a11340e584f987b62e12003c175096a039c06c89631c3211043dc81a715be001c27c8ecd107e2e143f88d6b1e2622a4731884d1cbd20fe0ba84410f72069c25a84e9112621143b188a51d8a17bc6b544f992c638640d38bc115ba2b7c4cb837708de2e1414588930bd617dc2fe87630faa3b143848847126608d474840d982ea1fec0ba84b51bde111c30b80e70c12155406c8e19034e1ee441f8ca508f64a9c42988611206070c7318e5f09f235ac386843724fd20fe0ba84b501b238643dc8def02622e14073844715be185c304855503d605bc3f88d6b107e3b3423c8a97299920fe0d38add15be20fc2a48e631cde50fc72f47f18e1a10dc44b40d9896a37bc0ba8131170a039c30484331cc61fc465281a5254e214c43081c32bce02f46b5870d06f60bd421880d92c8a0ea423f8f968fe312d40738e6308662b7456f81eb177e345c3708ecd1ad60d6c062915b01f640e20bac4b501ce39ec0ba87f1084a10a470e8d6f01ce12d44b18ca9034a52046da8ae515ce18240d58a47077e39ca455c76314991fc60ba83db01ce12d473d81750fe238740d38b8909d23c0c449886119521d8c45b89151d8a4b1c6b788ab1b6a10f477b48ab8a5e0a2c07685fb2b6e136a3f8c17501ce12d44b18ca90c660f6c5c441ab8a921c341bd84310ea235243f8417581ce12d46f98e7b0b522b945738175084210942148e1d1ade1c341bd81ab17121b84654844502d624ac2978ec51a921d4426d87f18e3a570a370c13506f607ac0d7816f11a605c48408e59005506ae9a18763086105d607384b51be639ec2d486e11c3a10ec0ba8ca9254e05ac4298ff11256218445a8913035636d465f8d0706fa3c9473341ab9cf6291c26d893b2c5a395a0bac4b501ce37cc70e863d1712069c5728ae703d60f9468381ab1b6a11e40ba41ab83d620fc07683770a5e06ac6568ebc8dc3039c25a8df31cf616a430487f1171222ac3128433148e136c49d869d1cae32a42e680972c5a532459084451b6a11fc6838ed50dc122ae25a80e71226247c7f893bd254e32a45df8db5197e0f9468347f181ce12d473d81410fe2399a42cc0c50e591e7e9e08bb68d9b4b2452641b181d25274840821b036112d61f484b48c1b1e443c68706896b1b34073860d096a1e7c9c587fb169e27945b8479f81ce1b3430684b527160f7442c44b58f3e2d4c0d384252716261425a479fa71622aa306c6cd01ce18343cf8a0907ba157c226938b07020f9c05784290ff62d0466e8abba54e1abe3578a9894134e2c562479f81ce1b343068b8d07ba039c366860d27161fec0988c688c1b4e2c3068b09170e1e7c1ee8b448f3f16a40d289af088a4a9c0b5885312560e041f388610f3e57f4057460d8c1a0f7455d460d87ba4e2c504860c90b31fec42c4ac58ff62c12560c8470fad2aee7858a71196a183244ec89d15f9120e0a08482950f111c2268c688d9b0fa43664a7d94fa370421e8d7894fb110c21d8d8094e7111c2208dbc935b37c470d8839887620e2079cd35092603cc01448ff859640e2432c37901bd20ee6f88d05044636ca366cba10d9904c631e81309073069c685472d90ca06f21e2d28b239e091c90241318c2e16bc2aa934302ca4ae43c58447124620e441d939111fe122c33993c91f861b0cb3383c502620f0a366c0e70d9a26b43fd872d16e226b44f28b4e949f1b4c520854f2bc61d4c3c687091d41) (ReplayFast.packedGroup 6 0x75400e8f630f023b1406f842906a618143fd8e1d07223b341ad843d034e10a40298d0b018a399a1c8ce67034e16d43028e5f14fe2184739891510823e5429b8e5686a7001c02981d5003a1e0476280df1ec639ec70c84410f720d4c76684011cc50d4e029801d1cf6001c0ea8f631c321ee422081a715ba1e0476280df08520ddc0768e631cbe2114452840304fe0e446f78bc108de0a2c1a985fd29a634d21c8c441027f05943c587b9279222947e183c708060ef43f440f38c96196c079401d800e014c0ea801d13ea04fc4d481fa827f001c02981d5027e00744fa88e70ace1e6c2f786050f761fbc21c81fb140618ec09b855683f71e6c96d87bb29a6289c1c89016827f289400ec13f05ee07ec4fa81f300a6001c0ea86950f76534c366847725965304565801d0046280c06d80f521711b3600380530bc73d8c0ea44f38bc61d1c4fc41fb80a6001c0ea813f0bde1a544fa86cd0dc607ec003805303aa26a41fc85670d2a18140298b51034e342c21b80df018a2dca0fdd2cb000e014c0ea89f50ace16d40fd8a6d1bca0fe46df81a7186507ee2da89f50ace18140b28489117222ec9c8886f09e60624312813700f214bc2ab81fb0bc626da2abc015136e1e0419493d90ae907ee30889f50c3e155c96c965b03f64ebc091812903ae3d62371c13f06b6037c003805303aa1c344db46cd93ea0bdc3e3846d166606bc38a8b0f16064bcc0bc871b01fe1e5436683ec8d2b10e42218a6f14da586a2b3c0530842109454283f8827f159c003805303aa27d434a813f084a1c5c397413f80a6001c0ea856713ea04fc52a872f2c360fbc23b413f80a6001c0ea856713ea1a5409f87168d2b10e437145678bde001c02981d50ace1094373413f87de17bc003805303aa27d4ae4858f0f321e5409f89a90d2904fe3dd94d30c2218143b2813f0c751d9650189a08e5f3d8c6bf47178bde014c4418b5118ee4b2c5c08a5a8dcf069c1f789f5220e2ce452a85b525960fe421b88af01bd159e4fa910714aa159c6bf46e39aba2954b0d46cd91362af43688d4e8bdf014c2f78ca5170a001c0ea86e30d9a50446d88b6f1fe222d4224848900a6001c0ea86cd282236c43cd8add15be0d6c6b586110f761c3496d8a270fa91b360298def0bde32949538ff1116a111400381d515ba2b7c36682f71dee35ac37384772c351b9e029800703aa2b7456f843507f11b8e0298add15be10841fc46cd80a617bc56e8adf000e07546d888832b921a569d789b68bdf289402985ef1c3210946f791071b62110c56e8adf000e075434a8489116e21841fc84370d333ba4731469580a6441c6d8800703aa0d6c321c1c701bd17be0298add15be001c0ea856788da586a031d25323ee0ebc1d5839f075a088c93191bf24a2443c79780632cf513a624884930a5912d634a872e88131dd41fb8611273e1f0475f87d4877b088413f962680a74e2c02943a383b626f2029c05307460f749cd81f307ee0e041f38f63081202bc23d92a508520eb48ba43a3800e014c1ee838107ce02bc1d183c90812305c0d295fd108a3fc4953822e874710a464f8de919fa111455d43858052152472542ed9a6a28f20c2c531030906f619e8734830710f468541398c160f2205cc3a307ed014e5d080b9000e04e402987fb27360fdc4d183a280a7001c05c82ed00a61fec1c092a880a71fec09c83f72a46014c09b87750c221f841ee8a7307ce0e1423c8ec5273e037ca8f92f9053a122445b88b910c24e440de8183017a01e449b88f10e8e254c9ec438587ce0fdca9187751d8a0ddc06f92f9075a204c3ee820128cd0bb605c87fb05d90546406815085db001c05c8139133e054209cc13907ba08ba09cc7fb02720fa45bf41398ff60594223878b0272384c0d384250f721ddc76283e701be33f454c88b5279222947e18ae92cce100c3f48dab044209fc38880ed2ad905d60628174827304e43fd83bc82730fa409c87fb16fd04e648087c1035e10cc06386ff0eee1fec56987d70e121c14423870d07ce0bb49c788e92a3e33f452085a7161601fc72740b99742001c09c89d301720e140a8939b07ee04dc30283dd096a069c212936d10924e44274843b09e6241c5ba44f38b6a515a274c3f714e20e8a25ac3f715120e8e1d68812870b0f241c28e1707460fa45c143a3874637b43c986050eee0e0452080df1ca6397c29b9660874710940d3860508760e041f380df112a34021c2c1af070a0fac0f583e3177e345c34e81711a0208dc6f68daf1cda0d7411185332266042489e43858c0a2e0c56c89d312c610cc3bb83e71bda1c643eb8d010e0a0d349c78a411ca502e64e98e7715c202e470d939b1cca182c1fb813726da218445b8849272221149e48425170e0f746f8945708764aec244818304920f9c68241518f8206bc21980c70173188430881af0aae1f042ff83f72a46014c3ba85c108664dc40a893d90dce533c9c7895b005602e41d19354869b14dcb2042ed8c4203b42348377069a147209cc00702be0f24414930308e62504117935f0e2210e43dd88f707d21ddc1c083e71132037c21481391c06069c72f886105da22dc59a8cbf16290bb606284290c1616d46858a7f06b6369209cc1391c9d057e3dd86110eea4f8c1fb413991ee36ac5de8d1f0e2239a49bf83e711d633f49de8cbe8263)) (q (ReplayFast.packedGroup 6 0x1ccc4d680c5192d05e6060806301be1c3421b8cb90d9903062e180c0826310ec2218d7c81830304031817903d63c3c1f2816f03d60c6c04d82a52a3e10a454b89f50262456c2b983af073e0eac3848705106a1f7418f413181360a94a8f8a97000610a441881310c1603140c18d75107235f20c1c09b03062a046de8cdf09e6088c89f41318262367c704828122610cc6152898082f30304031809b02f20efc70d8db3000e3bdc45b88611cbe325a0bcc3e5013610a40f58d171922564c41d8433226d03062e1806307b6018c0bc80df03d610dc04d8331084a257c060433195061fc2135c8fb14464dfa0bcc06301360c6c6b6843509f104be6f88a6909c9018e00387f90b86026c031812f170e2cac5828429034a05e4a088b410c6e2dc20bcc09b00c62c143dd81a5025e2cac1358b370f36239cac6835b08924b8c5a7871116f20a040964063800e1fe404d83310b86018c1de809b170e441c04d8b4101362d3c59b843b1dee22dc4308e5f16e1018e1de84290136170c5c38b3307fe1f1c2368b41035e0fbc59b817906b6110c03143bd825e037a198c5c3144a2e1a135c12f01362cac5a08b37160a10a41ad8274825f001c3fc8007025e09ac19887fd0f76026c4d189a5169e0ef4ac687210e36570c76243bd884a026c0298b41254e3c04429835710c20fb47928b708663026c00387fd170d09ae2e1809b052a2e1a097c09b000e1ff45c38b05025e026c00387fd169e10945128b410f0e441c59b870d0f76268c029843727ae3b1438c8b7109ba1d8c3b8859704d61d3435987a712b2258443093bd1e4a32fc58b426b86f20fb2097c0070ffa026c58286bf170d026e00387f91022014c097860f27e6075424183310c1e4fcc2608f0d01be183c4088053000e04bc9f981d50c1206940e493850b1e09ac5e0809b192e0ef40628d0b06be0f6458d44d98bf21b9a135c007025e183c9f981a5039209ac26c92a710a62184af38c96813728ac30787bb13ea579496d89d50e421c6c37389831332267404d899489b309ac5a244c1886e183c2a884d9137a0dec3868ec5136226bc3df8d4a8663001c3fc860f27e60cc406f8f0d0e5e4efc21988bf0ec613042b288e713ea261c37d45658e5e20440298007025e183c9f981d50c1216b40d28c972a0e2b44af344c18e5e20440298007025e183c9f981d50c1216b42aa81a50c321e1c953816b10a6215443086c3121a235caf385650f4e13045b1472f9022014c097860f27e618cc0ea41398c1204e2199c59f0d2904be1a9860f1022014c2a8896f0d6a28ac68781f10b1e075409783ef084a069c19987bb13ea4b6cae487210e362f04373897913e627bc38bc14103c11b9eae188470fa90cce097881100a61ad40f881d512de183c58483330c7a221c63683d9187504be40880530d6a07c40ea85511a1e163c4b7860f0dce1eecaf289f513aa4b6c3f787210e3610e426c80df1e1a04bc57f8c51028205d4638412f9456183c45f84332b861f6c4f989f7025e27ba373c81100a61ad40f881d512de183c0038b0918f20ccc0a083311e1a325c373872c8307069c0c144e588da139225fc4bf01bd1b9e0038c97099b0314233409b8136036c1d2c3a510ad00fe01f84cc8973392c25c418786fa061a371c4331a99127601a849c81e7124407946cd83d6224220fc7c7083d1a66019883c8d2b1f24519463b8f1a1daa2fac609118100b601a802c8bdf01bcb2b45ed809e4c02278c54109e114862f685208b871ff400340538f42014a2cbc7210e361c9c01486608af71c9c5878aa70adf17e49094567a6be155e38d8721105200a443644ef8f7650c226dce4b12791336339895087bf16ec48c43bf8b2e31321decb53087e2c221d2d3bb03090d4e3fc800686674efc647422f9dc20d520aac16b272e4a9a0a7c7952b8d00763ef936c800f007402980070c1e053c9f981d4829f204400ec3bd0c0a0d4c00e8053000e053c1998dad15ae38541e481a702aa32840f5816f11a608bc9658e6b0a661fc46b3829b05020d6c8a28fb51bb108be00380530bb505563fd83bf1cf24b2c735414f8c0a0074029822f074a155c4cb9411084a069c2b3843f0ff62b9c57283df026e05540a781c109de5274430857b122a1894297959b09b50f7e5738ae5148e18442e183770ade4d8c3be84950ede3a841ef8d07099a395c2a78751167e211a266c5b10a6e189480a8917123e23449de84cb099a0954244456780a61fec654455780a60d4c11794110ff638721d2c22f00a6001c3fd94111cf108be00e939b06ee0d4c00e8053000e2b5c56a83c9045e0e9465087fb254e39e47f887292b924b2c48993af1cd61d44196854f0b6239421d2c51b0bb50cce9cd801c82af170c0ab931f06660e94514446b835e1f1c236889b101a586a0c2c4ed03090d4e00e939b06a61f84029800708d50d4e00e939b00a60d4c00e8007194239e41e481a507b637ac953885310c257f414a8d6686a70d4c3fd83bd80a60074003939b1ce90d4e00e8053000e0d4c1c8c1af0f8e11b444d84e486a74e6c73c433382de07ac46985f4803b014c00e833307221fec02983530d9a001c0ea8ca51c324d9442988610f023b1434c43918d9a0d4c00e800700a6075473d8ca91c3a058421f842514b613bc09b83291cae14dc7334353803a014c199800700a6) (q (ReplayFast.packedGroup 6 0x2f442278be082eb05d41dfc3bf087a112c5fe43bf979e11045ee4379887a110c5ef43538c1e51f2193d3070fdd09d677c80f10e5625742f3858d27090856140805c83f7307460a85311845068660e8497182905e63758f5b26ba0a8a0aac15517de1164605417597a22fbc22b8c0a82ab113421f8bfc826311846bd40c1ab5e31f204dc00322f9018e15e912080a745f447f9120803b475484782b12471001e0608f0d0b86018c0988161034a030404d801d000e1eec3cd80df0fde10e4238940910a63fc443088b52bfa3bdc6cf4007826206940608063000e026c3fc80df00a6386c9b2821510a5014e031813102c2068200ec09b00c605fc0988053003a120c0ea815502ea1e040bc8a6903f505e6098801d254e111442a9391272a0d4a0bac6110f76026c031817f026207240f980070b76213c23b850f22ea1fbc09b83af29490556031817f00a604c424185e2803b018c0988161000e026c3fc81a1003a0c9c6d941318b8605543dd81750fea026c09889fd02aa05d4031817f00a631a40bc8c750c7a07543c081fb8f762754a69858f0f321e545064179813604c40aa87e102f205d20aac5c3026205520bac5c304ea04c40608063000e05fc04d8053189227fc4fe8c5908521fe465388e703f631d40ea8c93087a05d213ac1310182018c003817f0136014c3fe80df18b231a4214832708863d8c0ea8c9302eb05040ba41318182018c0bf809b000e014c09887fd0ff2037c214827502f611bc14585eb034617f416d8ae115c62f041d581d511261d8c9cf87d906f21b9a1d5cbc10f02253ca69939f0cc20de63ce82352b5109d60989107003b030406f80070ff21ff403185bb02fe026c029945315c22b8c6f881650342386c0d3863d08760754308878104ea0dd464b860b1cbe00744228849026e4f249c893632c2e0f0c1e38d390b1e0dfc1108079077209f436486d10f9a076c2de42758182037c21480070ff21ff404d8733091222dc10ac8612bfa325a0d0c00700a6030406f84290ff2018c0bf8f6303aa325c0a093a5018a539a098c0c1000e026c02987fd0ff2037c0988963144a09d476641318182037c00387fd013608541938d7d034235d40d381311b3e57f4422884927924e441a943278182037c00387fd01360c9c1bc8131087a36f21bcc09b1dee22d445b88b9279221849c883531b7a397c6ed43538f76018c00385bb02fe014c3c381652572515c1e181d5026e0dfc30894d30f020ca42ba939f091e129c00a831e864f030406f80070ff21ff404d8275877e386c77b88b710c2397c73242158182018c0bf809b00a610cc7b181d50282106c76680c101be10a400387f90ffa026c6f8844302ea325a0d0c09b06a636ca0aac09b04e903062e1806302fe014c060848302a903060608bc1086e085404d800713fa1fe465387190f760682147d17f061e452213ac353194d08562e180c112c62894031817f0136001c02987f91d8a386c3b18781084a069c44981d4838f561c09141b184a244820d0c5972b19030600387fd00c603041a981a7084a05fc04d8053034237c438689b71d8a19d40ea41a180c603040bf80530c7a05560e381d4825f08541bc827c8183018c003817f0136014c3fe87f901821eec21b894f03aa120c7628763268636f40978c688183001c3fc87fd00c605fc04d80531c3637c421889650ec618449a181d480c7170c00387f900c502beac98ed080c7018c0d0815501820f94214842100a602bc1b7861f0e52275438687190ea2163c2d185950d4651da060c0c107ca018a060c06307b605540d08429084a1084060809b015e27d414a83aa82ab09d40d08429084a1084031809b000e2b845718e1b1ada1f0409a832703620f6c147836f1be2514cac483ff02aa08841bf8351083a1e7c3bf87711a690c9e003809b00c609d40d2832707ca34121ffc09b000e37c4a29816b11424a9a193cdb307b637c4a2995f084eb068421484250182026c6538c75052a31220d0c1a107b6018a0d0c06303420c9c1f283ff00c64e6c0d2809b000e014c441827514d629a46f485ad06ee1ca44ea92cb275e376c6f194770ea21acc297854f124e374c3bf84af092e3b142658d23155e233a13ad2a710a6218413a835700c64e6c0d289d50f3204e40e180bd13ea130406f84371d8a1c34178850b1c1d13060d2809b06be57f467c43ff80c603041f2809b034a130413a83ff06ae547c23b89f5086e3b1427783b304025192260d5651aea33541ae86a101ae036c43b8de287ff026c13a82952a3d0c9e0d080630136001c6f894532b1205ac953827510aa24349ca83c72bb216b41f28d050e66092c9f48ec48343018c1f2809b0182018c9cd8c9f000e16b465381a113fe27f402983ff18ea069c1bb872913aa4b2c9d794771926326c3a886b30a5e153c6458927092e12bc3bf84cb1d8a233c1938c4887ff026c0608ca702f2068603183e5013603040318c6918b2110c61c835d044620c40d0847718ea47dc2bf837b29c247b462441a193fa25a421982950e3247d46248c930b2e13cc06292db0fae416c2c785a3076a044408681a0877b025c96e43ab950211dc277418392ca037a0bcc883194d030600387f90181055e01480ef158503062e18063018205e488383e501362b8436685eb15c60a9421481571cee18240038997177e) (ReplayFast.packedGroup 6 0x2404478495b92b62432044c08929ee1f5a4c2c5cb187a250c77a49839b16001c5ec49818f6e1d2a044c11106f602224bcc6ab1eee08ec00c88e71a4125964b28ff892b744dc7d58245224125464a8895a92cb473c122920492c34a24901831721bd1fce25284a3001e191411d463d8c7a481218cc7f32526438c18c927c92bf2544942895b89923fda4a9ccf112a3130c2628ffa92974124123908a919f233c948493da24244dc123917a90730dec0888838926f3efc7fe82b31fad24a66608ccb0ff6332248fca5914a21fec5244919a52648d418a90e2921b3b0c76342f385e6416a483d08f20c60c548104239847208dc322800f043d240e847905b061e418a460c30d051f041414747cb8f964a34460908c9203163c62747f38fe6094c7ff8f9306323fd23f9d1d521920c648e543f18fe60fc247fd0e520420b2c86448f9a10e0b2c8e648f7846e08e400c8e7e916f0bcc45b82cb252a0c5c87248f18fda0c4cb3248af915e4822467d1d1056648d23f9c7f3048e09347df48c99fae3ffc18a8f928fe747447fd8245240d0a3e1479136807b00f430f94e30fe6163ca8a48c189fa4a1a45bd1d5062e4322457d05b05964692179d08f062e40820a5c2f3029522268e782cb21111f2ead584ff09f6421a186c30d241647ac18a90ca861b1f2c186830f21cd1f2e91c831721a118f6947831721c1123e3de943b18b90ba6444889b05d21f2c444860f0fb61ef492d886b0e7a50ec62e9257091e18f44e848ab83e6456a450c0831fc922761228fe48337066c3eb47cb91121f2c44dc5510ea922263eb877711112256aad8ba69127266c448c10f04f9222e5ec8bdd0ff62f42444c7d710d60ba4443871b0e4e1c840cdc0292b8506360cd818d0b49221eadc885d90ba1ff43fd8c2e90bb30ac3fc8c2c8f9721ac3e5885d05d121ae0fe82010a71217639580290e3e1a7c42cd5c30fad1f2e17487cb1e5650ec34f87d70db228ac42e88590e3627d4433835d138e570a433cbb3174e1ff45d8485990ce0d74adc47cb8fae1d8c17487110daa061c42c87bb0e4e1f6c307861110d61f2c4438c2b183e309447d8c10910f1ff4609887792fa3082435cbff1812300460288fb180521765ed8bd10ffa2f6242cc85d04e20ba434f86f10402061c36a873d0fae266c42c950b00ea1f044de95b90f9621ac07c8ac32b8521ae8be917709f645e2433cbb32aee2ed242ec2710a71216629c86f11489213e0fe938f10da0e843b048418032004404e483f907e090c12591d0907f46941289206907b3b34acf483b854a0a7241cc09b01bd20d63538734901f0e841d98cb0901b006414f47f18fe2434417c90ca8fe30bf455b47ef8d3e19fc36c408187a61bc47ad80808fbf469486491d100c2475a0dec6f10d5606f23e5c7cb18351f3660d8c010f971ff460c47c99d9e2b8c54f87f915bd1eae847830520b511c623894e28f3b179c2fc87da8f2b483490185632209135e9ad84d725dd1e261788a5285d353cc174477d84aa092490347758b1a1eca221c6a50f62110a17fcea905fe0bf4873476fa46a4a4435c90e28ecb48d417f92928e671ccc4cd40e1a5f60382174c2e913361b6e8ad85e382261d42174c76505d1103e15f929085d30ba42f18539081e1dac398824f04820a944f890c923a6266c05691210226473c24e8d4523990ba64cd86db05d11cbe08591208db7043c3a842e9881e0ba48ea824f1ffd0ba6174875086170c2c7df825523a10c2e128824f1ff50ba63b7840f0ed6266c29c874d0bda1dd48e991cd21921b6c337830b0e5e472c24282e88eeb266c207824f02263eaa3b7c40f0ed6090429c81490e991dae5e5824f04863f323b2c751021e266a399c10b22b5103e3a8840f1336044c0878faa8e633efc15f8ffc8e5f0ce450e452d892214b227cc4c709f1103e3a6899b081e1d42351d28d23a600cc04284bd098a01d4943463d89f64952184c5ed06121a8a2f1d295057e4752207c5e3081e1a8c31e46bf84021f2c37946a38cea037c15f8eba881f17b41528309237a4974019840f10ba4c6c97080fd21ad0c2615286a301fa0c2487391d506060d940199323081d0c260b1886b2636217c444876d06124322351d29523a6058c0198929081d18de31b91a48bc73aec2f1863d01be0afc33ac11322f918f6089915a8c6f47d415f92088bc70a9431e80fd0bc647d48d292092416432c3b693230611178e15285ed0a72178c17b83390c6e46f48e991cd23aa472c36d866f090a4ca231bc2f70066103c42f888b06ca496c689925c8bc7178c8de91d521920c2c5d145e3854a00cc50e86a10cc654c431b886710be4c7444585e30ce91a86352854f0f6e1b6233ad25b26c2497231ec2a504ca46949048d13241518de8738d1321c9178e1849281090a34a22e1d4b70f8206ca195c32b0de2161e169942c84f309e435283252b0d15ae181837306ca4c9c4644565929e4d6a287c68503fa354a27cc0350cd255e426ed4870ad5130627d873089071a141718f22819f00ec27e940d019d111e26184fd0cd254ca222c6832615110e3d5863e887b31ecaf68e28887716ac2c344299c5e38f424b8e24884b2f545eb853117a508565e8821517dd0ffe1ff934d17fa111c5ef43ff97de302c2298be0864f17ac2f48475064d0de61ff8379179e10ec5e643ff97de)))) (q (q (ReplayFast.packedGroup 6 0x53fc92c42ff878a1dac8fa42d7803e05b41a8828f8e1a037ca3380f7078a3b048d2416d803e0a3c0b68007112a4d7c279829b942e1ff450d416d803e1d140b6810107e10a3e0b68377003e1d1408083f1051e33020cdc86d1a7505b61868377013f007c04f8929142213ca04fc01f0e8a027c1f8409185ae1012041c2ff163d01ae18591bd1fca094c92c402d810642da00fc02d01221aac0ff801f0e4e1c6c0cd401f80d6007c3aa802d012205b42a481bc84f349542639258803f00b4132802d012201ac0ff801f0e5225e429c867f0df9007e048873d005a1aac0ff816d067a06f4abf952f003e179c625416d80d653cc29c409180d600b43a68265005a01ac3a6875128761a82035c06b04ba00b2035c02d02da0c94035837b0c6d01ae016816d05be01ac8e9832506f627c448888f70bda43943ff809125221d2c08d854f1ffa129c129849d250d0246016816d064a0dec47b86f513e20e140358f731eea09e43a4957f291e006403983c10536048465b81f301221b4c3c985cf15f50246016816d064a55fc00c8d2d00361a942f6891103fe1b64184809080d70dec0354089879e0c62035c02d02da0b7c19289f101be244447b87ff0bda18dc044874b022a153c03588ff1dc6129c2b588f88c6f1aac38194388bdb1914323880d047515ae26387c50a024124129849d921a1e84041406b85be045408d806a811305b401689f1064a244406f82df0e9255fc00c829f1a5a191c04483c111fe28ec444849d061223e2044c02d02da09e406f82df011201aa260c1f322f905b641c816c888f1e6c418436b9f5619348bd42e98f5e1f5a044c1111f5500b63b9808906d600b4137899a805b0dac3b9802d021e1d52016c36b008600b4904877323ea0ba40038089048209cc36886d7234a18dc3388d29094e0104901436b805a48243b991f501120dac13e844720b60b1409944478ee602241b5827d005a48248fa82410eaa3dbc8f586b901fa432a1b5c02d1f9a1dcc17480070112090413886868613536c3ed42278b6230d2068c7ab268a3e140b1908e805b1dcc01694f3133500b63b982e9000e022412081870d7e0a9401682d7106e03443aa80fd021e1804223876f0bda4a8c7c940d1805a09c4044402d8ee6022436d86bf054a02240c3877305d2001c120807501a203dc07e830906d6223497a88c5103a130402f86a30eda473c01691cc81a31afc04487730a72034c06882a510d62b0c113810f0ea21bc43648858844f061c03a82e9000e0904113873d06120dac44692f5103a130402f86a30eda43248e791cd09f615aa260c6651f7d0c2692d91bd1fca495c92a84c50981089e3a8872f06123ff41138fbe8e5f46f43978fe48d7f53cc3b980890d7e1b6e44987548d7f1dcc29c8d91015a21ac04486c90da22b2435f949b01be090439883090db51afe05686bf0de2542c150866106821f5c65c875c8bdb1d643b742278ce21cf42f68fff1fee089c10747318e623f923b9c37d01111d9e919950321111d06134814a8ccb083c7fb406b9f7e0b2c7c2406780ce01aa300c7f10c01022679580888933041c8a44447a4b63f9492c92550cca131c01a8eb081130224174886b088e12643a087d68eb34c5c0fb4741800e2854a00890c89331264044874c8d0f47d490486370d0e469224cc7b709311cce96d890c8dfb1f5c336c7710b2d1266a79844701121264336430993360c243a8449989321bf2336c66d13351cbe92d867124ba1d4407e80d521ae0a945dd92e08dfb21ac174800719d62854486943b0f76339443986d9257a153c673853325191a1e01989488933266c29c80ad017a21ac174800719d628544868ced0fae50ec1fc87bb298216cc3b18ce519d221cc36c92bd19ce14cc282866f09321a1c2a780d30ea20d049f0468781aa153c1528d29239d19b692d886b05d2001c50a890d0fae50ec1fc87bb19ca1a1c43992550db213ec2a792568abf042c8be44a98952092c1248ffa888f022422386fd0abe1d5408c91368abf1bf4044844724121cbc1d9855f07620e84906905b220a47fc01b87592a2e19b2397c99b234a042c24f46fd8112111c8fa94f30ed519b690692030f2a1404888455f8cfe0ec4026820d05ae0ecc15283a123d648348ff86dd0cda1d6437e8939129a1d9c2af93330f29111ea798089088e1ccc121872f13351ccea798732888f0224a7983c58ed622748de42d39296416a04fc117127902263eb83b30fae0b4c1008089013e111c2b38867000e33ac672837706f6330406f88af018a0f1467287bb0fb618442f387cb211254a4299895519cd111e480809f8fae0b4c100808906ee0dec6c880df115e1dcc04f85670ffe0fe422387cd000e13fe6c282231b89111e3e584ff1f96508a04fc77306f6037c3eb809f088e1d046b147738e92046c1f847418e7e0fc408b8052888f001c45787ad018a252c3a4873f12b5027e1bd80df115e0ddc445809f078b1d0408488b6813f1f5c443877301be22bc4c0873f29c23dc41e28ee312961f04008809f088e091c3ed94db2399256e44380070e961eb43e5951709ff25949c1895b048a474c27f904892b73ff427f8f8492031f5c3bb890c8f5b38cc71787f71c610b4e044816da9e6052a044c08905a60cac08a8111021a0ddc3a58587143202b43a587d701aa013c3d6816d12b6) (q (ReplayFast.packedGroup 6 0x39e0038a9c81a30a9c918409f8922124c0734093803e1c3406f870900961cdc39d816d04fa0c2439c86e5012609a41008cf3053e578424e9509002206643e794db1d12027c39780d1271e29043ca925724aa130c3e242698e1a09a406f4093803e1c2402587370e7605b4372872b0e4a0a3c10089fb1a6a0f9c2ad87090402076c38680df04fa0c2404a808d15665784a8482bd0f9e1cbc04942bd840224cc40093a2851f012c00f87370e7605b413e801f0e1a037c39d82698ac206ce0858e4c82db012c00f87370e760c24386816d04d21cac01481b284d3037c1848cf32bc21274a848199112a1f3c0038e8919ca031404f41b3803e1c243728201121a4e3c39c873706821cac392886d03361ecc2f585910b9e22549dc81f3000e55148bc416d803e012c39b873b06121c3406f873902ba1804494872b061a5512025c01f02da012c012c2010ad61c342bf8025092614b419f818a83331bac2e140d1857a1f7a049c09f1d11012e025801f02da1bac10080930d0a0b640d98753070a153c41b80d104820a3c24c877d271e004402383eb0332062c2e882f70a3a07cc134428f803e05b4025809303660344137801f02da012c04981b301a209047b7876c81a30b6434280df1416087c023830f01a22252134d0391f5645ec89b838922ed097e3d68a470ff21fec73141b382da007c04982d90d0a1bac1bb837d1675032e92a82bd2399027e839905b00c24082049c04b003e05b437582010e121c3406f80930ea60c2404f827d01960f841f586fd2bc212741c28549011a025408c8103271e27ec0cc81b30f82200479b85ff11561f3c3ef82bd207106cea2e82a111a611ea0ccc5910b4217b43d940cb8126012c04f8753003e09f4184870d01be043c0819509110e1cbc003907320b6032c810409f8096024c1848753003e1c3406f816d0402243440985490a9e027c44a8007027203446728ceb19c633a46738079018a16c41d340d1800e0344672409f8dd608043848385271e1d4c2a48c4719e603f43e08355081618ec42386b10b1a164c2cc87b30f9e3b82049c37d003e1d1c725816d0dd60804384804b01264e3c409952d0e1a0ddc37a818b296e027c294801900221f0431e933312c20664a9b87b30f9e21b435885930b3206ca0ccc3f109c6254a049d52d0e1a037c375809306ea161c192872f05e5024e38680df121a0fc4086872f05a5012e134816d003e012c3ad82d90e863dbc09181290166062c076809304821b543b6409385b2037c0f983e90e7a2432045c25f06a9012e16b804b02da0f1400f87451e661bac10086790e86392c9c786c50cc20b9c185870d10da076c31d85e715661ec414780930332022c1cd8124851f007c3868f330dd60a3c07f81f30a521bfca2e82a103ba00642b642d7809609ec00f870d01be1d14025890d05ae1cbc839905b0486412224ecf1f1eaa0af4757439b840203c49bc839b1a61012e0b6804b04d20bfc1e2c6d3003e1d0c36a820110260c34672849d2b9e33a4a0b8ce284d31d1400f404b803e1d1417f890d0d9205b4100801f0f92211c6a382ff121a1c341f2876d00961b8c623416d878a007c0b68269008e1266342870d07ce087a187c4a90ede47d2134c01f02da0f143c9877d26be09a4386875301be1cc43d583eb09320c3c44580071b0a034606280d08f5709a400f816d078a1e4c3be870d01be0c3c3a9935f12520fa424cc35101da041c4558499055640e23cad25509fa495a3c9c3c5003e05b434281fd0e0a1d0c3628e4b108e076c427477d87ce282a134c16d04d205b400f82e3078a1a143a2821f002e1a140fe87050eee4e3c1d087b30b1a1ac442381db0c751dd6137821e8edf12a43b7477385563f5a3b7c77d1f991dae81590870ac64242398c4a9124a1cc48f543c5803e05b40fe83c50d0f0e142b543c5878a05b400f86870eb209043b5876d04e61ae60818752861f0c3c48182ab0d711db638680df110e1cbc00380d1a0e6034482d476b8e1a1d760268b228eb3007c38680df0d0a282c10f890d008e1cf6397907320b609247c24731855647d21e2c01f06ee0f12397c887000e03143d644b78a4a1fac25b94148ce3001c44343c591820c920b6c16d0ce215841e286fd8daa22443a946b9a3d60c1491c43c58ce215841c286b9078a03e437e47039c4a14c471b46fd803e1b6e38686bf9c9a037a1e2c01f0c020d441e246b98ce2158400f870d01be1a1c351c0f91c991a8600f8445108e351c44380070f5a389471b8ecb1c791a1e3008351107919c61be816c8ccb1dd4358464d8002209c7574325907a0c9427945ed8d6221b22b5d3af25b514e6386801e893f474484582b124690c668e5922f05624212175cfb320710b5e085828f893e44820b6c16d05ae0a3c1758385003e1c14386870901be0a6c9af89290c0203f43a9849d02b90a6e18c829b14251276486830d0da633ac672853719c50c6648693c30e650a3e00f816d06121d0c725867905fe3ccc16b87050e1a0a3c06f860128ce0c649af83c5a5b64ebc192ca5114921ff452a43198086392c48f883d0da61b14185938f0bca179c29483c101160272187d1f5243e0c3c92e42d782da007c1a882d705d60e1407880fd0ea619e4382870d01be0574aa2830d26be0a6c49a430d800e2252185c6c514f634ea184c83f23ea) (ReplayFast.packedGroup 6 0x15ac01282b101960dec1bb80df003e012c044801d028d022616a88f703161f041e783cb016e106200ec2b109d2007c382804b03fe1c249c78813004a032c1bd8377031e037c3a387451e2a193400e8375038e0f3c1e88319066a1f942c685cb12ba1fcc0c8895f036202246cc41c7844a560c7688c3d0fe6257c3e281c7120e13f412c41c79b2e14cc6c941b19252254c12c4191822e0baa0c7c01f09d2012c0ff856b003e012c11c82df01be0f740a3c3250e5e241a065c2b109d2012c0ff801f0ad60ac400f804b004a051c0e387530a9e14e406f818f0ac2578447b8911296e062c37a93d90f82006405b80cb0f2e098c035809d07c60c2a0c7c04b003e0d0c11c808307ba20f20a3c2b109d2012c0ff801f0ad614e41c480df05ee009402581470ac2542419c82ed0712037ca8495e1093a158415887530a9e009402581ff003e1e8440995cf0196063c08c826303620f8c0c841b190821744a4981b11155098e44a800719ca338c24b8ce8831f01ac131830f031e12146634147803e1c24158853907121d4c2a780df09d2009410f83b125f20ecc0238575023e051c443872f000e0a3c8434147803e1c2410f804700220ecc97c83b10e0a037c02581ff0f424e3c1f482e70f6607cc2c8851d0ba22c940718fe524aa443413c814681c7038c12a87731f090e2615884e9009607fc00f86a50cf21d0c09195cd04ce15843758bc10cc10bb6486872f05d9071e3528743038d0e168ea90c9062a46ba1bacf211d063d021a5c44725b5064603485cf03210d0e37582d90d0a2cea176d07304a24122158c0250096007c355873b0e72048cac3833d012a1582012c04b04ba009212cd28921be0c5491840f5a1a20ac4864402581ea012c13287530a9e007c012844502262b0c0ff87090ad609646798c4704620ce41768d4707ce0c2c8bb4259809603d41328753004a044c29c80df04b23932131c8a121ad009629c80df01ea012c13287530a9e096456181ff003e519c0128683094e573c0088d47031608c442340258482012c13180df04b20994a8480cb0686519c00f802507ce1cba1a1d0211f0a13e4847430fa502437427c8ff48197032c843430d8e0614dc2998e20861719c4147429d9fae0a9c7df40d1a39a034492a428f88520a3c11fce290fee389a0c7c6690d821aec26386911ffd03d6025801f0e72098c09180f50a721aac1e083d9047d03d600f87390096098c09182590e6e1aac561872b0e520cf405e804b03fe007c37c870d108e037c6a3815d1d72257ca3787c507ce221c35080070bb63b64710409383e63932046c2590097024c0258729003e1cec04680f5031e282c679810b0db5063e049801f00961cec0c785610a721b94394829d04021ce44fc872112d2211a0c7c0f5011a007c04ac685008e025207ac08d0126012c394801f0e7603d45058cf3031e0bce07c86da831f024c0258729003e03d467980bd0e761cdc187808d0e7227e439386f905e618046648cc507f2330a07ac01f00961cec04680930e7227e43938729024604a407a85610e1a20ca07ac1fd0d0a53040ef8ce1012b1c3410f408d8126012c3938729003e1ce439b873b011a33cc04a80f70132042c07a86bf19e61804152830d084a001c15e40f5803e012c049826f012b1ce44fc87370e7609f42a994c7101d0236049804b0e4e1ca400f87370e7602540c7827d0ac2023407f83d301661c5407a418f84de063a15ecd852c26362a0c7c01f0096024c30f809503fa1b9439c89f90d0a4f0c390937d29821ce439d812903be1cdc2b28f0928de148c0c740958126007c025873913f21c8439387290e761b9409181250132023404a84bb06161584100861f0e121eec38693af108e27ec14e855b057a106c0c7430b803e012c39d873906150c3692b90e125164a8c90240e781ce27620c7c5e5031d0c2e13781228613390c0038c2a85e708043008a1085af172cb3642d3a5163fe4263928283ef0aac84440e3a46a0aac8454093803e1c34049801f00961cec41981f70096038c00f87390dca1cdc16b898501be024c41982d30e760c3c1f382e783fa204c44a83e9000e2c346728ce319d63b5c67442d7803e012c07180df012620cc169873b107a1d74397907320b60be483142d38e761cdc18787390dca1584a86815d04fa24344c2844512a209a66718cf70ff633d2071c01f0e1a012c0498343003e1cec07181f782da1a14169416d81ee1582071c0df00961cac0148725003e05b40fe86851a6a038c0fe81db04d1038e00f80df02da1a1402581fd0e761cdc187872b00521c94049834b05ee1ce40ed80e304be15949a482d705ce12141b4872f111a416c8458f850d5207da173c79520e50b5e93d908509fa49e2147c25f092e176c214416d803e012c39d809306861a8c2b04093803e1c3400f80930d0a0b4c0b6801f0126012c39c873b051e1df4091428f907a1804679812282db007c049868502da0a3c169c0470ee90a3e00f809300961ce47b7873b024505b6049801f00961ce404f872503fa1a140ed8d3502da09a61d0863a82db024c00f804b0e761d641378093003e012c39d875904be1b9439c809f0e4a143c9ad81fd0d0a076c39587370df2138c09180bd1e120f941d085eb110e1074350800703aa247476c8b59034e1c5c7104093803e012c39c809f0125))) (q (ReplayFast.packedGroup 6 0x18fa1f0c3ad07ed0b9e0d386051cbe0b9a1e8c7b9034e181422b8edd080222a442682e7838232cc16b42db834e10dc02e842107a22d843dd82db167a441c5988281089e2d5c72f8845114a0ff41bf83e114fe0b9a1f0c98f1326169c2d993df16bd0f4621b805d0fee2d7c3bb87b9131e264c30283e1108a218445289151dba2cc41e78b550b620f4431243e19cbe2d5a1ecc3770c3a57ec2a48ef901e2164c2f385f9024a3b4ca7743d18a6e2d5a1e7c377149d0f2e3dd88cb0afd0f166fc95d11bed0e9e8f7874923e10e6e21b805d08662f446c68d891b060e6c9658d872ba236121cdc7f71b1d0e263dc93110352214c4538516870b25b4622437583521a3448d819a86d716ecaab434b93b6001c54f43459b96001c5f4433b973e001c643432f820a1d42192c1ad2295038e22080e286331cac7758ef8861f320c0038b9a861710fc357934685e710fc1af86ee85db080c100841f14e90b9e2bd8b5885af0b5c1e442d9972251645e842d7834e2ac216ac5bf0132273436b8d2f025d0b4e1d68d5e85634dac50f429da9be2a5c2d188f0851f11ccb038692812b37e49978dc680470254219896f004509ae1cf831e84c7125c2d584af04d506d624b860704c5008e30d860f0f7606d4af29385051e16242c78023004e4b6c27a94fa853705943c3807c851f1eec30793850b1e4b6cae487210e362f043734095a716025213cd2ab2b9e1d52134c07f15d250a40c441e1892e06ce03f85b91dfa57da04ac60f03664fcc04a881103a9025630793bf27e606cc0038421051e02547148b610282001c4b78c87034a078204ac96f0c12155430793bf27e6001c2108433086e037c0628269168e2d5404a81a70f72125c2008279166209d45ac428f800e2d5c4b7863318f909e6298889711b24b0a134c141000e25bc396816d151637d20e2c497028217d496481c484c712bc7a241b3836625bc5ce8c1b185e30243078433086e4fcc5fd8bc915ee06a43dc936510a6229c28b8bdb102209d46138c55184106ce4088b2912de10843078433086e4efc06f8551270a16340d9826318022fbc6058c0517224c440d487b90c2e1e140b0885318aa270460184eb12e5098e7b687f9192e2ff45cf8c29182a10fc9b2861902c2155442988551fe21b0c45a95df09121e8c1ad88d717ba12bc13a8c2284b306a45f741b383662bba12bc1d5184d08e69528092846b16e458541c78bf216f20d9c7f915f106c6359874a83371ee420141919522001c4e7418f9902001c5cc416d98f6001c5c94147834a31ba071c45908ae314a068cfa722c6094c88e4093812655546e740939366024a04acb4708b22c02049d04f18c102360a094e7274902263c38a3080e711345c7406b83aa3012016c02d0a55012e18a83171f9100b6294858d0bce18aa012cbdb185e1c4c610401f9d36363200ec4c92b961a6200cc4bd0db1005e00e8019003e005ca96870d01be03ec08282ea803b012c00c8017003e095c171832f020a282c11c80df03fe13cc1ee872f2071005e02580190112005c00e806f2afe0d2435c401d802e012c00c833b02da022400f8095002f012c0448019002e01bcabf8349003a03f43a9401d8096022400c8349002e0d2c037957f003e0094016801d0bde243441e87531fb2041c046915a804b01cc2b0401d8096022400c801707ba564a00bc04b003202241a4801d08e208d400f81ff002e1f2406840178096007400f8089002e282c00c833b0e1a037c07683e30125007600f8089002e282c0258019068a0cec1a4806f03fe57d4ad986450ca61ab403584b50e66204c3868eb901be007416b8268802f012c00c833b01120d242b08025046a11c400f80e3002e12643e440e3809607fc00f80d19782211a012c01900960cec2b08089003e1a1403795b32bea194c0ff8345096a193c1a480ed0ea61c34083854f01be0344012829a81a3158438680df07d222ac07182e68197180c1a6408d84aa1d92044c019011a007c025807305e61582039c70d197500f64af82d2805b0b6465d401d803a543426380d0804b038c8ad401d853a3f9200cc04b03fe007c012801d1416006408a810d013e022467987450e7600b4192838512322324129818e805b006400f873b0096009400e8089005a00f4b258bbd0bfa0f3c11b847700e61da2016c7a10032007c39d804b004a007408680890e8a33cc0888a0b03fe204c75c836b12522464464802d04b102261bb8019803e009400e8a0b009607fc5618089019633cc04180190ea6043c035856b125100660658025009655fc00c800f003e196400e40cb81122b0c00f8025003a282c02581ff0196051c3a9810f00d6063e2b5890c828f007c012804b0d4a2b0c00e81ff0e1a211c5e0848081970224561801f009607fc2b58089003e009400e8a0b009607fc06587530a9e043c222806b0e1a204c06f889504c6001c94480d119de1f9419c927881970224561801f004a007402586790d4a07fc386870510da211c0ed938f0ec20f04ad9839707aa1672044c01f004a007402586ab011208ec38683c08113032c025833d0e52007c39b8025003a282c38680df01122432065c04b068e0cf400f87370d561b945618025003a282c0ff87090e1a290c0cd80df0b22173c2f581e9012502de26f809c811306cc035401d809607fc00f82b109d2) (q (ReplayFast.packedGroup 6 0xd6c0038489116a22ec440886f063a189411183931755070e5f28be312fa2f9a077caeb17aa2f345e9834d1745024e0c487bb086e037c01f87fd000e10cca088a250f3656340778b9d25c61c445fd8bdb012606a421f83fb1841062621b80df007e1fec00384330046108442e877707ce2ed40e183ff17da2a6445c939103120fa457c41898b6a05940c4807900fe305452086d30a9e07620e1c03f000e008c0e0c3dd10b9055621c8d5d06f102562d485b515e5024e5e4806185022f6a01fc433007e2fbc030939b180a024c9658c03012a2e440d4815517c211440b58eb30a6630020aacbef03524b2c60187bb28221e6c5e88c01026f14cc3134095807e10cc04992cb180601845f789c7139210dc02e851b02de0b4c0f58bd1152e2ffc6ec8c0112fa1c442b54093807e018401183e9110d0186219803f17de2bbc2da8c0100c21eec9658c03065a244c7f8809317220b6499787f517c1024e01f8aef0b6a300421980612596300c19689172722244c9f793c90f76441c5128bd106f22f840b2809318121e1c69c83c700f208841118ba706fa02545ff81870dae1f4c7844095830a0c5c4be40938c0600fc3bb83e711322e9c1a68bfe80c300fc600860315de10cc5f789c7139210dc0118421181601845c881f302aa4c441ba8ff1110e08544898777079e0f641c98f9480c300fc01188870c4200fc600860315de271c4e4843700ba10cc3bb83e7174e0f745f083ff069a2ffc2a783cf14821b4c2e58bd1042a11e419285950b3e30f41ac82232a2a045c8fb403f807e10cc0308c6f034a10dc02e842101264e6c6fd85a9012a10cc0308093004604c61f4891c812700fc219806118de069421b805d08422d1c2da8093012b4b2c6fc8a7f1bed024e0308433168e16d401f802303e631bc0d2843700ba10847008df72bce29fc4228df91fe20f64098947280c3069c21b805d084201849cd83e90382024c53f85b30b5238fa049c43700ba070472f88451fe2108401f81a700c24e6c2198093259604dc1ed80948383108421b805d007e069c030939b0866024c965813707d218147188e2b0b6609ac42a8ff1272a244c31285351c3e173429783e91c622a4421992cb13ea008c1ed95c91b8a167caae93af077a55141cf83af0d9e15f46588f1d1b0904de63e818f18fe16a453f409380c24e6c0d3803f086e0174219802308420ac4049825f0bb603142d48ebd14fe14bc29b808d047e511425892bf2c5a173404b93b50546567c23e84e1009e0a0422a906481270fa4030c1a7007e10dc02e843308420184965809301de04dc4228ff10382070c2da95d328b229fc21c8d5d1b0d070e5af88cd16b107069978b571b8a5164a088d84826f01844fa87bb007e008c0f981a70c0a10dc02e84211cbe070c0e08a9116ae02f409b82d706521e044db857509e64ebca958fdd025103be219878f07ba5722049cc7d160208a463f4061807e008c0f981a7086e017421082bd00c2097c0778e5f16c221142da8ff114fe516404683d91079018615e803f086e0174219842100c221147f883dd01250af601f802303e6069c21b805d084231f45808c870b6a0fac1e88a7f18a60f6463f42b1807e3a1464340ef8fee0fac5af4093a65e024c077426ba65e3714a0885d51b0908a62da8a7e81df574c59e40619cbe0b9c5ab403f886600fc030939b1bf610dc02e802305a60fa46fa8dff123a15ec1e2408d9c761fdc71c403f80c205bc9cd817f086e017421982d303d602341f4851b053a0e6c1408e070fa2573c1d6839f22ae4534878803f228d023603082d3034e4e6c21b805d004610841f4825f0bb6031475e8537047d01862198061168e16d4302843700ba008c046891d144a15ec6db8df91bee0594299832d09da031495b89151bf6236cae289b6811b10cc0308b4714ea181421b805d08421ddc1f383dd19ae36dc0b28df7018a0d340468df51bf6172c52084a111d21e345064061857a0b6c0d38605086e0174210806113ea15ec51280ef1f2a24544308e5f03820b5c54881370f0218444db94d7273e09aa077c5b5034e181421b805d004610840778e5f14fe0c344248e391b8e4e4415892b9026e0ca471a40ef8c0a10847188dc51c5605941588535045204dc70f83290791018616d8319057a16d40d38605086e0174219802308422aac5548e471c66031472f8a7f108a212c4308e3b279221fc48a80ef1dbe3e5429b8e292b1e13c4b168cab0bce17e459395c32b3e1b9c3ea828117821be439b8dcf08f20b3c227924101120d6417d806121a50af618c82db0b6a181421b805d08420b9c425886110fe24547ca877700460af44148899061a387c29a8e2a857b0f9c3bb81a7086e01742108cef057a38cc1ac8281018a29fc29b82cf1c7638a437c83010bce4b9a18cc2db06320fae3dc87f70b6a069c302843700ba10847188e5f14fe21144308e39114a245476e8f951b1a14dcb168e2686330b6c2da81a70c0a10dc02e842107a20b9c43089151f2a0af61f38777086e0174219802308420fac53f82bd01da2b0c18c830d152a0f3a18cc37701da188418c42bd8eee008c4058a49057a361c52080ef1a8213c476f878d0bce13621f5c3e70eee188421b84331b0a03b41bb8ac315220f3c70f85351c560c66afd8ef90e563b7c18c858d0b3e164c593835108de) (ReplayFast.packedGroup 6 0x1b0c7dc8817122a14bc16c832d1a921d4454a871b2b850a3e0bd88e70f360b4c14742e781e609a4049803f0c46001c3868ec50ec61e040ea81411f72097c53c8533047e02343ce830084d3024c01f8007131e264c079815106f615ec5ac870d1d8a08a41fc8b570ec61dc42cb8b5b0ea21d342a786b3010e2d52079c381012700fc049841b0126001c02e803f0c46005c21382ed168e29dc51283f91b6e37dc6fd8165028229e46fa892f04d20fb2049c03f0c0a188c003809301e6258c7b1825f03aa05440a08a79047e07d40b288bd256e1d8c2998e6106020232134d46f092a248a0facdcf0fee37320a8cb5f0fee2d82079c03f01260bec0a880f308d21474b00859105cd05462da83dd007e06bc00383e70f82054406381f51c82362454d8dc919d20b9c0b282690b96388a0fac1af007e0f743e080c707ce001c0a0830b063207d47194319807e1ddc3eb86f9035e1f040638e6104521bfc003805d018a29e476c815705ce172c710921b154d07d60b2800719ca07d46c2430b94c237141738a790b96370a0fac1f515d10bee01f8093000e01744c789930eee054417387d716b62d5c2e586f9018a2d5424b85370a0e236c48a893a85e70ddc82342e7807e1ddc37f88e915810b6e1ac90aa8127001c02e803f0c46024c00b84271239024e049800700ba00fc3118017084e29dc53a87770fae08a440987051bf64e3c6fb8141148229e46fa4093800e017401f862301250b6600392b91b890b5e3dd82148127024c5a342d3807e191c10e870b1dd90a76a62829c84c714c4131426584ca110a167c03f09dd0af601f86fa836b14c40da42b1800e0efa151c25509f10a5e26b8836851717341de426b807e0db2077c37101dd08d6238965884670cf431b4229807e1c62061c03f0185085601f894e83c300fc1dc40f38cbe03ca0ecc02326a1071601f8296838700fc37041c1807e3a720cdc4e90465062601183a282e70934758413f8cb60e62096cd371a7d03be21a8d24812b519c2e890468127109c00b403f8842008c2198437007e024c6038bc717f202543dd80ef027e2e6c09687f5068a3c041af83e5176104b60118bf9180e2e6c21f81a9178e260c1e5835b05021c44393812d183d04fe07783e5004600fc04a9107130628941a280931762088c4188437178e10cc5fc828101de0fa46158c19259607ac1698c1f053a30440b985310d6e0e9a077c0950126008c01f8c1908662fe421b8bc7180e039c1a5842115ea03bc5cd81f3087e0bcc0b08bb10dde0d5c1ad8bd92596310c4ea8c1f18221e0c9d7843b136e3092077c093004600fc57a8095144a0d140b2813f275a008c01f8095144a0d140498165180e04fc61587870b7610dc5e3910713060d6c219815501ce0d2c2108489116a4f241e1837f01de26dc0c48555184906269658187183e4f14608413f812a024c011803f1832039c1a5882907c224bc1f38c1f184a30440f08bb0812b008c01f8093180e0254011803f012630b4603813f0ff230aa09fc093004600fc57a8189068a30b409f8437178e301c073834b08421ddc1f383cf176230441af807f046906260498023007e0704603413f8126008c01f8c07012a008c01f843701262f1c2198bf91306301c616844108422bd442e83e717620f741a28ae9279222d454c409587d22172049c007007e008c04a939b1c7a18242aa84331bfa069c21b805d1c5e031472f884510963fc446f813f1306062471b8093112e0b4c3da87b91906391499787f51b9506266fe92cb1df2391427586171a3504fe21b800700ba10cc01f80231bfa38bc72f884b11be21144528ff1018a02549cd8e3d0c12069c2108281027e39149658e3701260b4c2ea8c82812738dc7178429012504fe22b819a812b001c011803f01ce0d2c2108b5d012a04fc88389d519064ebc31989b71c7904fe09f8433007e008c0038dfd1c8a1ee430b8095034e10dc02e962d1c6e38bc3058e5f09da211448285551c7a0eb4194413f800e00fc0118e25000e00fc0118e4516ba10cc6fe843700ba04fc641931110a6218472f8e2e827f02541bb8023007e001c5ae84331bfa069c21b805d084203b47178e5f108a062409f8dca8313001c01f802308422d742198dfd034e10dc02e81c51c7a184404a80e706960a2c0bd846f0bfa0eaa09fc453027d0256011803f000e2d742198dfd086e0174073834b0842260c14080951c5e397c42288491fe222949c89459190628946e5844f07fa0dfc07789b7257238f2077c7d10e121c1418f4095804600fc4c18007086637f421b805d1c8a1ee422b84011c5d024e18692c2807f10cc01f80070ffa0624049809517f62f7c3bb83e907ce22641f08aed174a2fccab7834d17e10256219803f000e062404981550f7610dc06f87fd084202549cd83e9184e277c4ee8beb01de30c44ea8729173a4ebc0d4830b02d63acc5d9852f146d03be01f80070ffa02541f4939b184e16a40774095886600fc0038189012605543dd87fd084202544ef89dd17d62bdc2da816501de30c44ea8729173a4ebc0d486ef136e0d5c61390cf0ea103be01f80070ffa10cc0c4809302aa10dc06f842117b60d6c60d8489117621bc19692cb18410256219803f000e062404981550f7610dc06f84210eee0f9c9af889910520f84b24956f0e22025407782810386))))) (q (q (q (ReplayFast.packedGroup 6 0x37a14ec2a505390b5616a80de84670a9411945a1854a2aca0ccc2a50331167615295a484130a941044595854a23da097c12f01bd06260c480de84d709ac06f41ab8356037a14ac29501bd10ee21d80de83170a940c54593854a2cea2c0ceef01bd15ee15294ee8af30a945914575854a2b222b9c2a50fb90f0615283c08adb0a946f040ef81de037a2b5c2a51ab115661528b128aa70a9455f4539854a35a2296c2a5152d06b615281ac8a470a944994405854a10121b1c2a506c5145e15289f083cb0a940f2450f854a1742285c2a5197513e61528f2289ef0a943ff44f5854a1bca210c42101bd13be15286f489d30a944f344e5854a52da0cdc19b01bd100620080de89b30a9462044d7854a5732106c2a504191356152950a89770a94a7044b7854a537a25ac2a5106512a615293e0894351b406f4499854a310a172c2a505c9084e152821286c30a941b04493854a4be2248c2a51221123e152890e878b0f1406f42e385c6037a10bc21701bd0b8617080de85bb0b7406f42d185a2037a149c29301bd122615292a885230a4406f421f854a087a1b7c36f01bd035615280d485430a94150429f854a0a7a240c70b01bd034e06980de805300a406f447382d621a2238c2c321450c2e18582c105523e02237c5d116210c2e7c182b51fa90c0659283011e521dac155910b0ac648c2180c301061628b2234d28d239e0afc92b4211ab96084217ac2f522fa448415f915a81271bc41e140298052024a102c029040901de014807688af00a4247444f805212da223c0291485110e014884e888300a4a65443f80522622204c029081106260148188887b00a426a41ab805206aa21dc0290c1910de0148cb0886b00a4566443380524e3a218c02929810b3e01482ce885f00a442343f980520fe2212c0292b850e0e0148382857b00a415e44218052598a20fc0292c6d106e01485d2883300a44f4440f8052512a201c02928a11006014908087fb00a462e40b1805202c21fdc02910010fde01493ae83b700a40ed43eb805221b21f0c02927990566014815887b300a49e143d180524df21e7c02924350f1e01492d6878b00a438343c380521982015c02900550efea0c8630877b0ef48f382af24990ef616482b7236d0ee61dc91d1081e49621dcc3b905760b2493843b9a3ce0b0c8e243af85523eea1d6d27124b20b3483d43ab867208ea179c14b2bf2037c179829e874f31f40038b9481c7038caf78c868747218c21e439f85c24be21cdd1bb058e41ba18cc053128e0baa029c31900a50e661b4892d0d810e1e011934e8703007c4e3428f851e037a1bdc74702950d2e10081fd0a16156216cc7c12cc9055e16391b68053055c2bc802882af27d41c3409f88724c242c040298052124c32d865f0c96027c0ab89550b2e1eec2bf958d08720d2c16c8007003e29845498a8f13da05ac11342d98702277c3fe89c882af0e1c04fc0292bca15145158d0f0b920e640ab80290a8a027c06b837b13922a4c54d8a8f13da350c0a082d887330e0400389d6870f1f241c0c0290a923d9c1c04385850a214a1c0c491005257ec405815707020e141cc839b153e27b44e4846102c20e1a1cdc38113ea2aaa1ccc38113ea2aac1c08a9f0702264c1c28381092200a4afd880b02ae187475a89ed13922984230816b070f089c54943858702298c547438187021fec1a54381800e27d44f1437b9326001c4bb43798986401a17dc2fb01350dd6243801686e30dc46288d81089a35ea1b8c371089256421b8cc79089631ba1b6ce2f000e30621accdff000e2fea1a6ca13000e26d2192cc37000e2e2a18fccc1000e2e8a18ec24d20850c6e5e88c0b08c22e4218cc31905920b1c8204319a0620b34895430b8552409c2b1906686030b0415a91090ac6488a17dc57305522ab217ac2f505760b248b242f5a23a0b0c895400380062992178c2b524410bb681b9039057640c2175cfb329da0baa16cc80510a50a163618861037e13dc2fa4143834a4c94a39413b828604ec40342518ec6017210ed6551759086e62a838482e300fc008821b01a654e2068c0d102e23e8412a9128840f0ec4b0b4205a7864bc20e1cd03003e2eca0b8c0d104a2093c7d84153a02a4b4a0a6d647040a0e1a098c2c524ad024e17a82f1043a081a02ec93b259a336a00fc0932736007c0b88093000e04c40a682d900b9053617684e480bb00a40038093003e0a140988153035e2aa47208e3b029a070c7148e332ba201720a9c31b1c8d04c6311803f002e0a140b88093000e29d453b891d1bfe37ec28d80770af637d46fc8df70a6a237424b8152803f1fdc3f0809302e2188c0038131003e0a147678aa3177e01da00fc623012605c43f081310fee001c17d8285047e2efc34e801f12fa023217dc0070fee0a1471842e78862037a098c00702610b6634e8e00851f0deca32428587d2024a0c0cedb1d020602134c37b04d1078e01f8285002d0536767814c82e3188c049803f002e0a14762870d1972078c0b889f51029078e1f783db03c5054e0dd8f68829b1b3403bc0971abe17340b781eb11a60f940a9814d07b60a3c015842f00ed078e0f581e2851f1884ac989752a2909a636995e281e71e2c22e8e708127024c00382690b6a03cc17389f506f6441c2bd828f0f761c3476282150ec607542b4814111fa) (q (ReplayFast.packedGroup 6 0x8123b6c46f18490076019801c8ecf163c9e346bb815a0352011c0230c1e1aea36dc74725dd1ae62a684a68cf71d7461287fd1809195e1ac8427084630221c9c30d000e0e4a2ecc69507850ade3b386b9059a0adc834445389e61f5a11cc23907fe001c00f85ed1c8a114c2e4458b8eda47621fec67b07f912ee16c84bb13350de61bc858b200903361bc80cd0b174a64263929c86f30de480184c925350de62628378881b141c28484ed1c6a125c7104407880e17642c582cd0819101e32b84068d530b047c645f185860b347c145a38d523a7c75345238a46168c16082b52289168e7bd915a8a47368c81b42f18b460bc436d44118bfa17c42fb85eb0822148a092c1250e9d1db6908824324c11dae7ed82b91f0d1da600f8c048ecb270c225425995de007c5ae414784b2069c0a3425984b22e423b0c0070eba1ff4612415182a22d723aecc27000e38fa1afcbe104462f4210bc0d3042d06a6003835f03522ed23adce31000e306a27fc4ff19c91a661bb86988eb333ac0038bb08e7b15a496481be862f144418b8d9a8dc307f4100875e81870784061839c84b7096cad1463d800e4d0c9e98c6088d311a431e82c305764792366c6cd0dc11ce63aa87ef0ea11cce01f94f28e6314d429b8e048d771f6c27ac7c109e90abe49b86bb05920abc7f043d98b1e167c270892687a30f444dc83d90fd91cb62e5872c8e5f00fc795472d8f6651541f5424784a6091c7e94719800e1c4e46387128e2f001c389c38917691c3601f80168def179c37b470b8022087a19bc33719d506c637c81b0877b00fc1de4707807e3efa24ed1ab23ce09347e343af822218c2163c3af093a0b041638f1a8d1b1c0c346435380460d4a381c6f10dca1d7a09ec11125f50326420812280cb01940154037806e208c0648007027a26444c688028dfb22b421546fb84de167237ac0010dea3abc1548eaa8deb0ad41558f548de72d6c0038af28ddf0abc75143af875e1272373c6af058e431a366cea505560b0491842f18d9a0bc2370cea50552419a354d06b0d52422a36dc5a30d9a41d21d7ceab05763a8a0fbd23303ee495a1cdc39b056a0abc82a410f8ca60aec1d78fbc816f010ca9b810f016d1b3616082a920c91ab6356917a8d83132426290988d7f453c8bc82af224d1aee7dd82b71f8d1ae684f82b5249503d607a86ae8d631a14028821e8d5b3ea48a8903f055e282c894449f893e41ac166924c893f0adc15a90a282af127c0ab82b50d591abe80e9019055e4082356c2af20a105c6011860f02e10ef61de88ce86f70dec2b0449b8c1e126c68746a9855241ea0abc15720d51a8e15d91b082e305c43ed46a19f4a0abc7d0404990ea1b4c2a085cb1286012440995fe8d3f1514687469d8e4e1a1a1c2c1a5070a51ca34ccd350e99197e059818a8b071f6432f87d683a713b4299844901b615dc0e992cf0b06590a349c6f90369037e2b880de8ccb1e44332431b80e60c6a346d5190ebd19862988a66889f059442840938402024a225c7bb0ace2ef43c787b30e6e110e01f87d688831924221415582aa0ffa1d2c44f08810e269c581a884af036c1d241a98352095a179d5cf26b64e24251864705e5095e003896f0ff22e720d4c7f9000e06a45158c128353001c5948af70aa24bbc12b8c1b0896214c3618cdb0ec622fc1ac87b903520e2462a827518410e261ac800717b60e245b3444b800e2ca457b855125de095c0b0844d03921f84011963f26ca1a3406b835903461984610844b04ea07042f485f90d23582c9c24661800e306c24b84bd0a1a14c46ab837704f23b2c2439264874b0e94b1f465f8f7a10ba014c3c506de00a232dc5e91d1d19667108007181d194e7568fbc8c7f000431f82a9056e3d9231fcf55055a3dca0adc15b03c118ce3198fe88b37389c0038c1289531a942cd44578bce582a225c4a90ae2112c2a28201004630fc77284570ea112a631f82750a8a13bc29c858d0952041431844a98a8a09d431f80b3031612a220dc3fb0835112e13a863f0166151422584b503161d2a225c5450ae2112c17787548897008c22585710941112e31f80f90d6901ce003844b00e62f72325c5450a55085e10b898a88971124225833a8c7f09d42a295e51a1e14ac2c68723010302042b584668c7b18f4936463b8c7e192c31d8fbc8c970afc1618fbe8c7f3fbc7e382bb1ff918f616491c28c770b247f246378576477a319c2bb1f810bb615d91dc80c718cc17682c100c518ce176915b058e447230fc50f05dd187684f82c320f116d634285b48a5714ac294858d28690cde00f8ba682c7017c19b81628c230fec20e460d9812007c721460b800e2f52300c58f2c75024e34f80928bdf001c5d887fd176517b66e5801f17c1049625a81248bb731844738c6e8aef3fc4489885727760cb42bb8d0c84ef092c13b409d897a027220bc4c3007619a427e84168bab0f64189446582f611941eb40cf898619a406743718a6e14cc5b240e381c60dc22e9c711036910b63828446830313b442186f9030110ae21680070855174637882a08b9337f40038bf88b871224b158c068b77013402381228b6b19fc3a745a3a4a64214155922e895358d4254446f9aaa3012152c2a508dd0b661528d7082e30a9416c4095854a025206fc17101bd078e15281e284d309a406f42d385a6) (ReplayFast.packedGroup 6 0x83e01f875e841700fc7ce41f9807e4a2a0d4c03f24b1066e01f9000832700fc92b4173807e3e120b1c03f239d053e01f8fe4829b00fc20e4149807e105209dc03f247104c601f9232825700fc8f54127807e48d2092c03f243d040e01f8fd681eb0b04162800a81c717c47f740e1807e0384098908881c30b3430e40dda4da0b0484f40cf86821392050ce25003e2ffa042c1f300b501be003801f1c6d01a601f86af01ea0ad401f86e680bf00fc35f4001807e000432682b50ddd016e01f82ea80b30ac4071404199ae001c5d2403b9546001c4ee4037826a0f8201ac3c304261b8a019c7c3029d00c601f899b0ebe1a340568234805f00fc17f402d807e416c15c91ea803b1ca478e4017807e1d02006c03f0f6d002e01f802d00163ff40069287002e1e8c94684c5005e496c1bb826109c6007407d908d09fa387c0038c0c803b00fc016801d002e00bc92d83772aa24a5411d864f001a002c3d1826109c64a447fe9287251a13148728edf0a22105c6c9908d062a161c91b402f807e002c7fe800d250e1e8c00b8035091600b40ff801d06ae00bc872812300b600c4abf82f70ea20d1c19e927f246e1d7c24281f9014a08341b38401111a04ac4034031807e3ff402d8357250e4a3426280352522138c3a782552aa255e417b8347067a1ca440c927f246e33dc41580a505fa113406e402f807e0d5c3d1800b005a00741a4874f0f2200ba00bc03f0f2a00fc016806f21ca01640058ffd001a4a1c01a801d251a1314018925b0246049c00b875101a62ca431181ef2a020f048898033049e474c38083b31ede49fc94b83a1090a158c20a922d1bf500ce04283251042207c479888f0a76036c1b24031807e15c40058ffd001a4a1c94684c5005a01bc87280590916005c0698b290c4654041e09113211a13f405083c90a7a486447788ed0c7204ec01b400d807e002c7fe802d003a0034018929100760ddc2b8839f01f604548e990e5251a00cc129866b00b61324042882112161af434783c1047500ee0188755007e19d400640318f460034027867d0061003601f800b005a00743d1800d252219f4017837704c2003c018c0d3266500be01f87890292048a006c03f0d6600b400e800d21ca0d243a785710926145c0a5400d807e002c7fe928d09924234017802d003a035c02d81230ae2124c8e9814b04a619ac119808509ba4a52005c03f005a0074034803106ee045c086857102020034130811b0476560c005908d21ca4a54948928d0c8a144427c814b0922123c65e8417250e129c9998097098100c601f8031023245f2018c03f006200b403481ff003a4a343a786a52a2e55fc133928707761e5c846899b0f1213f401d80470b6a135c1d5814905260f0c0cd838f21ca1d5c095814d24e900c601f802d00d20074aa8833d0abe1e22016c03f241200c47fe855f007e48240188ffd005a4a1ca8b80412522496c1258697003a266c24983730f39010601f920900623ff40169287007e046c08b801701a60382016c03f241200c47fe802d0f1a00fc94880311ffa007492d824b0082439407b80ff020642343c48125251a033c27e800719c9010601f824b0cd21a5c105887112161af426187ac805b00fc90480311ffa01048e9802d24b61d7c4cd824301ee43942d08303045a083a016c03f0f464a340188ffd06ee045c08681010e7e423400b90e5252a13f40168316808300fc3d1920900623ff4020855f2119010601f928d09fa034c1e4803f07660ec455c9296806300fc00e803104920914126925b23a64a442b88a190e920ecc2498017211a4a3494b92870c4613f43399218806300fc0188041097a017c9438163252213243d641638f46034c955405f807e13143d64031807e00cc01891d30762444a020c03f00be0214410890b00824a440c9817323a6199c1d99296808300fc02f8085103e223c41088f3003a1e8c94680170c4614f402082970cfe4a1c27e908d041228647b7925b246e0be41b240d3807e058a020c03f0f46034c0208163a5de005a069c03f003a1b4c00b871919c5010601f91d300be021440d885f10324c6c0b1804101a6198ca984163807e007439f8017252a2ca434d83ed077608aa069c03f23a6017c042881b10be266c02080d3041e4ccc9434041807e017c042881f111e007492d875f1336058c94a87030976135400b888305ee06a41b4401d807e09041be879323a6266c00e92910da21b5c3d1930b251a4a1c33b804105463ff4262878b01f2439402d82108f1700fc8be42a3807e0df43c9878a803b00fc1be87931336157c01f86b30f5643941be879313361d7c056925b1ffa09f400e8361252a0a8c94387af809e035200ec03f0f56439402d879323a6090400e87ad8f2a4a323d5c03f06fa1e4c3c8899a8f4700fc3ca479da1ca03fc8be4797807e157a3c9c03f0f261e562a880168f2709c49ac42fd85fa1e4a260c4d309811e4e1b495432af11e4607c917c8f1b045c8be478b8abe266a260c03f098118b631481130c591df60e287968d4700fca7c82a90d450ba601f82e88eeb0df40868a190926138a3b9d0152b750bee01f82fa8edf00fc73e4053807e014a17ac03f05e9195601f8d32878f0e7432a82a0835f00fc1e38415035e11fa0e6c0db03991bc63fe85c881531b240ed4065808602a403242058de2))) (q (ReplayFast.packedGroup 6 0x1d32067c78701ce0d1c1b685b7000e3094114870d084630fc5b387630ee2336c2cb86c312b21e9ca8e86b3008221943a6407b809201ec0038061019e11b40af846b0afe0cc417387110e4e119c3b18c1f184a23ec1b6415f80f61ff403040cf80f601844b786f080f701240678bef003e172446381ef262628940ec8359124201ec6fc8db70ec62d1c035829b1bed033e4a080ce80df01bc60140cf96062ccc23682ff0e2a0cc410280f9020e120425f8739062d028608982f480c3001c0248061014230ac1a986f903de4c4c0f6807b1836308438881b5184d028646389410a2e1722030c00700920184050835908da15fc60d87110e4e21da050c007009225041f483dd02be20a41f38aed17be55bc398964100810186883852300921eec0038bdb00760fbc1a382cf1836309c29b805d0ec6110c5b384530d0e0fdca95806106b6033c91240498092070c0508049000e272c15e8c1482db108c38640a180920e240e1804981422d545948048814301241418bff009202843e083870ec608549e9816c814337d4024828317fe05042d780a1042a05b422a8908842b25bc02440a18092183c51780491b0605b4594821480932ffc5468049014205b410e859b0b6608fc6e1816b0fee38a41888d830e5235743438439003a14bc495431180922ffc050816d043a166c11f8dc30fee38a40d28a8d0c825894671885527220d1c71192b907ca2d5211fc23f1b0601245ff821d0b3602840b687f71c521e6c0d287bb25c6387c32c83930c4d08fe024821d0b361fdca088e28843b08746e180a102da08fc6c1845b07d22d545ff8a8d01724d9c711421d843a08fe1f4823e843b08740248bff014205b40d28a8d074602e471183e316aa51cc0a0948d0f89085611f82151bea1f043078bff16aa09043b193d3050508565ff8b55047e08545aa8bff1c52510c141c8111c4508563dd81d90ec64f4c10a423f96aa2ffc02480a102da08fc6fa82830b361fdc71487bb2822370c22888c3042b0854711428383c61dea11fc0a102da01245aa8bff151a220c714823f0812387c1ee8e231b860504693421d97fe2a344738df50e1a109c29e41c380921ff43fd870d0386001c4e58c150b362fc4211853c838701243fe87fb000e272c60a859b0ace1e3c1148418809313a47124041843a0124003889500920874020831f062217ba020c041064a01240038bab043a1d640e985ef10522eb2020c049043a1d641a6870d0ffa070c29e894108460102024c21d00922c345d38337186e06943ac834d05060e643dd8229099a56345e08596899b0b3c21c8229068e33a42d48ce5198230dc666847702d628d44b482272a8a165c67184f10ba90e6610e804907322c32141c28307330fa44864283a8220d1c3948d5d199a33a4343843902d6433c00e4049843a0cdc61b8ba70eb20d3402481a5121a0d1c6728ce902825234a39817f88720b3a024c21d174e1d641a6817f19ca02e40248ce91dae338a0bfc21d2a8a08743ac8337186e2e9c6738a5b087205fc6718ce512fa1c44141880882ff087419b8c37174e1d6496389131fe22b1c18f817f03e612f43d083770a9e1b4c8c9839922c1087610e80070c1e13349f98b0c899b08740038ce50c1e146c4b78c37034a28ac2a8938519c64bbc2d38ce90282125ca219013099a335a28dc21d000e33bc1a682bc80ef146c03b421d974e08743898bb2843b2e9c38b8bab14562ea41a681d906a60d1c343869d0ec608745d74501916210aa0c9c193029e131411540fd846614040b94083810603f41b245579b16007c5e840438086011c18b406383e6018a12ac15d04aa1324087803c85b30c5c16c820e8a7b30fc2b384428a77155c44c45238c46145e38684230ef50386600801f06d9037607080dd0015056e1d4814c804f07cc26e40158f76080c00a802703fa00ec1f48777042a056a27ed34316b90816587846d040a25fa191c4fd03760c8a27cd599088513a60038c1085f705bc296403f94160bea01ec03f0079114e01f8452880f00fc203437b807e0dea26ec03f0a45085e01f8216898300fc37a44bb807e168a253c03f0dc10fc601f83f0894300fc3464491807e194a087c03f021d0b1e01f82c6856f00fc15b41f7807e07da247c03f0d99122e01f8a56890b00fc3814157807e055a031c03f00c511a601f863e809300fc02442af807e0aba179c03f05e5113601f863a883b00fc3564029807e00a220bc03f0cb5105601f8610881f00fc2c142a5807e0a92201c03f0ab10c0601f830085e300fc1784401807e11a21fcc03f28fd0a3e01f828e87c300fc250419f807e067a1bac03f06e90ee601f83b8875b00fc1d64319807e0c621a5c03f0695025601f8094877700fc7304083807e020a1d5c03f0ac9026e01f809a873f00fc3cf438f807e3b8a1b9c03f1d1104b601f812c86d300fc7604367807e51f21b2c03f0f11057601f815c86af00fc65c419d807e06721a3c03f07f10c5e01f899a860700fcb2642ff807e5802063c03f018d0bf601f840e85f300fca9442eb807e13a2158c03f08050a8e01f93ea852f00fcaf04267807e3b2a130c03f2a11095601f950c849f00fc78a424b807e50ea122c03f0ac1090e01f908a848300fc3ec4235807e421a119c03f1fed08b601f9230845700fc92a4211807e47320a5c03f0295) (q (ReplayFast.packedGroup 6 0x21651581cb07d203840fe8201038e15cc04241cb987e09a2070c6d30b961ddc397822911d210b203dc0e100f601220e3c38101cd06c604b8048830b1be42e941698ce2221c7b1891d03c6190a0afc66d16cd049612a84e30091033e5fa80071bf103062d8860326ed029e2f381c68077039c3fd89e0804b03040038025019e00ecaf281248077009406780c1007619c497182b10b3e179ca0d4025814e03040038bdb02be0c2401281d30eb5057e2a8816902be1c4405380c1000e2f6c012844901b61d6ca4288eb10b658fc1448af682d34bbc3ae815f0e22029c060800717b6009422480db039214343ad84ed0a62012459485c515ee05842d7963f10aa215c9c893bb141e147c25684e1276a139c67092ec82bf029c060800717b6009406d875b25de13b43ae8607145601242578531030a125c2d588e311ca236c46885030362132a012c50d014e03040038b9d02be00940308a2b014e0304003815f173a14340128711007605a43868b0f0d0e195c0c1c5710ea105a605380c1000e057c5ce850d004a153c030415f8182001c5ce815f02d2153c0608007173a057c18481830eb614cc1c8803b01820d64386837508462d9c11487710b2e15c493741838182057c338416981820184338415f8182001c5ce8a2b00c20492060c15f018232142a8860c8183030406780a71b1a036c0af852f181215442a7830900921d6c30285b10bc206120afc0c1019e029c6c6815f1c8e05a4184860d190a1774299875a82d305a44b78c8482d3183c05380c102be391c0678d8d1812069451f88530d860a2497793bf16be1d740248bb90eb5057e0af81678c1e4efc048415f8182033c0538d8d18120c243068c8501b6057c6e696250aee1d6a0afc7bb0e1a239cac6871b02bd03060b38547018230240b48c85034a18641448b5f0eb6060c42986c3050a15a43da8763070d060e60480a71b1a5894a3994591b9a11841ac88e71c8d059e060818302d2321460483090e1a15240b380490eb6070ea0e891511b629e402e849703761d8c27c40c182d2321406080490a86059a060c75d01824e6c5af40c1830605a464280a71b1a30240608e4708c2296cade8308818316e40c18169190a029c6c68c092b7a0c2430289670181060e0c1852f02d232140538d8d18120a249778b5f0eba05042d786092bca391c23094730396050c3ad88530d860c8a0c1c18300920c2429b875a830714bc0b48167190905a6989860c82cf059c515830882cf12c401d81672836179c15841678c4607242789445014e00ec386815f0f82059c61f829f038217ec21e839e82cf110c2de85e70879057e01d86570ae230fc6a48145884a110a060ca3506b2239c6e640a78182029c01d860f05f904961c48c2e819f30840038e388183029c51580490eb60ddc2a88b2925de09e413a875d018239cc1c48e388183125c29882670302499424380cf1811029e06080a70cae1c3206ccc3f01b1029e060803b187e029c06cc72928224b6c88382fd28ee00cc3cc85e704960f0c14983d0814f110c3b1837701820d6401d8671110e2a94550860d1c86391c06c8c850c2618143dc845904521e043b88e3f1a6a15543a8852f283a3acc7dc89130b0a05a40b381451fe23f0c48281d10fd21b7c0538515100e38e4246854101df017402440c181de0494060815f1c86220c7b18e3f0b5238c47238c090c1a32140d2870d05820b0c76c8e390e560864a0e8fe3122605047f88b5f1f9e08fa0afc0c102be3424642415f818230240d28e310aa22ca49778b5f04ea38fc71c814102560812092c125000e220c72381d9043a060c1bb8e3102be1544642916124de07c45af8617000e1f943f192ef070a38fa0c1c125000e18346428e43043a07644418e47030607cc0e1823f87b637320e1c0070c1a32140d28e431c8e117c0b58eb30385060e1bb81a50c0a001c8b091671de615242a78e311c7201242d884af0c4a1c3c4898dcd2cba118c3f3915c81df29740c182e701de0ea420b421d824a001c0ec821d1c8638c410cc52f0a6614dc10c421d824a001c7188a2b009214c413a8e38843338e47ae804883b3076401d871f0e4a183c10ac425081d0816515804883db1f042de41d9824a001c0ec872b1c71076609280070c1a32147218711110638c44be853300920ddc2a7916103e60f6c6e6816b000e391c22f81a51c863acc52d815103874e6c3ae415f9a12183209dc5350091049660480c1800e220c61783890ce1024616b95e50122231c0308049165207542aa8125190a31f463f80c116021854257813b0bea069c47a83df0bb5049659481a5024a04ec0c882bc82772ca40958141131e0af2095c4970a6216ac8098181018a15c2092d5e51c563a4c5ac40cf82822d7a048c9c70579020e1f781fd026608641d083b304e20a0421b808309ca049409d83050255020e3a7808301220d8c203407b8852125c3b4406192de289488387bb00f60fbc06780610c1a00542ab85ed177a14f42b384b705020f9c2298ab50081033e16b80cf003e1e8402481c302be19ea0e1c0cf0ffa03820afc7fd003e271c0af87110e421c6c393842500de1a4c221415f803e271c34382510885033e02485b7144a01ec073834506da0d1c3c380cf180e38f43868427045230fc5b387630ee2336c2cb86c312b25474675886511c2) (ReplayFast.packedGroup 6 0x59e0af85371305057e3058d8482a7100415f84c5042105261e681e08277131c1154137805e010201ec4e3007a0122052c6c90785028e0518493014a0454086811109c6012409b813b098a462a09dc0a5022a04448c94137814a04340888fb0814b0e8405290a30146124c84c908307620ecc81790a71ab613ec09d40a5814a41ac1bb8342814b090c051849304fe127c2418f8b026e427427180a48277427409bc11d207d0296360804881470b8409b82e105a241ac17190a304860294051908307ea1bf431a40a385c204ec82e836f05c6428c12182d120d6028c1218e9707aa19443558237214a006c6a8839d10f20fbc280413b85a20b84835824302920b44170906b05c6428c36e813b128a04de09b90228147424c1f986fd050e028c8528349204505261fa83a1210504ee43c88b10856090a09bc105207d04be263804881bf091414b82c7033102fe1f6826f04e200f205ec5c50091027e63f8007172d0226473808902ce1e6c96d92e318062a5409780ce8113059c3cd92db0e222894a0887bb013e051c16b813701120c3c4f58b9118de16cc196897d122a037c0244089a82228943dd82d7028e027c09b8089180e16cc30180bc8113504451287bb05ae051c04f81370272022405f898281130b5ca088a250f76051c04f81370f36036c09d808901ce1724a0980df10a504ee286830d0c4d04de3cd8c7d1b0a30047178139011204ec3b940bf8b6602f2044c623039202243cd80bf0322239c96d8df7025f078c114815e817f04bc0d286050b6602fca0880bc825f1c9c41795db0add02fe2a78623152a239c06781e3017d037e2a788611cbe02fe2b8858103ad02f60e4879b065a14cc48993ef11ce1eec96d809f02a502669f7853301b64ad468693f50a2502263cd8c012822239c3dd92e317a2051c09b8c0280ef01dc030403392ae00942d9803301070a5411489690b2e15cc1a54033804a153c3a987510d660c4c3c187c70f4e1d8c343839f018d00762a78a7508ee0ddc0198b3f085e007203bd3a9029211b40b6807717de007c6fe407782da052405e80bf01321b5c1be93a9180e11d42ab85ed038e11b421c807716ba0f9c01280df113e0224110812f04fa170c04140dfa752071c03b946f092a1b0c2fa82d703a902fe0b693a9029211d405f40bd829211d40b680bd275202fe0e3807707da1b4c44c878f0b960e2c29d87790e5a193c21f40bd803e05b405e83e7181102f6a37837d275205b40e3814908ea11b42d98077017a037c16981de817b51bc24a809906fa007c9d4854f093202fc60083210246180c03780bd065a14cc28c891482db052423a846d0306001c5ef93a902da001c4df82468307001c0a4847508da060c0ec819d1386091a0cec571042e091c020820303fe08041ae82230339091e2b882d30a9e075a10bc57105a6037ca3781df85aa4cca0ecc57105a6153c4dd81d7987e057c3a8418388da001c0c181d70ffa00942e5876483af4ea40b64183a7521224386414982924ea407382ce829305243fe93030049052631181c7059d03de578800716ad03ae61180071c75039613d83ec8103039439180eb04ea57942a2869f0b1a0202072c0f70a8a03942f38529065e03942f38545077d039607b854501d609d4072814909de060a0a4c5250a521634315810501f20c5a075c0e501ee083c0a5811128f5039630780e503fa03dc2a284431dca1a2421a40e582920394075804d01a903ae0a480eb01ee15140bc837d02020414249853f0c5601242c681d7257e0b920ebc03d056e127c26184c90ed6403a0bcc74f096a0d920a4c54501ee18a42c680a70a4d03ae07581490bf217cc9df867f0a8a34f40fe861b1dbe1b641be82730b76048c2bd81888293151434840eba77e19fc2a28d3d03fa03dc0a4871d0e7e1fbc290862f01d603e41b284b507a6085c20d41498a8a03dc3a881050c5d03de2a280f70e6e14ac0788148821f12440878707054e040a0a4c54501ee1cdc0a4852b02f2077caf2847d187e1f04687865f0b1a14942fd81c082f3183c2a286290b1a57ec07b87370a8a18a42c685250bf617e42c4817903b23a2a0bcc0f70e6e1514314858d0a4a17e42c481490a561d14af2861b02f24c4c07c805905e230fa07bc54501ee1cec2958105029318c4317858d149503de30780f7048e08640a485450ea614fc97795cf2bca18a42c681d704964c4c23e847f07660e5a125c54501ee14fc97795cf0ea618a42c68c3f0ad6049210cc1ff03fa08fa0ebc7230dca08620a4c5450ea61c8c37280f70a7e4bbcae7804906f2052430786290b1a075c17f8219878a0f0c2b586850249075e12395e5262601620a4c60f0a8a1d4c31786290b1a16440a481d72966149a0ebc55b0cba1924391861b0a42075c0ed85fe8293151407b853f25de573c0248379048e579402c8219072a0522123c377286d08fe49f827d008108761ca841481ef03dc2a2821d0d0a1a04240823f0a5604043a9423f8e76091413083730ad61e946b08024843b151410e81fd09061d4c3728723078607f43de860f084a090210ec27528f603fc08b864b1dbe0d2c12286e5078608662ad81d98c3630fc307819881ef151407b810b0c62115c31741d383e60bd20e8c38f07e20744164824683a30fc41c7849d059a0c747bf40a9894e02a20e5c37b049d)))) (q (q (ReplayFast.packedGroup 6 0x1043dd8453002e159c01284730af9008e22d885510ae4e54442857d05b60094388964a802f035c06d8c030e4e2d344ae400d8aa22ca4001837d1ece0fb2001c37d008200041bb857100062ca440885510102003435a83dd1a1e28ac08b8111004a169c02482f9002e001c1c48c97173e30a40d080eb15f205840d9401780d6005c18d8aef17223004601825717a1005e00b83a716ae38ac0d2815f00fe073200bc0c5092e3e1c84b807f0a622d62006c0030002239c1bb83cb0e760d4a001c00106ee15c400188e707ba009438683cb178208a40448597000e108c4e1400387b600bc00380010ae20f74012816902a23c6412f80c51a3a0c3c3fb833a8003000c0008732800700041be800303de07ac0888117020a15c40a5800b06ee1cbc1f68cb709ee170c00f888680030df400181eb020a0ddc2b8873b0e8a000410084e5196e16541f687770dfe199421740018e8a1cec2b88003022e002c1be804103de0474082800103fa124c2718049002e003435b80250e8a124c271806106ee00f42f5802307ba07a41d0841708f1003605182b5001a43549248511249d00f624983b309c60184024800b04821f042e1801f02ea033423c802f87ba221a00bcedf154e179c374821480031d1439d85710006045c00581ef02220414310837706fa01a41cd800102ae072c288800d126232ac4ae81dd009216342cf816709920cd4025400d820601bc21187fb019e25fc075400386ee15c41be8003001a1cec3a2874712e2005c017810d01f6002c02086a100be00f4129841c807b42b4896911b0a220c54016402f802e000c02d8570802f00343a3800306ee15c432f8cf3002e0482006c0030ae2003407d8052801b15c41bb802f053a0144001837d008200f465b859500da014c1be832b0e9600341f6406d8ae204543a4811b03a1014629681ad02f611e201ecd1705f500be00186550ae1000e1be8571092600bc08a8a0b14323dbc3ba8003009100be1d984430ae200bc080810906fa124c3a2952d09c6012401e804107d2014201ec3a1005e0404084857106fa124c3a284e3009254b4020803d07ba014601286b7083900f61d98101021215c41be84930e8a138c03080490d0a54b439d81fd06ee564c1f68ba10cca06bc11c847906f100be39987470906048200bc101021a1d142b8837d002e05bc0bd83ed00471ddc510401783ce3cdc18c400fa4ca131c935400b805e005c007800b1432008a005c02f002e003c0058023822a00f2005c00b002e00bc088837700460df42c386470c9e003436c92fb0e19002e011800a805b2f5c0038d86801700b400b800f005e002c15782b30e1a014403680490b8a0eba028c70d00a2026e2a5804880a31d240ce402d802e003c0178707042200b43a48163098a1c3409e8048805b003c10880230e0e00f41de84c7016a012200bc0170046052c017837702e21c32011c00f004600ba00bc00f005e005c011c74701f9005e00780170f4600f200bc67f005e09b410f8011004600bc028800f0016034c00b800b0cde1d2415b84fb0e1a188c90c40178016026c0168051005e049c126801681a708d415c822c802f005c020409b805e0b7c0698129023a026a093c1270572090a094c02f001e00f41bb84d881a700bc1bb802f001e136406940fd8e8a00f2028c02f00a21d14028802f001e034e3a3803c80a300bc0b9800b05961c1c00780fd04661c341db80d304da19fc10f80510792082c2b183b30335034e386800f0aa200f2007c70d005e0df400780d30926052c1bb817081a71544027811125f6134c25240578c1e16f2007c02f06ee1d1c3a2816d00ae573c75b800f0e1a1714255825d047502fe0ed857a80af1b6c386402f80ae00bc05f8eb901a6015c01780bf016a1112081ce37000e307a05fc0570e1a154401e856d00ae1c342a8802f007a15cc05f8049020604a436486a5026d04a633c86eb188e02b401a41038326043c0ae806d098a0a9c10840b189ea16f203ac259160100be3d1875100ae02c4107807506c200bc081946f0081040e05687ae816301d43d180570162061c24940b1807a51bc10640758f46002c02b804900ea013441b8193055a1aec036810280eb012402b844d080202c42648075077102c6226800b02a6064a036c22d098a04c202bc70d0aa202fc024806d00ae002c0cc80dd03261314162823480db015c18b80550d1601b435c870c80db01b402b83170926048c36b817880db015c41b831680af015c122806d106e01b40248057016212ec09d8129098e053a036c06d016b153438640b18e8601b60368057048a1a141a580b1016a05640ed81a98d8e01220acc1f7032604a4262814f82e60aac0814129846a0aac11640b580ae091438683b3070d02c60368057048a09c4249406d8246015c12286850982122c1a5803d00aa20dc9ad87670b7e12ac03681db065202c40ac80b50ef9015e02b87a301d3048c25a875280af015c02480bf94561c3202bc0570e86048a02bc05701661c3425e881105e5015e3a181290cbe03c4074833f0166143c285834b13f613d4386838709363d9c0f88d0f076a10441fd8601017e015a011c0230e1904ee0a7813b0351067609384c7045906660a782c502e506461d9820682db05b401e83f10e1a4bbc9ad41839d6e00440c5416d86fa010201fc03f0edd) (q (ReplayFast.packedGroup 6 0x1f040a88141007a06f402d83f908720d040a188350306320ca37846507d9016e61f80170e6e007412f8887018a1c24338801f1c8a05a478c802500ba102c1ca838d1a6a372c27e883d09aa11743d29092807b3a2c0a6843906fe0e346e592b902ca50aa018c4b1276e14e41e783950299007e00e870d02d23c64338802500ba221c00b825f0f82007c02d8049007a14cc046962d288a13c40188723028a30fc0c581c1084a0e7a01ec70d003a097c44381691e3200943fb8671003e0cec02d8049034a16b409c805d0c4a244c48a822900be110c0538771087a38ec04c883d1a6a00f202fc01d110e009438681691e3216b400b81390fee19c400f833b0c4a245446d886104be016c02481a500ba1be461f80c51db23f8c0df85070a1202340a884950ac613ac21e84b10a82350409a85cd21420194270405b8a6e070a01ec3770a9e58b43a88e3b0df23bc461f4031807a00943fb801d0ce2221c00f833b02d23c642d6825f006220f201ec03d00920004019403d803a19c444381691e32097c53c814107b60542019c01d0ce2009402e854f0ea21d4c3828bc1083d00c60d287f703ea00f40b58a350c82089c2978cef00920004a4a401d802e0b5c4738883004a000403b801d006216cc02f8069006627ac0358c808067239c0128883000201dc2d9806900da0c4c2cf8d2b0872016c01989c718061a1c053941a80db000416b8a5f1b9201ae34384430ea21d8c2a780ee806706940b58ff3044e3fc4019804880d32a446e283a718023614343828d1469017e000808280b705ac2d9832d12263fc44598bd1149205fca04403191ce01dc000836d1906372c3c3816b01060b5c71e8a9d00021a1c3a884430a92153c3b1805b1c6d007600b88e7004a01dc00082d7000e1d843fe822912d2276460c8be91736165c3c3816b0d0e1d4422185490a9e1d8c02d8102802f005c16b80310e1a4b2c01285c30ffa022403b8147003a109c6028c01180605545f08a391721007600b80250e1a00c42e187fd011201dc11492cb05ae2fbc067805f1bf637dc21895d1003a012202fca811d9229d200bc017006330fc399805f00d2036461f80010062128403b83ca80d307f4100828e80bf009461f84430ce2247402e800100be15246a487510e3a109202fc25f000230fc2218771045205a478c80250ce201743b1805f107a108469a86b30ea2153c0248087011a38da02fc887034e05a478c8671004a017c3fb801f011a0cec06d85772825017e7228e370f0a1ee410d401586ee30fc09986c9002a109202ecaa90fee2a7202dc07d0091015e39b838280a7162c13b887c80a300e4240820e8097187c38582ee807719e4362803787d610cc2ec402f8952528a016c20f0e6e1b1433c81c500460fac1c1843307861a542ad83dd04ca0d441a780ed08f5008e382820e802b083c0048292801b10945b34009862e0024006844c80130c5c050807900160c5c10780ad01aa013c004801504261b8c20084c50092138c36780930ea100561078317015a17443a8807900160c5c10780ad01aa013c00484f5002a015c16c864f0c8e1014089854f0092131c1dc86d907ca100c0e98327002f221c33881e3123900560568777042615d40f083dd078d003608582f480130a8c16182a305764782001c4bd072614c408140018012005c003800d002a00043fe89d88003003400b8007001200541be80410452000c00083770ae213cc22982cf014e1dc421c84770b2e4b6c2cf941b0ffa0c3c4c183451ba2008cb3a4009802e0034001800106fa00b4003804106ee00bc0738983068a30b40b587f912d6009445180e107d20024024885115e900be1bb847f000e221c1bb8073000e1ddc39783e907761cec3a2874703e600ec6b0918501c21fec29281fa805b000400b800d061e1fec19d4017801a000c1be80410002005c1878c6118fa00b419d87f7190a02141f4804901962c02016c001001a005c187857100061c345c8842718de3d8c0c785a9045231f406289eb09e6114c4b480a70ec6165c31e805d25b601d4024858f0b3e153c04b895509c2012c04f401786fa15c4001800d0e1a010400b8427034a08a401782d7002a00b46db83451b8a297c6e489690b66031427984530b2e029c1b3876325b6175402e873d0b1e167c37b829900922cf4a0d80370a9e371c270804b8a661254282402d805a0056012801509e61cba016c16b045206941bb8641149235ec4c1815f09e60b3c4b485b3014e10e42cb892b0a5e14cc1d2802c805f0ddc001804b007a000423f80170ae20df4017810501f6564c89c903b018a13fa025c04b00060ddc2b8800d0e1a005c0d284271b6e0d146e28d731b9e3d8c68a8dc9291a05040fa83e91679012e00183770ae200343868017084e035c0258db7068a35cc52f80db1b8e3b7c0fa872f0dfe10ba025c0d700060ddc017803d88b63f446c7402f82d6000c1bb800108fe0df40068017034a01040e7885527224e5401780250afa20f2017c00d06fa010400080850eee1cbc02483e907761cec3a3844f03e603dc2948b5d06e2461200bc00d00060df4020800106ee301c4e38bd106be2f84600845b002e11fc60587f7005e009406d80b9010a300c602804905f202bc24b920e805f1fdcb3a80251fe2021448980c10091005e1bb8bd100062f8422d89c706fa) (ReplayFast.packedGroup 6 0xcc00080210006186c0f88a2b270a34f404085d70b121a9400580ff09ae210412280df045e0252005c011000628ac01981f1000a2044ae7874300920104382800f0002048c00580b3003a0a82005c00b091e0c2c03f86f3092e03da00ec003001e000445f801d0766091200ec011000602040108001000a1d0c0078123006607c49c287c11f3252b469e8a2b0bae1a942c885890cf2249c30d8ee108260f5c1f6400f80420044002800f03fa282c00bc7050d920852007c1c5000200440028033022603e40078737003e1114024810b001600842b9801d0d4a1b243438003008207bc3168589002e1f0405594ad0046022c679402382ba043c0968369098a09248e04017988e00bc00b401d8ae6004401087050429003e0408002800b0044019801d0226042c0028445009e1a0c4bd81970b3212cc2b98021017d0016019801d0216002c08980110002138c024800f0552008c01382010009009e58e84c309923f6a011c00b0002003c15484e300920bac0029249248a13147ef40058002008405686eb19e613d40028241141610941188f08801f138c0248023004e003c7f54027898613247f4402389c6008c024400589c601240058005006a009c2628fed05763f12013c63724cd001627180490016001401384c905da003a013c6330015001626184c70009007600180110002007412286eb04c2008406f834b0aa23d9c01287a50ea60dcc3928424803b000c51580010092000c013800b0aa203a441b801d0975009e00886850df5007600e84c3091d008e9358fed098a499a00fc021004500460108023000200c418b84430d120d940198021009220dc00f8027005a00ec01b821f00220a9201dc02103d900de01085bd00020c5c34480a8804f130c26380dd0232009c0054031804200c40008033022600841078469009a07142bd87bf0f7a000425387550cfe02941064035a3c60aec93540338d6a000a018c0ad016100760058031003a0ad458e403183f2427415a924880474efc001401f803e008c07a822a805b0eb407a84710485009e07185f10d51008e00f80f5059a49a2010c60f0005007e83b909b058608d200ed0971f124274271812e80370a4c0114009808e006c01083b3076204fc2fe81768007000c004801f0f82009c3828709003a0e7c47480c7006d009e3978002803f000c39780030eee002400188e9003e1c2461f83e707ba082400f8c470e121c1461f80090002000c38685730896111c11c802d08f21a8a00fc0090002000c3bd834b0e5e1c14384801f086600743d988e914821b543a181db085e11041f48245012a018c0f280c8803f000c000834b00121c143848433003a00ec3d9401d8eee000a00bc05908fa1a8a004c0090006172c2e095cf0e1230fc2e7858d00020f9c0208017078208241ee87b1016e08fc11e84a90226034200bc58f002e27540018777073e0f9c0048709187e173c000801d003e07cc031859d00960f7408f87c107420c0a00fc01700061ddc1cf83e700121c243828c3f0b96173c2c880010a3a4ee4150804b067221043d8823e803b163c00b89d500061ddc1f380090b961704ae78c3f0b9e1644000870d004e0914247851d0d6201ec2448301000e11ba00bc00307ce00243848c3f0b96173c000801703e600741a5803100c2007a018c3e70e121c1461f883b0b26062c1ee803b1082165411f401f8006002461f870907ce1ddc00b801d0b9e07cc2e585c12b9e00043868245091e1ac403d8301000e1db200ec5cb0b82573c0008113021633cc10487b10249005e00183e700121c243828c3f0b9e1644000801d11a60a7c00b84dc803b005c031859309b9005e679803e80130ba4001c025003a19c400b805d04be00c40248033000606ac0188049002e007412f8033000614bc00086710e1a05a400f842905f2009402e8887018a002483b848f05760b0c826909b006a03c432f40358452000437d8122801314bc000800922be042c07c8fe91dbe1324933805b0e6e1c14217895d084a0cca004c22900021f0415d82a9058600f400491b3224a1c1405680f91dbe00d201ec57507823dbc02692470af208741e784b88067000400e86710e1a05a400f803108520be40248e451e32221c09c802504be00cc062803d00be38dc2a4926505760aa48ee8f6f2485017e2aa8263258606043f188d9036e225a01ec0c50002012430b85550e1a425c83b8549058638dc20681b50cc213b446c87e3036e2412019c01d0ce2005c3868169003e00c402480251e32221c02e825f007a06ec0dc812b006500f6018801d02d23c6400b825f05ce1d8c338801f085200942d6805d0a0a00ce0d58e36806300042a780332bc61d4c01e80308067153c0008229003a19c4012805d002e1f0436386d700b630fc01e8737085e00cc34a83ed012e154c1ec81eb032a017a02dc2290f82110c1ab87510ee20f0c049815b090900f600e8c3f0ce2009402e8705084a1b1c2598763002e097c44380c5003e39143c281691e321f04000828b09522cfc3a98151107a1c8c353873d0ad238dc0d185df034a23d401e8c831f86016c23280f30bd9017e1d586e28063005c3e0801d0ce2009402e8c3f0e120e7c1dd80310e6e017c2e680970ece12ac34a842e80bf30fc00b839f003a097c44380c50e0a0094338801f1c8a1e140b48f190272))) (q (ReplayFast.packedGroup 5 0x154400486a506aa0d4400f875080130014001855100020f143a8400780120f741bb810b0696046400480ff000a001c02c836504d610ec0088737004e21ea003c00300120ddc085834b000a00f4149843307d204640118037000e07140f7802f1a7a02042e395bf0bca00741f3809d0082004c023804502fa005caa9806100a500460088377069610ec02c83512b62011c12d8225006254dc0e28015031a00b2004c00f004a0ddc085811900661c943aa836500860c5c1a5867f09ae024c00c8291036200ec015800901c900ce1bb81190ea10096137837702160152011c3770e52136c02b8752802f0fbc00b402187de1282003c3ef000d007603380710245005601a802080230ddc01f87530006004401f801d25de012c0d44011802200fc00a801d00b9005610092ef0029007e16e833f02450076341867d0e9d005e0be85a50f52017a00ac20f1d720912003c00707fd002e0268016800f000c1028005003a000c00f8007002a361400586b30aa2000497787550ea606146c4400b80660074005800303e2001c00f80151662008c62981611b0a14c4024802500fe16e426884cf1b122354412881727b5012603f85b90d6e4b7c1b54015801e0dbc25380030c1e110c2de877f03b615446a4400b80822194024804f094e000c22180150015013e02088650266018c16e804e8093000c019806302264bbc00f800700923622031c04110ca04cc02a4049800e007c6c28003006607c459880231d26314a00ec01d000500fe2a88002807b191432480288017183c007800b04521a6201bca5d002d00c62ae85f30bee018c015402f86ee171c04d803f0eaa1d4c372872507d61ecc6b084330d060122016c0670139009e2e38002804300f401b4017800602040678031004200b400b8389000215445f7881100ca050401380bd1a1d005e00b802e80cb2fdc0038dfa80c70a4405d4061807e1b141834037806e012200ac00500290036002800c80bf0524061405d800a062202dc00f0ea901661bb824480ab00141f0404f800a067a026c00508cd012e25e84a28093137c024403f8da6012201ec6cb009100ee0478048806f12cc02440358b960122018cdf7000e2fca017cb47000e2bb2016ce01000e2ff2013c5310301007e001801f003b02040038a950039008e4b78002803f000c002850d05ee30fc00f8ee48043183c0028bc2803f154400087511a92001c2f486ed277e024439a401d800215440028c3f1dca226c22187510f7a0ff200bcb290005004602a868b26b6536c0c8400f800a30fa005c6510ee2103a002c001000a0044007800b00420d2c00b400b800a004439b8743001e) (q (ReplayFast.packedGroup 2 0x1c00d86510cba003200ac00f0e65004e00085e3062d004639b802080130004001855100b5001e0008007000a002410c80111a6a014401c833d047d00460008009001e1d32004c0050002002408380f9069600a4392800f0ea100260008009094e1cdc416400980121c7c392800c8013001c00280010006) (ReplayFast.packedGroup 1 0x61ad4000800b000500060028009000200540038011001e004a003c0150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40404 : (runProg 6 (evenMask 217) (s40404,get4 s40404 0) p40404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6854,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4241,Z7531,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1489,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1489,Z1489⟩,⟨(R u45 Z2330 45),(R Z5716 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3536,Z6980,(R Z162 u8 8)⟩,⟨Z1044,Z4534,Z7773,Z1044⟩,⟨Z1627,(R Z5271 u96 96),Z1627,Z1627⟩,⟨(R u113 Z2553 113),Z5960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3718,(R Z7185 u16 16),(R u72 Z385 72)⟩,⟨Z1153,(R Z4927 u96 96),Z1153,Z1153⟩,⟨Z1962,Z5407,Z1962,Z1962⟩,⟨(R Z2759 u62 62),(R Z6262 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z567,Z4064,(R Z7368 u16 16),Z567⟩,⟨Z1266,Z5044,Z1266,Z1266⟩,⟨(R u43 Z2219 43),Z5541,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6718,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z6892,(R u65 Z28 65)⟩,⟨Z936,Z4314,Z7570,Z936⟩,⟨Z1519,(R Z5175 u78 78),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5754 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7025,(R u1 Z195 1)⟩,⟨Z1093,(R Z4577 u96 96),Z1093,Z1093⟩,⟨Z1771,Z5300,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z6040 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z401 72),Z3765,(R Z7298 u16 16),(R u72 Z401 72)⟩,⟨Z1173,Z4955,Z1173,Z1173⟩,⟨Z2038,Z5448,Z2038,Z2038⟩,⟨(R u120 Z2818 120),Z6316,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z613,Z4100,Z7398,Z613⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5073 u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2239 107),(R Z5563 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,(R Z6764 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R Z6928 u16 16),(R u1 Z45 1)⟩,⟨Z989,Z4366,Z7610,Z989⟩,⟨Z1576,Z5211,Z1576,Z1576⟩,⟨(R u49 Z2502 49),(R Z5778 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z256,Z3632,(R Z7065 u16 16),Z256⟩,⟨Z1109,(R Z4638 u102 102),Z1109,Z1109⟩,⟨Z1840,(R Z5330 u96 96),Z1840,Z1840⟩,⟨(R Z2653 u56 56),Z6104,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z472,Z3820,(R Z7317 u16 16),Z472⟩,⟨Z1189,Z4997,Z1189,Z1189⟩,⟨(R u120 Z2081 120),(R Z5468 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2876 120),Z6416,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4144 u78 78),Z7427,(R Z694 u16 16)⟩,⟨(R Z1382 u28 28),(R (R Z5094 u78 78) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2271 107),Z5662,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6786,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z6959,(R u1 Z100 1)⟩,⟨Z1022,(R Z4476 u96 96),Z7662,Z1022⟩,⟨Z1592,(R Z5248 u96 96),Z1592,Z1592⟩,⟨(R u113 Z2521 113),(R Z5827 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3680,Z7139,(R u72 Z328 72)⟩,⟨Z1133,Z4706,Z1133,Z1133⟩,⟨Z1885,Z5372,Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z6188,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3864,(R Z7337 u16 16),(R u43 Z519 43)⟩,⟨(R Z1222 u8 8),(R Z5020 u96 96),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2174,Z5491,Z2174,Z2174⟩,⟨Z2942,Z6472,Z2942,Z2942⟩⟩,⟨⟨Z772,(R Z4186 u78 78),Z7470,Z772⟩,⟨(R u92 Z1448 92),(R (R Z5128 u78 78) u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2312 45),Z5687,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z6814,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,Z6860,(R u1 Z12 1)⟩,⟨Z896,Z4250,Z7535,Z896⟩,⟨Z1497,(R (R Z5154 u78 78) u96 96),Z1497,Z1497⟩,⟨(R u45 Z2336 45),(R Z5727 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3545,Z7003,(R Z167 u8 8)⟩,⟨Z1065,Z4550,Z7779,Z1065⟩,⟨(R (R Z1646 u16 16) u28 28),Z5279,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2557 113),Z5978,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3733,Z7215,(R u72 Z389 72)⟩,⟨Z1157,Z4936,Z1157,Z1157⟩,⟨Z1967,Z5419,Z1967,Z1967⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6276 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4076,(R Z7375 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1279 u26 26),Z5055,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2226 107),(R Z5545 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3016 43),Z6725,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z6905,(R u65 Z32 65)⟩,⟨Z959,(R Z4329 u96 96),Z7574,Z959⟩,⟨Z1533,(R Z5182 u78 78),Z1533,Z1533⟩,⟨(R Z2482 u128 128),(R Z5760 u96 96),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R Z7037 u16 16),(R u65 Z221 65)⟩,⟨Z1097,(R Z4586 u96 96),Z1097,Z1097⟩,⟨Z1781,Z5311,Z1781,Z1781⟩,⟨(R u113 Z2613 113),Z6052,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z405 72),Z3793,(R Z7302 u16 16),(R u72 Z405 72)⟩,⟨Z1177,Z4960,Z1177,Z1177⟩,⟨Z2046,(R Z5454 u96 96),Z2046,Z2046⟩,⟨(R u120 Z2822 120),Z6336,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4110,Z7406,(R u45 Z634 45)⟩,⟨(R u90 Z1342 90),(R Z5079 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2243 43),Z5571,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u92 Z3082 92),(R Z6768 u16 16),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z6937,(R u65 Z65 65)⟩,⟨Z995,(R Z4382 u96 96),Z7618,Z995⟩,⟨Z1580,Z5217,Z1580,Z1580⟩,⟨(R u113 Z2508 113),(R Z5790 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3639,Z7073,(R Z269 u8 8)⟩,⟨Z1113,Z4656,Z1113,Z1113⟩,⟨Z1856,Z5335,Z1856,Z1856⟩,⟨(R u120 Z2661 120),Z6118,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z483 u26 26),Z3830,(R Z7323 u16 16),(R Z483 u26 26)⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨(R u120 (R u72 Z2085 72) 120),Z5474,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u120 Z2885 120),Z6426,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z724,(R (R Z4152 u78 78) u96 96),Z7432,Z724⟩,⟨(R u92 Z1387 92),(R Z5099 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2275 107),(R Z5666 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),Z6793,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,Z6965,(R u65 Z117 65)⟩,⟨(R u92 Z1026 92),Z4494,Z7669,(R u92 Z1026 92)⟩,⟨Z1612,Z5253,Z1612,Z1612⟩,⟨(R u49 Z2525 49),Z5838,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3686,Z7147,(R u72 Z332 72)⟩,⟨Z1141,(R Z4906 u78 78),Z1141,Z1141⟩,⟨Z1889,(R Z5376 u96 96),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z6235 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3880,(R Z7341 u16 16),(R u43 Z530 43)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5024,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2178,Z5498,Z2178,Z2178⟩,⟨(R (R Z2972 u26 26) u62 62),Z6484,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z776,Z4212,Z7489,Z776⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z5133 u78 78),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u109 Z2316 109),Z5693,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z6822,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z6869,(R u65 Z20 65)⟩,⟨(R Z907 u26 26),Z4258,Z7541,(R Z907 u26 26)⟩,⟨Z1509,(R Z5160 u78 78),Z1509,Z1509⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5735,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z176,Z3553,Z7007,Z176⟩,⟨Z1071,(R (R Z4558 u96 96) u102 102),Z7787,Z1071⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5286 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z6000,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z393 72),Z3756,Z7260,(R u72 Z393 72)⟩,⟨Z1162,(R Z4944 u102 102),Z1162,Z1162⟩,⟨Z2006,(R Z5423 u102 102),Z2006,Z2006⟩,⟨Z2787,(R Z6286 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u92 Z599 92),(R Z4083 u96 96),(R Z7381 u16 16),(R u92 Z599 92)⟩,⟨(R u90 Z1284 90),(R (R Z5063 u78 78) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),(R Z5551 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z6735,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R Z6917 u16 16),(R u1 Z37 1)⟩,⟨Z969,Z4334,Z7598,Z969⟩,⟨(R u90 Z1550 90),Z5193,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R Z2486 u128 128),(R (R Z5765 u96 96) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3602,(R Z7055 u16 16),(R u65 Z231 65)⟩,⟨Z1101,Z4600,Z1101,Z1101⟩,⟨(R u107 Z1815 107),(R Z5317 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,Z6068,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z423 1),Z3799,(R Z7307 u16 16),(R u1 Z423 1)⟩,⟨Z1181,(R Z4969 u96 96),Z1181,Z1181⟩,⟨Z2050,Z5458,Z2050,Z2050⟩,⟨Z2830,Z6356,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),Z4120,Z7415,(R u109 Z663 109)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5083 u78 78),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2247 43),Z5578,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u92 Z3098 92),(R Z6774 u16 16),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6941,(R u65 Z69 65)⟩,⟨Z1002,Z4402,Z7635,Z1002⟩,⟨Z1584,Z5224,Z1584,Z1584⟩,⟨(R u113 Z2512 113),Z5804,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3654,Z7098,(R u72 Z276 72)⟩,⟨Z1122,Z4674,Z1122,Z1122⟩,⟨Z1863,(R Z5355 u102 102),Z1863,Z1863⟩,⟨(R u120 Z2667 120),Z6136,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3848,(R Z7327 u16 16),(R u90 Z495 90)⟩,⟨Z1197,Z5009,Z1197,Z1197⟩,⟨(R u120 (R u72 Z2095 72) 120),Z5480,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6440,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4160 u78 78) u102 102),Z7456,(R Z748 u16 16)⟩,⟨(R u92 Z1394 92),(R (R Z5105 u78 78) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2299 45),Z5674,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3202 126),Z6801,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z6969,(R u65 Z127 65)⟩,⟨(R u92 Z1030 92),Z4510,Z7678,(R u92 Z1030 92)⟩,⟨Z1616,(R Z5260 u102 102),Z1616,Z1616⟩,⟨(R u49 Z2529 49),Z5846,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z336 72),Z3694,(R Z7175 u16 16),(R u72 Z336 72)⟩,⟨Z1145,(R (R Z4913 u78 78) u102 102),Z1145,Z1145⟩,⟨(R u109 Z1930 109),(R Z5382 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z6244 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3884,(R Z7349 u16 16),(R u107 Z547 107)⟩,⟨(R u120 Z1231 120),(R Z5031 u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2204,Z5521,Z2204,Z2204⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6580,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u72 Z821 72),Z4220,Z7496,(R u72 Z821 72)⟩,⟨Z1467,(R Z5139 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2321 109),Z5701,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),Z6826,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6886,(R u65 Z24 65)⟩,⟨(R u90 Z924 90),Z4296,Z7552,(R u90 Z924 90)⟩,⟨Z1515,(R (R Z5167 u78 78) u102 102),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5744,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u72 Z186 72),Z3560,Z7017,(R u72 Z186 72)⟩,⟨Z1088,(R Z4566 u96 96),Z7797,Z1088⟩,⟨Z1749,Z5292,Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z6008,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z397 72),Z3761,(R Z7293 u16 16),(R u72 Z397 72)⟩,⟨Z1168,Z4949,Z1168,Z1168⟩,⟨Z2018,Z5428,Z2018,Z2018⟩,⟨(R Z2811 u56 56),Z6300,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4090 u102 102),(R Z7386 u16 16),(R u92 Z608 92)⟩,⟨Z1296,(R Z5067 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2235 107),Z5558,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),Z6745,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R Z6923 u16 16),(R u1 Z41 1)⟩,⟨Z984,Z4350,Z7602,Z984⟩,⟨Z1572,Z5203,Z1572,Z1572⟩,⟨(R u49 Z2494 49),(R Z5771 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7060 u16 16),(R u65 Z239 65)⟩,⟨Z1105,(R Z4624 u102 102),Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z5321,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u56 56),Z6084,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z460,Z3813,(R Z7312 u16 16),Z460⟩,⟨Z1185,Z4976,Z1185,Z1185⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z5464 u96 96),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u120 Z2869 120),Z6402,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z679,(R Z4132 u78 78),Z7419,Z679⟩,⟨(R u90 Z1358 90),(R Z5090 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2251 43),Z5654,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),Z6779,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z6947,Z88⟩,⟨(R u92 Z1017 92),Z4418,Z7655,(R u92 Z1017 92)⟩,⟨Z1588,Z5230,Z1588,Z1588⟩,⟨(R u113 Z2517 113),(R Z5817 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z318,Z3671,Z7113,Z318⟩,⟨Z1128,Z4690,Z1128,Z1128⟩,⟨Z1877,Z5364,Z1877,Z1877⟩,⟨Z2678,Z6164,Z2678,Z2678⟩⟩,⟨⟨(R u90 Z505 90),Z3859,(R Z7332 u16 16),(R u90 Z505 90)⟩,⟨Z1202,(R Z5014 u96 96),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5485 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z6464,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z753,(R Z4170 u78 78),Z7463,Z753⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5110 u78 78),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u45 Z2308 45),(R Z5681 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6810,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3522,Z6976,Z141⟩,⟨Z1034,Z4520,Z7769,Z1034⟩,⟨(R Z1620 u96 96),Z5267,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2549 113),Z5861,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z381 72),Z3710,(R Z7180 u16 16),(R u72 Z381 72)⟩,⟨Z1149,(R Z4920 u78 78),Z1149,Z1149⟩,⟨Z1953,(R Z5392 u102 102),Z1953,Z1953⟩,⟨Z2734,(R Z6250 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z4054,(R Z7364 u16 16),(R u107 Z556 107)⟩,⟨(R u120 Z1240 120),Z5037,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2213 43),Z5531,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2987 90),Z6616,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4228,Z7506,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1475,(R Z5143 u78 78),Z1475,Z1475⟩,⟨(R u109 Z2325 109),(R Z5710 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3271 64),Z6850,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,Z6856,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4242,Z7532,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1490,(R (R Z5150 u78 78) u96 96),Z1490,Z1490⟩,⟨(R u45 Z2331 45),Z5719,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3539,Z6987,(R Z163 u8 8)⟩,⟨Z1056,Z4536,Z7776,Z1056⟩,⟨(R u64 Z1629 64),(R Z5272 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2554 113),(R Z5968 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3719,(R Z7186 u16 16),(R u72 Z386 72)⟩,⟨Z1154,Z4931,Z1154,Z1154⟩,⟨Z1964,Z5409,Z1964,Z1964⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6264 u16 16),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4066,(R Z7370 u16 16),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1275 u26 26),Z5046,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2223 43),(R Z5542 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z6896,(R u65 Z29 65)⟩,⟨Z941,Z4316,Z7571,Z941⟩,⟨Z1521,(R Z5177 u78 78),Z1521,Z1521⟩,⟨Z2435,(R Z5755 u96 96),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7027,(R u1 Z200 1)⟩,⟨Z1094,(R Z4578 u96 96),Z1094,Z1094⟩,⟨(R Z1778 u102 102),Z5302,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2604 113),Z6042,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z402 72),Z3767,(R Z7299 u16 16),(R u72 Z402 72)⟩,⟨Z1174,(R Z4956 u96 96),Z1174,Z1174⟩,⟨Z2041,Z5449,Z2041,Z2041⟩,⟨(R u120 Z2819 120),Z6320,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z618,Z4102,Z7399,Z618⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5074 u78 78),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2240 107),(R Z5565 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3053 64),(R Z6765 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,Z6932,(R u65 Z62 65)⟩,⟨Z990,Z4368,Z7612,Z990⟩,⟨Z1577,(R Z5212 u96 96),Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R Z5780 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z257,Z3633,(R Z7066 u16 16),Z257⟩,⟨Z1110,(R Z4640 u102 102),Z1110,Z1110⟩,⟨Z1849,(R Z5332 u102 102),Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R Z6108 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z474,Z3821,(R Z7318 u16 16),Z474⟩,⟨Z1190,Z4999,Z1190,Z1190⟩,⟨(R u72 Z2082 72),(R Z5470 u96 96),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u120 Z2878 120),Z6418,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4146 u78 78),Z7428,(R Z695 u16 16)⟩,⟨(R Z1383 u28 28),(R Z5095 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5663 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3143 109),Z6787,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,Z6962,(R u1 Z102 1)⟩,⟨(R u92 Z1023 92),Z4488,Z7665,(R u92 Z1023 92)⟩,⟨Z1609,Z5249,Z1609,Z1609⟩,⟨Z2522,(R Z5829 u102 102),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z329 72),Z3682,Z7140,(R u72 Z329 72)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨Z1886,(R Z5373 u96 96),Z1886,Z1886⟩,⟨(R u49 Z2700 49),Z6204,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3866,(R Z7338 u16 16),(R u43 Z521 43)⟩,⟨(R Z1223 u56 56),(R Z5021 u102 102),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2175,Z5493,Z2175,Z2175⟩,⟨Z2946,Z6476,Z2946,Z2946⟩⟩,⟨⟨Z773,(R Z4188 u78 78),Z7474,Z773⟩,⟨(R u92 Z1449 92),(R Z5129 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2313 109),Z5688,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3213 64),Z6815,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,Z6863,(R u1 Z16 1)⟩,⟨(R Z904 u26 26),Z4252,Z7536,(R Z904 u26 26)⟩,⟨Z1503,(R (R Z5156 u78 78) u96 96),Z1503,Z1503⟩,⟨(R u45 Z2338 45),(R Z5729 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3546,Z7004,(R u72 Z172 72)⟩,⟨Z1067,Z4552,Z7782,Z1067⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5280,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z5980,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3735,Z7218,(R u72 Z390 72)⟩,⟨Z1158,Z4937,Z1158,Z1158⟩,⟨Z1969,Z5420,Z1969,Z1969⟩,⟨(R u120 Z2773 120),(R Z6278 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4080,(R Z7378 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1280,(R Z5057 u78 78),Z1280,Z1280⟩,⟨(R u107 Z2227 107),(R Z5546 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z6726,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z6908,(R u65 Z34 65)⟩,⟨Z960,(R Z4330 u96 96),Z7576,Z960⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5184 u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2483,(R (R Z5761 u96 96) u102 102),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z225 65),Z3596,Z7039,(R u65 Z225 65)⟩,⟨Z1098,(R Z4588 u96 96),Z1098,Z1098⟩,⟨(R Z1782 u102 102),Z5313,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2614 113),Z6054,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3794,(R Z7303 u16 16),Z406⟩,⟨Z1178,Z4961,Z1178,Z1178⟩,⟨Z2047,Z5455,Z2047,Z2047⟩,⟨(R u120 Z2823 120),Z6340,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4111,Z7407,(R u109 Z657 109)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R Z5080 u78 78) u102 102),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u43 Z2244 43),Z5572,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u92 Z3087 92),(R Z6770 u16 16),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6938,(R u65 Z66 65)⟩,⟨Z996,(R Z4384 u96 96),Z7619,Z996⟩,⟨Z1581,Z5219,Z1581,Z1581⟩,⟨(R u113 Z2509 113),(R Z5791 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3641,Z7086,(R Z270 u8 8)⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨Z1858,Z5339,Z1858,Z1858⟩,⟨Z2662,Z6120,Z2662,Z2662⟩⟩,⟨⟨(R Z484 u26 26),Z3842,(R Z7324 u16 16),(R Z484 u26 26)⟩,⟨Z1194,(R Z5004 u102 102),Z1194,Z1194⟩,⟨(R u120 Z2092 120),Z5475,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6430,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z741,(R Z4154 u78 78),Z7453,Z741⟩,⟨(R u92 Z1388 92),(R Z5101 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2276 107),(R Z5667 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3151 109),Z6794,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z6966,(R u65 Z118 65)⟩,⟨Z1027,Z4496,Z7673,Z1027⟩,⟨Z1613,Z5255,Z1613,Z1613⟩,⟨(R u49 Z2526 49),Z5840,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z333 72),Z3688,Z7167,(R u72 Z333 72)⟩,⟨Z1142,(R Z4907 u78 78),Z1142,Z1142⟩,⟨Z1890,(R Z5377 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z6236 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R Z7345 u16 16),(R u43 Z531 43)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5026,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2201,Z5500,Z2201,Z2201⟩,⟨(R u126 Z2973 126),Z6488,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4214 u96 96),Z7492,(R u72 Z808 72)⟩,⟨(R u92 Z1459 92),(R Z5135 u78 78),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2317 109),Z5695,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,Z6823,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6870,(R u65 Z21 65)⟩,⟨(R Z908 u26 26),(R Z4274 u96 96),Z7546,(R Z908 u26 26)⟩,⟨Z1510,(R Z5162 u78 78),Z1510,Z1510⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5738,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3555,Z7011,(R u72 Z178 72)⟩,⟨Z1072,(R (R Z4560 u96 96) u102 102),Z7788,Z1072⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5287 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2577 49),Z6005,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z394 72),Z3758,Z7261,(R u72 Z394 72)⟩,⟨Z1163,Z4945,Z1163,Z1163⟩,⟨Z2008,Z5424,Z2008,Z2008⟩,⟨Z2807,(R Z6288 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z602,(R Z4084 u96 96),(R Z7383 u16 16),Z602⟩,⟨(R u90 Z1286 90),(R Z5064 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2232 107),Z5552,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z6739,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R Z6918 u16 16),(R u1 Z38 1)⟩,⟨Z979,Z4336,Z7599,Z979⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5196,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u49 Z2490 49),(R (R Z5767 u96 96) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7056 u16 16),(R u65 Z232 65)⟩,⟨Z1102,Z4604,Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z5318,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,Z6070,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R Z7308 u16 16),(R u65 Z437 65)⟩,⟨Z1182,(R Z4971 u102 102),Z1182,Z1182⟩,⟨Z2051,Z5459,Z2051,Z2051⟩,⟨Z2831,Z6368,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z664 109),(R Z4124 u78 78),Z7416,(R u109 Z664 109)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5085 u78 78),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2248 43),Z5580,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3099 u128 128),(R Z6775 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6942,(R u65 Z70 65)⟩,⟨Z1005,Z4404,Z7652,Z1005⟩,⟨Z1585,(R Z5225 u96 96),Z1585,Z1585⟩,⟨(R u113 Z2513 113),Z5806,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3656,Z7099,(R u72 Z285 72)⟩,⟨Z1124,Z4676,Z1124,Z1124⟩,⟨Z1866,Z5356,Z1866,Z1866⟩,⟨(R u120 Z2671 120),Z6140,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u90 Z499 90),Z3849,(R Z7328 u16 16),(R u90 Z499 90)⟩,⟨Z1198,Z5011,Z1198,Z1198⟩,⟨Z2102,(R Z5481 u102 102),Z2102,Z2102⟩,⟨(R (R u120 Z2891 120) u128 128),Z6442,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4164 u78 78),Z7457,(R Z749 u16 16)⟩,⟨(R u92 Z1395 92),(R Z5106 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2301 45),Z5675,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3204 126),Z6802,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z6973,(R u65 Z128 65)⟩,⟨Z1031,Z4512,Z7682,Z1031⟩,⟨Z1617,Z5262,Z1617,Z1617⟩,⟨(R u49 Z2530 49),Z5851,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z346,Z3696,(R Z7176 u16 16),Z346⟩,⟨Z1146,(R Z4915 u78 78),Z1146,Z1146⟩,⟨(R u109 Z1931 109),Z5383,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z6245 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R Z7350 u16 16),(R u107 Z548 107)⟩,⟨(R u72 Z1233 72),(R Z5033 u102 102),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2205,(R Z5522 u96 96),Z2205,Z2205⟩,⟨(R u126 Z2983 126),Z6586,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4222 u102 102),Z7501,(R (R Z826 u78 78) u96 96)⟩,⟨Z1468,(R (R Z5140 u78 78) u102 102),Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z5706,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3262 u128 128),Z6833,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6887,(R u65 Z25 65)⟩,⟨(R u90 Z926 90),Z4302,Z7555,(R u90 Z926 90)⟩,⟨Z1516,(R (R Z5169 u78 78) u102 102),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5746,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z187,Z3561,Z7018,Z187⟩,⟨Z1089,(R Z4568 u96 96),Z7798,Z1089⟩,⟨Z1754,Z5293,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6012,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3762,(R Z7294 u16 16),(R u72 Z398 72)⟩,⟨Z1169,Z4951,Z1169,Z1169⟩,⟨Z2020,Z5430,Z2020,Z2020⟩,⟨(R u120 Z2815 120),Z6302,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z609,(R Z4092 u102 102),(R Z7388 u16 16),Z609⟩,⟨Z1299,(R Z5068 u78 78),Z1299,Z1299⟩,⟨(R u107 Z2236 107),(R Z5559 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),(R Z6748 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R Z6924 u16 16),(R u1 Z42 1)⟩,⟨Z985,Z4352,Z7603,Z985⟩,⟨Z1573,Z5207,Z1573,Z1573⟩,⟨(R u49 Z2495 49),(R Z5773 u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z244,Z3618,(R Z7061 u16 16),Z244⟩,⟨Z1106,(R Z4626 u102 102),Z1106,Z1106⟩,⟨Z1833,Z5322,Z1833,Z1833⟩,⟨(R Z2650 u56 56),Z6088,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z463,Z3816,(R Z7313 u16 16),Z463⟩,⟨Z1186,Z4991,Z1186,Z1186⟩,⟨(R (R Z2074 u8 8) u56 56),(R (R Z5465 u96 96) u102 102),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u120 Z2870 120),Z6404,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z688,(R Z4134 u78 78),Z7420,Z688⟩,⟨Z1360,(R Z5091 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R Z5655 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6780,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z6950,(R u1 Z89 1)⟩,⟨Z1018,Z4420,Z7656,Z1018⟩,⟨Z1589,Z5232,Z1589,Z1589⟩,⟨(R u113 Z2518 113),(R Z5822 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3672,Z7114,Z320⟩,⟨Z1130,Z4692,Z1130,Z1130⟩,⟨Z1879,(R Z5365 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z6170 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3860,(R Z7334 u16 16),(R Z507 u78 78)⟩,⟨Z1203,(R Z5015 u96 96),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5487 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),Z6466,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z755,(R Z4172 u78 78),Z7464,Z755⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5112 u78 78),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2309 45),(R Z5682 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6811,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3524,Z6977,Z150⟩,⟨(R u92 Z1035 92),(R Z4524 u102 102),Z7770,(R u92 Z1035 92)⟩,⟨(R Z1621 u96 96),(R Z5268 u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2550 113),Z5867,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3712,(R Z7181 u16 16),(R u72 Z382 72)⟩,⟨Z1150,Z4922,Z1150,Z1150⟩,⟨Z1955,(R Z5394 u102 102),Z1955,Z1955⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6252 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4056,(R Z7365 u16 16),(R u107 Z557 107)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5039,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u43 Z2214 43),(R Z5532 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2988 90),Z6624,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4232,Z7507,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1477,(R Z5145 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z5711 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3274 64),Z6851,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,Z6857,(R u1 Z7 1)⟩,⟨Z883,Z4243,Z7533,Z883⟩,⟨Z1494,(R (R Z5151 u78 78) u96 96),Z1494,Z1494⟩,⟨(R u45 Z2333 45),(R Z5725 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3540,Z7001,(R Z164 u8 8)⟩,⟨Z1063,Z4542,Z7777,Z1063⟩,⟨(R u64 Z1634 64),(R Z5274 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2555 113),Z5972,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z387 72),Z3721,Z7206,(R u72 Z387 72)⟩,⟨Z1155,Z4932,Z1155,Z1155⟩,⟨Z1965,Z5411,Z1965,Z1965⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6265 u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4068,(R Z7371 u16 16),(R Z587 u16 16)⟩,⟨(R Z1276 u26 26),Z5048,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z5543 u96 96) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z6722,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z6898,(R u65 Z30 65)⟩,⟨Z957,Z4326,Z7572,Z957⟩,⟨Z1522,(R Z5178 u78 78),Z1522,Z1522⟩,⟨(R Z2457 u16 16),(R Z5756 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,Z7028,(R u1 Z206 1)⟩,⟨Z1095,(R Z4579 u96 96),Z1095,Z1095⟩,⟨(R Z1779 u102 102),Z5304,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2605 113),Z6044,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z403 72),Z3769,(R Z7300 u16 16),(R u72 Z403 72)⟩,⟨Z1175,Z4957,Z1175,Z1175⟩,⟨Z2043,Z5451,Z2043,Z2043⟩,⟨(R u120 Z2820 120),Z6328,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 Z622 45),Z4104,Z7402,(R u45 Z622 45)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5077 u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2241 107),Z5566,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3063 64),(R Z6766 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6933,(R u65 Z63 65)⟩,⟨Z992,Z4376,Z7613,Z992⟩,⟨Z1578,Z5213,Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z5782 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3635,Z7068,Z267⟩,⟨Z1111,(R Z4648 u102 102),Z1111,Z1111⟩,⟨Z1850,Z5333,Z1850,Z1850⟩,⟨(R u120 Z2659 120),Z6112,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z477,Z3823,(R Z7320 u16 16),Z477⟩,⟨Z1191,Z5001,Z1191,Z1191⟩,⟨(R u120 Z2083 120),(R Z5472 u96 96),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2879 120),Z6420,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z696,(R Z4148 u78 78),Z7429,Z696⟩,⟨(R Z1384 u28 28),(R Z5096 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2273 107),(R (R Z5664 u96 96) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3145 109),Z6788,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z6963,(R u65 Z115 65)⟩,⟨(R u92 Z1024 92),Z4490,Z7667,(R u92 Z1024 92)⟩,⟨Z1610,(R Z5250 u102 102),Z1610,Z1610⟩,⟨(R u49 Z2523 49),(R Z5831 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z330 72),Z3683,Z7141,(R u72 Z330 72)⟩,⟨Z1137,Z4726,Z1137,Z1137⟩,⟨Z1887,(R (R Z5374 u96 96) u102 102),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z6233 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R Z7339 u16 16),(R u43 Z522 43)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5022,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2176,Z5494,Z2176,Z2176⟩,⟨(R (R Z2968 u26 26) u62 62),Z6478,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z774,Z4194,Z7475,Z774⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (R Z5130 u78 78) u102 102),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u109 Z2314 109),Z5690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3220 64),Z6820,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z6864,(R u1 Z18 1)⟩,⟨(R Z905 u26 26),Z4254,Z7537,(R Z905 u26 26)⟩,⟨Z1506,(R (R Z5157 u78 78) u102 102),Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R Z5731 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3547,Z7005,(R u72 Z173 72)⟩,⟨Z1068,(R Z4554 u96 96),Z7783,Z1068⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5282,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2574,Z5984,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z391 72),Z3737,Z7229,(R u72 Z391 72)⟩,⟨Z1160,(R Z4942 u96 96),Z1160,Z1160⟩,⟨Z1996,(R Z5421 u96 96),Z1996,Z1996⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6280 u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z596,(R Z4081 u96 96),(R Z7379 u16 16),Z596⟩,⟨(R u90 Z1281 90),(R Z5058 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2228 107),(R Z5548 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),Z6727,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z6909,Z35⟩,⟨Z962,(R Z4331 u96 96),Z7584,Z962⟩,⟨(R (R Z1544 u26 26) u62 62),(R Z5186 u78 78),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R Z2484 u128 128),(R (R Z5762 u96 96) u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3598,(R Z7053 u16 16),(R u65 Z226 65)⟩,⟨Z1099,(R Z4592 u102 102),Z1099,Z1099⟩,⟨Z1784,Z5315,Z1784,Z1784⟩,⟨(R u113 Z2616 113),Z6056,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R Z7304 u16 16),(R u1 Z408 1)⟩,⟨Z1179,Z4963,Z1179,Z1179⟩,⟨Z2048,(R Z5456 u102 102),Z2048,Z2048⟩,⟨Z2827,Z6350,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z4112,Z7411,(R u109 Z659 109)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z5081 u78 78),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u43 Z2245 43),Z5574,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u92 Z3093 92),(R Z6771 u16 16),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z6939,(R u65 Z67 65)⟩,⟨Z999,Z4388,Z7623,Z999⟩,⟨Z1582,Z5221,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z5795 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z272,Z3652,Z7091,Z272⟩,⟨Z1115,Z4664,Z1115,Z1115⟩,⟨Z1859,(R Z5353 u96 96),Z1859,Z1859⟩,⟨(R u120 Z2665 120),Z6124,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u90 Z488 90),Z3845,(R Z7325 u16 16),(R u90 Z488 90)⟩,⟨Z1195,Z5005,Z1195,Z1195⟩,⟨(R u72 Z2093 72),Z5476,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6434,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4156 u78 78),Z7454,(R Z746 u16 16)⟩,⟨(R u92 Z1390 92),(R Z5103 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2277 107),(R Z5669 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3193 126),Z6797,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,Z6967,(R u65 Z125 65)⟩,⟨Z1028,Z4502,Z7674,Z1028⟩,⟨Z1614,Z5257,Z1614,Z1614⟩,⟨(R u49 Z2527 49),Z5842,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3690,(R Z7173 u16 16),(R u72 Z334 72)⟩,⟨Z1143,(R Z4910 u78 78),Z1143,Z1143⟩,⟨(R u45 Z1892 45),(R Z5379 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z6240 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R Z7346 u16 16),(R u107 Z542 107)⟩,⟨Z1228,Z5028,Z1228,Z1228⟩,⟨Z2202,Z5502,Z2202,Z2202⟩,⟨(R u90 Z2976 90),Z6504,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z810,(R Z4216 u96 96),Z7493,Z810⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5137 u78 78),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u109 Z2319 109),Z5697,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z6824,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z6871,(R u65 Z22 65)⟩,⟨(R u90 Z920 90),(R Z4276 u96 96),Z7547,(R u90 Z920 90)⟩,⟨Z1513,(R Z5164 u78 78),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5740,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3557,Z7012,(R u72 Z179 72)⟩,⟨Z1077,(R Z4562 u96 96),Z7791,Z1077⟩,⟨Z1731,(R Z5289 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z395 72),Z3759,Z7267,(R u72 Z395 72)⟩,⟨Z1164,Z4946,Z1164,Z1164⟩,⟨Z2012,Z5425,Z2012,Z2012⟩,⟨(R Z2809 u56 56),Z6296,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u92 Z603 92),Z4086,(R Z7384 u16 16),(R u92 Z603 92)⟩,⟨(R u90 Z1287 90),(R (R Z5065 u78 78) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2233 107),Z5553,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z6740,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R Z6919 u16 16),(R u1 Z39 1)⟩,⟨Z980,Z4346,Z7600,Z980⟩,⟨(R u126 Z1554 126),Z5197,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2491 49),(R Z5768 u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R Z7057 u16 16),(R u65 Z233 65)⟩,⟨Z1103,Z4612,Z1103,Z1103⟩,⟨(R u107 Z1819 107),(R Z5319 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2642,Z6072,Z2642,Z2642⟩⟩,⟨⟨Z455,Z3810,(R Z7309 u16 16),Z455⟩,⟨Z1183,Z4973,Z1183,Z1183⟩,⟨Z2054,Z5461,Z2054,Z2054⟩,⟨Z2839,Z6372,Z2839,Z2839⟩⟩,⟨⟨(R Z665 u78 78),(R Z4126 u78 78),Z7417,(R Z665 u78 78)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5087 u78 78),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2249 43),Z5585,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,(R Z6776 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z6943,(R u65 Z71 65)⟩,⟨Z1008,Z4410,Z7653,Z1008⟩,⟨Z1586,Z5226,Z1586,Z1586⟩,⟨(R u113 Z2515 113),Z5810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3660,Z7102,(R (R Z298 u78 78) u102 102)⟩,⟨Z1125,Z4682,Z1125,Z1125⟩,⟨Z1869,Z5358,Z1869,Z1869⟩,⟨(R u120 Z2672 120),Z6152,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z500,Z3854,(R Z7329 u16 16),Z500⟩,⟨Z1199,(R Z5012 u96 96),Z1199,Z1199⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5482 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6458,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z750,(R Z4166 u78 78),Z7458,Z750⟩,⟨Z1397,(R (R Z5107 u78 78) u102 102),Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z5677,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6806,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z6974,(R u65 Z130 65)⟩,⟨(R u92 Z1032 92),(R Z4514 u96 96),Z7701,(R u92 Z1032 92)⟩,⟨Z1618,Z5263,Z1618,Z1618⟩,⟨(R u49 Z2531 49),Z5854,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z352,Z3707,(R Z7177 u16 16),Z352⟩,⟨Z1147,(R Z4916 u78 78),Z1147,Z1147⟩,⟨(R Z1939 u102 102),Z5385,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2726 113),(R Z6246 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R Z7362 u16 16),(R u107 Z551 107)⟩,⟨(R u120 Z1234 120),(R Z5035 u102 102),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2206,Z5527,Z2206,Z2206⟩,⟨(R u126 Z2984 126),Z6588,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4224 u102 102),Z7503,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R Z5141 u78 78),Z1471,Z1471⟩,⟨(R u109 Z2323 109),(R Z5708 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6848,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z6888,(R u65 Z26 65)⟩,⟨(R u90 Z927 90),Z4304,Z7561,(R u90 Z927 90)⟩,⟨Z1517,(R (R Z5171 u78 78) u102 102),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5751,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z191,Z3572,Z7022,Z191⟩,⟨Z1090,(R Z4570 u96 96),Z7803,Z1090⟩,⟨Z1755,Z5295,Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6032,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z399 72),Z3763,(R Z7295 u16 16),(R u72 Z399 72)⟩,⟨Z1170,Z4952,Z1170,Z1170⟩,⟨Z2021,(R Z5444 u96 96),Z2021,Z2021⟩,⟨(R u120 Z2816 120),Z6304,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u92 Z610 92),Z4094,(R Z7392 u16 16),(R u92 Z610 92)⟩,⟨Z1306,(R Z5070 u78 78),Z1306,Z1306⟩,⟨(R u107 Z2237 107),(R Z5560 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),Z6755,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R Z6925 u16 16),(R u1 Z43 1)⟩,⟨Z986,Z4358,Z7607,Z986⟩,⟨Z1574,Z5208,Z1574,Z1574⟩,⟨(R u49 Z2496 49),(R Z5774 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z247,Z3619,(R Z7062 u16 16),Z247⟩,⟨Z1107,(R Z4628 u102 102),Z1107,Z1107⟩,⟨Z1837,Z5324,Z1837,Z1837⟩,⟨(R Z2651 u56 56),Z6092,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z466,Z3817,(R Z7314 u16 16),Z466⟩,⟨Z1187,(R Z4992 u96 96),Z1187,Z1187⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z5466 u96 96),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2872 120),Z6406,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4136 u78 78),Z7425,(R Z692 u16 16)⟩,⟨Z1371,(R (R Z5092 u78 78) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2269 107),Z5658,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6781,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z6954,(R u1 Z90 1)⟩,⟨(R u92 Z1020 92),Z4472,Z7657,(R u92 Z1020 92)⟩,⟨Z1590,Z5234,Z1590,Z1590⟩,⟨(R u113 Z2519 113),(R Z5823 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3674,Z7137,(R Z321 u8 8)⟩,⟨Z1131,Z4698,Z1131,Z1131⟩,⟨Z1880,Z5366,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z6172 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z3861,(R Z7335 u16 16),Z512⟩,⟨Z1206,(R Z5016 u96 96),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5488,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6468,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z756,(R Z4178 u78 78),Z7468,Z756⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z5114 u78 78),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2310 45),(R Z5684 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3209 126),Z6812,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨Z156,Z3525,Z6978,Z156⟩,⟨Z1038,Z4528,Z7771,Z1038⟩,⟨(R Z1622 u96 96),(R (R Z5269 u96 96) u102 102),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2551 113),Z5903,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3715,(R Z7182 u16 16),(R u72 Z383 72)⟩,⟨Z1151,Z4925,Z1151,Z1151⟩,⟨Z1956,Z5403,Z1956,Z1956⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6258 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z559,Z4060,(R Z7366 u16 16),Z559⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5041,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u43 Z2216 43),Z5537,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2989 126),(R Z6715 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4234,Z7508,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1487,(R Z5147 u78 78),Z1487,Z1487⟩,⟨(R u109 Z2327 109),(R Z5712 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3283 64),Z6852,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z6858,(R u1 Z8 1)⟩,⟨Z895,Z4244,Z7534,Z895⟩,⟨Z1495,(R (R Z5152 u78 78) u96 96),Z1495,Z1495⟩,⟨(R u45 Z2334 45),(R Z5726 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3543,Z7002,(R Z166 u8 8)⟩,⟨Z1064,Z4544,Z7778,Z1064⟩,⟨(R u64 Z1640 64),(R Z5276 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2556 113),Z5976,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z388 72),Z3724,Z7209,(R u72 Z388 72)⟩,⟨Z1156,Z4934,Z1156,Z1156⟩,⟨Z1966,Z5416,Z1966,Z1966⟩,⟨(R u126 Z2769 126),(R Z6273 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4074,(R Z7373 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1278 u26 26),Z5050,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),(R Z5544 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),Z6724,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z6904,(R u65 Z31 65)⟩,⟨Z958,Z4328,Z7573,Z958⟩,⟨Z1527,(R Z5180 u78 78),Z1527,Z1527⟩,⟨Z2479,(R Z5758 u96 96),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z207 1),Z3591,Z7029,(R u1 Z207 1)⟩,⟨Z1096,(R Z4580 u96 96),Z1096,Z1096⟩,⟨(R Z1780 u102 102),Z5306,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2612 113),Z6050,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z404 72),Z3774,(R Z7301 u16 16),(R u72 Z404 72)⟩,⟨Z1176,Z4959,Z1176,Z1176⟩,⟨Z2044,Z5453,Z2044,Z2044⟩,⟨(R u120 Z2821 120),Z6332,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u45 Z628 45),Z4109,Z7403,(R u45 Z628 45)⟩,⟨(R u90 Z1341 90),(R (R Z5078 u78 78) u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,Z5569,Z2242,Z2242⟩,⟨(R Z3076 u28 28),(R Z6767 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6934,(R u65 Z64 65)⟩,⟨Z993,Z4380,Z7614,Z993⟩,⟨Z1579,Z5216,Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R Z5787 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3637,Z7069,(R Z268 u8 8)⟩,⟨Z1112,Z4652,Z1112,Z1112⟩,⟨Z1853,Z5334,Z1853,Z1853⟩,⟨(R u120 Z2660 120),Z6116,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3825,(R Z7321 u16 16),(R Z480 u26 26)⟩,⟨Z1192,(R Z5002 u96 96),Z1192,Z1192⟩,⟨(R u72 Z2084 72),(R Z5473 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u120 Z2882 120),Z6422,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4150 u78 78) u96 96),Z7430,(R Z697 u16 16)⟩,⟨(R Z1385 u28 28),(R Z5097 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2274 107),(R Z5665 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3147 109),Z6789,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z6964,(R u65 Z116 65)⟩,⟨Z1025,Z4492,Z7668,Z1025⟩,⟨Z1611,Z5252,Z1611,Z1611⟩,⟨(R u49 Z2524 49),(R Z5836 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3684,Z7142,(R u72 Z331 72)⟩,⟨Z1140,Z4728,Z1140,Z1140⟩,⟨Z1888,(R Z5375 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R Z6234 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3875,(R Z7340 u16 16),(R u43 Z525 43)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5023,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2177,Z5496,Z2177,Z2177⟩,⟨(R (R Z2971 u26 26) u62 62),Z6480,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z775,Z4196,Z7479,Z775⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5131 u78 78),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u109 Z2315 109),Z5692,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3226,Z6821,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z6865,(R u65 Z19 65)⟩,⟨Z906,Z4256,Z7539,Z906⟩,⟨Z1507,(R Z5158 u78 78),Z1507,Z1507⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5732,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u72 Z174 72),Z3550,Z7006,(R u72 Z174 72)⟩,⟨Z1070,(R Z4556 u96 96),Z7784,Z1070⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5284,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z5996,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z392 72),Z3741,Z7230,(R u72 Z392 72)⟩,⟨Z1161,Z4943,Z1161,Z1161⟩,⟨Z2003,Z5422,Z2003,Z2003⟩,⟨(R u126 Z2778 126),(R Z6284 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4082 u96 96),(R Z7380 u16 16),(R u92 Z597 92)⟩,⟨(R u90 Z1283 90),(R Z5059 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2229 107),(R Z5550 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),(R Z6732 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z6912,(R u1 Z36 1)⟩,⟨Z967,(R Z4332 u96 96),Z7597,Z967⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5191 u78 78),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R Z2485 u128 128),(R (R Z5763 u96 96) u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3601,(R Z7054 u16 16),(R u65 Z227 65)⟩,⟨Z1100,Z4596,Z1100,Z1100⟩,⟨(R u43 Z1789 43),Z5316,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6066,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3797,(R Z7305 u16 16),(R u1 Z414 1)⟩,⟨Z1180,Z4965,Z1180,Z1180⟩,⟨Z2049,Z5457,Z2049,Z2049⟩,⟨Z2828,Z6352,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z660 109),Z4118,Z7414,(R u109 Z660 109)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5082 u78 78),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u43 Z2246 43),Z5576,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u92 Z3094 92),(R Z6773 u16 16),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6940,(R u65 Z68 65)⟩,⟨Z1001,(R Z4392 u102 102),Z7624,Z1001⟩,⟨Z1583,Z5223,Z1583,Z1583⟩,⟨(R u113 Z2511 113),Z5802,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3653,Z7092,(R Z273 u8 8)⟩,⟨Z1119,Z4672,Z1119,Z1119⟩,⟨Z1862,Z5354,Z1862,Z1862⟩,⟨(R u120 Z2666 120),Z6128,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z489,Z3847,(R Z7326 u16 16),Z489⟩,⟨Z1196,Z5007,Z1196,Z1196⟩,⟨(R u120 (R u72 Z2094 72) 120),Z5478,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u120 Z2889 120),Z6438,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4158 u78 78) u102 102),Z7455,(R Z747 u16 16)⟩,⟨(R u92 Z1391 92),(R Z5104 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2278 107),(R Z5671 u96 96),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3201 126),Z6800,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,Z6968,(R u65 Z126 65)⟩,⟨(R u92 Z1029 92),Z4504,Z7675,(R u92 Z1029 92)⟩,⟨Z1615,(R Z5258 u96 96),Z1615,Z1615⟩,⟨(R u49 Z2528 49),Z5844,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z335 72),Z3691,(R Z7174 u16 16),(R u72 Z335 72)⟩,⟨Z1144,(R (R Z4911 u78 78) u96 96),Z1144,Z1144⟩,⟨Z1913,(R Z5381 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2719 113),(R Z6242 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3883,(R Z7347 u16 16),(R u107 Z545 107)⟩,⟨(R u72 Z1230 72),(R Z5030 u102 102),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2203,Z5507,Z2203,Z2203⟩,⟨(R u126 Z2978 126),Z6572,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u72 Z812 72),Z4218,Z7495,(R u72 Z812 72)⟩,⟨Z1466,(R (R Z5138 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z5699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),Z6825,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z6872,(R u65 Z23 65)⟩,⟨Z921,Z4294,Z7549,Z921⟩,⟨Z1514,(R (R Z5166 u78 78) u102 102),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5742,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3559,Z7016,(R u72 Z185 72)⟩,⟨Z1083,(R Z4564 u96 96),Z7792,Z1083⟩,⟨Z1742,(R Z5291 u102 102),Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z6007,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z396 72),Z3760,Z7272,(R u72 Z396 72)⟩,⟨Z1167,Z4947,Z1167,Z1167⟩,⟨Z2017,Z5426,Z2017,Z2017⟩,⟨(R Z2810 u56 56),Z6298,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u92 Z605 92),Z4088,(R Z7385 u16 16),(R u92 Z605 92)⟩,⟨Z1293,(R Z5066 u78 78),Z1293,Z1293⟩,⟨(R u107 Z2234 107),Z5554,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z6742,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R Z6920 u16 16),(R u1 Z40 1)⟩,⟨Z983,Z4348,Z7601,Z983⟩,⟨(R u126 (R u90 Z1563 90) 126),(R Z5198 u96 96),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u49 Z2492 49),(R Z5769 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R Z7059 u16 16),(R u65 Z237 65)⟩,⟨Z1104,Z4620,Z1104,Z1104⟩,⟨(R u107 Z1827 107),Z5320,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z6076,Z2648,Z2648⟩⟩,⟨⟨Z459,Z3811,(R Z7311 u16 16),Z459⟩,⟨Z1184,Z4974,Z1184,Z1184⟩,⟨Z2060,Z5463,Z2060,Z2060⟩,⟨(R u120 Z2867 120),Z6384,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z677,(R Z4130 u78 78),Z7418,Z677⟩,⟨(R u90 Z1353 90),(R Z5088 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2250 43),(R Z5653 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3119 45),(R Z6777 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z6944,Z87⟩,⟨Z1016,Z4412,Z7654,Z1016⟩,⟨Z1587,Z5229,Z1587,Z1587⟩,⟨(R u113 Z2516 113),Z5815,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3665,Z7109,Z300⟩,⟨Z1127,Z4684,Z1127,Z1127⟩,⟨Z1875,(R Z5363 u96 96),Z1875,Z1875⟩,⟨(R u120 Z2673 120),Z6156,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3858,(R Z7330 u16 16),(R u90 Z501 90)⟩,⟨Z1201,(R (R Z5013 u96 96) u102 102),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5483 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,Z6460,Z2893,Z2893⟩⟩,⟨⟨Z752,(R Z4168 u78 78),Z7459,Z752⟩,⟨Z1412,(R Z5108 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z5679,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6809,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3521,Z6975,Z139⟩,⟨(R u92 Z1033 92),(R Z4516 u96 96),Z7708,(R u92 Z1033 92)⟩,⟨(R Z1619 u96 96),Z5265,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2532 49),Z5856,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3708,(R Z7179 u16 16),(R u72 Z380 72)⟩,⟨Z1148,(R Z4918 u78 78),Z1148,Z1148⟩,⟨Z1950,Z5389,Z1950,Z1950⟩,⟨Z2731,(R Z6248 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z554 107),(R Z4052 u78 78),(R Z7363 u16 16),(R u107 Z554 107)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5036,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u43 Z2212 43),Z5529,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6612,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4226,Z7504,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1474,(R Z5142 u78 78),Z1474,Z1474⟩,⟨(R u109 Z2324 109),(R (R Z5709 u96 96) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3270 64),Z6849,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z6889,(R u65 Z27 65)⟩,⟨Z932,Z4312,Z7569,Z932⟩,⟨Z1518,(R Z5173 u78 78),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5753 u96 96) u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z194,Z3574,Z7023,Z194⟩,⟨Z1091,(R Z4572 u96 96),Z1091,Z1091⟩,⟨Z1756,Z5298,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6036,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z400 72),Z3764,(R Z7296 u16 16),(R u72 Z400 72)⟩,⟨Z1172,Z4954,Z1172,Z1172⟩,⟨Z2022,Z5445,Z2022,Z2022⟩,⟨(R u120 Z2817 120),Z6314,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u92 Z611 92),Z4096,(R Z7393 u16 16),(R u92 Z611 92)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5072 u78 78),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u107 Z2238 107),(R Z5561 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3047,Z6758,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,(R Z6927 u16 16),(R u1 Z44 1)⟩,⟨Z988,Z4360,Z7608,Z988⟩,⟨Z1575,Z5210,Z1575,Z1575⟩,⟨(R u49 Z2499 49),(R Z5776 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z255,Z3620,(R Z7064 u16 16),Z255⟩,⟨Z1108,(R Z4632 u102 102),Z1108,Z1108⟩,⟨Z1838,Z5326,Z1838,Z1838⟩,⟨Z2652,Z6096,Z2652,Z2652⟩⟩,⟨⟨Z470,Z3818,(R Z7316 u16 16),Z470⟩,⟨Z1188,(R Z4994 u102 102),Z1188,Z1188⟩,⟨Z2080,(R Z5467 u96 96),Z2080,Z2080⟩,⟨(R u120 Z2873 120),Z6414,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4142 u78 78),Z7426,(R Z693 u16 16)⟩,⟨(R Z1381 u28 28),(R Z5093 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2270 107),Z5660,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6784,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z6956,(R u1 Z91 1)⟩,⟨Z1021,(R Z4474 u96 96),Z7658,Z1021⟩,⟨Z1591,Z5247,Z1591,Z1591⟩,⟨(R u113 Z2520 113),(R Z5825 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3675,Z7138,(R Z323 u8 8)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨Z1884,Z5368,Z1884,Z1884⟩,⟨(R u49 Z2693 49),Z6182,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3863,(R Z7336 u16 16),(R u43 Z516 43)⟩,⟨Z1212,(R Z5018 u96 96),Z1212,Z1212⟩,⟨Z2155,Z5489,Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z6470,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z758,(R Z4180 u78 78),Z7469,Z758⟩,⟨(R u92 Z1447 92),(R Z5127 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2311 45),(R Z5686 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6813,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3531,Z6979,Z161⟩,⟨Z1042,Z4532,Z7772,Z1042⟩,⟨(R Z1623 u96 96),(R Z5270 u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2552 113),Z5956,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z384 72),Z3716,(R Z7184 u16 16),(R u72 Z384 72)⟩,⟨Z1152,Z4926,Z1152,Z1152⟩,⟨Z1959,Z5405,Z1959,Z1959⟩,⟨(R Z2757 u56 56),(R Z6260 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z565,Z4062,(R Z7367 u16 16),Z565⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨(R u43 Z2218 43),Z5539,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6716,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4236,Z7513,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1488,(R (R Z5148 u78 78) u96 96),Z1488,Z1488⟩,⟨(R u109 Z2328 109),(R Z5714 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40404 ok40404)
