import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s25558 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213919) (lf 3589) (lf 3589)) (node (lf 14645746213) (lf 12528184224798) (lf 14645746213) (lf 14645746213)) (node (lf 54365831) (lf 15971283161130) (lf 54365831) (lf 54365831)) (node (lf 12885122300288046) (lf 16240641865770) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 54345359) (lf 22591372328) (lf 54345359) (lf 54345359)) (node (lf 7933290003) (lf 7895890450753576) (lf 7933290003) (lf 7933290003)) (node (lf 59089609) (lf 5851894024521736) (lf 59089609) (lf 59089609)) (node (lf 16271069753) (lf 15969252575292) (lf 16271069753) (lf 16271069753))) (node (node (lf 95899) (lf 14594751899712) (lf 95899) (lf 95899)) (node (lf 48590505) (lf 7895066622332974) (lf 48590505) (lf 48590505)) (node (lf 63051) (lf 11701385712654) (lf 63051) (lf 63051)) (lf 207763)) (node (node (lf 14103629349) (lf 7893276963134488) (lf 14103629349) (lf 14103629349)) (node (lf 25954186911) (lf 14522662278152) (lf 25954186911) (lf 25954186911)) (node (lf 61196997) (lf 14315683870756) (lf 61196997) (lf 61196997)) (lf 200005))) (node (node (node (lf 9710085) (lf 13423691717656) (lf 9710085) (lf 9710085)) (node (lf 14914706987) (lf 13765134815262) (lf 14914706987) (lf 14914706987)) (node (lf 31325523593) (lf 16246162642992) (lf 31325523593) (lf 31325523593)) (node (lf 67492585) (lf 8390121199556650) (lf 67492585) (lf 67492585))) (node (node (lf 13380115) (lf 30107549740) (lf 13380115) (lf 13380115)) (node (lf 64320179) (lf 17066889341996) (lf 64320179) (lf 64320179)) (node (lf 14872050501780) (lf 6204150064894984) (lf 14872050501780) (lf 14872050501780)) (node (lf 9024343482937528) (lf 16799526607932) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 25443865) (lf 28505319500) (lf 25443865) (lf 25443865)) (node (lf 33468797593) (lf 7895892329801782) (lf 33468797593) (lf 33468797593)) (node (lf 48719) (lf 6485214337452052) (lf 48719) (lf 48719)) (lf 220441)) (node (node (lf 14107824649) (lf 7894513913724952) (lf 14107824649) (lf 14107824649)) (node (lf 8740698673) (lf 15349981936654) (lf 8740698673) (lf 8740698673)) (node (lf 62770887) (lf 9023439096567844) (lf 62770887) (lf 62770887)) (lf 206161))) (node (node (node (lf 6977933276680327) (lf 17068642594840) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123999911) (lf 22581631016) (lf 32123999911) (lf 32123999911)) (node (lf 5984586550283113540) (lf 29985120316) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 30729779) (lf 17615841949744) (lf 30729779) (lf 30729779))) (node (node (lf 8139287) (lf 14179608861742) (lf 8139287) (lf 8139287)) (node (lf 8470160935) (lf 14183076237356) (lf 8470160935) (lf 8470160935)) (node (lf 114375) (lf 7331012052807688) (lf 114375) (lf 114375)) (lf 67237108)) (node (node (lf 13567808037) (lf 5921852599843864) (lf 13567808037) (lf 13567808037)) (node (lf 17205419664538) (lf 7895069038252096) (lf 17205419664538) (lf 17205419664538)) (node (lf 54887) (lf 9018628733160484) (lf 54887) (lf 54887)) (lf 208167)) (node (node (lf 24876765833) (lf 15413596962840) (lf 24876765833) (lf 24876765833)) (node (lf 25954185905) (lf 28362962980) (lf 25954185905) (lf 25954185905)) (node (lf 61198025) (lf 8316178505166886) (lf 61198025) (lf 61198025)) (lf 215393))) (node (node (node (lf 52769417) (lf 14594742986782) (lf 52769417) (lf 52769417)) (node (lf 8737021481) (lf 7050091124785192) (lf 8737021481) (lf 8737021481)) (node (lf 7825252091006094) (lf 16248993536104) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65399509) (lf 13493731358776) (lf 65399509) (lf 65399509))) (node (node (lf 14955029) (lf 13426116558906) (lf 14955029) (lf 14955029)) (node (lf 94777) (lf 17072526508076) (lf 94777) (lf 94777)) (node (lf 31765017) (lf 8316999112361992) (lf 31765017) (lf 31765017)) (lf 131833)) (node (node (lf 24607806119) (lf 11565293129752) (lf 24607806119) (lf 24607806119)) (node (lf 17062723127) (lf 15420031539272) (lf 17062723127) (lf 17062723127)) (node (lf 124579) (lf 7330466055086116) (lf 124579) (lf 124579)) (lf 214327)) (node (node (lf 5372024291182003210) (lf 13215362734110) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 11428729413) (lf 16247770634278) (lf 11428729413) (lf 11428729413)) (node (lf 62773995) (lf 6697148158074922) (lf 62773995) (lf 62773995)) (lf 205711)))) (node (node (node (node (lf 9735) (lf 215423) (lf 9735) (lf 9735)) (node (lf 8468586027) (lf 7894102402167838) (lf 8468586027) (lf 8468586027)) (node (lf 14114132551) (lf 16383600024618) (lf 14114132551) (lf 14114132551)) (node (lf 62758575) (lf 6909216464862250) (lf 62758575) (lf 62758575))) (node (node (lf 27829026447) (lf 25007256620) (lf 27829026447) (lf 27829026447)) (node (lf 10774259140674578) (lf 12530312829996) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 43603) (lf 11288263542792) (lf 43603) (lf 43603)) (node (lf 6777925770114281528) (lf 17618526308412) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 79509) (lf 17068653080640) (lf 79509) (lf 79509)) (node (lf 33470902967) (lf 8741140826210350) (lf 33470902967) (lf 33470902967)) (node (lf 114331) (lf 13488094214158) (lf 114331) (lf 114331)) (lf 201993)) (node (node (lf 7661178377) (lf 7260508016634904) (lf 7661178377) (lf 7661178377)) (node (lf 25684700847) (lf 29966235656) (lf 25684700847) (lf 25684700847)) (node (lf 62245541) (lf 17614231336996) (lf 62245541) (lf 62245541)) (lf 206151))) (node (node (node (lf 3936775) (lf 13214557423128) (lf 3936775) (lf 3936775)) (node (lf 14914706959) (lf 7895476791712798) (lf 14914706959) (lf 14914706959)) (node (lf 8177645701663940) (lf 17620552187952) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 67492529) (lf 12668021796912) (lf 67492529) (lf 67492529))) (node (node (lf 11415071251) (lf 42794028) (lf 11415071251) (lf 11415071251)) (node (lf 48581269) (lf 14181197181996) (lf 48581269) (lf 48581269)) (node (lf 61017) (lf 6907837511914504) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 8176268870715454) (lf 33355323) (lf 33355323))) (node (node (lf 38679904286) (lf 51182668) (lf 38679904286) (lf 38679904286)) (node (lf 8471737899) (lf 7894518477127738) (lf 8471737899) (lf 8471737899)) (node (lf 114383) (lf 8316176089247764) (lf 114383) (lf 114383)) (lf 203041)) (node (node (lf 31317118629) (lf 7261744967225368) (lf 31317118629) (lf 31317118629)) (node (lf 17071665) (lf 14522665423892) (lf 17071665) (lf 17071665)) (node (lf 8671741968485542) (lf 8174478943081510) (lf 8671741968485542) (lf 8671741968485542)) (lf 217429))) (node (node (node (lf 9293625257364484) (lf 21918930974) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 25681546895) (lf 7048854174194728) (lf 25681546895) (lf 25681546895)) (node (lf 11688645606021700) (lf 32002333756) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 125557) (lf 8317004481071152) (lf 125557) (lf 125557))) (node (node (lf 41759383) (lf 15416559452206) (lf 41759383) (lf 41759383)) (node (lf 25684176551) (lf 26876612652) (lf 25684176551) (lf 25684176551)) (node (lf 102039) (lf 13487288907784) (lf 102039) (lf 102039)) (lf 17347440239)) (node (node (lf 10280713976038404) (lf 7047752515075096) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740173357) (lf 15418957797440) (lf 8740173357) (lf 8740173357)) (node (lf 118501) (lf 6696735035905060) (lf 118501) (lf 118501)) (lf 216365)) (node (node (lf 8175442375036068) (lf 6555859302240286) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 25953923248) (lf 15972892200996) (lf 25953923248) (lf 25953923248)) (node (lf 61197001) (lf 15965226039334) (lf 61197001) (lf 61197001)) (lf 221537))) (node (node (node (lf 73231) (lf 26213940254) (lf 73231) (lf 73231)) (node (lf 20897309677608) (lf 7894516061208616) (lf 20897309677608) (lf 20897309677608)) (node (lf 107089) (lf 17623919951980) (lf 107089) (lf 107089)) (node (lf 126583) (lf 17616915691576) (lf 126583) (lf 126583))) (node (node (lf 5047131659050690568) (lf 14594750326842) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664849433) (lf 6767929756511278) (lf 7664849433) (lf 7664849433)) (node (lf 56994457) (lf 8599298724896776) (lf 56994457) (lf 56994457)) (lf 131777)) (node (node (lf 24607805063) (lf 11977602127896) (lf 24607805063) (lf 24607805063)) (node (lf 8471211567) (lf 8741144315871304) (lf 8471211567) (lf 8471211567)) (node (lf 28627557) (lf 9019315927932964) (lf 28627557) (lf 28627557)) (lf 205113)) (node (node (lf 31452649122) (lf 17063668111390) (lf 31452649122) (lf 31452649122)) (node (lf 28506688194) (lf 15348110221354) (lf 28506688194) (lf 28506688194)) (node (lf 65920747) (lf 8315629286219818) (lf 65920747) (lf 65920747)) (lf 199029)))) (node (node (node (node (lf 75399) (lf 23396648494) (lf 75399) (lf 75399)) (node (lf 14911036967) (lf 7261196016713758) (lf 14911036967) (lf 14911036967)) (node (lf 10890807817) (lf 17622161227818) (lf 10890807817) (lf 10890807817)) (node (lf 67493613) (lf 7331841249937450) (lf 67493613) (lf 67493613))) (node (node (lf 107151) (lf 26886311980) (lf 107151) (lf 107151)) (node (lf 63794867) (lf 15416541862956) (lf 63794867) (lf 63794867)) (node (lf 108179) (lf 8314800089090056) (lf 108179) (lf 108179)) (node (lf 34559355577) (lf 17620136927292) (lf 34559355577) (lf 34559355577))) (node (node (lf 5155429569463331854) (lf 14183106911304) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50688681) (lf 7894105623393334) (lf 50688681) (lf 50688681)) (node (lf 128715) (lf 16786641680398) (lf 128715) (lf 128715)) (lf 206095)) (node (node (lf 6587435529) (lf 6768201681630232) (lf 6587435529) (lf 6587435529)) (node (lf 6768549873409182) (lf 16247762769928) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 29151847) (lf 8317002870458404) (lf 29151847) (lf 29151847)) (lf 212301))) (node (node (node (lf 10231303) (lf 13765812719640) (lf 10231303) (lf 10231303)) (node (lf 23802500751) (lf 15414402269214) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701663880) (lf 15349992946744) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61186737) (lf 9019867294363696) (lf 61186737) (lf 61186737))) (node (node (lf 40184467) (lf 12805219316782) (lf 40184467) (lf 40184467)) (node (lf 24742807700) (lf 13769684058156) (lf 24742807700) (lf 24742807700)) (node (lf 111315) (lf 8385581150655496) (lf 111315) (lf 111315)) (node (lf 128747) (lf 8317831799152708) (lf 128747) (lf 128747))) (node (node (lf 22051) (lf 27700034638) (lf 22051) (lf 22051)) (node (lf 8471209515) (lf 15418152491066) (lf 8471209515) (lf 8471209515)) (node (lf 6345578553394901072) (lf 17612083853332) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 202021)) (node (node (lf 24874667657) (lf 13764329508888) (lf 24874667657) (lf 24874667657)) (node (lf 17331157561) (lf 14522669618212) (lf 17331157561) (lf 17331157561)) (node (lf 16267907625) (lf 8174891259944998) (lf 16267907625) (lf 16267907625)) (lf 214359))) (node (node (node (lf 9293627408781828) (lf 13424767036446) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 6697148857535630) (lf 6767928951204904) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14918913551) (lf 34393341500) (lf 14918913551) (lf 14918913551)) (node (lf 13096848487663700) (lf 9023165829271600) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 48049811) (lf 23396678702) (lf 48049811) (lf 48049811)) (node (lf 25683650215) (lf 33317492780) (lf 25683650215) (lf 25683650215)) (node (lf 25473621) (lf 16373517940744) (lf 25473621) (lf 25473621)) (lf 6886012574026480702)) (node (node (lf 85543) (lf 7892177451498520) (lf 85543) (lf 85543)) (node (lf 42429610540) (lf 8739906291539008) (lf 42429610540) (lf 42429610540)) (node (lf 120551) (lf 8315216164049956) (lf 120551) (lf 120551)) (lf 203057)) (node (node (lf 87595) (lf 7259546749259806) (lf 87595) (lf 87595)) (node (lf 17618139967664) (lf 17622159654948) (lf 17618139967664) (lf 17618139967664)) (node (lf 65393321) (lf 6909215927991334) (lf 65393321) (lf 65393321)) (lf 199017))) (node (node (node (lf 9502945590383622) (lf 13770111881256) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 46489257) (lf 7261747114709032) (lf 46489257) (lf 46489257)) (node (lf 13040392777) (lf 6905913366551560) (lf 13040392777) (lf 13040392777)) (node (lf 65400563) (lf 8319479455993912) (lf 65400563) (lf 65400563))) (node (node (lf 14868143221908) (lf 26221280314) (lf 14868143221908) (lf 14868143221908)) (node (lf 16257413673) (lf 7894104549651502) (lf 16257413673) (lf 16257413673)) (node (lf 65385161) (lf 5992632319232014) (lf 65385161) (lf 65385161)) (lf 34559345345)) (node (node (lf 8104935923207842) (lf 20421040152) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062196783) (lf 28487231564) (lf 17062196783) (lf 17062196783)) (node (lf 30726757) (lf 7331015810904100) (lf 30726757) (lf 30726757)) (lf 203069)) (node (node (lf 8200149547) (lf 6767377853209630) (lf 8200149547) (lf 8200149547)) (node (lf 101959) (lf 28364535850) (lf 101959) (lf 101959)) (node (lf 61707947) (lf 8315766725174314) (lf 61707947) (lf 61707947)) (lf 203659)))) (node (node (node (node (lf 26080781446) (lf 13422886408216) (lf 26080781446) (lf 26080781446)) (node (lf 8468059687) (lf 13215378997278) (lf 8468059687) (lf 8468059687)) (node (lf 5911824443228325896) (lf 15349990849584) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62771889) (lf 8177090820087850) (lf 62771889) (lf 62771889))) (node (node (lf 90761) (lf 27691621420) (lf 90761) (lf 90761)) (node (lf 32664020627) (lf 13218583964716) (lf 32664020627) (lf 32664020627)) (node (lf 6128138514200037396) (lf 11425702497288) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 9024343486091480) (lf 17623358165052) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 15281266963598) (lf 26886339656) (lf 15281266963598) (lf 15281266963598)) (node (lf 65368745) (lf 7894517940256822) (lf 65368745) (lf 65368745)) (node (lf 25475669) (lf 8177087061991438) (lf 25475669) (lf 25475669)) (lf 211225)) (node (node (lf 14103628297) (lf 7050088977301528) (lf 14103628297) (lf 14103628297)) (node (lf 13219822918814) (lf 14522663851022) (lf 13219822918814) (lf 13219822918814)) (node (lf 64869095) (lf 8319476771639332) (lf 64869095) (lf 64869095)) (lf 213327))) (node (node (node (lf 52236935) (lf 14182424550424) (lf 52236935) (lf 52236935)) (node (lf 32124526247) (lf 14178781255720) (lf 32124526247) (lf 32124526247)) (node (lf 28088907) (lf 16247775352888) (lf 28088907) (lf 28088907)) (node (lf 16386971771056) (lf 15966568216624) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 78485) (lf 13767291998254) (lf 78485) (lf 78485)) (node (lf 93751) (lf 15418957791276) (lf 93751) (lf 93751)) (node (lf 111255) (lf 8315624722817032) (lf 111255) (lf 111255)) (node (lf 67499757) (lf 8390126299830352) (lf 67499757) (lf 67499757))) (node (node (lf 87715) (lf 17072546181216) (lf 87715) (lf 87715)) (node (lf 25684694683) (lf 17067427819578) (lf 25684694683) (lf 25684694683)) (node (lf 34418834640) (lf 11429460593700) (lf 34418834640) (lf 34418834640)) (lf 197927)) (node (node (lf 31319216805) (lf 7895475986406424) (lf 31319216805) (lf 31319216805)) (node (lf 17331155505) (lf 12116664541220) (lf 17331155505) (lf 17331155505)) (node (lf 6489412817325690920) (lf 8175028698899494) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 215387))) (node (node (node (lf 22722974343) (lf 13765814292510) (lf 22722974343) (lf 22722974343)) (node (lf 8386960926002318) (lf 12529526402088) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020685853485730830) (lf 17622166470718) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65399539) (lf 16241715607602) (lf 65399539) (lf 65399539))) (node (node (lf 6414433838244998) (lf 14182432414774) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668436978558118) (lf 17070110579756) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473609) (lf 7331424369671176) (lf 25473609) (lf 25473609)) (lf 17347441249)) (node (node (lf 5298136284355380230) (lf 6415121007530008) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697631) (lf 14594331945024) (lf 8740697631) (lf 8740697631)) (node (lf 124651) (lf 6486041118662692) (lf 124651) (lf 124651)) (lf 199987)) (node (node (lf 5370334616419582986) (lf 11566111543326) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 101059) (lf 15349182918694) (lf 101059) (lf 101059)) (node (lf 120427) (lf 8319477040074790) (lf 120427) (lf 120427)) (lf 209257))) (node (node (node (lf 41754247) (lf 15415754145832) (lf 41754247) (lf 41754247)) (node (lf 50684585) (lf 14178781272104) (lf 50684585) (lf 50684585)) (node (lf 54894281) (lf 10188751906824) (lf 54894281) (lf 54894281)) (node (lf 17075645566134) (lf 16243326221372) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 79387) (lf 26222827584) (lf 79387) (lf 79387)) (node (lf 10985779033828392) (lf 7894516866514990) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 47691) (lf 8174063404992526) (lf 47691) (lf 47691)) (lf 201607)) (node (node (lf 86569) (lf 17062862805016) (lf 86569) (lf 86569)) (node (lf 17062194719) (lf 15421650026580) (lf 17062194719) (lf 17062194719)) (node (lf 30722597) (lf 8597653215539236) (lf 30722597) (lf 30722597)) (lf 217409)) (node (node (lf 14645746219) (lf 6556821374921758) (lf 14645746219) (lf 14645746219)) (node (lf 54366919) (lf 15349989276714) (lf 54366919) (lf 54366919)) (node (lf 121573) (lf 13079533877290) (lf 121573) (lf 121573)) (lf 215971))))) (node (node (node (node (node (lf 9733) (lf 210303) (lf 9733) (lf 9733)) (node (lf 10562741395806756) (lf 6768202486936606) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 8106588688450694) (lf 15972893773866) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772911) (lf 16378081343530) (lf 62772911) (lf 62772911))) (node (node (lf 54353551) (lf 23396637740) (lf 54353551) (lf 54353551)) (node (lf 15450533427) (lf 8741140020903976) (lf 15450533427) (lf 15450533427)) (node (lf 59089609) (lf 5992631513925640) (lf 59089609) (lf 59089609)) (node (lf 17345860153) (lf 16244131530812) (lf 17345860153) (lf 17345860153))) (node (node (lf 41760403) (lf 15418975371328) (lf 41760403) (lf 41760403)) (node (lf 48590489) (lf 15416541878318) (lf 48590489) (lf 48590489)) (node (lf 6237280849675981850) (lf 6696732083115022) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 208131)) (node (node (lf 7663276583) (lf 6556820569615384) (lf 7663276583) (lf 7663276583)) (node (lf 25954184879) (lf 15347295998984) (lf 25954184879) (lf 25954184879)) (node (lf 61196965) (lf 15964957603876) (lf 61196965) (lf 61196965)) (lf 202053))) (node (node (node (lf 18098693) (lf 12528862129176) (lf 18098693) (lf 18098693)) (node (lf 14910510607) (lf 14589757528094) (lf 14910510607) (lf 14910510607)) (node (lf 31329718981) (lf 16247773255728) (lf 31329718981) (lf 31329718981)) (node (lf 62247633) (lf 8601227433662506) (lf 62247633) (lf 62247633))) (node (node (lf 47000211) (lf 30115938348) (lf 47000211) (lf 47000211)) (node (lf 47008405) (lf 24460684332) (lf 47008405) (lf 47008405)) (node (lf 16796599297172) (lf 6485625043702792) (lf 16796599297172) (lf 16796599297172)) (node (lf 9024343214502072) (lf 17624163474492) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 25461279) (lf 30115938380) (lf 25461279) (lf 25461279)) (node (lf 8738943295639704) (lf 15417623494710) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 65119) (lf 6485626654315540) (lf 65119) (lf 65119)) (lf 210207)) (node (node (lf 23800925861) (lf 8738938850148376) (lf 23800925861) (lf 23800925861)) (node (lf 17071677) (lf 15972886433806) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 6204154091426854) (lf 62770855) (lf 62770855)) (lf 209233))) (node (node (node (lf 70153) (lf 21917400088) (lf 70153) (lf 70153)) (node (lf 25681548943) (lf 6415535471877160) (lf 25681548943) (lf 25681548943)) (node (lf 11687544482993220) (lf 31197024316) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 64349875) (lf 8316592164207664) (lf 64349875) (lf 64349875))) (node (node (lf 14430743) (lf 14182430317614) (lf 14430743) (lf 14430743)) (node (lf 5588619561984091158) (lf 14595394670636) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126687) (lf 8316174478635016) (lf 126687) (lf 126687)) (lf 67237100)) (node (node (lf 10276865685341188) (lf 10878089968664) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17205419660442) (lf 8739493974675520) (lf 17205419660442) (lf 17205419660442)) (node (lf 58983) (lf 6204153822991396) (lf 58983) (lf 58983)) (lf 197931)) (node (node (lf 31321318057) (lf 11566090047518) (lf 31321318057) (lf 31321318057)) (node (lf 34544647865) (lf 29973575716) (lf 34544647865) (lf 34544647865)) (node (lf 61197993) (lf 9019865952186406) (lf 61197993) (lf 61197993)) (lf 217441))) (node (node (node (lf 52777609) (lf 15415081746462) (lf 52777609) (lf 52777609)) (node (lf 8737020457) (lf 13216708067368) (lf 8737020457) (lf 8737020457)) (node (lf 8389164252632206) (lf 16386432490600) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 127733) (lf 14318368225336) (lf 127733) (lf 127733))) (node (node (lf 7656974857) (lf 13770116599866) (lf 7656974857) (lf 7656974857)) (node (lf 8739122729) (lf 30097850412) (lf 8739122729) (lf 8739122729)) (node (lf 59093717) (lf 8177086256685064) (lf 59093717) (lf 59093717)) (lf 67498721)) (node (node (lf 23532490375) (lf 7470652178059288) (lf 23532490375) (lf 23532490375)) (node (lf 8740691487) (lf 7895482428857416) (lf 8740691487) (lf 8740691487)) (node (lf 100003) (lf 8174890991509540) (lf 100003) (lf 100003)) (lf 219447)) (node (node (lf 31590276779) (lf 13765120645150) (lf 31590276779) (lf 31590276779)) (node (lf 13578312261) (lf 16385209588774) (lf 13578312261) (lf 13578312261)) (node (lf 65919723) (lf 6908254392180778) (lf 65919723) (lf 65919723)) (lf 207215)))) (node (node (node (node (lf 34311) (lf 217471) (lf 34311) (lf 34311)) (node (lf 6589011471) (lf 12803062133790) (lf 6589011471) (lf 6589011471)) (node (lf 10890808841) (lf 16385210637354) (lf 10890808841) (lf 10890808841)) (node (lf 32138698415) (lf 7331428933073962) (lf 32138698415) (lf 32138698415))) (node (node (lf 14179607584390) (lf 26221245484) (lf 14179607584390) (lf 14179607584390)) (node (lf 10774259677545490) (lf 12805191785516) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 109267) (lf 6907425195051016) (lf 109267) (lf 109267)) (node (lf 6777925769845846072) (lf 15970863194172) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 78996) (lf 25812597824) (lf 78996) (lf 78996)) (node (lf 24878338713) (lf 15416549752878) (lf 24878338713) (lf 24878338713)) (node (lf 108235) (lf 15962004813838) (lf 108235) (lf 108235)) (lf 206089)) (node (node (lf 14107824679) (lf 7893826718952472) (lf 14107824679) (lf 14107824679)) (node (lf 25684700831) (lf 14527762571272) (lf 25684700831) (lf 25684700831)) (node (lf 64342725) (lf 8316590553594916) (lf 64342725) (lf 64342725)) (lf 213321))) (node (node (node (lf 6033927) (lf 13216056901656) (lf 6033927) (lf 6033927)) (node (lf 5444222897855681550) (lf 14177451678750) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 7614145052117128) (lf 17622162800688) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62235313) (lf 6697698719199280) (lf 62235313) (lf 62235313))) (node (node (lf 11415071237) (lf 51182636) (lf 11415071237) (lf 11415071237)) (node (lf 64320165) (lf 15418152481836) (lf 64320165) (lf 64320165)) (node (lf 60999) (lf 7330049980126216) (lf 60999) (lf 60999)) (node (lf 32302651) (lf 9020693807138878) (lf 32302651) (lf 32302651))) (node (node (lf 83491) (lf 14596229081166) (lf 83491) (lf 83491)) (node (lf 8202774059) (lf 8738943413551162) (lf 8202774059) (lf 8202774059)) (node (lf 114335) (lf 13076581087252) (lf 114335) (lf 114335)) (lf 206113)) (node (node (lf 24876765863) (lf 7472851201331224) (lf 24876765863) (lf 24876765863)) (node (lf 17331158577) (lf 15348104454164) (lf 17331158577) (lf 17331158577)) (node (lf 119401) (lf 6486041387098150) (lf 119401) (lf 119401)) (lf 221525))) (node (node (node (lf 9293627404848132) (lf 26213898270) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32128196263) (lf 7893279110618152) (lf 32128196263) (lf 32128196263)) (node (lf 14919441991) (lf 32807643196) (lf 14919441991) (lf 14919441991)) (node (lf 16271074901) (lf 9020691928090672) (lf 16271074901) (lf 16271074901))) (node (node (lf 40185479) (lf 15419380908078) (lf 40185479) (lf 40185479)) (node (lf 33201943223) (lf 27669338156) (lf 33201943223) (lf 33201943223)) (node (lf 126615) (lf 14311925774344) (lf 126615) (lf 126615)) (lf 17347436095)) (node (node (lf 10280714512909316) (lf 10878098357272) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 21723960603692) (lf 17068231530560) (lf 21723960603692) (lf 21723960603692)) (node (lf 120549) (lf 6907841270010916) (lf 120549) (lf 120549)) (lf 220463)) (node (node (lf 8174891678910600) (lf 6766965536346142) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17618139967664) (lf 16246159497252) (lf 17618139967664) (lf 17618139967664)) (node (lf 61196969) (lf 16240104994854) (lf 61196969) (lf 61196969)) (lf 197987))) (node (node (node (lf 10611334667) (lf 22591330344) (lf 10611334667) (lf 10611334667)) (node (lf 20899323730984) (lf 8738940997632040) (lf 20899323730984) (lf 20899323730984)) (node (lf 10892384841) (lf 5991119685426184) (lf 10892384841) (lf 10892384841)) (node (lf 33354359) (lf 8316593237949496) (lf 33354359) (lf 33354359))) (node (node (lf 24870464137) (lf 15418170064954) (lf 24870464137) (lf 24870464137)) (node (lf 16255315497) (lf 7893829671742510) (lf 16255315497) (lf 16255315497)) (node (lf 59093705) (lf 9021511193108488) (lf 59093705) (lf 59093705)) (lf 67486401)) (node (node (lf 31052357287) (lf 12527360038936) (lf 31052357287) (lf 31052357287)) (node (lf 8471211551) (lf 15420039413832) (lf 8471211551) (lf 8471211551)) (node (lf 30724709) (lf 9019453366887460) (lf 30724709) (lf 30724709)) (lf 212283)) (node (node (lf 31455794850) (lf 21239453726) (lf 31455794850) (lf 31455794850)) (node (lf 30654171842) (lf 14523744937002) (lf 30654171842) (lf 30654171842)) (node (lf 62772939) (lf 8385998030921770) (lf 62772939) (lf 62772939)) (lf 200053)))) (node (node (node (node (lf 99975) (lf 30115938339) (lf 99975) (lf 99975)) (node (lf 8468585999) (lf 7472302250819614) (lf 8468585999) (lf 8468585999)) (node (lf 14112033289) (lf 15349185540144) (lf 14112033289) (lf 14112033289)) (node (lf 62773969) (lf 8176266186360874) (lf 62773969) (lf 62773969))) (node (node (lf 46472841) (lf 26894700588) (lf 46472841) (lf 46472841)) (node (lf 49112723) (lf 17065815596076) (lf 49112723) (lf 49112723)) (node (lf 109141) (lf 9018487536109576) (lf 109141) (lf 109141)) (node (lf 33484559065) (lf 16248963387452) (lf 33484559065) (lf 33484559065))) (node (node (lf 25677344399) (lf 15420049113160) (lf 25677344399) (lf 25677344399)) (node (lf 50688665) (lf 12806283359286) (lf 50688665) (lf 50688665)) (node (lf 104091) (lf 17611278546958) (lf 104091) (lf 104091)) (lf 208143)) (node (node (lf 14105727525) (lf 7260782894543896) (lf 14105727525) (lf 14105727525)) (node (lf 13219823971502) (lf 17622152314888) (lf 13219823971502) (lf 13219823971502)) (node (lf 27577895) (lf 8177090014781476) (lf 27577895) (lf 27577895)) (lf 215373))) (node (node (node (lf 37556871) (lf 13770107686936) (lf 37556871) (lf 37556871)) (node (lf 32124526251) (lf 13216704911400) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701662856) (lf 14318369022008) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 67478193) (lf 13080339183664) (lf 67478193) (lf 67478193))) (node (node (lf 28628560531) (lf 13425308103726) (lf 28628560531) (lf 28628560531)) (node (lf 32797451428) (lf 25789759532) (lf 32797451428) (lf 32797451428)) (node (lf 114393) (lf 12112897269768) (lf 114393) (lf 114393)) (node (lf 128699) (lf 9021519246172228) (lf 128699) (lf 128699))) (node (node (lf 26147) (lf 15421659725908) (lf 26147) (lf 26147)) (node (lf 7932237339) (lf 7895892866672698) (lf 7932237339) (lf 7932237339)) (node (lf 17622443339984) (lf 5992772710976548) (lf 17622443339984) (lf 17622443339984)) (lf 204069)) (node (node (lf 31321313959) (lf 14588952221720) (lf 31321313959) (lf 31321313959)) (node (lf 17070641) (lf 15347303339044) (lf 17070641) (lf 17070641)) (node (lf 12674634408839240) (lf 8315628749348902) (lf 12674634408839240) (lf 12674634408839240)) (lf 218455))) (node (node (node (lf 40178311) (lf 13425303909406) (lf 40178311) (lf 40178311)) (node (lf 8386960926004390) (lf 7049403930012712) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485732934) (lf 34418262076) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 25579378755668) (lf 8601228238968880) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 41758343) (lf 26218134574) (lf 41758343) (lf 41758343)) (node (lf 25683644055) (lf 33069100) (lf 25683644055) (lf 25683644055)) (node (lf 23374409) (lf 16785836374024) (lf 23374409) (lf 23374409)) (lf 6886012573489609790)) (node (node (lf 7394316839) (lf 8736602387921944) (lf 7394316839) (lf 7394316839)) (node (lf 97855) (lf 14182015081536) (lf 97855) (lf 97855)) (node (lf 124647) (lf 8385584908751908) (lf 124647) (lf 124647)) (lf 207153)) (node (node (lf 7931189803) (lf 7470652983365662) (lf 7931189803) (lf 7931189803)) (node (lf 34410426544) (lf 14522670142502) (lf 34410426544) (lf 34410426544)) (node (lf 61182633) (lf 7331428396203046) (lf 61182633) (lf 61182633)) (lf 201065))) (node (node (node (lf 9505146761122822) (lf 26216536104) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 50684591) (lf 7895065817026600) (lf 50684591) (lf 50684591)) (node (lf 23100636305480) (lf 7328125834763272) (lf 23100636305480) (lf 23100636305480)) (node (lf 65400551) (lf 13494536666172) (lf 65400551) (lf 65400551))) (node (node (lf 7612489329617032) (lf 13769707917376) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16257413657) (lf 12805209617454) (lf 16257413657) (lf 16257413657)) (node (lf 56988313) (lf 6203738553337870) (lf 56988313) (lf 56988313)) (lf 67486401)) (node (node (lf 8104385361822854) (lf 14176633772056) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062196767) (lf 17072526508108) (lf 17062196767) (lf 17062196767)) (node (lf 28625477) (lf 8175440747327524) (lf 28625477) (lf 28625477)) (lf 205117)) (node (node (lf 14642600491) (lf 7259959066123294) (lf 14642600491) (lf 14642600491)) (node (lf 20746823) (lf 29975148586) (lf 20746823) (lf 20746823)) (node (lf 121453) (lf 12667216490538) (lf 121453) (lf 121453)) (lf 211321)))) (node (node (node (node (lf 5509637) (lf 21917358104) (lf 5509637) (lf 5509637)) (node (lf 6319525391) (lf 7261745772531742) (lf 6319525391) (lf 6319525391)) (node (lf 5912387943877871624) (lf 15350796159024) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 67493585) (lf 8317828309491754) (lf 67493585) (lf 67493585))) (node (node (lf 107145) (lf 27700010028) (lf 107145) (lf 107145)) (node (lf 8527424342803602) (lf 24447577132) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6128983214411523092) (lf 7329775102217224) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 9024343486091448) (lf 16386939738172) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 15281266961550) (lf 26894728264) (lf 15281266961550) (lf 15281266961550)) (node (lf 65368729) (lf 13218600222774) (lf 65368729) (lf 65368729)) (node (lf 25475661) (lf 8389842563551246) (lf 25475661) (lf 25475661)) (lf 213273)) (node (node (lf 7663276553) (lf 13214560583704) (lf 7663276553) (lf 7663276553)) (node (lf 13150432353438) (lf 15347297571854) (lf 13150432353438) (lf 13150432353438)) (node (lf 61198023) (lf 8389845516341284) (lf 61198023) (lf 61198023)) (lf 215375))) (node (node (node (lf 43851399) (lf 14594741413912) (lf 43851399) (lf 43851399)) (node (lf 25682075279) (lf 14591099689000) (lf 25682075279) (lf 25682075279)) (node (lf 31461054146) (lf 17622164897848) (lf 31461054146) (lf 31461054146)) (node (lf 17624191836336) (lf 16241447172144) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 55915157) (lf 13770113454126) (lf 55915157) (lf 55915157)) (node (lf 8470687283) (lf 17068231524396) (lf 8470687283) (lf 8470687283)) (node (lf 108231) (lf 9019312169836552) (lf 108231) (lf 108231)) (lf 65923821)) (node (node (lf 91811) (lf 30107565152) (lf 91811) (lf 91811)) (node (lf 33738815147) (lf 13769685110848) (lf 33738815147) (lf 33738815147)) (node (lf 17622443339984) (lf 7329778860313636) (lf 17622443339984) (lf 17622443339984)) (lf 200999)) (node (node (lf 24874666633) (lf 7895888303269912) (lf 24874666633) (lf 24874666633)) (node (lf 33849913) (lf 15348108648484) (lf 33849913) (lf 33849913)) (node (lf 12674634408824872) (lf 12666679619622) (lf 12674634408824872) (lf 12674634408824872)) (lf 207763))) (node (node (node (lf 27017941639) (lf 13770109259806) (lf 27017941639) (lf 27017941639)) (node (lf 90673) (lf 6768203829113896) (lf 90673) (lf 90673)) (node (lf 6020685853350202382) (lf 16797534316612) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64349909) (lf 17616110385202) (lf 64349909) (lf 64349909))) (node (node (lf 78361) (lf 15417633194038) (lf 78361) (lf 78361)) (node (lf 8668436978558102) (lf 27681922092) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 31769177) (lf 8175849306094600) (lf 31769177) (lf 31769177)) (lf 17347441217)) (node (node (lf 5299825684777029154) (lf 6555858496933912) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062723131) (lf 8741143242129472) (lf 17062723131) (lf 17062723131)) (node (lf 120515) (lf 12116655366180) (lf 120515) (lf 120515)) (lf 202035)) (node (node (lf 5372024291182269986) (lf 11978407434270) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 102083) (lf 29974100006) (lf 102083) (lf 102083)) (node (lf 29153899) (lf 9023164487094310) (lf 29153899) (lf 29153899)) (lf 199021))) (node (node (node (lf 45948551) (lf 15419379335208) (lf 45948551) (lf 45948551)) (node (lf 50684585) (lf 15415736571944) (lf 50684585) (lf 50684585)) (node (lf 59089615) (lf 6695219449309192) (lf 59089615) (lf 59089615)) (node (lf 127609) (lf 16793084132412) (lf 127609) (lf 127609))) (node (node (lf 15482395) (lf 14182024780864) (lf 15482395) (lf 15482395)) (node (lf 10985779033828376) (lf 8738941802938414) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 63069) (lf 8314800894396430) (lf 63069) (lf 63069)) (lf 203659)) (node (node (lf 6587436581) (lf 20434147352) (lf 6587436581) (lf 6587436581)) (node (lf 17062190623) (lf 17070917480532) (lf 17062190623) (lf 17062190623)) (node (lf 26511909) (lf 9019865683750948) (lf 26511909) (lf 26511909)) (lf 220481)) (node (node (lf 8200149541) (lf 6767927609027614) (lf 8200149541) (lf 8200149541)) (node (lf 60658375) (lf 14526160865322) (lf 60658375) (lf 60658375)) (node (lf 122479) (lf 13491852310570) (lf 122479) (lf 122479)) (lf 219513))))) (node (node (node (node (node (lf 17925) (lf 211867) (lf 17925) (lf 17925)) (node (lf 89647) (lf 7049677465744414) (lf 89647) (lf 89647)) (node (lf 102985) (lf 16246161070122) (lf 102985) (lf 102985)) (node (lf 62770895) (lf 16790399776810) (lf 62770895) (lf 62770895))) (node (node (lf 23529856647) (lf 24470383660) (lf 23529856647) (lf 23529856647)) (node (lf 10770410849977362) (lf 15415744446504) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 107209) (lf 6203737748031496) (lf 107209) (lf 107209)) (node (lf 6777925770117427256) (lf 16381571008572) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 49102491) (lf 15419385626688) (lf 49102491) (lf 49102491)) (node (lf 65368759) (lf 7895478939196462) (lf 65368759) (lf 65368759)) (node (lf 114379) (lf 8315213211259918) (lf 114379) (lf 114379)) (lf 222127)) (node (node (lf 6587436553) (lf 6767926803721240) (lf 6587436553) (lf 6587436553)) (node (lf 25954184863) (lf 15348101308424) (lf 25954184863) (lf 25954184863)) (node (lf 64346853) (lf 16239836559396) (lf 64346853) (lf 64346853)) (lf 206149))) (node (node (node (lf 18106885) (lf 13424765463576) (lf 18106885) (lf 18106885)) (node (lf 14914706983) (lf 15414394394654) (lf 14914706983) (lf 14914706983)) (node (lf 31325522569) (lf 16385212210224) (lf 31325522569) (lf 31325522569)) (node (lf 62247601) (lf 9023439901874218) (lf 62247601) (lf 62247601))) (node (node (lf 7400970914441363) (lf 33328787500) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64317093) (lf 13219120837676) (lf 64317093) (lf 64317093)) (node (lf 16796195850388) (lf 11700580406280) (lf 16796195850388) (lf 16796195850388)) (node (lf 128635) (lf 17624968783932) (lf 128635) (lf 128635))) (node (node (lf 25461273) (lf 33337176140) (lf 25461273) (lf 25461273)) (node (lf 95803) (lf 7050093540704314) (lf 95803) (lf 95803)) (node (lf 48671) (lf 12114507882516) (lf 48671) (lf 48671)) (lf 215327)) (node (node (lf 24874667685) (lf 13214573690904) (lf 24874667685) (lf 24874667685)) (node (lf 8740696625) (lf 16247764342798) (lf 8740696625) (lf 8740696625)) (node (lf 64868007) (lf 11704606938150) (lf 64868007) (lf 64868007)) (lf 211285))) (node (node (node (lf 9808654857) (lf 26212367384) (lf 9808654857) (lf 9808654857)) (node (lf 32128196267) (lf 6556272961281064) (lf 32128196267) (lf 32128196267)) (node (lf 11688643994620996) (lf 31730751548) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 64874163) (lf 7331842055243824) (lf 64874163) (lf 64874163))) (node (node (lf 14433815) (lf 14591925725230) (lf 14433815) (lf 14433815)) (node (lf 5588619561984085014) (lf 15420031537196) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114327) (lf 9019861925654536) (lf 114327) (lf 114327)) (lf 65661164)) (node (node (lf 10280714513697314) (lf 6555171302161432) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17205014647962) (lf 13769698218048) (lf 17205014647962) (lf 17205014647962)) (node (lf 58987) (lf 6485628801799204) (lf 58987) (lf 58987)) (lf 199979)) (node (node (lf 31321313929) (lf 6133646834028574) (lf 31321313929) (lf 31321313929)) (node (lf 34544647857) (lf 15349987703844) (lf 34544647857) (lf 34544647857)) (node (lf 33481412265) (lf 13491315439654) (lf 33481412265) (lf 33481412265)) (lf 218465))) (node (node (node (lf 13766483841670) (lf 15419376713758) (lf 13766483841670) (lf 13766483841670)) (node (lf 10700453750265896) (lf 7261197358891048) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 8389164252630158) (lf 17623383081064) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125669) (lf 15967641958456) (lf 125669) (lf 125669))) (node (node (lf 14955017) (lf 26221254714) (lf 14955017) (lf 14955017)) (node (lf 8739122713) (lf 33319088172) (lf 8739122713) (lf 8739122713)) (node (lf 56994505) (lf 8317823746088968) (lf 56994505) (lf 56994505)) (lf 67498689)) (node (node (lf 31050257063) (lf 7892864646271000) (lf 31050257063) (lf 31050257063)) (node (lf 17062723119) (lf 8739907365280840) (lf 17062723119) (lf 17062723119)) (node (lf 8530729332999330) (lf 8315628480913444) (lf 8530729332999330) (lf 8530729332999330)) (lf 198969)) (node (node (lf 25010198178) (lf 14589757511710) (lf 25010198178) (lf 25010198178)) (node (lf 5840188786643076100) (lf 17622160179238) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62248651) (lf 7330466860392490) (lf 62248651) (lf 62248651)) (lf 209263)))) (node (node (node (node (lf 9739) (lf 219519) (lf 9739) (lf 9739)) (node (lf 14911036971) (lf 7050089782607902) (lf 14911036971) (lf 14911036971)) (node (lf 14112034313) (lf 16795916888106) (lf 14112034313) (lf 14112034313)) (node (lf 16455422287022) (lf 8316591358901290) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 73353) (lf 25812566060) (lf 73353) (lf 73353)) (node (lf 49114803) (lf 13217510218796) (lf 49114803) (lf 49114803)) (node (lf 108227) (lf 7329637663262728) (lf 108227) (lf 108227)) (node (lf 34559356649) (lf 16245742149692) (lf 34559356649) (lf 34559356649))) (node (node (lf 81439) (lf 26222853184) (lf 81439) (lf 81439)) (node (lf 33468804777) (lf 17065817206830) (lf 33468804777) (lf 33468804777)) (node (lf 128723) (lf 16236883769358) (lf 128723) (lf 128723)) (lf 208137)) (node (node (lf 14103629321) (lf 8738251655375896) (lf 14103629321) (lf 14103629321)) (node (lf 25684696735) (lf 15352396292104) (lf 25684696735) (lf 25684696735)) (node (lf 64342693) (lf 7331840444631076) (lf 64342693) (lf 64342693)) (lf 214345))) (node (node (node (lf 10228231) (lf 13214558224408) (lf 10228231) (lf 10228231)) (node (lf 23802500775) (lf 7895889108576286) (lf 23802500775) (lf 23802500775)) (node (lf 8177095005538440) (lf 29977245746) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 67490513) (lf 8175442357940272) (lf 67490513) (lf 67490513))) (node (node (lf 18977855382532) (lf 12530341407790) (lf 18977855382532) (lf 18977855382532)) (node (lf 64320149) (lf 17067426214956) (lf 64320149) (lf 64320149)) (node (lf 36375) (lf 8174474916549640) (lf 36375) (lf 36375)) (node (lf 32298555) (lf 8177093504442430) (lf 32298555) (lf 32298555))) (node (node (lf 18979) (lf 15420862808142) (lf 18979) (lf 18979)) (node (lf 8202774043) (lf 13219137093690) (lf 8202774043) (lf 8202774043)) (node (lf 115297) (lf 13488899520532) (lf 115297) (lf 115297)) (lf 198949)) (node (node (lf 23800925833) (lf 7895063669542936) (lf 23800925833) (lf 23800925833)) (node (lf 8740172337) (lf 29969381396) (lf 8740172337) (lf 8740172337)) (node (lf 16267922985) (lf 12116923801638) (lf 16267922985) (lf 16267922985)) (lf 210263))) (node (node (node (lf 4758337233296296964) (lf 13423693290526) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32123997839) (lf 11979770584104) (lf 32123997839) (lf 32123997839)) (node (lf 10892381711) (lf 34393335356) (lf 10892381711) (lf 10892381711)) (node (lf 16271067733) (lf 8317829114798128) (lf 16271067733) (lf 16271067733))) (node (node (lf 48050839) (lf 17065826906158) (lf 48050839) (lf 48050839)) (node (lf 24878337687) (lf 28476217388) (lf 24878337687) (lf 24878337687)) (node (lf 8670640303869078) (lf 15961199507464) (lf 8670640303869078) (lf 8670640303869078)) (lf 6886012574028586078)) (node (node (lf 60117669) (lf 7258858749180952) (lf 60117669) (lf 60117669)) (node (lf 42429610554) (lf 25802872896) (lf 42429610554) (lf 42429610554)) (node (lf 117443) (lf 7330053738222628) (lf 117443) (lf 117443)) (lf 198961)) (node (node (lf 8175442375036040) (lf 7048440515153950) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34410429624) (lf 16247770109988) (lf 34410429624) (lf 34410429624)) (node (lf 33481411241) (lf 16377544472614) (lf 33481411241) (lf 33481411241)) (lf 204131))) (node (node (node (lf 10611334663) (lf 26216519720) (lf 10611334663) (lf 10611334663)) (node (lf 20899323729960) (lf 13216721174568) (lf 20899323729960) (lf 20899323729960)) (node (lf 13040393805) (lf 9776435043336) (lf 13040393805) (lf 13040393805)) (node (lf 31780407) (lf 7331843128985656) (lf 31780407) (lf 31780407))) (node (node (lf 12664958429320) (lf 15419384053818) (lf 12664958429320) (lf 12664958429320)) (node (lf 16255315481) (lf 12530331708462) (lf 16255315481) (lf 16255315481)) (node (lf 65389273) (lf 8319473013542920) (lf 65389273) (lf 65389273)) (lf 67498721)) (node (node (lf 31050256007) (lf 12802238994456) (lf 31050256007) (lf 31050256007)) (node (lf 17062196791) (lf 15421642156108) (lf 17062196791) (lf 17062196791)) (node (lf 27576901) (lf 12666411184164) (lf 27576901) (lf 27576901)) (lf 198973)) (node (node (lf 16105367754402) (lf 6415534129699870) (lf 16105367754402) (lf 16105367754402)) (node (lf 15696547384002) (lf 14524550246442) (lf 15696547384002) (lf 15696547384002)) (node (lf 62772907) (lf 8597104265027626) (lf 62772907) (lf 62772907)) (lf 205173)))) (node (node (node (node (lf 83603) (lf 30107549763) (lf 83603) (lf 83603)) (node (lf 14914708015) (lf 7894514719031326) (lf 14914708015) (lf 14914708015)) (node (lf 14114132489) (lf 28366108720) (lf 14114132489) (lf 14114132489)) (node (lf 62773937) (lf 8317003675764778) (lf 62773937) (lf 62773937))) (node (node (lf 54861449) (lf 42768428) (lf 54861449) (lf 54861449)) (node (lf 63796915) (lf 23386938412) (lf 63796915) (lf 63796915)) (node (lf 15725791765) (lf 5992768952880136) (lf 15725791765) (lf 15725791765)) (node (lf 33484559033) (lf 16386402865212) (lf 33484559033) (lf 33484559033))) (node (node (lf 15277104901262) (lf 15420057501768) (lf 15277104901262) (lf 15277104901262)) (node (lf 65372857) (lf 13218587115574) (lf 65372857) (lf 65372857)) (node (lf 128667) (lf 7331837491841038) (lf 128667) (lf 128667)) (lf 198933)) (node (node (lf 7661177353) (lf 7471889128649752) (lf 7661177353) (lf 7661177353)) (node (lf 13219823971486) (lf 15346492262414) (lf 13219823971486) (lf 13219823971486)) (node (lf 29150759) (lf 8317827504185380) (lf 29150759) (lf 29150759)) (lf 216397))) (node (node (node (lf 39654023) (lf 26212341784) (lf 39654023) (lf 39654023)) (node (lf 25682075303) (lf 13766462822440) (lf 25682075303) (lf 25682075303)) (node (lf 104011) (lf 15972897443896) (lf 104011) (lf 104011)) (node (lf 17624191848656) (lf 13492657616944) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 76435) (lf 13217536180270) (lf 76435) (lf 76435)) (node (lf 32795871380) (lf 14182002491436) (lf 32795871380) (lf 32795871380)) (node (lf 111303) (lf 7330462296989704) (lf 111303) (lf 111303)) (node (lf 65922747) (lf 8319481066606660) (lf 65922747) (lf 65922747))) (node (node (lf 84643) (lf 15421668114516) (lf 84643) (lf 84643)) (node (lf 5660817894048289818) (lf 8741142436823098) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 30257295568) (lf 6203878945082404) (lf 30257295568) (lf 30257295568)) (lf 207141)) (node (node (lf 31317118601) (lf 15413589088280) (lf 31317118601) (lf 31317118601)) (node (lf 33849917) (lf 12116661395492) (lf 33849917) (lf 33849917)) (node (lf 12674634408839208) (lf 9019316196368422) (lf 12674634408839208) (lf 12674634408839208)) (lf 210267))) (node (node (node (lf 44372615) (lf 13216058474526) (lf 44372615) (lf 44372615)) (node (lf 8385998717799566) (lf 7893828866436136) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020121941324106766) (lf 16247776925758) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25579782195284) (lf 9023440707180592) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 48053911) (lf 13425310200886) (lf 48053911) (lf 48053911)) (node (lf 33201942183) (lf 14596199980076) (lf 33201942183) (lf 33201942183)) (node (lf 31765077) (lf 17610473240584) (lf 31765077) (lf 31765077)) (lf 6885977045520137278)) (node (node (lf 7392742919) (lf 10878111464472) (lf 7392742919) (lf 7392742919)) (node (lf 8740697655) (lf 7895893671979072) (lf 8740697655) (lf 8740697655)) (node (lf 118467) (lf 9018903611069476) (lf 118467) (lf 118467)) (lf 208177)) (node (node (lf 7930664459) (lf 7892865451577374) (lf 7930664459) (lf 7930664459)) (node (lf 99907) (lf 15347303863334) (lf 99907) (lf 99907)) (node (lf 33481396905) (lf 8177090283216934) (lf 33481396905) (lf 33481396905)) (lf 202089))) (node (node (node (lf 9505146765057546) (lf 14178803555368) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 50684591) (lf 8739490753450024) (lf 50684591) (lf 50684591)) (node (lf 23102650358856) (lf 8383657005292552) (lf 23102650358856) (lf 23102650358856)) (node (lf 65400503) (lf 14319173532732) (lf 65400503) (lf 65400503))) (node (node (lf 14868143221896) (lf 13770118172736) (lf 14868143221896) (lf 14868143221896)) (node (lf 16255308313) (lf 13217513373742) (lf 16255308313) (lf 16255308313)) (node (lf 65385113) (lf 6485213532145678) (lf 65385113) (lf 65385113)) (lf 197891)) (node (node (lf 8104935117636742) (lf 14588952205336) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8470158879) (lf 30097850444) (lf 8470158879) (lf 8470158879)) (node (lf 28625445) (lf 8316178236731428) (lf 28625445) (lf 28625445)) (lf 209815)) (node (node (lf 8199099941) (lf 7893277768440862) (lf 8199099941) (lf 8199099941)) (node (lf 27038279) (lf 13079539383338) (lf 27038279) (lf 27038279)) (node (lf 25028547102764) (lf 6697697913892906) (lf 25028547102764) (lf 25028547102764)) (lf 213369)))) (node (node (node (node (lf 9703941) (lf 26212325400) (lf 9703941) (lf 9703941)) (node (lf 14910510631) (lf 7895064474849310) (lf 14910510631) (lf 14910510631)) (node (lf 28104298181) (lf 15352406777904) (lf 28104298181) (lf 28104298181)) (node (lf 67493553) (lf 8388197054193706) (lf 67493553) (lf 67493553))) (node (node (lf 107185) (lf 28496930860) (lf 107185) (lf 107185)) (node (lf 48588453) (lf 14180660309036) (lf 48588453) (lf 48588453)) (node (lf 32939281045) (lf 8174200038640648) (lf 32939281045) (lf 32939281045)) (node (lf 9024343486083256) (lf 16799258171452) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 7824008685366414) (lf 27700010060) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33470902953) (lf 7895067696074806) (lf 33470902953) (lf 33470902953)) (node (lf 24422989) (lf 5992633124538388) (lf 24422989) (lf 24422989)) (lf 214297)) (node (node (lf 14107828777) (lf 7261195211407384) (lf 14107828777) (lf 14107828777)) (node (lf 98881) (lf 15348102881294) (lf 98881) (lf 98881)) (node (lf 61197991) (lf 9023164218658852) (lf 61197991) (lf 61197991)) (lf 216399))) (node (node (node (lf 43855495) (lf 15415080173592) (lf 43855495) (lf 43855495)) (node (lf 25681548967) (lf 15415736555560) (lf 25681548967) (lf 25681548967)) (node (lf 10891859525) (lf 29980392508) (lf 10891859525) (lf 10891859525)) (node (lf 17624190787760) (lf 16378886649904) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 109205) (lf 23396653102) (lf 109205) (lf 109205)) (node (lf 7664854567) (lf 25802866732) (lf 7664854567) (lf 7664854567)) (node (lf 126675) (lf 7330599735944200) (lf 126675) (lf 126675)) (lf 67496685)) (node (node (lf 84517) (lf 30115953760) (lf 84517) (lf 84517)) (node (lf 13081846043802) (lf 7261750335934528) (lf 13081846043802) (lf 13081846043802)) (node (lf 52837) (lf 8174203796737060) (lf 52837) (lf 52837)) (lf 202023)) (node (node (lf 31321313957) (lf 14588963235864) (lf 31321313957) (lf 31321313957)) (node (lf 33849905) (lf 14524548673572) (lf 33849905) (lf 33849905)) (node (lf 12674634408300584) (lf 7331016079339558) (lf 12674634408300584) (lf 12674634408300584)) (lf 211297))) (node (node (node (lf 27022135943) (lf 26213914654) (lf 27022135943) (lf 27022135943)) (node (lf 6589012521) (lf 7894103744345128) (lf 6589012521) (lf 6589012521)) (node (lf 32132404879) (lf 16247781644368) (lf 32132404879) (lf 32132404879)) (node (lf 125683) (lf 8316592432643122) (lf 125683) (lf 125683))) (node (node (lf 6565385) (lf 15419383005238) (lf 6565385) (lf 6565385)) (node (lf 8668024526163094) (lf 15421642156076) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473561) (lf 8386955540200456) (lf 25473561) (lf 25473561)) (lf 17347428929)) (node (node (lf 5299825134215644166) (lf 6766964731039768) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740695599) (lf 15418965672000) (lf 8740695599) (lf 8740695599)) (node (lf 120483) (lf 6697147352768548) (lf 120483) (lf 120483)) (lf 205107)) (node (node (lf 5372023466279846922) (lf 12528165345310) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 104131) (lf 15349988228134) (lf 104131) (lf 104131)) (node (lf 28628523) (lf 6486041923969066) (lf 28628523) (lf 28628523)) (lf 200045))) (node (node (node (lf 54337159) (lf 17065021599784) (lf 54337159) (lf 54337159)) (node (lf 90793) (lf 7895478133890088) (lf 90793) (lf 90793)) (node (lf 59089615) (lf 7328538151626760) (lf 59089615) (lf 59089615)) (node (lf 17345867369) (lf 17617720998972) (lf 17345867369) (lf 17345867369))) (node (node (lf 81563) (lf 14182435036224) (lf 81563) (lf 81563)) (node (lf 10985779033821208) (lf 13217526480942) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 48715) (lf 11426507803662) (lf 48715) (lf 48715)) (lf 205711)) (node (node (lf 7661178405) (lf 6767377047903256) (lf 7661178405) (lf 7661178405)) (node (lf 25954186935) (lf 15346490689544) (lf 25954186935) (lf 25954186935)) (node (lf 62247653) (lf 13078728570916) (lf 62247653) (lf 62247653)) (lf 222127)) (node (node (lf 14642600485) (lf 7049402587835422) (lf 14642600485) (lf 14642600485)) (node (lf 52792967) (lf 14527771484202) (lf 52792967) (lf 52792967)) (node (lf 14925209135) (lf 14316489177130) (lf 14925209135) (lf 14925209135)) (lf 199555))))) (node (node (node (node (node (lf 5639) (lf 213375) (lf 5639) (lf 5639)) (node (lf 6589011495) (lf 7260783699850270) (lf 6589011495) (lf 6589011495)) (node (lf 9816541705) (lf 16247771682858) (lf 9816541705) (lf 9816541705)) (node (lf 62770863) (lf 17615036643370) (lf 62770863) (lf 62770863))) (node (node (lf 27829018247) (lf 26220194860) (lf 27829018247) (lf 27829018247)) (node (lf 10774259678340642) (lf 17065011900456) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 115409) (lf 6485212726839304) (lf 115409) (lf 115409)) (node (lf 6777679273082794040) (lf 16793889441852) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 49100435) (lf 17068242825280) (lf 49100435) (lf 49100435)) (node (lf 25952612009) (lf 7895891256059950) (lf 25952612009) (lf 25952612009)) (node (lf 128735) (lf 12113702576142) (lf 128735) (lf 128735)) (lf 198921)) (node (node (lf 14105727527) (lf 7049401782529048) (lf 14105727527) (lf 14105727527)) (node (lf 25954180767) (lf 15349175054344) (lf 25954180767) (lf 25954180767)) (node (lf 62245573) (lf 16377276037156) (lf 62245573) (lf 62245573)) (lf 209221))) (node (node (node (lf 69127) (lf 13425302336536) (lf 69127) (lf 69127)) (node (lf 14910508559) (lf 21239470110) (lf 14910508559) (lf 14910508559)) (node (lf 31329718921) (lf 16797529073712) (lf 31329718921) (lf 31329718921)) (node (lf 67492561) (lf 12255704933424) (lf 67492561) (lf 67492561))) (node (node (lf 76309) (lf 33337176108) (lf 76309) (lf 76309)) (node (lf 64317077) (lf 24984450092) (lf 64317077) (lf 64317077)) (node (lf 45639) (lf 6696731277808648) (lf 45639) (lf 45639)) (node (lf 33355371) (lf 7331843934292030) (lf 33355371) (lf 33355371))) (node (node (lf 38679886872) (lf 42794060) (lf 38679886872) (lf 38679886872)) (node (lf 8471737907) (lf 13219123986490) (lf 8471737907) (lf 8471737907)) (node (lf 115423) (lf 12664263700500) (lf 115423) (lf 115423)) (lf 218399)) (node (node (lf 22726658697) (lf 13764316401688) (lf 22726658697) (lf 22726658697)) (node (lf 17071673) (lf 16385203297294) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 7330054006658086) (lf 60657319) (lf 60657319)) (lf 212309))) (node (node (node (lf 9291426234108932) (lf 11566791020574) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 32123999887) (lf 6767379195386920) (lf 32123999887) (lf 32123999887)) (node (lf 11688645606021706) (lf 31733897276) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 8813030826419378) (lf 8176266991667248) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185491) (lf 14594747181102) (lf 40185491) (lf 40185491)) (node (lf 24878343847) (lf 17069305270316) (lf 24878343847) (lf 24878343847)) (node (lf 126663) (lf 13074970474504) (lf 126663) (lf 126663)) (lf 67234028)) (node (node (lf 5263725831013024772) (lf 6766277536267288) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8809174868251802) (lf 14594320930880) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6381115388755739682) (lf 11704338502692) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 203051)) (node (node (lf 6486041818646664) (lf 6415121812836382) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34544644785) (lf 15352403632164) (lf 34544644785) (lf 34544644785)) (node (lf 65393381) (lf 14315952306214) (lf 65393381) (lf 65393381)) (lf 220075))) (node (node (node (lf 11279883) (lf 17068644167710) (lf 11279883) (lf 11279883)) (node (lf 10700453750265896) (lf 7472303592996904) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 8389164117101710) (lf 16386969361516) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 125653) (lf 16242520913976) (lf 125653) (lf 125653))) (node (node (lf 23343625) (lf 14182433463354) (lf 23343625) (lf 23343625)) (node (lf 16257413687) (lf 6556823522405422) (lf 16257413687) (lf 16257413687)) (node (lf 65385173) (lf 8388192490790920) (lf 65385173) (lf 65385173)) (lf 131809)) (node (node (lf 24606232199) (lf 8737289582694424) (lf 24606232199) (lf 24606232199)) (node (lf 17062723103) (lf 7895894745720904) (lf 17062723103) (lf 17062723103)) (node (lf 117349) (lf 8385997225615396) (lf 117349) (lf 117349)) (lf 201017)) (node (node (lf 16105367754402) (lf 15414394378270) (lf 16105367754402) (lf 16105367754402)) (node (lf 5840189336398889988) (lf 14523476500522) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62248619) (lf 8174891796815914) (lf 62248619) (lf 62248619)) (lf 218023)))) (node (node (node (node (lf 4650039322884967428) (lf 221567) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6589009423) (lf 13215365890078) (lf 6589009423) (lf 6589009423)) (node (lf 14114132549) (lf 17620550615082) (lf 14114132549) (lf 14114132549)) (node (lf 62773993) (lf 9020278805920810) (lf 62773993) (lf 62773993))) (node (node (lf 90767) (lf 26222821420) (lf 90767) (lf 90767)) (node (lf 48064147) (lf 23373831212) (lf 48064147) (lf 48064147)) (node (lf 124627) (lf 8174062599686152) (lf 124627) (lf 124627)) (node (lf 34559355625) (lf 16383181627452) (lf 34559355625) (lf 34559355625))) (node (node (lf 16530959) (lf 26894702664) (lf 16530959) (lf 16530959)) (node (lf 33468804761) (lf 6768205708162102) (lf 33468804761) (lf 33468804761)) (node (lf 108187) (lf 16374323247118) (lf 108187) (lf 108187)) (lf 197903)) (node (node (lf 7663276581) (lf 12527378918424) (lf 7663276581) (lf 7663276581)) (node (lf 25683648159) (lf 15972884860936) (lf 25683648159) (lf 25683648159)) (node (lf 60132005) (lf 8176265381054500) (lf 60132005) (lf 60132005)) (lf 211277))) (node (node (node (lf 18616839) (lf 13426107645976) (lf 18616839) (lf 18616839)) (node (lf 25682075307) (lf 8741138678726686) (lf 25682075307) (lf 25682075307)) (node (lf 8177644761352328) (lf 29978818616) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 67490481) (lf 8316179847344176) (lf 67490481) (lf 67490481))) (node (node (lf 40184467) (lf 13424771230766) (lf 40184467) (lf 40184467)) (node (lf 64309909) (lf 24997557292) (lf 64309909) (lf 64309909)) (node (lf 6165082517612825622) (lf 8315212405953544) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128755) (lf 9023167708319806) (lf 128755) (lf 128755))) (node (node (lf 20003) (lf 17070130262094) (lf 20003) (lf 20003)) (node (lf 16524801587) (lf 7895068232945722) (lf 16524801587) (lf 16524801587)) (node (lf 33866321) (lf 16237689075732) (lf 33866321) (lf 33866321)) (lf 199973)) (node (node (lf 31319216807) (lf 8739488605966360) (lf 31319216807) (lf 31319216807)) (node (lf 17070649) (lf 15346766466084) (lf 17070649) (lf 17070649)) (node (lf 16267921961) (lf 7330466323521574) (lf 16267921961) (lf 16267921961)) (lf 213335))) (node (node (node (lf 9293627408781830) (lf 12528863702046) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 32128196239) (lf 6556822717099048) (lf 32128196239) (lf 32128196239)) (node (lf 14919441935) (lf 34415116348) (lf 14919441935) (lf 14919441935)) (node (lf 25579782202468) (lf 8319478382252080) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 41758355) (lf 17068648362030) (lf 41758355) (lf 41758355)) (node (lf 33200369319) (lf 30089975852) (lf 33200369319) (lf 33200369319)) (node (lf 111193) (lf 16236078462984) (lf 111193) (lf 111193)) (lf 6886012574028577854)) (node (node (lf 30645766818) (lf 7469964983286808) (lf 30645766818) (lf 30645766818)) (node (lf 42428822572) (lf 7895481355115584) (lf 42428822572) (lf 42428822572)) (node (lf 117411) (lf 8174478674646052) (lf 117411) (lf 117411)) (lf 201009)) (node (node (lf 8175442375035016) (lf 11566098436126) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 34410429616) (lf 16385209064484) (lf 34410429616) (lf 34410429616)) (node (lf 65393353) (lf 17614499772454) (lf 65393353) (lf 65393353)) (lf 207203))) (node (node (node (lf 10615537167) (lf 11979780283432) (lf 10615537167) (lf 10615537167)) (node (lf 46489257) (lf 13766463885352) (lf 46489257) (lf 46489257)) (node (lf 13040393801) (lf 6694807132445704) (lf 13040393801) (lf 13040393801)) (node (lf 33353271) (lf 9020693001832504) (lf 33353271) (lf 33353271))) (node (node (lf 14863981684872) (lf 17068651507770) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739115545) (lf 6768204634420270) (lf 8739115545) (lf 8739115545)) (node (lf 59093657) (lf 9023160460562440) (lf 59093657) (lf 59093657)) (lf 67498689)) (node (node (lf 6415535501558918) (lf 13214557427736) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8471207455) (lf 17070915889228) (lf 8471207455) (lf 8471207455)) (node (lf 27576869) (lf 6908803342692388) (lf 27576869) (lf 27576869)) (lf 199997)) (node (node (lf 6588487205) (lf 6556271619103774) (lf 6588487205) (lf 6588487205)) (node (lf 30657317570) (lf 15349183967274) (lf 30657317570) (lf 30657317570)) (node (lf 65918635) (lf 9019316733239338) (lf 65918635) (lf 65918635)) (lf 207221)))) (node (node (node (node (lf 99987) (lf 13421544225816) (lf 99987) (lf 99987)) (node (lf 14911036943) (lf 8738939655454750) (lf 14911036943) (lf 14911036943)) (node (lf 5912387943877872708) (lf 29976721456) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 67493609) (lf 9020691122784298) (lf 67493609) (lf 67493609))) (node (node (lf 54878863) (lf 51157036) (lf 54878863) (lf 54878863)) (node (lf 32664022707) (lf 12806265531436) (lf 32664022707) (lf 32664022707)) (node (lf 6128983214411523140) (lf 6203875186985992) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34559349433) (lf 16798721298492) (lf 34559349433) (lf 34559349433))) (node (node (lf 15281266963606) (lf 17069324955720) (lf 15281266963606) (lf 15281266963606)) (node (lf 48583321) (lf 7472305472045110) (lf 48583321) (lf 48583321)) (node (lf 17209720673434) (lf 8387368662370318) (lf 17209720673434) (lf 17209720673434)) (lf 206101)) (node (node (lf 14107824677) (lf 7894101596861464) (lf 14107824677) (lf 14107824677)) (node (lf 13219823967390) (lf 15346760698894) (lf 13219823967390) (lf 13219823967390)) (node (lf 62771943) (lf 8388196248887332) (lf 62771943) (lf 62771943)) (lf 210255))) (node (node (node (lf 43848327) (lf 14178129583128) (lf 43848327) (lf 43848327)) (node (lf 23802498703) (lf 22568523816) (lf 23802498703) (lf 23802498703)) (node (lf 20748875) (lf 16246164740152) (lf 20748875) (lf 20748875)) (node (lf 17624191848624) (lf 14317294483504) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 55913107) (lf 13426113413166) (lf 55913107) (lf 55913107)) (node (lf 32797444244) (lf 14594320924716) (lf 32797444244) (lf 32797444244)) (node (lf 126681) (lf 8174887233413128) (lf 126681) (lf 126681)) (node (lf 65918651) (lf 8319482677219408) (lf 65918651) (lf 65918651))) (node (node (lf 85667) (lf 17072537792608) (lf 85667) (lf 85667)) (node (lf 25684698795) (lf 15418160365626) (lf 25684698795) (lf 25684698795)) (node (lf 34418834648) (lf 6485353923890212) (lf 34418834648) (lf 34418834648)) (lf 208165)) (node (node (lf 24876765861) (lf 7473263518194712) (lf 24876765861) (lf 24876765861)) (node (lf 17068593) (lf 14523474927652) (lf 17068593) (lf 17068593)) (node (lf 12673603213496360) (lf 7330603762476070) (lf 12673603213496360) (lf 12673603213496360)) (lf 212315))) (node (node (node (lf 52761223) (lf 13426109218846) (lf 52761223) (lf 52761223)) (node (lf 8386960926004366) (lf 8738253802859560) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732878) (lf 16385215880254) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65399539) (lf 7331017689952306) (lf 65399539) (lf 65399539))) (node (node (lf 48049799) (lf 13426115510326) (lf 48049799) (lf 48049799)) (node (lf 6697699689188502) (lf 15420836846636) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 23374361) (lf 6909211901459464) (lf 23374361) (lf 23374361)) (lf 131713)) (node (node (lf 13838864935) (lf 11565284741144) (lf 13838864935) (lf 13838864935)) (node (lf 8740697647) (lf 8740318608402496) (lf 8740697647) (lf 8740697647)) (node (lf 118435) (lf 6274934884556836) (lf 118435) (lf 118435)) (lf 197939)) (node (node (lf 14376787499) (lf 8737290388000798) (lf 14376787499) (lf 14376787499)) (node (lf 35395) (lf 15348109172774) (lf 35395) (lf 35395)) (node (lf 8741766846058664) (lf 8599302751428646) (lf 8741766846058664) (lf 8741766846058664)) (lf 207209))) (node (node (node (lf 9505146765057542) (lf 14594745608232) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 90799) (lf 13766476992552) (lf 90799) (lf 90799)) (node (lf 54894281) (lf 5991532002289672) (lf 54894281) (lf 54894281)) (node (lf 64874167) (lf 15968447265852) (lf 64874167) (lf 64874167))) (node (node (lf 14868143220872) (lf 25812572224) (lf 14868143220872) (lf 14868143220872)) (node (lf 10981929802813464) (lf 7261198164197422) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 8741146621743256) (lf 11289068849166) (lf 8741146621743256) (lf 8741146621743256)) (lf 199555)) (node (node (lf 8104935922943110) (lf 15413589071896) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062194735) (lf 8741145926484052) (lf 17062194735) (lf 17062194735)) (node (lf 30722629) (lf 8386546981433380) (lf 30722629) (lf 30722629)) (lf 211265)) (node (node (lf 14641550885) (lf 11978428406814) (lf 14641550885) (lf 14641550885)) (node (lf 5876288089845695494) (lf 14525355555882) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 121579) (lf 8316179042037802) (lf 121579) (lf 121579)) (lf 214393)))) (node (node (node (node (lf 18092549) (lf 11979106311192) (lf 18092549) (lf 18092549)) (node (lf 8468059663) (lf 8739489411272734) (lf 8468059663) (lf 8468059663)) (node (lf 31325523653) (lf 15972895346736) (lf 31325523653) (lf 31325523653)) (node (lf 62759601) (lf 8319477576945706) (lf 62759601) (lf 62759601))) (node (node (lf 27963497608) (lf 28505319468) (lf 27963497608) (lf 27963497608)) (node (lf 48588437) (lf 15417615608876) (lf 48588437) (lf 48588437)) (node (lf 16796599297220) (lf 8314937528044552) (lf 16796599297220) (lf 16796599297220)) (node (lf 8777846451450040) (lf 17623895038012) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 17055257) (lf 28496930892) (lf 17055257) (lf 17055257)) (node (lf 33470902937) (lf 15417615620150) (lf 33470902937) (lf 33470902937)) (node (lf 49759) (lf 6203739358644244) (lf 49759) (lf 49759)) (lf 218393)) (node (node (lf 14105727497) (lf 7472301445513240) (lf 14105727497) (lf 14105727497)) (node (lf 8740698681) (lf 29967808526) (lf 8740698681) (lf 8740698681)) (node (lf 64872167) (lf 8390120394250276) (lf 64872167) (lf 64872167)) (lf 203089))) (node (node (node (lf 52252295) (lf 15419375140888) (lf 52252295) (lf 52252295)) (node (lf 23533014671) (lf 17065010288680) (lf 23533014671) (lf 23533014671)) (node (lf 14651005509) (lf 29981968444) (lf 14651005509) (lf 14651005509)) (node (lf 17623922352304) (lf 16791205083184) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 77335) (lf 26218108974) (lf 77335) (lf 77335)) (node (lf 8470687271) (lf 26863505452) (lf 8470687271) (lf 8470687271)) (node (lf 108183) (lf 12662653087752) (lf 108183) (lf 108183)) (lf 34425399532)) (node (node (lf 6050564613) (lf 33337179256) (lf 6050564613) (lf 6050564613)) (node (lf 17205419664554) (lf 7472856570040384) (lf 17205419664554) (lf 17205419664554)) (node (lf 54885) (lf 8314941286140964) (lf 54885) (lf 54885)) (lf 207143)) (node (node (lf 31317117577) (lf 8741137873420312) (lf 31317117577) (lf 31317117577)) (node (lf 5769115597764849712) (lf 15349182394404) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 65393383) (lf 8175441015762982) (lf 65393383) (lf 65393383)) (lf 213345))) (node (node (node (lf 44380809) (lf 14182426123294) (lf 44380809) (lf 44380809)) (node (lf 8737021485) (lf 12804404311080) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252632262) (lf 17620560576592) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65399525) (lf 13081412925496) (lf 65399525) (lf 65399525))) (node (node (lf 6564361) (lf 17068650459190) (lf 6564361) (lf 6564361)) (node (lf 8668436978551958) (lf 28487231532) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31765065) (lf 7331836686534664) (lf 31765065) (lf 31765065)) (lf 17345856065)) (node (node (lf 5299825683971458054) (lf 7048439709847576) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740695583) (lf 17068233125952) (lf 8740695583) (lf 8740695583)) (node (lf 124611) (lf 6908253586874404) (lf 124611) (lf 124611)) (lf 210231)) (node (node (lf 5372024290913567754) (lf 12803044300830) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 100933) (lf 15972892725286) (lf 100933) (lf 100933)) (node (lf 29152811) (lf 12117460672554) (lf 29152811) (lf 29152811)) (lf 201071))) (node (node (node (lf 45956751) (lf 17068646789160) (lf 45956751) (lf 45956751)) (node (lf 98993) (lf 14178793856040) (lf 98993) (lf 98993)) (node (lf 107215) (lf 8313700577454088) (lf 107215) (lf 107215)) (node (lf 17345866345) (lf 14319978842172) (lf 17345866345) (lf 17345866345))) (node (node (lf 79507) (lf 14594341644352) (lf 79507) (lf 79507)) (node (lf 50688695) (lf 7261747920015406) (lf 50688695) (lf 50688695)) (node (lf 42571) (lf 6204150870201358) (lf 42571) (lf 42571)) (lf 206083)) (node (node (lf 5513169417) (lf 7259958260816920) (lf 5513169417) (lf 5513169417)) (node (lf 25954186927) (lf 15346759126024) (lf 25954186927) (lf 25954186927)) (node (lf 64344805) (lf 13491047004196) (lf 64344805) (lf 64344805)) (lf 198981)) (node (node (lf 14645748269) (lf 7260508821941278) (lf 14645748269) (lf 14645748269)) (node (lf 60661447) (lf 15352405205034) (lf 60661447) (lf 60661447)) (node (lf 17074789935) (lf 15965762910250) (lf 17074789935) (lf 17074789935)) (lf 201607))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1198fa157854615499d265e99822bb8c821458eae3ac8dee37c8fd239d8c9e34099c60d4993615e82b11f7c7b21f7817a3339e1578cc57615e99b211e993578ac5f61354927249892a78b99bd785c7b21f79df2789415b32081420564beb09a829e2fa822665a8e2b2c499ca0ff9995056c15a1458e2a390cffa3ab4e0b3828e412fac8663ed8d8e21999d278a99822fa8c823f74beb78a99822fa8fdf14e99792facfb621999d266599ca2b89e3263e9e2a66082660509e1637b8eae14585121928656193857265599b21e19dea2c18b1e67199be1eb8bea673848a1c94e03329815a3808fdd785c8666748fb66728ae278c98fa3f49e163294fb709a8b120a74beb2ed8b222fa8a8e3ed8ffa3e55e3378a85526605e2f1ec87dd3f6cfc23f64fbb2fa84ce7818fb978ac22665a99961d6826a0a78b062c499c60ce94663748c7d786c0760b95e073ff8e9d77ec40a089996a09a842276499cd77ac26a0a75de33fe8e7139ecdf639e4cab2f18bca28b4ca3655996a771841216899b117dce723fe8e9910cce9a13443bf3ff8e89089c2260d183be66c846a09a84320a743bf08985f677883bd10cddfa63e8b1a67482260d19de62c1885a7889dea66099c63408ace2a49dfe65585f666f80461eb826a0b882e6013807663980ce10c8ece66c85a265e8142320801e3288caa37a443315c9dfa63e8b1a67482260d19de62c1885a7889dea66099c63408ace17d83be66c85a210c5dff0d1826a116829e2a583d117dc34609a8262099995665e845a0a78a922a582e214685f5778c26a1928ece655845a0f24ecf194999517dc45a0f343bf77e82260d19de666f9de26749dea660826a0a78b066718d020ef85f6665443365e8c8210c8ca23ab8cab3fe8fd117dd8fa24a8aee660873e32a8fd637c8ece75e85f50efcb126728a92089834677a998209a85720ba82e201d840a11698e6655999603383f21cf83be1a55de30898346219c26a2c6829d089c22666544330508509089c22666c9e0667484321939e1910cc4322199955775cdfa3ae571b0808681219d93677a998208999b215f9e066748b1a0979dfa63e826a0a782f20dc854a671997a2c981421428eb237c8e760ad840a1129dd110cddea660822666c993615f9e066748b1a0979dfa63e826a10c86520a782f20dc854a671997a2c981420ad9e0214243bf0ec9dfe3b6422778199d27759996672822665583f22ee99360979dfa63e9dea660854a65e814215e86561428eb637d8e8e77883bd089de066748b1a64d9dfa77a998209a845e0a782f20dc854a671997a15e98fa65e81422c9825e5c5971a0f483ca2ad8be22f6864a19c99ce1428eb237c8e760ad8866113804e6398032052899208988be0455dd76659e066748b1a09a9e2a655829e0bc9e06674826a2c6854a65e865664d825e77a998215e9dfa63e81421428eb237c8e760a783726718b260479dd578acbce11783d1786c54a65e5e0764d826a78699c60dc9e05786ddea6608d022b583162c99e1a2da5e271ec8b1e1f55e23249892a66f9e1f1ec8b1e1f65e1b77a99823408ad677e98fa3e98df23f58caa785c92624a99be784c7b22c787dd783cbce0f54e2f37c8fd632a4e033808e2d782c26a781cb060a75dff3fe8e8577ec26a77e99ca2c4829e0dc854615799c665e99d22b59dfd780ce763ff8eb177eddea660826a151855e665997a67482663208ae277f829e2a48a962c199c63408c9e3f48dee39c8eae77e9936780850e19286560f59955780c57215d82e211a99b177ec2660c5857a77e5dff320826677a99820bc83460dc9936671857a3408c9e3f48dee39c8eae77ec86677dc0121445df327289453c1cfe23c15def11783c977ac36e77999be09a829e154853a1558a962b398fa65e99d2665814224a82663208ca63f48dee3ab85161928656193995666c845e0f35de709a8b1e0a75de3033811e6395ddf15599d1398cfe239840432ba80420a55ddb2f883d5775d9ba6395dd36739dcf2f683d1772c9c629a59bb098806210d82b9391d00a39152b317885ce17992b1658c5d617a9309653c05a2c982b9637c6221e958d73028ac90f6cbce0f64443637844263a843e6584443114844263558df65398de11199b9771d93665a840e655490729389d62418a6903cc0f276e5dc30c382f66475dbf29389da376cdda29b5dbb07e8229766ca527665db72f783d176cc68a76bcd6e35a8ac9762dd8a00c48672c982bd216c86625a885924ec7b224e8b161f75dab2f58bd228b5da707f8031768c9e607a4f4f3df8b7b4008f4d2ddcb7a29e8b75767c86e22155d71c687165755d9b1fc88c9765cd663625d932f683d919fc61e27a81e907bc3ca0f482022f78be228b41db07b8972076467b19f8a2a19e5d8f2c88bbe3005d8b067820608e5d8712682ed760c20a08b542f27085da34252a74a9942e5ad82424d152a74a9945e08f937d75fc1fa08b52a709282464a95d7b63e81c26605d77096828d) (ReplayFast.packedGroup 6 0xc4cb329389da32c4e2b3de8dfb402900537dca4633786c23674df305c821537bc19e00c4deb05d8215379ca4633786f23674de30f18ac9351c24a09192ae4e189ea0648a5603c815e18d81e1057c15e00c4d371fc886132ccde229b47171c581aa7604ca306681e1322ccae32f8ac92facf8e3934b4f3e28f8e3fd4b4b2939dc90a3c04a0a34ae31209dcd2a2c09639c8ffa3834a832d38b4a266400b09b8b4e0024a7f2ae8aa201b82e51f7cff63e38e3d0f5c2720f5429309682911a6de06397450b2ce850916acd062da45832f383d1142c0760bb44cf3f08ee5118cf763c2441311883d10eddde2396429709682950ebc53e08542271fe8031056c7ae24a87cd006c9ca266400b01f82e9001c50a2fa801a0d299820029956089996a00183ae104815a66c8ca2665875a0ed4007665822665a8bea006834a660875a006800a655850a2ef99ce2ee99ca2a08a7e2fa8352671834a66080060bc822665a84ce3088ea26758df63418faa2da450b2fa801a0d499c60d29982089996a1f78b2267399961d6858216a854a66c869a168864a0568509249cd3625b8d451f7d9962fa801a0d499c60d2998200182f2089996a1d6858215299d22b58d0216a99b2168815a1338b6a3a886a33f88fa91a6c01a168815a2fa834a660835267199d2340800609a84962d1951a54982ee00885363228dde34d415b006800a655822665a826a05645ab0029956089996a1048ece1424583089996a2fa801a0d299821d6800a655997a195850a10483b666c450b2fa822665a801a0d2892666043b72fa829a0068352671834a660800a6558006089996a09a840a106841667398e62d180760bb85aa0ed954a1c293be1428c7e3778de65569556340824267492da15781d9142c006445801a2d18bea0a68352671834a660826a2f08c222b299d6341955a32c8d350edc6fa4479db20ecc20e00c415b106841667398e62d18076761401b056853a65e8bea0bc800a0899dc60068e8637b8e9a00184d265a401b64d8bea056837a6718b260028226771995600182f20068656665401b09883b60ec8a8a003801a0ae9e02145415b089998265a8582142800a0899dc664d99560018bea0bc999605699ca2ee86a21f7415b2fa82260e68c1e673822665a800a77199822fa869a00182f265599361428bbe05687df0988e723a182ba00383b91a6c2261609969142d9961f78bea08999362a099820029dc6655826200182f265a875a1a683ba003850a0ac469b089996a660875a1f78bea64d800a771995609882f23a18e8a37b8df23b28e7617b82b2003869a65e854675e46a337b8eda1a847df002822677199822fa839a2a099362ca99ce665996a1d6857e66c995609880061f78dee3a183ba03398e61278c2e1e995191f7d9826658eda1f749271d6800a655826200183b63a18dee3b686951f7c22665a875a00186a11a6c00a0899dc664d995609880062fa82f22a08a862c983ba6718e8a3a3837a37c8df66608e763ad857a77d82b1005cdea007400b089996a005998200285831d69995002c58266c800a64d847a2fa8352089826a0f48bce2f68c71002c58266c801666080062fa82f2089996a09a800a15e997a19b854a77e99d20f58bb22f399ca2b88fb9002c25e16099b200599820018bea0bc822665a869a1028486639850a002469b16099b2001822665a826a0f283d22f699ce108951a1be9511160c69a37b8e721f78bea00182f2089996a09a83d60f4864a10284ce3a78df23b785811f7c0166608bea0bc822665a8bce2f699ce31c842a0d49936097857e2ca82b51a6ce9a0018bea0bc822665a869a2f699ce10a84cd1a6ceda001826a0f5864a160c696665450f0838681002c40a785806266c800a0ae450b39c815b3fe8e9a13240170568bda005415b2fa837a08980162f38c71005c016192826a0f540173f780162fa834a64d825e155855267498fa320814214540172fa82f20d299360de99c62c98eb237c8e76056822665a826a005842277440177778bea0d299363ac8df239d825e0bc837a6718b260ae80160568eba37e8f9a09a8ad63208a8e2ec83d1056c25e10282b60ae858201899b212198e5001c22665a8e2a2fa82f2089996a09a99960f883fe65599ca2f383d60f4864a1028006674855e155854a63e998265e875a0998142056993611e99b215d850a3ab8dee3a684d5056c2661028bea0bc857a1428eb237c8e7678582b666c800b2ca848a6734007665822665a83fe67283e26558bce09a83d619283d210297161f799be0018bea00299820d2837a14e855264d885a65e98fa0979e22056400b5c58bce1f799be2bb826a0f5864a0f48bea0bc800a37b8e723ab850e65e854619b98fa66c892678599360d4869a6718fa63408e2d785c40a097857e0ad82b22ca8062673848e639469b2fa82f20d4848267199ce3408b222da450f0998c8278c850d002c22665a875a2f3826a0f5864a3b68699001cbea0bc8002001800a)) (q (ReplayFast.packedGroup 6 0x144451709985150aec25e0ae42b709782b50eec2620ee43c309883c11f2c7ae1f247cf1eb87cd0a2c25a0a248ab29088a924dc91224d492f244892d298ca3e2984d9f2918d9d088ca4a0884da32918da1366ca463664dab2918da922dca4222d48b329088b1229ca4222948af29088ad0a1c25a0a14f133e38f11384cfe23844f773ff8fd53c0cffe3c04e5f3ff8e5d3cacfce3ca4e933f38e91257cff22574f733fc8fed3d7d0023d74f234008f213d8d00a3d84eeb3ba8fc93dbceea3ec4f473ba8f453c3ceea3c347ef3dd87ed3d0cf763d04e573dd8e55388cf763884e173dd8e153b4cfc23b44f6b3fe8f69005cffa0054e1f3fe8e1d2a3cf9a2a34f6b3e58a8d3d9cf9e2a34a073dc8a053d8cf6a2814f5f3db8a05257cf622574f133d9895d381cf5e25747ef3c487ed007ce0600742bf09782bd7b2c1fa064822d369ca46369542f336942d794c9ea7945e672799e65328c61e3284d472938d45142c26e142441309c8411786c26e7864ae309c8ae103cca5603c5dbb2959db90f6c2720f65db709c9db5764c27276447db1ec87d9323c91e323414b24881490bac26e0ba42ef09b82ed0f2c2720f24a732938a7129aca4e29a42e709b82e50b8c26e0b842df09b82dd252c9162524943245894121dc7ba21d47d31ec87d1646c7b21f548c329488c129dca4e29d48071ed88050f3c2720f343d309c83d1231ca5223148bf29488bd232ca5223248cf29488cd001c006646453709d853519fc19a19f4237295823508aca5608a422f295822d783c2727835ddb09c9dd97b1c032057818e07752df7af92dd7b0cdae5c55ebf293890e3738a7108eca5608e58fb33198fa2495d7f2959d7d251c9ce245817a2515ebb29580f204680320679db97adc7f223c88617acd11a4479ea57abc9e23708b9e34c5eab03f820a1c6823329582317a9cdc23319e063609e9a79d5ea351d8d094b7d2de55c5e9f29581fa03c9df578ede3a55d5df73ae8215520c91605e9df54b7d2de090948229593c17a6cbf23328d8d520d11a447824252093c17a5d47e08541e326581e17a4c31a69c416707881ea0599d797a3c8422665e8b2d588517a1c90a03081de7a0c9922184d3b3318d3979fcef61df5e7b2d88d1179dcd623578ac979cca2a3624f1b3fc8f1979bcbf279acbee2b25e6706480c20775e63235959d797cd123f990074028a464018d9d796ccea331860a34e5e573548a461b68cde3675e5333a861e3504edf29587f223c8edd175c5d6793ccda3444ecb2748ec924cc91224c4a6f2938a6d785c9ce7855e4b09a8565791cd422cd89993becdc23be429f0a7856537fc01e3dd8dfd3b2ccce3b25e432be8ac978fc4ee242813d78ecdb255e5e3726481dd78cca4e2778a6d3cbd00a3cb5e233598cc6360458309c858177ec6ee77e5e172458945781cce62df8d31780ccca3624efb3638efa34e49473308945760ca567604ecb2458ec93becbf22fb8f093a5cefa3a55dfb0a9858916cddd234245af16b899616c5df733389451c5ca561c55df303d813d777c9de64dc19a1819935371ca4e3758dc5774cb7a3fa5d7b0298031675cdd213f87a551ec91677c4ed74008ed53afd00a3af538708092af37690db1568215435c17218999c63a1c1320764cb332c90d64369d7a375947a675938609092ae37c81721898e860765d7b75e947a772ca4e3715d7b32c99d64e182424ab84fe75e5dc705c9db3080821575ed9c632c59d743590da65eca56520c1fa08580f251fc16a00c547737e8fe53d6d00a3d6895d519ca4e65e4a673248d09240ca4e24089d62994ef73be8ef532cd46632c938608f82464ab947a51cc9de51aca4e2438a6932cccb251e8dce51a546f4058f3b3f38f3951accb251e8eb32958dc532cca565208cb251f946643590da28f89b609292ae06480f276e80d204094723ac89d2279947651a8a3223787e62988f7a4028f2e22a886e51b548332c947e5198db652059d33338d81673c62607659c718987a565ecdae371c90e29c4d473758a6d32ccd4651e8cb23714f8b76b99793a2c1fa3a24d473e28dca35159bf05c81d9660c91e28b597b1c486821a1852e378596b029815d64dc1720784f8b3318f8a24990d643698fb2df951a3578d815c5ca4e2768a6d556c8fe2324d4751990d64368d45546cb8e2b28fdf2fb8d6235f4fbb2958702760412b04a81e93eaca2a3604f8b18a8dc53b0cff23b04e3b3fc8e393c2cce63388ac93aec16e00c4ddb3598d81371d466371938608f82464ab947a27a8a4e3764dc75198eba3e28f0a37194793e2ca563c28a6e51e4f0b5198f0a09292ad3c2d0d643681fa295819208a80f23ac4ee71119c793b7c1022304edb245894524fc91624f4ecf3e38f893b2c1762514ebb27a89da4ab824a51e4eb714686793acc15e04681dd3abc51a1a04e8f27a81e13a2ca561c281aa08b4e4f27a8e4d3a1c0a67694ca327a8ca103cc1a603c4e732788b9e3504e4f05c81e238fc18e38bc196) (ReplayFast.packedGroup 6 0x81fc54608552b72938a5652e939209092b581ec55e08560772d19e1981cca522958076045606f81b986a60983265df606f81b983e0cb977581bc31e0ce979181ac6e21bd93bd819c47e0f4606300e9d75817c07e01d88c1104cbce104605b2ef841a1349f5e0ee6053018a051815c48e0f460532c985f710784d217d82b93c3c0963c38e19813c70e7f1604b3728d39368cbfe36860471f988de22a604309082464cf603f2738cc224f603b30287fe22f484b2129519556c9e2556492f269892d80dc9b22378a617c4d0164068f3a3b388a62538a61250c17627489423b68b1664680c27c460332c0884a646446711983d180bcb6232c601305d894164bcb0e2c58d8d20bc8e220b590364b83260c3833e640592f80483320c0992d804e012642602b80a9bfe6c183de71c602b80a83e20fd9a9d80adac60fa9bcd809c14614d602313f879d807c3020c39ab56aedbc26ae83ea719601b806a01e6c583fe6be601f0fd83fa73c601b6ae9c861009c65805c26a09c9aa92d3cb4e34460130c69a693e3cb463e35eb72e99eb5803ca36298600b09b826a0e55eef2f2887577dc9ca21849ff2ff87e621b9eee36a47ef7699df508dc2061fb823521cc0f600c47ef0698031017c9fe21b88723d68f6601787ed801c1027aedeba04f6003031813d7ffc2922db9ffb3db8e6d7cbc7021e7482f1f087e628c9f2e7678f263c88f1a3df882e33f8a617fdcd524015ff302a9da57fbdf623605feb04f890a1f45fe708282317f8c80203e88c17a8df764c7930636c8d527a85fb70319fb5081c206067822d773c2067735fdf07e82157f6cb6e7f5c0967f4ce163eb5fcf21b88ad7f2cd661a04def0698ded7f1c0fe08c5fc31c380fe08d5f237c88d11757d51a7575fbf07f9fbb21d8a2d24bca3a1f0892d7edcba624288597ecdbda6f78cfe6f35faf0f783fa0fd9c017eac3ea0fb9c757e9dfa67ea86f61b893f17ead3da1b995cd7e9dfa21b686f24f75fa31ba86d21bb94157e5c9b67e55f9f041813d7e6cda638a8a617e5c9aa27093757e4ca3a24d5f8f2cd8b322665f8b230849e22f5f4f2bf9f4d7e1c2620f7828d7e0c3ea0fd9bdd7cddf3607450074018a617dfca3216c5f7b1f089317a8dea23674b4f2d38a617ddccd6336931d7dcccd633696457dbc5821a25f6b23d8a717d9ca960f45f6328a82157d7c3be3a74fef3608d8e2888d5e3fb5f5b1bc86f654450074018f793fbcfee22f5f572788b9e2145f532ce82ed220c9a6220401f3c3801d7d3cafa3635f4b2c1835277a5f4735486e23675f3f7cf8d8d7d0d5a636c95a17cfcc4a2495f3b1ee8a2d7cdc0862165eeb1f09cfd777c6fa55b557b0b0839155bc2023598ead55ac2c60e355672f08ac9552cbaa35052df0f1868523ec32271842970a58f0e39b483720d88fa36b9e324b755332e889254f0cb0e64648fb4b788fa05d88fa20d92de27789423b68b16241991923ed56e4b781725598a3a24492de20d89de55e9db25528d522918a6a0859dde07c81fa54c93c2379900e3d7886e23e956924bc92e7ba88917cbca3a7679eea24b5f233c48ff57a1ccde2579011446c62e076483744688364b7911f05d89d27a1511b4b780c220d92de2748176446911e7c45e3b263886155cc86e3d8483720d9e3a55c5f1725b89960775eb33248d8178ede3a4b789ea7ac5f0b2c587d97b9c7e663e5cdf27a8ba21908d4120ddf0a20d5cdb28c89a223887c27b9557703e8031558c23a042c10a00c48377c5956255c956e28c89a24b7956623887c22988f7e3e08b7a3dc8f1a24b8c927c895767cb81da021883634087d27369cde3139f317c8d56e7c59562559957228c89a22388a623de8dfa4b78ca27c895313e3c0763e35f3379c82157cbd2de18b860632c9532175cb621755f2b02f81d97c9c0f20575f2376c954a79595792e6cb9a2b25f1f0649db93e1cf3a3e15f1b2c09e2d7c5d2de279911a44780c27c29f130779f0f0659ec57c2c1724b745b316c89357c1c17a250546f229946e3665f032f9889133bccee1488c8d7bfca023664a772718a757b3cde651d942d068c1a27b348bb76a88ba21d5e4f1769e4d7bec7f22305e077819ef779d8d817bcc7e622a4ffb06b8ff93d3cf4e24b5eef51b88a5220c7c224c88827bacf2a3d45ee724c8b7a3df8a617b7c0f27b75ee33c89d9d7b7c1227b6cdee76e5ed708a820a1c9555b556885d7b4c0aa00c5ecf14781497a1c9423b68b166465dd3774892d77ec9da29a469b75d869a1365dcf0678149770c94a789856d197c65e3d85d8b37f8f65761cb0264659630b085bd653cbda0f558fb21b88a5635c5460d485b9556c98e34f551b2c087d9402c29a78b500306b8fff01c89993fec1a200c4ff32df9519059c9d20594fef2f098d53f8cdc263e4fd72959d8907bc27207b4fcf2799e853f2ccde77e4fc329495590a3caf60a34fb309c9dcd3e7c5e26584f9b0c29dc13e5c31a653404309680410acc25e0ac4f8f09b9d85144c266))) (q (q (ReplayFast.packedGroup 6 0x260896621897c263098ce62e97225d297cb20a844e52452af4ad8a124ab57273178c4a5e898d210098a55bfd6fe31797ca5e882fe5c9571f4ad8a12283853a77a9f661a256ff5bf975e5e4831a5be56ff87396fe0c0971d873c2fe0cc97bd872c51a1cc61674ad9e2285958cb632a1c34ad873a28483ae82860df837a14d828ca122838a561a0868a164a0a160ed83a0fd9881859ca4e85961b7154821586ac23e4b259630929281632e1aa658a1ba632a1c286da1b20ff83f65e661b7294898229389663108c4e2fc876662198825209e2e86d987d870cdae2948982293896660b97aa3108c4e2fc948a60f948278b983686dc852207a0a586accb2658d2b6283a1ba63294b23108d8a1569db1632c53a154855665858575f298560bd830a0c397a25c9837e632617f09ca1aa0f559632838d8a3ed85694adca561ce99621caa1b618186021648a12283a1c285f821643685523629e0e31094b232c92b61a4982e5f9a1c70f79785870ca561ce99621cb84ee86e61bf2848a0e83461bb86e87661da985586ed82e1de98a561de1ba1da875e61d61bb617877662961b785fa0bd86cd88e60b83fa5e161af260898a86161ab2ad8031867ca12085617f6588a561ce84ee1cb611362998220fc98d1658e11265882f286798aa2848a4e295a17e08558ab86a98aa78397f20fa8fb65e261ab0fc84025fc978a869c3d6868ca9677a619f1d1a111863cc2212b57ab283984636284025ea61131ce987a841a18e83dd87a1d3985d658c73a261898a844987a82ea10683da196658611384498631d1875e61861131ce8a12283a196844876a62c8c52866d0da36261830ff83e28606197841860283d58b72b38af62bc9e2e62d61938588291863c606293a18e86482461b39381864ca564a286b64aa618f2938a56092823e50486b6518618b0929285861c08200c618362a9e0e5fc6177295845e77fa17585fc17285e928609293cd85ec23e09192ed85dc5be1cc6173164873185bcb3a0b8616b1568d81859e16636d8dba5416167293950a36f950d846d0f643c9d7920bc9be20b437f2c1837d828c47a1cc437f0df9de92eec36a2ee586b2838a121a2848a828a1015c3e11a5df970e0cc9869858ce1639a615f2838d89837e0de5c783225e460df0c9a0dd856cb460ba574f2ee974d609d82685697760ca9709856c3360c796f9609d8265df83225c347931c18791855c24241761532aa82da00c614f5dd970a0cc983d852cb3a0ba60bf852876682f614b60b876e617614701b806612a613f50987c25066107295a10684fa0f2850e0e650c613f8418a564fd963684ec6e65874043398804184dd7b260997760be97ad5ece1365d7831e5ec61370c182f65df4bbb2ce806e0ba43bb2ee83b916fc98626285be16e844a82560df0cf96f9834d0da36060bb295a0ba834a0de83b61332d182e15eac5565dd57375ea844e10e97355ead72e11197a9827c986262a09d84bc0760b760d384ba0bb834a0b984bca5683b940684ac6f6596612784997ae5c282fe5dd612784982f60c296f9849d6fe0c8975d83bca5657ea0ee3aba1264f886c24f661271b386f257460bb295a0ba57986ce4f760bb29586b21ad93ed576ca567e993ee82e95d9848c89e7634eaf2848a0e3ab611f5e1982e0bd97b5846e11a0d0832a5e4611b5c7832e5be60ff2cea0fd82de06e82da11e60982fa0caa11982de06e0bc97765df83060cd975e82d96f9847c2f20bd831e0c897b282d970d846c2f281b97ae82d9709845c06e0b960e301b82dd82dc06e52fcb3a0b954b352c94be5d783265ef54bf0c382f65e454b35dd983e0c097ad522d83a31398554ecc052025538f4e393b21ba94b14e3c6f61bb938d4e4d48a4e486f61b794bd4e4ca564ec86e24e4604b18aa049527ca5617f949e82d938e1b994b15d3cc1e12c43b70eda0c5112ca5619b872d10ad74e838842a11260e383898315d3d74e62b8426612465f196865d844d8321d99879843caf23208c9d841ca56841a10b1b386c21ad93f1841ca5684196261ac9401841ca561aa86be50561032848a0e261898a295868216e873183fc2e60098ac983dca5682c8a5683d939683ec6e653660f729586b21ad93b183cc6f21b6940583bca5657793e21b995f981cc47e81c60eb016a0a9839c6d6596444b1028452112973a81c97ad838c40a10b84225d0a0725ee60df1b786e250c60db2d182e5835ce9e13460d329586ca1b186ae50560cf01682bd832cb222db60c7018844e82a6097295a0961cc60c3236900582fc75e60960bb1b595e582dca561b686d61aa93b21889431527ca564e4949e52f548b295948a52686e64e260b352d93921b394bd82bc1ca0234433778843182acb2a0ae605b033a059825e0961cb5fa72959fa5829d4e653888da53745f701885f5828ca522f68b46306609f17f85bd826c55616e549f1bc949d825ca12283851a1a2609353494ca823c8da531608b3848ea1821c2ba2dba0833db8e81) (ReplayFast.packedGroup 6 0x20d81ea0fd83de86c97e629fc58278387123ab429b112804220d81ea0a6842b295872a84192fd0a6c04210a829a09d852600ca19e05c8789148ca5648690ae1bc91ad10ac52207a804220d844a2848a0e29580aa0e382c601d87324bfa0ba83b86862b884290a6c52207a804220d844a29585620a68a7e09c873211e838e02f80aa1e2947d148c2f20108a1218b878a085853e05a852201088361128a1228386828659391148ca122838a561ca8732380868a0f1803202a85214e4ca12283987a60c868286052ff5e2987a0fd9831301d83a5e349873038c062b244f31cb82c216e429b2838a121a2804220d844a261898a2958a7e4bf85ba1ca41eb284a1b60a684f209a804220d844a2848a0e26089862628a56259a19e07a8546157816a4e48352635878a29f87321ca868a121a18529fca12283868229f478b2938a561e253931128a12283839a85792fe1609e0e11e86814bfc04220d844a2848a0e295868a29fa0960b0872929fc98626285b64bf429b13c829a09a804220d844a2848a0e261898a295834e0dd837e867855e05c854629f868a16e872a4bfe10660ca18261e4a7f2618a0e3238a122608a4e295a15e2f39e0e1a0986a2d48aca1e2d20a85590ad148ca12283898226280320f583d21a0a0a2121808113cddea2c48b1a857444b13b8449117c21e50c444b2848a0e112878a1a9868682e84f21e28a12283844a1a9868682e8d3a17fa09e09b898626285b61488ee24e492fe4ee97de5d9832a117832e5c1980629f8afa83f53bb2848a0e1a986864e481325c393ba0fa97120ca985d4eed7860fc8c4a5e652ff1e28a12283844a1a9868682e8d3a17f8986262a07e16d4d3b2959fa657693ba7e886de589478b1e2844a53e811e5d0478b1128a1228394f21e28d3a1a197f261e83ea5e2836e62a4d3b1128782825478b53c80d21128d3a1e294924f984465cd97de608971e60392fe5d98c4a6018b22341832e2b78b6a3e98e5e0a4803a5bf57230d19de95c7ca0e2f98d855bfc1325c1549334e94f21128c2a11794925fc94fb13fa095524c43653e83f25ed94925e154fb30a97c25e694930d194f94f9d81662484360fa83f25f1979e63392ff0d18fb51e2c44a1e297f230e94911e2c44a1e2a09534ed4f211297225c78d3a4bf889e3148c6662e97fe0fc98814bfca522848a4e29593e6582824237c92fd34ec44a53c8d3a62c98a6608a11282583ea5bf97a134ec042261896634e8a4e13f972757c95fa36c95f55c8ca0e30a8c3a361571f53c844a62b9816624a0960fa83f25e798ce5bfcb1213c9de95bec34678254fb2948b468688c1953cc04213f8835524c44662b4ee32958ee24ed952a7d686e63ab95153b8ca5652493d63b88eae81a54931bd86de1ba955e3ab95454eeca565769fa27e994014adc5461a04ee329593d64ed86ee4ee444b1128a1228385820f28682085854e85745bf2ff96a1112c042293898a295896616f8ee277f85824ad878a1cb844a317a0a204c81ea5c3948b4e594d209092b94adca0e361500b07292b93b8c11e3b84f972958732182a1013b8c3d22ad827277b866e284898a04ca1ae05a814916fc5be0db84f285d45bf2958ee213c873218085bd3b8cee21e28a0e1608d853b8c3560d6a0721128ee2158827252483d1010ca561ce92b60108e0282f8f96402948a1388732825851a16f82ce0f48562524cab651f548b618a0f54abc5821a1500b010987682f900a314a15d402cf96010a0be0d192b61ce854a138a1013e5c04261da0be314a15e219804282f98763e58c5e04c970d3e5c04261da0be314804282f813a04c987626089668578c5e2188c3a219a0be047813a32c900a5cf9892620889e3e5500b1d7977e10098713e5ca5229394fa53888e253c4ee3260898a29580825be82ce1cc4e032848a0e1a7c27609c8689117c45e5f983ee623445f0fa84026034043117a1ba4ab896652080421a7853a15485560de8376402985a5d69896621971261f8c82050892a2b5803e380469f01089664ab94820bc97861a78c223108d7a3138bf2624988662d988278b8b2261f881e0129ffd1a7ca12283a199010c9664ab9482524840a4ad845e1928a0e1d98f9636297aa6118556156869e5dd97560108ee13e5cdae0bc8c223108d7a2fc948a612983e6139e2e2c88ad660d881e2db8fa23e99de23978f965dd804a0a44f970d283765eb970a097c25e3e556fb260898a0b18081524d2b64ab86021ce8a122838a561cc83ad117d2ae18092b61ce8a122838a56085845e14f87321a043af0eb86814abd2ae36ba16687098ca13b81325c7876a5c497860bf97b54abd8ca04c98ca4ad92ae117ca12283821614f868211786894abe1c26328982259813a047971e5bf8cb25c988624ab8c5230e9722524975e5e496fa5e3972a5f2979d524c982259886232c8aea10098825c4803a0a48e5a39a9de2385949220a97be5d1a0c663154932948a564e694925388096037805a5cb5723)) (q (ReplayFast.packedGroup 6 0x435c1923ee50272778d453e6cd521ad8f973358d9d3d9c8ca2008031006c91600648a723787e62294d0f33685da3434f2708282293b8c7b27c14e4b21ba04538dc1fa7f14dff07ea04d372ccc63634d5b26e89ae49a4d572aa8a9a2268bad2d7c17232849c7271893d035cdd2035498b05e8cce7cc41b3294949d035d0d6035415328a8d85035d9d60358a2a05481574368d8d035d9d617f8d82086802e00981b22d784fe1e786a667587ba77286661ec8abe24687b62aa8a9a33c898a7ed9dea0eb9386333899a035873626782427e2908a4138d5235641532f98b5e13f879e1a999d61ee9dca1998abe246802e1ed8aaa009821a2838d4a3599f6217f81b21cd8cf20559f8a2668c7a2678b56355907e49c815249e91ba37994767934d5705e8d59055c14e2d784fe1e786a667585c21ee9dca1998abe246802e1ed8aaa009821a06c873633c849e7e2899a04f899e35589ca356907e49c924649e926a0609f7228e89120554d5b090908242290767dd906a41c8db228ca0c1355ddca199817a27b4b5f13f879e675802e2aa80260868b5e3768d8e30985fe85f81221cd84aa18882e92d7c90a67585fe2624b5b18899d5262c21a00b802606c99d677286662af8aaa33c862224687b62a69dea0eb8cce27b8999226c90a4e448976408ee23e69a7a0c899391eac7b21ed89e62174667372862a3319f3e1e9415336b87ba1ed802653c907e45184fe0358d8e3608dda4918be67838d4a28a91da49e8a46675879e08585c218a862217f85521a9814e05e927243d91ba0ba9f7249a89c2061891228e80da055990280a8c1e22f925a21b8152074865a3c7888e1998daa2ff8896465895e1c38a0607d90c9199ca4640390123d78ec207d8fca432a04e465465b3af8f62162858619686660bf9a8d054c86e2918e3238d8dfa3d68f22054415729187ba1ed808604681d22308e3238d925a37e8f5a3c8886e054cdaa225888d036cc4604d990280a40d741f94fa43281822928cce49a891233192722708c9245187ba00b87b6009924628e99d61e785c218885fe15590da4e186a643d91ba0ba81f228a91da85f8cda3618be65768e4a3c9822203480da3098c1e230a02a49680d621b8e32223889a3d640db03484aa2629195035c0d243d8a3a41f8182292891227090261ea87ba1ed8b5a2d799020218f9607488c20548156496886e03580da2818dfe3558d5a3d955db3368f723b08d0e16285860c0830e80786566a154fb7f7855a1e954f336b90d519cc67228b442b10a879d52ccd6636144f718884f61e9549f1ee891a524c2023598a2d4f9c8d238093bb4ee88da23892214eed23a237921d274c9d280453931ec87b603089e621552ff4bf8dbe36e927d4bfd21236c92194abc8d67ba4f97009890a0324ee3640996e6b182fe6d84e031ec87b67d54d3b27a9e59347c3727824c0727a891a1ed8cea06689992e6c2424204b8b09090ad2bfc42a1a24a7f08f90c9284c6fe1e7498b1ee87b603480de23392591e4d1f21f092011e2c9a2298453f2e28b99112cbda81543af11283ae07a8dd21e94523148853e5f983f65d9453f0f8a1c5148d82e5dd83ea5f4442b16086fe78343af2848a0e834842a07a862232c844a2848a0e1e192fe0eb949d10ac1ea112842a84da12652c85fe148878614f811a1e28ee230b84b11e2d8325e282f65ee453f2848a0e0a692fe0468c1e12c92ae34e4523112842a86fa13510ac42a37481e910ac2f2112842a8378b3a07a982617f82ea009826e2838d8232e8cca79a8d8510ac1ea10a85221e1a1bd148c2f201b81ea10a85fe0ba8b462aa8aa20b7826e1128a12283811a12b80320f585261a0442b07a844a82da06e1e48bb90f1cafe3478bad0a6e1b20a683f610098450a6d7760ff979907ac98a0f1844a010883607a8a7e10a8e020a68a12283821605c816a1e280324e4811a01b81365eca11e52c8c0614f86460fd83fe1a286823e5972a5e6848a148979d4e4c98a112804220d81ea29f842a849982614fa0a1262c44a010883607a8a7e0a68a4e5348a52532898a8238c05262c04229f829a29394d22959396262896604d82424ae817207743c7112804220d81ea29f829a294982e5dd83ea10097d2611858210283c611e848612297ae5ce984a2ca80624e4970a849803a53282ba2278e763018e5e31182922b7983d4e4c44a010883607a977660b83ea5f4840261185820f1848a61284865ce8a7e0a68a524ee94ca22793914eec44a010883607a977660b83ea5f4840261185820f1848a61284865ce847a52c85224e4c13630145230108a52293889e5a78a5e31098550f1c44a010883607a977660b83ea5f48402611858229f842a0f18e020a68a1228386824bf852614a85224e4803203d93ba5d3806e52c53bb849a14e8549e414e4ca5653693961bc94a13abcb0e78b4a7f112804220d81ea3ab982e5dd83ea10097d229f98453abc04220d81ea3ab97860f883fe5d98a7e5e64eaf1128042) (ReplayFast.packedGroup 6 0x2bfc8ee07c8c963749306080987a3598d861538afe1a05307292932e07d932e3748cda15c99d680885c24e087363549e56188900e404817a4b28f727e5937634480a22d8975e4d64c974fe88ee17689c207c818a3368572053817a4c186f24c78a3a16c8c923258dd2360a0223528736379840a40390122de8f7238e8ec23e68ca6162531f1bc85da270818a33696667958dd240484f63dc8e3a3b095023e681d20c685894c1c17a13f85da2708cda15c814e5bc927a49d8a3a16c8dd27a68c928088d8e36087360849e0e3579e767a589864a0c2da411c0f612a48ef07c88ee09097d24fe8dd2412904626d84fe808931e7dd873608493067a5890a3fbc0ae77c48ef07c92824c5938223b9dde4cb48ef41e907e292814e07d86e63548f964038b7a05e9f964dd8a3a0289f927de886e324935a3749e9a4dc88ee1fc8fed4a0c1f24a093fb374938667552834a097d258852834fe8cd613f8182270814e4a08d523e590123dc8e3a67585c217f85521888d1207494aa0cf83323749ad1503c86a5d553fb5f496454a0c6a6391cdd28084a6729986e61bd95e1299d66e1b7961507cc1f22998e464a89db237494125189e564048f724a0942d391ca6607c9db2391535351e9845391ce4641e907e4d44e4739191d6476935315c9351391ce464fe54037039bde0fd9aa9391cd523919ecd4fec57249e92764d4cdd2808873613a8dd27a69f6250082163618cba7698bee783898603d8aca0b684a94c3d47a64689494aac98612a52830858c923ea506f30481062314ff75978b6252e4a6707c8a665f4963a6759f6250085c218893fa32494aa5908d172d88a3a1f08d15299c1f25f491ba46d8dd27a6890a7d894020858d8632e9da62fb80ae2b28b82616410f043803107cd30e33689b628d81f22998ff64a488e22988f823dc99d617086224a04ff715c89b613f906e80388d223888da42c90b650d8dd276c8ff5299c57226d824213f9db2299a00e23488e2236906641893523748ff70859da61e78a2620098a9299ccda3e08f7229941f34c38cda15c89b628d81f23fd84fe4aa8dd276c879e4a286a61cd8d525d390053fdc9b613f9db241ba00e236940e3fd9011503c57237482161e78a261cd975a5039e56515506f3e08ff73dc8e4650b47bf1ef892a7cd41f307c8e47324940107cccda26d81f23f98d0a17099d507cc18a09084fe76c8cda15c89b63918ebe3749e9a6759f6208580d61e785c23608d8607c8a261a98736342858a32e9e0e088975a3fd82a20348ece12aa00e26188da41b54033749fed4a0de7a4a04edb3338ed94fecdd2674531307f81a14c3d30e4c497d24fe88e2500530f4c489b66258cd676c82425f4930728d9306605930d625d9d617f82424c753134c497d317f99d54ffd7d270f531362588da24284fe4c4824262b93fd4c4d31262bc7f2374821676c879e28998ab7e28735625c4fe26d94020908dd276c9f62675879e36085c21a98c927a8540326d8a362988f823dc94023358a673749f626758d821708a65620c4ea1e7587b3748dd961dc1fa37c584f0649dba046984d61cdf26799586b05e9fdd618c10276e585f03c8031616d4823ab8859615c9e664d584f05c99cd612ccd660f4f4f23887c23d38a613b6ceda2729dc1611de26252583f238900502dc0c227980b67b1583b09a856160dc7fa14558337699e95520c9ca520582702b8861608c17a3339dc1605c8e2603c6e67fd58070b383995ffc75e1db9c7604e9d19589c6be1ac96252a3e10a2a394155fcc9c21798d115f9daca53c9bd15f7ccda3359635198da1a67d83ea68246531949c1a72e865673c46531949c021939be1194c6621949cb15f4dbee3409c455f2c7b624689995f1c9227ef4d1726a8d15423d08e09190f15f0c9727c357bf14997bb06381495eddc8e1d99d015ecdc6a6af840272441e325b81e15ebc19602057ab13b88fe7e757a309d826e16e579f6959ce624a9cf55e6c96a78d570f5c3875e1db9c815c3dc621d99cd1355cd561d7874e1db9c65355cd56715876672f4d571d487467144c9b1fe80811eac0c235587a92a3c6b25c345172189f1a21540a32448a3a3d7409f3268c961459dd62a3400302780020284d177748d1518bc62e7ca579315b85623218535427d09e428803102dc19602d81dd5e3c17204d81d95e2df027cc57871c69d815ddc2025d9c17a085575f21a886e4dc975b041975723c9ef95d3c8e24a488d2236929a0418c12766574b7579d555d1c0ae1fe885a21788f22589fb95d0c71255b573b25a8a695cdc1aa1c79d7d5c2c4ee0b097095cbc90a8004ca7329831a074572b1a4877d329cad62c981d20978e763a08f763db8ca62db971f28e9f795c3c6aa1ad9401256c0d204182224dc895a21b88d622a570b2e980c618083995c1c26e83f56ff0c3a051343c9c234355db09ba15153ec6c283c54f30f79fa93e6c9c2793478b36d8f99119ca321e2428f2f68465096c25a0a3547709c9ded)))) (q (q (q (ReplayFast.packedGroup 6 0x26a89120628cda2928b6234585d65d69f223f98fea1fa8ebe37e8b7a1618f967de8d4e02740670198031175c9be175538308f82464cbc0424da43c311183c1083c20e5ef526786883d113cc4f216d4ff71b195cd3d6c8d67b94f532428c7d3cac6f284e409f050809d010c1f251c80413bcc7c259047db2c387d93b5c9d21ec8941329c4c61df41f3329804207c8e9305c8e9123cc7f223c85153a4c0c22798eca5e6890a14541f3010817201081f217085e20769f2a43d90f2029983107cc04276c81f23b28e921b38de60868ed61ca862e1f48ef23ca965e5558ff652e87c275484c65d29e0a3108c5e5ec4f2b1b38cd61e2975a4048f723428c925e7869280b95893bccde65b396665d795013b5c04276c819a3b58df218199361f48a265e381da078896a029811a5e89da623091da48a914649686924ab4ed7499926a181931275e81d93a4c21a49e92765bc96d605c8df277187c21f481fe75e98b659b95c60768692181872a7394ca701081f2481920a5ae8eca5aa89aa05c8df2771862e07a8a1e07f9d7a59494d2076979a7c597c2170899a5d689e62d896812fac0023848e51256ccca32e8ac9222cdce7da40437af804119acc1223145b32f88875128ce923bc43a325598f9089c7b6089422335982025d0851a7db418307b872101cc3de6c4404301c8182359820207c9342010907a41f8a4a76c97767a5814e7e5937628e82224c58cda173818a16c8c927ac9d963ab8be628e89122fb8c5231097464d687c27de97b63d28f523d68f2a2048889088d7764dd9f9676c814e3598202010907a41f9742146868a4e085823359d96324855a16c8ca617892c901cc1824bb81f206093424cb93821e2901e3bd901a2fa90123b0900e3b58d5233581f662a821a1a4866a0e883a64c080724c5872a173818a162877e08882a212d80d21284073060932e07c93424e0878a40381f63b58d5262a869219a83a64c083a2292895a17085e24b2970a01c98224dc9376028c86e028495b0e993020e886924078ef64068bea4058f3a07d877e12d84c60f992ca5c286020b0935a7349cce2568c2212a418308f81813b6d49612f8cb10a7c6ce1b19615060c1f20a785c217a85da534963206081f25d096523b6817a05a974e5aa4edb07c97425948eda5aa93125d3c1f607c920a4818a4a62c96ba3358d52367900e02882d221b969d060c1f20a785da58c85ea53485c206081f207a920a4818ca73598202146868a7a58ffa07b82ce25e85b9060c1f2060829d0b4d8c200c418359481f662595f2176963217a94d24829206060821a5ae872e3359f4607081ca4068bea08880d2037969e0b4816a00c8ffa02a82ce62e42d34c49ed263d429f0b481f22709db25dd814e5aa8a3a329974258c8cda16c8c923769d965d09632481920a0809e9603d8cf65ae86f263284ee2fc8c4e04f806e85180aa12c866e191829d329c1f25dd96aa28e820276c814e270821a35996ba33585b23249d96326c5821c8c68a87286850b4c72207c89c2633965207d818208696ba3358d525d68f9640390124068b7a3dc8e3a3b08bea342822232480d20b496321ca858a1618506324840a13b8ca6053974d0b4d2064828c9a4c49f320858a2a7838d8200c8c220b484ee12a4c9b4829206270814e05e816a4de96aa3fe80320218a3a7de82d232696815d3df320858a2a783a18e360472307c974e6339632336821a1c895f259481f606096ba79590124068ec22fa858a3f28222107843653483ca13e9bc15d3c1f263395f259481f606089c2292821a5ae872e3358d523e590124068bea08880d2037969e20d95f259483a65d383ca5fa8602707895e53487e212e8fc230e9bc1633c1f262d58cb3358d662fd8da64048f723428c923768c2236258c723c9d9901cc4ee5ea88fe30481063f0807212a9d9a0b080c9630cffa0b380aa03e98bb200808162dd8b259486ce59b58b31ac86e65ae58af08f932d62ad3421ac932d625d8961b186b2578589759486de57c4cf32aa8abe33c97c9611c7ba05741f307c981718999d55e2c17218b41f337181f15d7cb625d641f308681f15d6ccd635486e67975757128994e12c574f0f29be955acc925e254ab0b782e201e8a81515c21228b530f05e930d4dec9c206081d14dbc3f66d0489302a9569222c88a27c88914cac0f60b184a9421d32a421530f262821628a99d235e93074c1930d4d4c13a29c532b07081ca63f53272c59e2d4c7c5564d453072c28b0e252508769481be6614de726a89be5b34c9721b88da2ff9f123694aff1fe886123bcc927e4487b2729eb507cd3fa07c88ee2bf814e09089b6336857232586f24218dd2675a0221cda16a24486f228d818a2928d4a288900637988d2236900e4048b7a25789321f8887a7e280a207d9325421cc9605e8a364ca8dd26758d52808855a401873636088e22368a224d5975a4db4fef236a00d325c17a13f814e4de908a4219cda3749362808890a08487363fb9e95) (ReplayFast.packedGroup 6 0x36e95c1661c05220980967f48b75660ce2239f596f340882a0d08b75655c4728364eeb2c98b6e82099b9389cb2a22780e63008eea389401709880ce014801564ec64a14d415b0118159541c14254159370168b260c682bd640c3022c98062821574711c82e551ed91a51e9e2d513cb727f48099493d24e51382465d1524f494924e65e554b2788cea186954963fceba78558eb63a89f922bc8ae1194a0336c89b62378a028118f2e3ce8f7a4058a6227d8f95280c9b63358a0227c9005115c4be1154cef3578ced63dc0ae00c48a780d8bfe3de8f2e37e9efe22958eb3d28f2e3d658e736e86ca07c4bd72f58875635c6e22ff8d5236a58d32788861633dbfe6e4843668558bb62e9a31632da3668b882663a58c336d8cd636958bb639882668a53f3708882665553db2099b19063dd46703843a6e7416306381623a3511b331863254c468f09d82721a346bf05c91191aec6be1ae93f21ab93d91aec6aa1ae93dd1afc6b21af58b344787d1574c26e09c84a91b5d5de4f886d657455237af952162ac11e08a54f362a9fae53c9bbd62adab66c283e66a3478f104878e36358970d9a1493c0c0362b5882624a87ce3c08b71620c35e52f583b1c39881609c07e0b94a6b2778a69608c192603c1723a3c6363a3447711d849e31e48af22b8f795fac60a3f857df06a9d7d5f0dd3e6c483ee703422f06a822d5efc47e2ce9e191f2c87e20887c9239c89e23957b725c859a5e757af2139e8d5e7c00a0ba807a26643b70ed82915e6ded61cc578f1678bb9096c03e09680955c7cade0a4550715e971d4ebc2fa0a450fb2c08bad371d78e4b38dc6535823e43e4dc74eb8dc654153af5e392ce09090fb4eb80f207e90fe43e9e955e3d78e4eb90fe43e8d995e3d472541824660594d53c8cf22221575f66a8826744575b1fd885d096e1620964b4f26d8b4d5d3c39e0e4806e0bb4edb3b684c213195215c7dde2390a0ce2a18511221c7c222153b72b48b2620a8b6d4b4d5224b493b559fcbde0f5567729581fa416564f733857a72c4d9b7c99fdd22bcf2e37e88ad0e8cdfa3cb8bfe0e88d990aec06210782b9592dab26b9830e69b562f07e823158accde16256272f783cd55cca4228d957155accde36e900522cc73a36d809d22bc8b222b89567bf540f26482294e0cbe20f4531336c95294b4d31209092d14c4d81609188353eacfaa37c461f0668cea18797a12a3d6262a348bb28988b9379c9b637949fb269971d017c9fa01740db04e80d93fccdc23fc530b02fa11927fc8d627f53071a0868a1218731224c5d23f244df13788913e2cdde18a87950e8c8da0e84f831c48f823e24b932e493051b7c6de58753072e08ac9416c91a7ce505774e9c0a0f99c7d3fac27660e4fa726380813e0c2d612c4f033c08fa53d7c16a4c44ecb2b29dae66044570e984553a4c7fe3f04c97333817a4c18d8d1fcc7f2590462f3e1a035175c4de77c409f4d3809e1759ebe5a445d7010809f296809d07cca36325409f4d381f23a4809e4d385d60298f5e02785d64d389be28d88e22988f7e3c880a63b2817218b87c255a8f4d18bd20247f9831175c9be027934e175969a3cd962a1bc817218b81da77194c6170964e2d88d525b045d726f809e4d388e228d8a623e08f723fa8cda175978a536980e77194b53fac9be28d88e22988f823dc809e3b2934e3fa9cda05381da17086065f78d122d8862e5284feb58b8f3718199bd3c6cf363c688313d7d1f247b98313a4c09e771934e0278f5e26a90563358e9259d9682479964a37c8a3a6038a2607f88d22368fe9415ce925a24f5f3b28e9259f47eb1bd95f1027c09e7af934e07c930e7e587ea41790564d293364cf983228d89123d793223599db2414814e7ed9cda4cc47eb4d387e923bc27609a8562159814e23b505378b8eae780469f0909331060c2021a7409f7af930e060934e4e097de7e581f2090a042417905641690524ae934a4c293362448a3260c86f23d7809e4c893323599db224280ae0539f7e3248d827658c42616533b3caa0e658d41834c381ea4d3821a7af9f9607c8242810905e415934a4cd891228c98323d7932276c8182053896225d9cda4cc890a02b85153d7ccd629281f61b98d524018f962389332236900e4ce8f5e03e940d060cd66080974206053833e792ba17694a14ddc03a2ba82914c5c5ce17993153fdc7c24dd42cf0b380811afc6be3fd534f4e0978a4d3574b3ba8e814d3d34e7af824653dc04253d534f4e09dc67af85e24d38b6226f824601097465d696615d1debe5ba56c33359e5d4e0debe4e0534f7af934d083c162083534f4d38e925b056271b396255b0c24601096c14d3c23e4e0890629680424d3572f0c2a0e95c2ceba51e56cf13e972d599c27609c8679597c23e4d656430418c123f048331f988d620c55fb01d82e9573c6de57e5503090933507cc1f25a44feb59e91ea00c9d7a03e880281797ad353c22660947eb1fa824207c47eb0909691027ca3a)) (q (ReplayFast.packedGroup 6 0x4c4986226587e228d8a32568912e5668dc21f547e3618819225c87e220d824a22dd2f240e90367a947e3618819e0648996264897204080f21f8903a40d80311f8c236795901a3b389ba29888d223087ba00ca04a45243a35199ebe1f8953e443910a551953654b8d9a4b589ba4b98f7a0e8953a23f8102801962e13b84fe1c943a335482360e895121e0cdfe1e047e351980f22959ebe08d973606a8e8a76e9d7e618883603486a6441894e567955654895c256b8dc23548bfe33a9a5636890163ce9a527f388b656288d21f889e22e7954a26688623b68126614494f06a9dba0348e8a20d98625cd80f27af823625395a244a912e547959663f8bfe56688ae682987209292e1253c1aa75f86a676e80d26189736519894e56c913244d97e9253c236236894e3cb8f3a3de9016803895207c8d9e3549515253c86e2368a3608d9fce22a8bfe25389567fd9515441debe08d95c6572915245595a656d8cea63f8dc2236886e56f84663de8f2e39288aa56487e2278890a62f89993e5debe4418f965719546454915656989b606a8e8a4b99dba61888363de80d256d8f2e392959209298724bd4f975199ebe3358f96555952e553973606a8e8a545986220d98e65544f973e586a61b89d7e38d81aa5444f977af8f964c4d14245199793e5c2363548f964068ece26d92e654d912a44b81aa3a29dba61888360349596280824a55f98724b852e708da00e23688e24c4953a44c91365608e8a61c883609292e54c4c0f261881aa067910e4428031441ccda7af82365199312549910665e87ba4519676445912644b8ede26d8d4a1b68a368309135441ccda08d9142448911244a89b67958d521b68a3640490063b088da44c986204087f205f81925b3910640d889232c55277af8cda51989be549952a65e552708d914659d911644b8d4a549552b08d9142444912a35495271b68a3660f546703c81fa2958d665279db27aa818200c892205181ee1a25313454915665e52ef4058f3a3d652d30be9c5933bccba33b52ab33a8ba21868d41453ccde6394fe303f872533ec1925e142375198235292c26e09a83911ddc7767144237292823633e883666e8dba27a91564549ea51c1c7068454fcb13a870e1e84de337884ad33eccfa08dca4a20d914645099ba08d8fe133eca4a20d8dba5494b931bb86da5454a4b08d99d528adb7e0c99b55281db5a68384366ef49ff125a13121ac242424478f164a13117fc2424f2423736b85fe5c5823517fc5fe20d878e21a8dba4bd987609193d521ac78e08d86364bb478f17f88361e39142451886a65e93cd21ac1b685e47d7273a03e3308d322c09eae1f5478f17f878309288351bfe03e330992e781466b150878d17fc62a08ddebe08d866a6738cb25708b6256285fe6c68dae13a91464508b562428f5260c80ae61645ff6c68dae80885fe1bf8dae1cd8a0637646ff6738cb27af85fe08d953e548866a5708b625628cfa6c68b561708dae13f890a31e8bf657186ee1e787025558d5236a90123b08fca06186264bb42376c68dae1bf983a08d9ebe6c6862667d9a2d1bfc6fe7af9a2a17f9b1a4fe997a21a42376c693fa36c823654a9ebe6c68dae1899a2e60e9be108dd9ce32c85fe7af95420a9840a36c866a2d8959233f9b1a2d58dae29782361e0890a31ea1326d79bae0c9855669d423729789fe6738cb217f9ebe55082a636c955e1b4840a19a8b625649a2a08d890a6e949ff10285fe6c6886b1cd8e4519adebe66f9ebe19a91461bfd15636c914d19adebe68a85fe550866a6738cb236b86fe57195226fa82a627f8e461e0886a281987a3638d8255587360f68d5e7b7a02631ea1326e49b721959b5127fc9fe3118c623638a061e749ff54895c27dc95c627f8a0639149ff7d38d823f78d4a2888d5e79d959e2e4a03a56289fe56b46ff7af9a2a17f954219a99ce32c8dae292987a3638d823f78bf20f68d4a2888a2a3579e767d082168098e461a987821cd93120a986fe85b8c462e4a03a4aa8db233795b227f958d4aad55e56495b62379b8e6db86566d346ff7b78dae31ea1321bf4a4b7af85fe550866a36b8a061e7855a76c82167f78a2a4b48d867e88c563128a5e7564a07156886b76c9fde1cd46ff2979ba919acdae13a879e1c386fe1a984ea7af9a2a17f95421708dae1899e9a3259a2e67d9bd2292824245195c655595ba35481f6244983256780f628e92aa281886a69595ae23f86694aac1863dc8ec2343962a32482a23608d5e59f92a908dc2e284b8aaa08d5a2b68a9149284c4ea2845beb1a986ee1e784ea5485543550953d68bda2e4bb5be30909bd117fc5fe6c65bd34f58db24f35b1b20d9ebe66e5a5721b959d694cf5a5675a3705f9fc168cc5fe20d5a2f4bc8db24bd55435508db25515a2b4508db245459f767d95c1682da0a2379e61682d58a236957d673c632673552709292f54c4d31254959cf7af99cd67dc2424f459cf18899bf20d99bb66e95ca36f95c566ecdb6) (ReplayFast.packedGroup 6 0x37e878a493494b09190b922ac17a252417f491845602289da1b688d621b92721f9934e432817e76e80d222a8f3a4058a3d05fd27226f8a4225c817e06a89fa46e4a3f1e2927927ecee233682ae49a49df09190cd276c4561b689da4bf9271276cdbe24fcdb649e46db2768456484808a4bf89fa24f89de1b649fb23691f1277ca3647c46db484921a3358d524bf89b640186da1b891ae5cd916d276debe48249bb0e9883524fc09e42b48872688f4d115c666221845648648872219dbe115808a199920a41789ba27690ae24f91ae0618cde482808a47c894e4ee8a421ec886e28da03e480891225391ea1f98f22381481b2069d7d24fca5606a893e29b89e248091ea5cd916e2ff899e47c49db2218456199905e76f824248248ef28e88ed221ddbe115808a18f888622691e9221d20a23787b280f920228c91f221b89da3c78885276c7b280f92022448f2e39280d27c7921a42b8d5207d9571115ddbe27e89de2768456022907e28f927a21b81f629087b235489d249a891228e8f623c7889a48a87c22359d9d28fc9da49149fb27684566089dbe41f49df2769dbe43249db1ec89da277824680f89fa43093e628f8e2a1194a3f00b802637090d27958d3a42749fb36e90d1277c9da115824640b49db276845602287b280f9822422907635486b62688a324f9846655a8f7a4128dfa24f8da227890424198dc21c79d561f09069276cdba29584561ce864a4228c0626bc1927b2881b3f89db9115c24a1159ec223b8456022881a7b08a4224489ae49e894e48a87e6491886e28e88d62678f223648bfe381818625749c73318632249499f1f089ae63a8f5a06f8f19206c23e206494f2428e01115c23e115881b76f8819115c94e1ad8d520229dbe115901e3689e56257c24a465973646e44571eca03e0229dbe356894e1ad8a423bd8e9609288ee2449146267922a1f9895e46e81aa5cd9dba46580d22ff8455267c6921ec89e224f91ba172877e1319fb643d495f0619e86795494f76f824a49e48ef1eca03e49a481b09290c91efc24a29f408b0229261074ca4e0809059022c08a41c87be47e894e29a89de28f808a41c87be47e8a6a24d91ce26791b23548df64048cde172818623b8e323f98a461ec89c250b8d1232489c6495891225781fa085814e074881a2419221267ca6a23b8f4a3f98a3e02290721ef91fa1ec81aa267925e1798cd62708d0a32489c649581fa085814e241923a27e9221267ccea26748ef29a8a3e1ef91fa37e8b7a42f89364738d521ad878a7958d9e49791b233489da23b493735989352dec08a41c87be08f91f929ac08a41c87be29a91f929bc9ce33a97c928fc08a41c87be47e8a3e29ac24a4964a3f1ef91fa4988db6277494f08f90bd022c7be47e808a42f894e4969e3236b934e277ddbe49745970808729022c94e49689de29381925f28a3e46c97de76e85960224a3f253925a277819229385726088cf1253c7be47e987609190bd24dca5608290591efc7be35996762534933293949d1efc7be4968dd629b8a7225c894e204c12276e47bf199925e29a91b233691ce28f89b603590be4988d521b68db2367900e404901a2de8f7238e8ece2e492562448a3211988d27f7814e05c893624c907217681863e6895e2d588121ef92212e4c0d661a90bd29ace8a253499f29389da5f2494f03590bd24fccea23bca5606a97c918fc63e67547c72868a0e26647872f3a0651c3d6161ab966d1c2cfde24f87b22b246ff11b9e19196cbb6389415b2b58826056462b76889e67a0412b04a87b280f458729082af23587e62448a3a1f09ee2381412b27386fd00ac12a675862200a412b1c2870e457915a65e408b277812a29a405f644830a69c402b1c0870e1a9894e65e8a9e40890de46891622918cde354917a613986a40f918a78b818617489ae00a878618a919a0229e565b0805e40483023b09629017c26a09d805e6b5408b36c9ebe464405f09a9b12195a01500aca3a26b8912174818609c826a095802a15c88ee5e48f4a3d5814e3af8e0a161858a07485060ab808a19682fe01787c66b7494f1c38702459984e41091a63548cde1ee81fa1a9917e61a918e26b8a3a08599d6053878618a919e772919636c900673688da45d8ede46148b722d9a4e07298f122dc1c206f997d1f5c0f27b644af29580fe7aaa04e7f084e61f58a1e25c89965e78aa22d183d612b47d703f9eaa13997551e6c31e6da466b0e39f520e742330828d661c082321e686821a1866a7cb478309292d907cc6ee07c43a33e59ebe0e895c657291524558d9a4bd824a19988350e8cf960e887d61e09ebe4c48236795901a3b3910607e82362538b923fb899e37c88b5441c236795901a3b389ba2538fee2e4d12a44b9979253d13244d99791e0d4667af95564459112557954e5548d9a4b687821a98e362e44783337823607c878254547d70e8946603c9862067894e1f591164448031253d86206780f245487e345580311f5debe))) (q (q (ReplayFast.packedGroup 5 0x1ec824209180d647a91f2417886e28d87a9224c63e419482f18f9089204c94e42e90b64348a363d68f2e3dea03636e93fa42b47ab3d689d23cc8f22480470b429824209184eb13a904d13dc7c245d44eb18f91c1115c17e477845613a8cfa13d90cd173c24648444f711585ce13d927113ac4ea49c85cf05f893247744eb022817e4778456467924a13a90ce13dc246605921113ad0d6484927e1c5914e46f445705f91de24c92724208242433817e24d91dd05fc17e03584ea11590ce17384ea115817e022908249f8dd23a2983a46f919e0618cde63590123b0889213d90fd1aac9f251b465f010924513ac4ea035817d13ac17e022865e1aa902643290d21c28dd213a470b23690b913ac7b227490c240990ca28c89aa3548cd636c90061a986e21e784ea42644bb0a984ba6d146ab197902e270817e02290d23548cd67af8e4642e90ca1a98a3636ca0c1197c65e05f864a0228ab62aa8a9a374983a0f38c1a1aaa02267584fe00a83a231e83a61c2837a77a470b1b6870a2ff927a23692511c2dc066f583f66a946db6fe9bca0fd9a991aacaaa2ad817e374983a306865e115808a0489dba58b897200a8ab61928dd260e83ce59d8aaa2a6890a04e99d60e883a61aa86222eb46ab3748abe2b18aaa2a68c6e35d870a7ec862212e90f643990ee20b90e1197c17e3758d4629c897220445cf605817d119c0c21af87a905fc9da05f86da02285ce22689b636f8465173c5ce15c89da05f86da1ec89de241907e1799fb643d823e24f90ca06a9d7e257927a1a984c21e2901e3bd972a45145cf276817e1b685ce226864a24191ba41f93161aa890a24f823e43289c21ec87b659d927a2068d4a5b089727a245cf276817e1b6845602289de173824a41245cf1aa85ce33689b636f864a00b8abe14d8a421ec8aaa009824a7ed890a41a82ea191903221b8a362368fee72b8b4e6de98663de8f920c3865e79f49df226817d276c4561b689da49c817e2268a69276c90605f44671198fee0929069119cf7a37e878a293417f7af86da115808a276817e48b922a26d92361e2901a3b38fee487417f05f846602289da26c8fee3de8f2e39280d21b6845628f89de7c78a6b092908128fc9b23fb8f7a37e878a3cb8e4a0348a3e7c78a4f092908928fc9b23fb8f7a3cb8e4a034824a091902e20b87b22749f1e4d390c1119c08a05f89da1b6845611949fb7039c820f99d3d119c8de1ec924a27e8f7a119824a49089d241a49fb) (ReplayFast.packedGroup 4 0x41342af0ab9dbe11542af0ab870a482861203590c91c2c2ae184817e47690ca08f863b771907d184c45676f817e0ab8a5652791d90abc45618482ae18e824a608908918ec63a486870213f8f8918ec17e47844eb092904d0abc08a11586121c2817e20484ea0ab8bfe45980fe0929f1e41342af0ab88da28d886e7c487a236998e61b091665cd91a913ac08a05f82ae2368a3621b87b247084ea7c487a236986a680f91d222b80d258b44eb295891a2aa8bf62ff916600a84fe37780fe7f08fca12c899618e97b50abca421ec8dba470894e80f91c647489b213a8bfe364916668d82ad13ac99e13a481324d86111ead04222691751e8c8da28d89522558a623e198f91c2c17e24d91c91bec24a40b4613115817e022894e4ee870a18490ba42990d22ff909a25390b61be90ae3778a111beca3621b87b20928dba40ba0362748f7e3c890c1184c08a05f845625393ba1ec8242091881221b8a3622489b213a87aa184905e274867e48087920218f223c58831184c4fe37786121be87a11eac24609087aa20b92191eac94e090824622487aa204489322491e9204d1f218f90691eac0d626c82460908a421ec905e46b89d20628cde0ab92011c2c94e1c28812)) (q (ReplayFast.packedGroup 3 0x735408b18484661c282ae05f808a07c89364718e8a46a8cda13a8dfe45944eb23787e647888a62ff89f61aa41f307c87027f98fba25c87b21ed890a046885507cc17e1c282ae02291e23358e8a37f91aa45981f24724467184817e24d91c213a817e18489360ab808a0649eca76e86a603484664718a0247844670ab8cf611947a32ff86ca369470b0ab8cf64bf82ae36c817e4788dae08c461343482ae00b80261c2909e3368612432817e429808a36c87a200b80264278dd242e81f228490991e8c1ea527470b05f90a65279dde07a46fb1be90ad184c17e24c90a5115c23e) (ReplayFast.packedGroup 2 0x8f824618e422b24c817f02280d605f8dae022809e0ab417f05f846608a808a47691c278c8455119c17e08a91c2091808908ac0d6022c17e119808a476822a25c946908ac17e119808a4768dce18481fa05f808a11991da08a812229c446724d861107cc1f21d3876e72141f37178752))))) (q (ReplayFast.packedGroup 1 0x4b4422b2baa061074c2f61328ea23988e7a75d8a7a0ae417f1239d91022c22a05f808a0ab8cf6035920a4bf809d05fc17e35981d205f808a) (ReplayFast.packedGroup 0 0x115c45628a831e0cb9b61115da6e69a833a69e42af0bd8302)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(1,14311925762056),(2,26757124263),(5,7009926146103710212),(6,8670639898856598),(7,5857004023020260356),(10,25954172462),(16,8812358572575),(23,2996169743511343652),(25,13353360105097),(28,4617465059608910379),(34,105667),(39,25803420191),(40,7516303142908893722),(45,13838695608980),(53,51216927),(54,4276777685147998761),(60,81543),(66,6837815878689935),(67,7296520131519631),(74,34425121442),(82,12252775786643),(84,67229851),(85,34421699226),(86,11407790846519817),(87,13353361943174),(88,65352339),(89,7507627572015766),(95,32126883471),(96,65631907),(99,4620071603609303087),(104,24602290323),(108,54363835),(116,591180137395687529988),(118,24736245896),(120,33200091796),(122,114368),(123,29851475115),(124,8316593255798849),(129,49888915),(131,49099411),(136,62224055),(137,27030013074),(138,10281332988987913),(139,25549422234),(140,34410428063),(141,66092),(142,13078081645710),(150,1299467443392221702),(151,20217631100425),(161,20072003291652),(162,20079520534565),(163,62743211),(164,20079519484420),(165,22347263265284),(166,16247773284397),(167,7893269438823967),(171,8175442341416485),(172,10347922430381574),(173,10351222040580135),(174,10351221367918095),(175,10351222039006726),(179,3573301278731210887),(180,7296521207104658),(183,12530342776454),(184,15829952975015),(185,15828877659782),(186,15829951401606),(187,15829952974470),(223,61164169),(232,81452),(235,114340),(236,13356719748742),(237,2003119425784651268),(238,10492439491008010),(239,201515),(240,5372203513187933706),(241,9059251231756456),(242,48848043),(243,31455796395),(244,61430955),(245,61437099),(246,31858449579),(260,31856088719),(266,17624046330027),(268,20278834386984),(272,4294123577359228424),(274,62740111),(277,4185826495615226406),(279,6766274046623247),(280,207685),(285,9023170140790415),(296,164653),(299,6803664987312287),(302,1626381770624710497321),(307,204605),(311,12667916208263),(316,1163476399381655666900118),(317,3609752623071398446),(322,16036111404687),(323,17205419664531),(324,21043474884114),(325,7614420870335624),(328,15348110280749),(333,16655125669522),(335,4494115958587740834),(352,62217387),(353,2128801100641636886),(357,13219822910619),(362,6489729476674482728),(363,13081444705446),(364,54105771),(367,2291113995375887548463),(371,8739150377304607),(373,14317183635591),(381,3592179123506703),(383,7469957601318937),(391,33468270233),(394,8177095001846408),(395,11795573786058313),(399,65372825),(404,8316592448919611),(406,1025760718628887204870),(407,7894716857499679),(408,4257390680574286350),(409,127681),(410,1700385279739406913670),(412,4511425016226477739),(414,25550480554),(415,33468265096),(419,17205419656858),(422,1803695023932328452),(423,3609645559735943199),(424,203625),(430,6556823548625471),(431,44380808),(437,1774244524733012934190),(438,3753199043803634218),(439,1774244517161117179423),(446,6874167943152158),(447,15829280312975),(449,4150115391020027529),(451,4041781533458072127),(453,49114783),(456,4510367900752231578),(477,6486036423407664),(480,6554751605175340),(481,31854513807),(482,26267917517371),(483,8422215225266343),(484,7472512969771584),(486,2364359624982012382245),(488,6886012573481468463),(490,13423670746136),(495,15419376697881),(497,17281662946454),(498,5840507096467247620),(499,11406619797654020),(500,55677125),(501,26080788110),(502,31865278661),(503,193305),(504,11152186211372),(506,2069500231590309035551),(507,28639315078),(508,54366895),(513,15833181032070),(518,13219151822486),(525,50364460),(530,31328406153),(534,15970888681608),(537,64311461),(538,11222506559513),(540,13355109131407),(541,61447371),(542,14665084392072),(544,997784500822728020500),(545,2309931074535594569),(546,115407),(549,8174891275718697),(554,64072388),(556,17077404191),(557,12664283625497),(558,16453806429839),(559,16383207118022),(560,14321487285390),(561,16383207117966),(562,16383207115918),(563,16383071587470),(569,11829587775361039),(571,8776328010578509),(572,14871915500168),(574,2364504092013674908169),(576,67224265),(577,115401),(585,17625670340792),(587,4088820295309897),(590,64326293),(592,28639315097),(593,127701),(594,13421529831489),(595,65376963),(598,16867739141282),(609,8531072653024930),(610,121045),(619,13219151822489),(622,13202744958507),(625,34425131177),(628,55937177),(638,4620001647718856749),(639,16449638322343),(641,3176526907431739439),(644,34410428079),(658,15967660888739),(664,12393708111573072),(665,7894104549654047),(668,67224272),(669,34418830032),(672,8142874722520726),(674,10384342939601924),(675,12806291751487),(696,62740135),(703,8177645701632135),(722,59091664),(726,98985),(727,65367705),(733,24755145314344),(738,6874167928717337),(742,8739145008595487),(750,31320526473),(757,62758091),(762,19869602951177),(769,17140997254809),(802,8777776389260450),(803,17212950832818),(805,131285),(806,4511951542839491738),(808,33468265108),(809,2953787186055603051049),(810,16318115456154),(812,44062760),(827,124599),(835,13237654558633497),(837,1182775450175730380841),(839,61170341),(845,8177645703238280),(851,4186954599242474631),(853,25549692993),(870,26080788121),(874,13449173917031486),(881,33330098216),(882,67236588),(886,67233979),(888,300158026447919965649783047310),(889,15421669438041),(890,55915673),(891,26080788119),(892,79001),(894,211839),(895,50683551),(896,33474843331),(900,203529),(901,207625),(903,199439),(904,207631),(907,13353361944210),(909,49897119),(911,26080785047),(912,199475),(913,99006),(915,17137236264089),(917,207649),(919,201509),(924,17625670849208),(929,24742539924),(930,50687647),(931,33460399252),(932,32004480654),(939,62236869),(940,67224223),(941,25550483114),(942,14663329327750),(943,211767),(946,1107159247667671765697690),(948,204601),(949,55919769),(950,7893279110627889),(953,4293623424367744527),(954,1895035234288684559),(956,2069860798902623832630),(957,222017),(958,8777705244422306),(960,1108916030425909963273),(961,203589),(962,8777913827689634),(963,11439874102266884),(964,7732335187937758230),(969,25140472974),(970,3465321331036290591),(973,48050824),(976,207697),(977,208721),(980,17623922348720),(983,93843),(985,4294759445663655054),(986,7011619336587609122),(987,208745),(988,215929),(989,201589),(992,576527182403976295619310734),(995,32125832847),(999,6767926818665001),(1001,8701967509033095),(1002,67233945),(1004,62741675),(1005,62214309),(1008,31998184590),(1011,31191282324),(1013,6838846670838918),(1014,204661),(1018,48318100),(1020,8777708744311970),(1021,2069859743371461167640),(1022,26086294679),(1023,4439367835568378503),(1024,4439367835577029255),(1026,3464685942296825865),(1041,8385998717799559),(1044,65644741),(1045,4403828865601927213),(1051,27971654831),(1057,8316176096614425),(1059,7892866138931752),(1078,64320154),(1086,8741766838717096),(1094,67236521),(1095,55939225),(1171,33069121),(1177,23398797477),(1184,8389778424550535),(1193,8741143252119672),(1194,17625662975657),(1195,3753896878680609340),(1196,6415121025106489),(1197,8809174864835733),(1207,8812267649719962),(1211,26334344288841),(1215,17068653085281),(1217,2309308365735972123791),(1218,7891833059590184),(1219,213),(1221,4041639283470139961),(1223,28636957332),(1225,64334021),(1226,8385998717801095),(1227,4040582103040015896),(1230,6768205708164639),(1235,17211621919),(1236,67224241),(1243,2365440418530687476269),(1245,20080727443977),(1246,5048292744135714824),(1248,53304491),(1249,67204793),(1251,6415121815199272),(1252,27970078361),(1259,10280716258265604),(1260,9293627406422532),(1261,6489025786398395913),(1264,62230725),(1270,1921997983236976035849),(1276,1921998196476869644842),(1278,99003),(1279,2254762350482360162346),(1280,4617890172271352362),(1283,26751087758),(1299,290638987776135951605304324),(1301,17209720673429),(1308,115353),(1309,25684435627),(1310,32808995476),(1311,26080782982),(1312,109257),(1314,4041992231683391528),(1316,29851489467),(1322,4006810749039628455),(1324,67229883),(1327,16035036089990),(1340,8315629300906029),(1341,4041145052993441823),(1342,6768202503454263),(1344,6765857840594975),(1345,7009610039469812233),(1350,31328407749),(1356,17625670316201),(1362,17625659043497),(1366,4494186185598529672),(1368,1792763079285679926418),(1369,4367909821669803170),(1371,49903287),(1373,14251012465807),(1374,4185826977996690084),(1395,3464895261824546335),(1396,16378903742094),(1397,4041958353100893230),(1398,31050256018),(1406,15829951401615),(1417,33737497771),(1418,5588936221332884502),(1419,49888910),(1424,54365359),(1426,2143143165754999853604),(1427,4257884219280223783),(1431,4042272598806004255),(1433,49903267),(1439,65893547),(1470,31319215781),(1471,7222133280271),(1473,4367733624648847527),(1474,8599651066922118),(1475,17616928309313),(1478,33604335282),(1479,20080190573060),(1480,30648127141),(1481,4475465347226697774),(1483,10351839844781577),(1486,59089095),(1488,49114799),(1489,8424894209543814),(1490,188199),(1491,2143972110662565974692),(1494,8178677567555720),(1495,4618591518413066812),(1497,109210),(1501,109243),(1506,86681),(1507,17005032066697),(1510,6768549334428814),(1512,16929735394966),(1514,54353544),(1515,4439755275991592073),(1516,4258306301824622637),(1517,2273100658110023945879),(1518,12252776573075),(1519,16034633436815),(1520,4620001234596689965),(1521,17211334433939),(1524,98999),(1529,4257602202076471341),(1532,6777925770114269721),(1535,16232313029177),(1537,4185826977995100295),(1539,65352342),(1541,98969),(1544,65355417),(1545,15832234676391),(1548,50939014),(1549,7614420870303879),(1553,13971837233798),(1554,310085877799219447712748094),(1557,52784793),(1558,16317709128328),(1559,26080788114),(1560,54345366),(1564,13838695612057),(1565,81561),(1568,16035440316038),(1573,16036516155014),(1578,23798297750),(1579,4041780017594922015),(1580,52529817),(1581,7894518477127199),(1582,2143576213353649967630),(1584,13449173780693566),(1585,31998186126),(1586,2199348791139014054414),(1587,4185333223974271023),(1588,8776879538801800),(1589,13449173369910831),(1591,34410422441),(1597,13838695605385),(1600,1895035234691074575),(1606,59871429),(1613,20217633197577),(1614,16654587995195),(1619,62747819),(1621,16447755603590),(1624,3031988538779652126),(1626,13353361943177),(1627,12674428244881929),(1630,50939039),(1632,151311),(1633,2165426927223706116),(1649,34410422425),(1652,67237077),(1666,15420027608620),(1676,24878284844),(1710,3428939870628241453),(1846,4510276845343252),(1847,17625670832793),(1886,13353361941641),(1889,61182149),(1890,276136600307031751799606276),(1891,12885122159762475),(1893,64084155),(1897,26080786054),(1898,16455554409626),(1899,8847113526539938),(1900,95892),(1901,65887403),(1902,41757838),(1903,127713),(1905,95897),(1906,131297),(1907,23932512403),(1910,53310635),(1912,199463),(1913,51728549),(1914,59855013),(1917,8177439543233672),(1918,65389264),(1919,23801450149),(1922,61165733),(1923,62223531),(1924,55675557),(1926,15828877659791),(1927,28506688165),(1928,67236539),(1929,52529829),(1930,20280848440360),(1931,59877573),(1932,67224217),(1934,8706511870202504),(1935,27023711368),(1937,1211226878936714068979862),(1938,32797451427),(1940,17625667169945),(1947,16661983364258),(1948,64084123),(1949,17279518606498),(1956,2996167613205465097),(1957,26080785542),(1958,131301),(1959,28639315103),(1962,49110687),(1966,7331704637832846),(1967,225),(1969,7613177733124230),(1972,13354303825033),(1975,28102444191),(1978,3753896878814827068),(1979,62233803),(1980,11757088458445326),(1981,9023997737010338),(1986,32939020485),(1991,41759374),(1992,310057506400483478959845398),(1995,17618139177119),(1996,64084116),(2002,61165221),(2003,67228389),(2007,156459),(2008,128660),(2009,60120235),(2010,67224271),(2016,4617890167421950501),(2017,10278584881795109),(2019,8213862748890262),(2022,605636407631978352910398),(2023,14321480457864),(2027,16240626391589),(2029,52791465),(2030,8812203231255706),(2034,25550480538),(2036,185097),(2037,12706511497464836),(2038,970295055908100901892),(2039,81556),(2040,27971654791),(2042,14595016170632),(2043,67233940),(2044,13354303829641),(2045,605636407174237379394619),(2046,185125),(2049,7332600410621087),(2050,15966585308808),(2054,8316592178887725),(2055,6203733590430247),(2056,67207870),(2058,8174891812573229),(2060,61180553),(2063,65383108),(2064,7472301448931359),(2070,3908838473093135),(2071,14321487269511),(2072,10280714513697289),(2077,16447352950415),(2078,64309914),(2082,156425),(2084,4042486463483641896),(2086,4440174804092930710),(2089,4042487013239459880),(2090,10351839440555526),(2091,9292596612697092),(2092,3465320373124101160),(2097,20218434833935),(2098,12674015933009960),(2101,26944623630376),(2102,16447352950406),(2104,12530342776457),(2106,10351839440555529),(2110,3464679894849179679),(2115,25579782170149),(2117,15828877659785),(2120,6597182546201040399),(2122,3465313213546520095),(2123,12530342776463),(2124,16448428265639),(2127,1958964517782580133918),(2128,3465319681634631223),(2129,8385998717784711),(2130,16036109831814),(2134,16448426692230),(2139,16036111405223),(2140,6768549737090718),(2142,15413580945439),(2143,25009398918),(2146,5569589186680862),(2148,18224093612548),(2153,25009410213),(2154,4041146698897313823),(2158,34418286657)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25558,get4 s25558 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25558 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2178d020d08099071c0125d881c65f6836e0779e0a60041df5d480125d881c65f6836e77997f624a813225f8962077897625881322d5885e5c097f6209891606f9355071c1325c0975200d80125d8891625f896217081c607982b20bc83460dc97a6600805a2c98ad63408f025fd9e1e202944d0acc1325c081c600497622459de65fd892a4b183120d097a65be98010a4cb260ae428b2b783022c98b6d0a1ca1e085427b136824a000423b108972d074cb2e0b0412f24581d1004c23a09e82865c0803a0048af204b829239a8e1631798020479732014813a11c80950a1c13204b427b04b828609e98010a1c23a317812d09ec33204c970108ec0123248a1a360401360680125f68a1e436412f5f3812e60083265f883f600497da32c86221d9883504bd7e20fd823660780125f6812e5e982f632c838a5c0803a30b9812108972e39d8e5e0a1412f5f883f600497da0d98cb20c897022ee85925fb874268c401300497a65f8812e5f3875a0fd831e0ac823a3998e5e3b48e9e132840a0a2973210997ee20d8cb21c0970207282790b0c91e2468afa559428b2ce97e25f3875a1429e1a15c836a17b81ca5c0423b04b97ce0c797e20fd82860a2823a2ba98090acc12e5f3831e5f883f66008ade0a28e5e3a7875a136423b245804a3ab97f504bc0125e9826e247891a04b98122d1863a5c0803a0ca82c21ce823a2f08aca2b38afa2c28292600981a3998d023b481ca17e423b0b0873a00497a604b981218e97020ca803a08e97e222982863998ed20d6835e0aca16d0d6c0125e9812e604863a5c0803a0ca82c25f888a60a18e663f684ce3b4873a2478922600835a5fd84626068d0284385f25f5446324593250d6c0125e9812e604863a5c0803a0ca97e2229828639a846260288261f297fa048973201482590b0d7e21d780125e9812e604863a5c08b4609b85c2247891a25d897a25882c22f08aca2be8b0a2c398026068d3e5fd885e34088265a142c35f888a620d42b315c846d04bc9762858bf604b82b208e835a13982c25c0832a53f949a2fe846a31798010b0c2b20d684e608e80125e9a1162ce82c260044e708e80125e985c225e896260784e68458b3a6008d420cb8d0654344e75f8981e1d897020ca84fe536435b00497a60bc835a0d79702600803a2b78b225c78e6e3db84e616a981d139c0125e9835e60082f20d6970200e971e39b8f6e2b78b222db8c6611cc82a5fe446f07285ed0acc4fe0ac846e607446b2b7891611a446f31798022c8832e2b780125e989160b0835a11ad70200e971e39b8f6e2da8b6e340880a209981a7c297f50b0c32e5f88c522298cb10acc23a5f880125e987620ac82c22ce835e84597020ca948e2ff94c90b0cdae170897a25898023508d0616f95f50accbf6285897604bc8ce04b88bd08ec4e65f880125e9846a5fb873e2878a1a1a1897e11b823a5cc8472604891e24882b214d82c2087939650c832e3659802317981d0acd7ee1cf85c225e897e5f585b61938576587427b5c0803a5f3831e170827a0e7851260293760fe8e6a0ac8e16013808d144c03a2458eae5fd8af60a48e6a38580022088c465fe42b30c785c209e82863998e5e3b48e9e17b84ca15c840a19a41d320288261f497f5026c82653a401324588ee2398e6a385809a5fd804a004857a5f5827607480665c0805a0ac41d35f888e602697f6012973214481325f3875e0fd841e0744513239809a5fd804a5cc806239a8e165c082b30bea0ad004c8e602697f60128e6a3858e5a3909de20be80125c0805a0ac884a5cc841e5f3813a144484b5c097f6048851302588225fe401304c97ce004841e22e40130ad82b22a1801201885125cc97d609d8065026ce6e3db8e6a38582fa2458932600884a5469702202803a01681ca02649332458b262db8b6a2028d027c29819239c2fa24588e624588ef2bd8aea5fd8eae60248e74eb828a01297f63ab88a65f848bb0469731019c91a248806522bc8a65e583f25d848a710083ea60244f721f84f5226cb2a83188935d28c011ead50638346c3493969919dccea1cc467319d867118ec35a18e44f71f288223c18f3e23940d702288fe1ea91a62249196035916e36e808a1ed87ba22f8bf645f8a3613d919e26d8a623de8dfa09198c21e2909a1b091661c5915d13dd17e469889246580d645b8dba1eca03e3708e0246384f675940d702287ba1ed88c204080d642647ab224919602287ba1ed88c2040909a09087aa238917d224c88a02247cf20999c91a5c8261f345f317c869615c9939221c9965ed46d71ae86d504acdc204a48833748a111f2cae61f2483328d88850eec3e60ee482f28d88ed1e3c4961e3481328588b91f9d5d23e0474f28e8881175c0aa175470b1b38f291c1c17a4c747032ce836a1c18bb91aac1c6026463b01b9955184c72600a873513aceae77d93c1126c49a81d43bb10580ce0ee44676bd9ae633f9af1115c0fe0f242af11582ae59283060c59ac5) (ReplayFast.packedGroup 6 0x20986da04d9905094c5aa13f8dd25f481562d6850a17e8bf280a82520fd83de1ae880a6469bf620788261b6813665246bb37497d20558b5a14282520f783f613f85aa80a86ba2428c7a1bc852a27f879d1bcc3262b7828a3e89de20a49a02046994a00e86691aec15613f85aa37497d22d6850a80a82520c983de0fd8ade17e8bf264692be6fd804a1ae8c7a1bc852a19a828a6528fa20469de20a49a011bcd4a627fa13212b9bf253b86df1bc93991aec4fe2438c2604894e612e879e18ec02a0909399094c15613f85aa37497d22d6850a80a8ade17e8bf22f9863a094851200e86ba234890e24288fe64687a61e785c21a986de209866a1b546df71a83ea6f146d753994e24af94de529886e28d81862238f1e3af962a53b46bb13f85aa37497d20558b5a1428252144803a80a863a2b785fa2fc8c7a1aa866a14a89fe39146ab202882a209991a722466b0168b267f6425337497d216a84fe80a863a2b785fa2fc80721ce813604687a61e78c7a1e3852a2c9866a1b699fe29786aa2db99023eb8e563d088ea03782511aac80a207991a6f1466b2b783ea68382563ba880a207991a71a463b13f83020cc852a1448136838879e1258c79144d9660fa9941142c4fe08d8cb2144863a72883020cc9b6a142997518ec4fe0c983220bd99de1429bb5144c4fe6ce9ad20cf830e6499a82142c13601b879e0268c79141d9ee6ad84166a3450325a896e2d444bb701842e68043ab35986890bec03e66142ab1ee8509055c4fe374815617c87a50a0c2aa0a08bba0be9c620bd9b850bec2fa1e642ab6bd9ad20cd83066498bba6a0415713f8dd205587a50a0c282662831e65d42830ca88f909fc6da0f89ac1055c62205542576fe83de71b415719a81563078bee18e84fe16a8dd201c864e5f49dca4fe86aa09b825609f83ea14483f61b68a5e43c91b60bf84ba650919204695d109fc27609f9a866b09aae2978656475427f09b85360f89aa61b68422297919243c95d20c2811a641425709b82566ad85366c39b021088a5e46490f2574830a0469911095c26e09586da6d29bbe29782f643c4257095826e09d83de7139c6e71e9b5a2978bbe2ca91d640a90f246d83aa140850609f82820aa9d8901cd4021ae807272046bb7e083e26b446ab3749f4e1aa837119ac63a0558c1e1938bee3749f4e7af866a1ae8aa60dc46bb37481567af863a2fb8c1e19a864e7d38aca1aacb3a16a97d213f8e464fe983265e90461cd466b40d91420e88869193c7b61ee88be02241573748152055463b13f8dd2311815236390da1e945fb53c85fa18e83e20ff9aa118edaca0fc9a8517ed4f27eb84025f945f30de9e09143c52614345bf1ed87ba02288fe16f45cb78385c917bcc0e2e08c7916acdd24fe85aa172d67e36145c70f488820f545bf22f844a304938223045b715c8ac916acdd215ec4fe10a43db0f69626361457715d9ada6f983de714457715d9bba0fd9a8915dc3ea0f89ab115ccd5e32d8d8114fda0a56b9596238958114dda6669a83e269c452b1449b4a0f79b59144c3f60fa9b45142c7b61338089019de2a01944e7304808a26144cb1328a664fa86e251840a329080a1136cb8679d44d31079b49133c8fe23044cb2999411070c4ca06f81c265144cb63b81ca69144732df8c8911bc86e1d341df4e381de521446b4b087c24b1446314a8c8d109c6ba1b584261b486ea50144271b793f50d6c35a4ac85de17193190eec4c21df43732569ef50d7c8f677e435b0d692ba4ac92cd0d6c35a52885da535435b17292b252b434732b8c8d0b0c3e610583ba7d784d10afd4f208d428764c82866e442bb3e39b9d0adc4361119b990acd9660c69c710a1c33269c41b306c8089099c71a55841e711f83c9077d49a1bc9389019c42201941d30c38291071cb222b5833a3408b6904bc592124a12d026cb4612582ed019cb2a0ad401300497620a1855e60685465f58c8215497da07197ce09a891602682f20798eae5fd8aee04b80660df834e5cc98025e982923408e763dd8c9d04bc1d200497620a185525f6855e606970209998020778d0204b8172072935d099ca1a00497620a1855e3608c4207941d302680125d88286157981a24581e63ab97f62bb87ae15197d63208266154826a247891a25e896233d8d3e14f8c9e0d481d22ec8fd25e998122ca8f69079c0125d882861578a1a362409b00497620a185525f6855e5f881c65f38fb6026980a0ff81c65f380125d8837e32c833a60041df24589762589e1221741c70049762071886604c97020049762071855e5d480360bc83460db83725e997da600805a2c981de5fd88261aa8e0e77882be15e854a5f541df01680125d8855e5d480362459e1e202854a1aa87aa5f541c704c80125d8891660681c602682f20d1836e0dc97a65f698022b58d0278498022c9970201680125d897f62098b723e89de20af857a15197d5026c0125d8981a5c0897625e8962779855277a97f65f68b066008d3e)) (q (ReplayFast.packedGroup 6 0x2fa824d1c3d98203b46ef41f907a1fb86d31f4861a744438749e88cd0e0d692481920a5a087ee1f489b50dbc72673e870e1b486ee57c43570bc83860e0836e0d59d3266a9b126e78ade8189ffa0a248cf49d96ea1fb87d227d9d111b4d66e59186d258544cb00a84c90d6c35a1919cd1186d36a3fd935913cd54a18692aa54c943a2739f0a27944e35a480425ad44cb77284e213288ce13b8b5e26e88ce7208cea13289422e8861a4aa953255e897215284f1250ccea534860a7348e720cd830625048cf23389c250a4a035a489b65a049bb182970d250d9aa6e7806e03248a726e95f1138c4e202792a649b927225089fe27687d274444e3132942a518945e50488ce1ad878a3359cfa404901e3dc8ef61389c825c385926e788a64a897f20c386024ea44e312d84e21df85e24ea49ff24280d9229d44a43190ca250945a615943a1f488a527dd6f21f096d527cd4f637149e72299459277c07245049db5b996ee1f096d1270c72a4ce9cf926dc8a65aa49ab02792a50aec40e105841a0ae48f759a88f658444cb1cb84ca73e499f595809e5014987027928d257e13e50748977658d8a59f85f91bbc6e21bb96210a7c29e22594610aedd460ae9a25255c08a04082a9254cd0271c493f316839d24dc6ca1ad93dd0eec5e20ee465b113865924cc64e3d947ab13e87a90d6c73a0d644f700f84f51a5cada1a5488725f8885220c31a4ed446335a84610d1cce20d147cb00f87c9204ca0a204465b01886591c3c8821c3491b2b7990123ec44684848e70898861226c89e1138899099cdee09947a32ff92ee1e845271499dcd21bcdba59c462f18b886e23947371ed87ba1cd48f70e995c123cc08a23f864d23bc4e637848e72359ef1233c72a2a39cf91a3cdc24464267082871a1a38265230c8c202248bf2df8c7922ec08a21c48a71f09d11228c77272f48971b286ce4fa488f1869531220c6ca1ad95e116ec5ba21ac99a212ca82609422f1c7822d1eacba63d4479b6838ee66ef475b5bb8db65bc474f27980c223c474323f906d1bcc7f630646df1bc86de36c96ad0a0c2820ab473f16080711cdc8ce02247033708ff224946f336e86df5ac8dbe5bd46db1b686de511924248f99791b6d68e7af96da1b69446490923e366824a4d946df7af96da09098164d946db1b682465b646db76f96de22c96e111ac46a4af44931249e191b5c5b219c46bb16c8ec91aadc526b682f66dd46573028e9116ade92644458b1309c81142d9aa6c4833274c42570aa84fa7b4813d094cdc60948255002e1320028fc1141c50636f8dba58645075858db658444af4408dba43c447704088fe2318fc2289940d09fc47636c96965a1827e5ab44775a296b25a6827f238892d095d4d65348db2536425336f8db654241cf596965236c965500acdd213f99c600a41bb14a82f60bf8511055c6da05583ea095415709f9b01036c0c22799ec63b59835024cd66152868900ac4fe374802a7a698de77a402b13f8dd205585aa5f48b5a142a02a09484ae11d802a31e8092679811a1268895024c4fe16a825212b9ab637497d20558b5a142a02a11d802a09f8c7a6a185fa2fb8bf201c80d21aa82aa7af879e29793fa02483723038611024c27647586566ab402b13f97725da85aa6a185fa2fc8dd201c97d2243890a23f8c260488136036991a6b387a61e799e664282a26af85c21a980ce1118ada209803e00a8b2202496d64d6963a5b18d9206e81ce2288f123b18589024c0922d98db24d8824251040930148fa23eb8e1e38580e2090809111dc5aa13f825212b9a8637497d20558b5a14285fa2fc8be680a85066428476234890e24288fe048991a1e9879e6799abe17086a62b688263ba86d511dc4ae09481562d68dd25f4847614246ab102843684c853511dc4fe16a9ab609f8dd280a85fa2fc850664286aa6a180727af879e04f847629794964b294e60e981be21694ba68f893a376450716a84fe6a19ab617e8bee2fc8dd201c97d204d811a7af879e31e827e0aa99e629789fe43c853610d9496303837112bc25205584fe16a8dd25f48b5a142a02a1ce850612b8136046879e31e99e227f853618ec30e0a4c41e0a444af14184fe16a8dd205597d22d6850a80a85fa2fc82521ae80721ce99060cf84ae18e841e6789ebe048990617e86da29790f24b294e606f885a68e8eae13a816e089463b0cf870112bc15613f85aa37497d22d6850a80a850609499060cf85fa2fc86ba14d800a18e8c7a13a89fe84c885a12b86de6a4463b2f997d213f8dd2234890e24288fe1e9879e17086a61b5450713f85aa37481565f48b5a142a02a17e8bf209486ba1ce83e21bc99120cf873614d873e243890a04892be539879e14186391cfc00a13f8dd231e89fe84c84ea12b9afa21686df53b86de52947370cf840e1c0de2a09746f313fa02a1ce813604687a61e78c7a14199ee1e38536807829378a82911aec80a64686ba0f89afe20788266c0813664446bb6a5881e) (ReplayFast.packedGroup 6 0x61cc7a1939b1272080620bc831e0bd9cd26e7826e01b8bba00c80ca769858e07597b9018dd460469a260189c82703807281640632be9d220469a26751889e720842e19382721608bce7839eba17182023769db21f9847265a8bba26a9b9e83180621c3414b7e18e5e835404f013814a056c4fa3ed414b01399aa6c4803a0529d220569d32142882a2b7811e689805205fe192025415b312804d052c13a013d9aa013814a056985a0529d2266a815a74c882a3ed978a0bc8b1209a9e26744803e2b6866a6e7834a7348c7a2f08b4600a868e0dc922e41985e647a415b3ed82f272085f20d49b9e3079d4608e84227788e9a5c384d5052cfb60bc81226898c4674c8c26751814a7899482784414b66a9d125d7809b00f8ada4ec9fd2832404f72099aa62798a66c4803a0c8817e748804e74c882a2b7866a6e7826e026885a1ec8eae2c384ea26487f61fe82267698eba5c28caa0528c862b2409b0139d3266a9b1200e817e748882a72083222b7866a6e793c2744815a0269a261e18071013db1272099aa6298afa061804e01c82721608bce78382022e085be1fc86b9061c17e6c499aa62798a67619d1202680721609e0e0808d6628b9f9e16c409b2bd9d220269c820c8803a2969126448853e801869a09193c505fc1226898c4674c815a24293c1056db122b799aa0149c820c8803a744975e4ec825a3838e1a01c9de23db81d28329b9e2b89d45013c3222e98cb1007c01e04c804d023c59e266404f007804e04d837e31f404f720801e62798a66c4804e0bc831e0c982f67349d326e7806e2ee978e16697ae18180c9013dd3e7209b120fe8aea007813632c8c7e720a0320e29d12012817d007d9aa013808e3479d3206182f20c683422199de677a9b9e7349d4a7448a9277f853a15487ae00f86fe7039cb66989a2609880ce050815a014801d061cd1e09a99aa74f818604e885a1ec9e122728afe1fb418704e811e7489a260148185023c04e66a9c8202382f20cf9e0a74c408f02389fa063d4b21724187789809a744803e3c387c9023c08e31f9c8274f9d320489a265bf82c26e79c0e2b88c6d049c05a2a28239023c5f21e9970e20d404f66a9d3e0159b120139c82023803a0fe832208a8e6a385880a2ba8186000408f66a804e0159b12720832274f83fa08a8e6a3858e5e3a7812672083fa0c8822a39a8e162ba803a015812268980520238187092869905fd70e1a641277209d220268279013db1266a9d3e62798a601383ee70381260bf817d049dd3e6c4804e0fb9c0e66a812620283ee703828e751803a62798a60479a2601480963839de2831817f6e7845a07b4127049828e234817e7449d8631a417f0269d3e21f84fa537404f013812704e9d21013db1266a989e62988d20499d1201382f214282fe0ca9d86211883e6e79cd21458b3a221801a16784ee52a404f2ba99aa00e822a39a8e6e3858f6e05f8a922c08b1674c9d4a20a88822db996e0259b9e2c89cd20139d460d5974505fd9aa646880a02580520479a25049db122ba99aa00e82961f2409b20a882274c9d867444057772817e04980f21c59eaa01582de6e7809a08c963257c82a6534409b7aa8202026841206498a9026c73a1c59e220634057049817e255871603c821a080989a62882f213e9f2e720836e0e083865c3876e02681b637a80be190824e1f499aa3949d1200f88ce384841e27689be5d7880e0238cde0159f21026c7167aa895613e9c8203c9f2e0db83821d49cfa02683861bb8186066409b72088fe040a0060269191066d5d612f953d061ccde061819e581919258296021fb819a583419f12f959e56b87a2562418f0d6864658c934253485d2734412705f802a788818e04984ee4e1970d066c9a6161418f1389429049c19e0ee829e0ae8676049954a4aa888e73789ce7c2822d049c45626e989e629860a7348e72049819a13089ce07b8d4230c818e1698869130c23e1b4419b52585de4c0412739c89ea0669e521878ca219f9e46266900216e8c6230c8146049893220144571828e7225187d228042bb0a783ba13882ba13e970e18589a90aec2ba13889f216289f2138845673485de178937e05c8e85115c60626a44133b69c810eec19e51293ea50a829e0ee945e13c93aa1829cd21778b5e4a843bb0ee93aa13e9c8212f93cd0eed4621a984c217883ba7209cd23bb859237e9b9e630843a1139c0e52c8412689441f58f8ef258e42bb5818042584429f1cc819d08bdd12186823e069d6925aa87c25a0419f73e819e0a787ea5ae419f0a7942905fddca13281fa03c817e13b8dfe03f822e20682aa067803285f826a277417f132817e06982ba720970e1808ed90aec1aa0ae41a706984c90dbdfb61ea80c62e9a00a1fb8ead0aec1fa62a417f06981aa3a2986276e95f25ae96525a78bfe751817e2299c0d069c36e13fa02272086120ae809a1159c0d026da2676e81a610b841e751809a6e749b758196021f0960d250d75e74c48cf))) (q (q (ReplayFast.packedGroup 6 0x309823630a815610a8a5e481927636d926d10ac01e08d8c2a1488c0e3048bf22f09e765f19ed10d1c15a0078c1e30a831e0d18582304808a0078bf22f082720948c0e10d4347007815a3078c2a0c782362fc82523098bc205582be1388c12303808a82484ae10d415b10a85a631e8136007815a10a83461698fb60e69e0e1549db10d5c50a1b08db636e96e50d1c5a610a8356007857a10a85a60c7801e05682522f382722fc88f23c28c7a23f9e0e160812235984b219b834679b8b5225d89821b545a7007815a11cc4ee160442b056801e10a8c461938bce2be827216e8fb510ac01e05685d210a847115ec57a05644ab1de877511cc4aa056801e2f382722be8c46193847112ac4aa05685a602a801e0a7827278382027a545a70078c4a0a784aa056825209c9e0e160811a7aa84b21c49db265a86464a98f9e1aa44ab12a85d2017815a0078c46193842a2e7801e3118ba22be8bce09c812a16994c616d87da5339eea53045d3312801d12ac01e31284aa10a815912ac01e2be815a312805e0948b8609c801e0a78bce0dc42b32c4825b1a39de906ec2b20969b59056c1ba05684aa171c4a600744ab056801e06e8ba23ed44a72718fb5096c2b2096993110ec12231e432f0c1830e732415b0cb815a00781ba6378fb50d6cb1209a8bee0dc432f05681ba00784aa0a7835a2fb8b1209a81220cb435b3ed801d0cbc5ba31e415b007815a06ec1ba0d6832e2e883570d58c790eec13631e432f06e832e0d698dd0e3ca5e481432f0d681ba007823612a81220468c7a0558ba629793c20cb82c210e83ba12f96822089b8a1089d090cbc01e08d835a12a81220558a5e06e8c7a046838e1488bee23c84a603f810603d832e185872a35981820078bee16fd7c600c432f03f92a60cb927636d92050cbc10621c832e5f144ab0af84aa0b045bb2e183710d6c4fa06e424f0938b510add78260a83de00441bb00a82b60d681ba23c801e2fb8bf208d84e20af812231e815616dc2521698b9e53494c623894c106ec01e0ad831e3118afa0d68bee06e82be19384d211c82c110edb5a6ef843a71e435b0ad801e12a835a23c81060488c7a2be8bee08d815682485a709484ae11ccb7e11c9ef50d6c2b612a811a017431f0c79b5a8079c71017c35a0179b5906ec236046835a06e9a7110dcc8a7bd42b704782b613b84e20078c4a10d422f08b879908cc23271c9c520d09965089c2266ad99660cc9c710bed9666839c5271a9c7234182f9167c32a1648389162ca5e13245872658fa5145c42278a823901ac06a3ff42bf0af8a050acc2b20c3830a666435b017835a6ad450b5a6969236c9695141c9e26348d361bc44bb6f99cce0fb9ad9039c0e612e43bb65283ba66844f36c383ee701438b0e29d2a685845273b44db0399d0212ec82a664438382980e72078822666401f00780e60e084b9107c41e74944cb7459b020cc999510dc1320a143830548d8e81e84fe0e0441b644999e0fb99490e0c4fa0a38d862f48a22363815230c8c3e08d838613b81320478216297893a21683822d18c1a81782e50e0c41a0e0828613894e6633843620a994912ec0e613f84b90e1c38674644bb03984fa12e432f7d384d90cac32a6c199120d09ad90cac4ca0ca832e66644e3523949a36e9495134d1a24648dba45a44cb732833265f44c374a9bfe1119a1512ec0e60078d863578d6228894b23638152172813a13b88f20478c6a08588c67d3893a5c182b60b08cc211c8b9e45c918246292ae45e44576fc9afa0fb9cf1113c17a784438b0e2833266898da114998d0e2db0e67b84526be42870e282850e0c3826e5441f6c183ee6ff438b0e283020c69911106da1a104d9ee0fb9a01103d94a668844663643bb10e99310e2db0666682fe6e442b70ad9b9a6d2844667e42b70e282b610e9a1d0e2dc061139a010e1dbfa0fb9b010e0da720fb9b490dbc2fa659435b0bf99650d5c1360e5431f0c782f60c39b050c7da720c99b910b0c5065c942bf0af9a0210399f9077c1de73a42bf10584d10aec3922d1974d0a7d2fe49e920a36d92710a5c70678442931d588a109eddea2c68d8d039c0e6054a07a36342632ed8899096c33e0c29b91093c96a34c423308c999a0cd9cc908cc33e0ce997d08bc4ba1068416687422b0fe9d25089c226644833e6c142270c98322666405f01783220bd9931075c42282a41b72c88b2a6e4419f19c83c9026c826026419b2ca889283a418709c9dae59f414b1de84d5039c01e06382bd018c4d63a88e1282b405701480e5013cb1209a85b5007c056007806204c804d018c04e72080623ed837e0bc834e0dd9d326e7811a689970e0a44063720804e2969b1204d811a689814a20280c60188c1e74c8326066807232c406331e864e02b9b12720989e629884221380620c782f67349b9e5e3989609b8ffa266414b013811a68981367489b127208a5a4f09d120618c1e74c8326207819a70380721058149066c5822b8840a2469b9d) (ReplayFast.packedGroup 6 0x132d2ea44f913a65e85fd130c3fe0f99bfe7028d026f944af27e83e20ff9c4912ad7c212a9b420fc9aa912ac3ea1009c49129c3f267841c307090860fc88b5041c10622e449f2868a0e7e39e75123c5a215940bb02e8afd051c56e051856511dca3628c86d90b5d66a504804259840a302882d511ac36a74c445f4df932e4a8443b27c93a910dc276792440f17280710afd3160af43bb12b8ded0d1c9220d1409b0cf80990b3cad283241af06b82cd0e7c13604684ae1f5438b1cd87e50e0c31a19a40db4e480d9044c52a14d410b044808a042436f35b92dd002c00a720436b36b80090d9d6a636c96a10b6cc1211d42d740398d5078c23e51240cb59097aa20080c9068c2460b5419306481fa05c89ae068860607881da5e882d90d6cb4631e42fb37b88190b7cf5e61741ab1ad81a904addba04a962d0b6c95675e42d709292890b2c91627388690aec7c24cc412f2a3812d0adc6ce24d4293535809e4e541bb261934506ac6e61b893e1052d39683e94b504bc12e850963504bc70a53e93f504ac1aa1c940e75ce88c9013cb4a1f4401f2648849002c01e0478009007c292039814a002801e01d94be1268439007c0e601382d6007814a3ed800a11f849a01d826e2fb8bf208d85220ad810623c88760b7404f007814a3ed80e6002847e04b807609b95fa8528226094812a3ab823601381ba0d6412f039800a05287a604b879d052c00a046800a0b2801e03982ba0b68786048807609b8bf208d82b6148814a0d98c7a2d188120a782df79d8531052c2ca002801e03982ba0b6878604882360558a5e2fb8bf209b839e12a8b3a2e9920a2b29d86052857212784a50b6c1221e983661838f8e31e42cb0ae80e6002801e0d4834a0488c7a1e98b462f0829e12342bb002811a18c82b9056c4da05642bb2e885c60e742930468009052d6d25b58db65a0408f166808d013c04e80a8826129404f1349965002c01e0138fb60b281320b685823128c2a13f800a0b08292130840e0cc8251002c2ca13f801e30a80e6013813a04c82da31285823ed826e04a8eae216800a794814a132858a16782b9052c2fa130840e052882611a94e6077c24a530400b21684ae09b82de002807a5e687d607784ca162838a0aec4da58041df21682ba07742db13b82cb007804e3ed82ca0b6858208b836a31e813608982fb00a84e10b6c2ca007804e3ed82da0da8c7a04d82260be436b0078c460398b3a0aa826e79b8cee0da42db0aa801e039826e2fc8bee10d82da60c436b2ee813d0b2c01e01380e62d18c260b2a11604f42fb00a82510b2c2ca0398482304801e3078b462f082aa0138fb609b8bf200a9e7608d8252148822601b85bd0b2c0e60078b462f082aa09b8bf210d42bb138838205242936c399ee1119a8d052c14a742404f13e804d052da121119bf5013c2ba039804e0d98c7a242801e4f0829223f82aa09b8bf2052858278385b20b2847a23b9eaa24785720da836e15ea1ba0be436f7429a1271a9ce61de8d96117436b0078582039826e0b29e0e2fb8c8a376414b00780e609b82aa0ae8bee2fc804e0d98c7a24293c20a4823623f83620d282f208ba02a14884a60528cf60b082c60b29e7616f414b0ee8f6e3aa814a0db9a0d0bed4927834293188804f0ae80e60da82ba0aa82f2007859631e839e2428b1264687a60be804e0a48581013c01e0aa82ba165839e31e890a1e982b20bc8b1264682fa12a822e1358ea21a880e609b801e2fb82c20b2804e256857a7439d0a74081c673045970078c4604f44d365283de64444a76bf84d271a42930078bce78980e609b82ca11e804e129829215e9d0a7409cc27398d0636596bd15ec1a612785075a28db25a143bb2b68b762da88262c899a10dac36a0ee42bb039801e30985060ae442b00f86950aec0e6007842a09b8b460aa9e6e307857a33b82b915ecb462f0848d10ac0e61258796120801e3078b462f082aa09b84a615e842a0e7457b00780e6309834e04f45330d18031141c36204f44a732289250d1c1fe28b42bf4d085da58c41bb2789759056dd16665882673f40e700a82be046815a0d1801e30781ba08d82be11284a603941bb007815a0d182360af844a0398c2a30781ba094839a15585527fb40e730a8c1e06e8c262f0a02a055839609485064f080e60d6d4c253b8dba53943470af811a08d83460568c120228359127c3561f086de069448f2c4826a0dc4347007815a30a8c1e06e8c120228c0e0af848e1278c262f081560e582522fca09238d908e10d42bf14c801e0d1815a3078c2a12982c216082bd14cc346007815a30984ae0d6cc0e0d6801d0d1c01e0568c2612b8345142c1fa16544d30f79bf512bc7b61ee88c10d1c01e0568c1e30a83460e58c2612b858208d81560af82c2134812a3ab80c629795f226d877a71a44af0078bf20568c1e30a834630384ae09c848a1398bf209c9e760e580aa09c9e0e00c820214c868112bc15a0078c1e30a83460e5868e10ac01e)) (q (ReplayFast.packedGroup 6 0x72646133d78645181c612185860664246170fe83fe644461365c99220fd999d183c4026b0460710099650f0cbbe03383c117fc07600c45fb1b796a9179c8fe7bb45df5409691176d29e0929459174c1a250445a717485a672183e270645a70ff85a5174dcf26fc83e671945cf082871a7f245cb2d482c9171c36a62745bf2b688260e0410b1c7810916ec4d260343df00485ba0f883de5e045bb60a83ea5db45b77338d0274945a70fc9bc1167c5a61679c9d169c3e20ff9c3d168c552166408b02285a20fc90562549c51168dbda6ee8d026f3459f0fc9bcd166c2163ed9dea2c69e71165c36a74f40cb7469b020fe9c6d02dc7f2032402700980b5099c026099458b009985d15ec0267a7410f009810d15cc02627f4567009947d061c026061453f00987010dcc0260dc45370099e6d14cc0267b4452b0099575138c02625644db00998f5134c02638f44cb009997912bc02660c449f0099ff10b4c0260b444770099e95119c0263fe43b300983b1116c0261fb43cf0099edd059c02605943a30099e750d7c0263be432f0098c890c5c02676942fb0099dad0bbc0263f542cb0098ac900cc02600c415f009815d0aac3e24ff408b727808a71742a70a99b320fa9c3d0a9c4020fc9a9d08ac2a66c1822a71c42a70a983f61009c9d0a9db320ff9ac50a7c3e264141ab71781aa72741bf06f83060cb830e0ff9ce106fc1be6ec833a6e041bf0ff83e66d241b30fc9bc506ac3166d941930099d79015c1aa5739431007c4ee5df977a04e811e6b899ea07b80426a2801e11180566bb401f0649aee227801d064da8a010805730a81926ba401f0159af62979a8a6bb801e3129ae67638fc63d088ea202881e4f09add007daee0159a8a03384fa13b88d26ba8c6a196813269b990e00781b1015da8a0338c3a06f9aee3f1889e11181323888056643428f52483c906fcc5e30e9ae623e9aed06cd77e2ce8c4a30ca16e52f9aea6bb807a13d9ade54690fa33a82c9007c13a6b8801e3178c4a24081be6ba401f04e81322169de65de977e6b884ee06c801e6ba89ca3ab41b3047813a04c885a77999ea5df977a6439ae618a84fe13b801e25c89d627289e206c829e6bb828e30e9a8a6bd846629792a63c988f50a7dde62279e2e7d99a8a03388fa1118fc63888055007c01e21841bf00981b22f9826e06f8b022118c5e13b94be01e849e35f41bf0479e0a67a81320a7990d06cc11e04c886606c990e67a81be0a7dade13d8c326bb41bf047886667a8132643893a0769a4206f8c5e30c9af66319aee297889e4dc41b304e885a2c5972209b81b26a2845a0f48aa20b9802223989ca78b41b304e885a2c5972201081930fc9ad9062c5fa01040d73598181009c0261ec8cce22a408b3409ca5009c02a06c8956035808a064874e0a99e32062829e11d8956035802643390ae42990d242e90b63798d521ad98490a9c1b202287ba2ad874223c82aa0f38c2230e80422a685fa04686be77a419325580d6022888a06481890a7c02602785cd064c19202786f9064c0262e690cd062c02649c865e43240d736b808a7da802a009829d00bc02e1d9876e733402f71d875e7174027022835e00b802625586662e2920900bc02600b907e18f920900bc02e00987b60229642035895623f8a521ec818a30189d218f873246b91f21e488e275386ea42b418b009802a417402f009895625391ea48a90b618f82424194027255894e009922a09190b5009c956009927a09190d1009c3a21ce87b6022964203586ca009802e255894900bc73a0e887b6022964203586ca0098dba26c88f22fd8956294882e23882467e6902e3378c06428402729187b6022964203588f22fd895623f8a521ec802e2aa802641f90ca30189d20be91ba06482ee1cc926a491818a36a89121f089a64069ba27538f120a988164c299ad0e8c9561ef42fb35481b247642df20799b508dc4026b4420712b89fa6f783f272a41971da8369064d1ba3379279058c1624f795e61b395dd058c1621b1a129058d4161b29405034c6b21ab93ed010c16201080d25729816064416301081723a386360588fea06580d21f8404301080d24bd82420e893d5064c0d2454915608d997a02793d5034c1924c380d1064c19208182de00a8836010824a40e9036132419376c8191081c2de081802a20da18a01042df771819300a82de06482de00a883613486b60be820601089a228c8a5a08d909642493d23359ff62348df260c80da2899fe214f44d300a8836010878208193be00a81910bec2060b798226038162425909238b42df010802a20d824a081903a40d82de4a1420700a88360918041042c206042962d010debe01042df0b782f9010c042450914665e93ce85e84d1010d142451823605c84da56781da393839e57080424f344db08d862618d883657098764d393cd132c16a61740d30349ebe56e40d313284da4f29f1e034913e44e823661c810256186da11d862e56a44db09184d300a8835) (ReplayFast.packedGroup 6 0x749825e741852e0219b95097c23a13e85aa7849e2624289ca02e8459021c23a74984fa71d808624381221659a1a30d8209021c03e08e9d26209808613e9c760bc8c722b89c020619a1a0db8f5e3e341871058185021c23a13e9c7612f80866e5834a00b40870219d260bc82a22c9852e097839a7418e827898f6e20285562db8ad674e423b13e9c760bc8ba60df83520de9d866679b967339d06016803e09f877274f8c2e3169d36746823a2088a8909fc3526e5837e66784fa71d82f21459d3630b82537728595082c09a74d4187135a08a4ec417b00e9d1a7498c7220a8ade0e08ae26e540670c1857e019406b05e806a2fb84e105ec17a2c2855e01a81122ae84360848d7623f9fb905ec55e35e817a09c8072055855a15d802a7af85be0e3417b2c2855e01a811205e85221628b0a01a8cba0b2417b01a8d7a2c28bce0f585820618632173802a084971a0be9306122813e05e8c79044c91e0f782722f382c901acd761578b0a0eb806a3098c4604485e651541132ab8aa225e89220f785ca576858101acd7a29c8d7a0d6855a331802a157806a31e83920ab8c0e094873d01acd7a0d6855a3318d7600a855e2e1806a1cf840e5d0820a05c8282099406b35e8d762e18b320d6855a33199d200a8aae2a8855e0da825201a83d609f817a0e7406b0eb83de15d81120c4816a05c806a0a7458b2f18bca51542d73ed868e16285ee0b5966a36d966d17bcfb6162978a068458b09a84ca3ed868e073899d149daba0f886290e7cdae3608cba33281ea2fb80d60808222138839e32684e608080d636b84ee0d68c7a2cd88ca107c0827ee439f080841e4c1434729783850afc44a04f427f03c852616240631db8061093d20e132402748392a65ad8dae3ea8c9236b8ed637c817205480262f9827d043c1320df818a0638c2e010837e04c818a16a8136046810e2a88be22f78345043c0420df813216a8c2e0a6818a18681360f483d6080841a76c9fba05a810d05ec2720e7813604c811a0218b5600a8afa3079e0e2f38582080838a3109ebe1069db2360824e057814e32492a619685ee05e942a0af96324d0937a1f78d0d17bc1965c3417b0578c4200a839e0df813604c817a15b85ee138417b2968be601085de23881567838c423769db2324892e05e863515bc69e506416f116816e353446308083c910dc26a0eb40eb03a8d2e36340eb2df8b8e2e88436782856e3638d1a317829a062861a061821251580ea2f884620b242bb25781a609082ba810466725b9e39198dd1e1009b2d001d3da00142df0b799b2753882675642df0b799ae20a9d510b7c8220b74643190837616846431908a920f582721389d95190c132186829a0f582020f4811a190838a0be8c1616c9491190c6420f483d604c813609c820237482161968d22225465b19185d615946432f68be22f78aa204c813604682720d1c29a0d188960958c7213683c503addda129400f03a800e03b463f02a84ad128c4a204f45b70f284c376c855e765447707e847506ac1be06a408b0629dea7828b1a02242ab0f8995d022c08a18f84c20aa85b518fd0560ff83e27114637810850d172c97624785c9128c44a31c440710184a21df45db0168a8a64d45d31749405143c5da50942674a9809e4ea99620a4420b082871a14382661a1460f1228fb117ed2fa4c886e24d245df177941d16ac26a09c8189134c63605c980e3fa84d1032c0ca18383fe0fd9b29149c566149410f0438931153c63e13c83f21009aa5106cd6659f43eb106864210083ea65744f313c863d107c54e085430310785aa0cc830219645ab17e85aa0c6864264445ab69983f216a83320c0993117eda7e6cc831a648442b2f68bc206240471b7875a17e40171eb804610a80163bf45131448916784451309a8976258851204881360209f4a217451325d8962215837e214406b01a80310a7c5120fd829d197c1fe11d429f0a7990901ac0ae27b8069196d93e64c83f264a464f676999a0fc995914ddb261009d6d129d67e28b408325f89762488081115c5361154413198841210084a50e1c38619383f21009a99193dc360fa9b29190d9060fc9921129c4a6198463f7109d360fa9b3d067d382067441f0a9841d18ac3f66a4453714d83f20fa9b1514dda921009c19093c62a14d8b7e303835a093462b32b8cbe18a84e622f46232a8862114dcd8214d8d8d188cab218a45ff16c9eee06245c3170862116fc7620da44632b08461093cce6093426709c826514fc43614f435f10d835d14bc03e16f446f235846d0dbc26e17f42fb1c496660be86820db852e0b2415f0298316057821518cc27632182c918bd3c25208ead14dcd5e14d462b14d83a2361462701d813d188c69232945131449909020c08200c435b2ce835912ec4ba1889a8a1009bed188c3ea0fc9ae9187c7123ad461b186976e5e583fe5e0461b18683f61009841186d88a0fe9829004c8ae004988a0fb9781118c32e11846171828731183c60e)))) (q (q (q (ReplayFast.packedGroup 6 0x60c9423138159050c36a74440b337c80b21af410b050810a06081da06141830428142076818251041db0509232132418308f8181061c1de061418351c936102cc0b20c541430509ebe0614143042824a050810a29681da060987642c85ba50f41830798143091810b00a9ebe06181425a1810a5068506027410300a810206082da04a414300a91e605084ca50641437af821a1348141042c02a7f791e604241db061824607c819661d90b20579dc6502878a4078ef605c80425e281da1ad85c24e641f3061824609281e74a4906213241df0919441060c10223f986226484ce0ee8a22060419323f8fc223188026118215061c02a5a081920619439064d226132418759796d613488b25b4417f3108c46054417b71b99662089c6905bc04a6d6832669c416b055a02a20a829e056415374499aa2089d21050c02a15b9681042c0f215940176ef996671c800231c9c7a24281227899a0e71a805200f8826054810a155853a1549c7e7139a4a0508015059d96671c80020629ab6089803a128890a0488c366839c7a014808e5ec8826054dfd60b3408f02387d1052c4120e1889e1534127272816d039c02a10483860628c3a153889e36b84ee05c816a03f809e08780e6185845503fc02a03f890663194524a6824a50840ff42c893250d40e700a92a624180e65b240cf00a813204e9352054818e12e83ea12a834608585be07281724d0402700a8025002c07a00280ce03f9b11033c0ce4db400b00280ce72a410b08c80be167834203b40ff0fe800103bc0ee0aa997103bc3f20ff9941038d886624982e5c4973e026987d02fc0be0fc83e271740cf0ff823502fdbba0ff9bed024cdda0808091025c27615a40871a9867a109407f083819101ec0727838dda01ac06a76c406772583e270b404b8079c720bd9b0500cc4221d28065005c92a005402f39f8e22003401b1318041000c04a71d811e025802e00c804a71d84ee8369d360b98aa200680be0009882216999e7419d1a2089a1a195889e57f84460f49c01012c0be667801a7418002746882200c803e025802e12d807a686808652f807e31d84820124087667805212d9d06746882200f9d262168c720cfa0da4ec840a12584823839cf270094ee38780ce06186ce038407f0148c2e52f9d36102889e04293b23838e1a3858e1e3d18ea603b88ea09184d501ec4b6000809600b849a31c97be012de0a06240030069d0602f999e00b890e24280861659d263198c362098ada71d9d360cf94e68328fae3858dd2077800100cc01a74180be667809601d9a1a00c890e02185967498c6630d820a71d4033025807602f813e02f999e0069d0674688220258076686807e00b84b613f84ee010825236b8c5e30e9d262169d363f0889e53895fe59e83320d08452101401b02f999e00b804a749801a779811e04e9b0a6869d1a00e83322b7805220a817d006c04a74980be667809609b802e71d833e00c801a01e8c7e31c8dd2126a0da856878e120858e73c82ee19e865282c407b006809609b890a11687d1006c0be012809601f807a006890a1f49e26062808f6468a965dd83d5006d99e623801900cc0be667804a7499c760cf809600b988e00c807e01e808e006c01a6c2817a062401b7899e121998019023dcce02f999e025826e00b88d2243890a1f4859637481665ff900900cc03285682ea31c8a92242991900cc26e7798032051893a1478561012c0be667809600b988a6238b3a0219d862c08b9e211883e78b804a36b8c5e71d812652fa14a0239cce0cd814a12480fe37481f20a4414b02f80862c09e2e0128c5e04f41270218b0278b804a31780be1898095042c3360c89cce17c9b0902fc13204d80be0438c7102fdc76025806e09b802e126a0da8569a1a125848273c818a04d810a1d4821e0df9d2631f861e374940605286520ce853a733409700b9b96025999e0499d0680c9d2602f9c7604d8c720469a1a18e9de61d4818a1839cf102fc0be6e541276e58096667812604c9d26025999e71d81e60469a19079c30e2b68b26025999e0748e823db8b6e207813674641276e58096043999d02fc09604c999d025c0960c282fe0c69c766c28d1e749409702f809620281267419e266c29d86749882a2b79d1a243859630d9d3604883b6686412714b8822749808674640bf00f803a00d9d066c2844e697409701680963868f6e02f9d260a283821769b0a2b59d3a155854a59340bf0948c2e3179d360499c75012ca76165402f13e802e02f9d262e98b966469d060219d1a08e999e2089b0a012818a71d82f2622988e04f844a74d81266e5847e0799382524423b02f810e74940bf13e802e2d5823a04d80be31f8c72010842a0628ae2190839108ecb5608e9a1a13e802e0629b0a71d85aa667839605e8ae22429d360269d066469fea2a5845a0b183d108ec4fa00b818a046812212840872438c5a165402f01084fa71d823a7498086667811a0d383766869b9600b8639021c23a) (ReplayFast.packedGroup 6 0x20c1463198c36048890a003810a0e59e2607081de06d8082059996617d98d9020cc660488c36242800e0e59e26038810a23f8c4e020801700080160f9816e652408316a839602085b204584c2129401b659801a71c416f6ff88266fd4167016816671c852e71a416710884320754147051800e0e5815a7899e1227280ba802845900ec03a0429dca0da846a66a882a748403b202815a13e9dca779836a11a9b1266a9b9e2b7803a0e0414713e800d043d932668999609898d9031c0c621b9669031cdb636f966d02dc0b64da407f091a1a9017dbf613d9a01003c05e00381323198c5e05698b205c8fcd003c00e16a805e00085720108ed604287d2031810e04d8c7206083e6103807e65340c7017800e16a8ed615c87d204280c6316814605c8599051c04200081660fe80e7181822a2099afd031c0c6056405f373805d031c0420038002317810e782817a18180c303283fa2089afd017c0c201c800e36b8dc209980c6317810e782805e06240c701c80420038dc20a08dae09980c2031813216a8c72039808a6538ae2130831d039c4ae01b85a20c740c736b8072010800e3708266030815a77982260a1832a04784ee08f838e4c3956e4c987d20f29f3220280e5030c07236b8c6604d8c5a2438dc20998226166855208c405f01797be04f40b7078830d01eca5a09283a1006c82671a400f36b8c42313800e046862e05f81bd003cdae3088c423138c52006800e04f807201e9472030810a4f0911e370829210e82464e793a62389ee901ec0720108fb601e82a20b382920909dfa0cd401b02d813e71c8fb6006816d02ddc6e683813e71e889e01c80b60c682920be9dfa6318336238810902dc0423ed807a03198b20608109012c29277e8391003cc423ed84b6089804a00383266e4801b09b806e12b400f12d8c423ed82260128c226c39b0669c833a01b9ada04699ee10b801a3088fb66c38c4e6c099ee2278c426c1800e02d9a8d003d9ee7638fbe3f183be38883c2003864a086821e6be859208d40b73ed99ee09b8582783847a7aa83b26be821e0bd819202d40c7241807201080c23ed82662e7807900bcc2236b807204c811a7af8dc235e8282027802e2928146061402f04d8132031810a4f0818202a811a0d8827600b81d280a427705581d309c84ad00bc81e6e29d0a68481d2227802d060dc6e71c881e71a407b04d813201e8c2236b80720469ebe3708282099809e13185e271e9c6e6839c72714889e2d8839e03f407b29c819601e417f05f818107ed55a2ea9e09040c202118994e0f58a9677a85aa0c582c607f810612c85860dd8466040411708083d62a59dea11885aa0c582c607f994e04581060dd84b1077d9a2742882674a41c364c9b8a2099b91026dc7e6889d0e74b9d4202699a506bc20207e85aa0c581ae04581dd06bc5aa0c5818a07f835207084660b4811206b898e040c10279c41b371a81b272441c308081fa07741171809805044c26a044810603d865d044c11a01c8042045807604481c208482da4ad83ca09d42db76d8277169854615485ae02141c37d89db20f285a60d38f36070855636241c31698d5607083ad056c85a0568109044c072044412b4a582460b241131308289040c54a826407303c847601c8dae3ac81020da81fa5d9827209a827601082160ea814e04a85aa2f9876a0cb830a0b6833e297846e055890a042407309c826a2ab8a9e09d81fa29580420ea812a16a811201c8102109412b04784ee04a442b0109de604e81323ed885a042815a10d84462089d6a0fc842a70944470109de604c813a216810a0568fb675b83f210a9c3110dc04204c8fb6193842b13b9265109c18a17f8d7228b441704b8236806440f6fd9bfa208881e6529bfe0df8c4204c81890aec0fa197852900ac02a0ae424f00a824d0b5c02a0b5408700a8085102c02a174426700a8265101c02a52243bb00a86590edc02a14343af00a85f90e8c02a177404700a80450e7c02a184405700a8055058c02a058429300a82910d9c02a0d9412b00a812906ec02a06e412f00a812d0e4c02a824438f00aa1710ddc02a142435700a83550b0c02a0b041a700a81a50dbc02a25741cf00a81cd0d3c02a109409f00a809d0d1c02a1c8434300a98b50cfc02a47d433700a94d10ccc02a42a432f00a92050c8c02a5a6431b00a94c50c4c02a507430f00a96910c2c02a47b430700a96a50bfc02a57b42fb00a94c90bdc02a50842ef00a969d0bac02a4cf42db00a91fd0b3c02a4e542cb00a93350aac02a4d042a300a92b90a7c02a485428b00a872d0a0c02a4a9427f00a95e9097c02a50a425700a93e1094c02a50c423f00a864508ec02a1cc423700a8729083c02a5ad420b00a96b907ccc0a14040eb34a80e907ac4fa16a8a0e28681ea31c83a276a8b423038b3e1f184660f48d6607741eb16a8b860e841e700a81e905ac16a06fc85a04241ab06a81be06c9c69077c02a04b872a16941db0cb8d81061c53224f8255)) (q (ReplayFast.packedGroup 6 0x18883720ae8655014cdae010804a0739e9a009803a188837236c84ca094835612b88da0f5804e0b0828a00583a60379a060489c15013c0062a984e64a04027009804b010836a1a480c500fc20a0bb8cd635480a100ec29e36c832d009c24e009403703da14604f403300c8039007d7b20ff801d00cdebe03c8036186818a07988960638cc607b8c923338dae00c9dc60298f36105403316a802204180f209980320a0809e0ed803e04280ae78f403f345883217a845d00dc03a186818a079889607b84de156854200d403b16a84ad00dc562180807276c8415006c036065804216a84c212b803e00682061a4800202a800d00dc03201085aa26284ae784803e00d837e02a80ae01b859a101855200a81a900dc03e2629e1200c804200080ee00d855e1548d8e02f8dae07282aa00e82e900fc5aa12b802213080e2869855e14c8102085403b154855e05381ba73681fa042403716681ae0854013004858216d80124e0800600d401f00797b100dc29a186828d007c3f66c8401300180122428c4e316810a062859e04d9e2603b882606c83e20ff9c29004c012001818a3108c2200c815636b8d72370930e414828205a809e04680361d1801e1d9823a6ae40370cc825e12b88da238802203f401300180123ed85a20228dc20a0401309a863e001813e004837a180853a0a5808608e8039004c26a12b800601d80fa0e68c42044400700d8c663178c3a31484ee01084fa047800e0138006779803e004838500fc27200f9475004c11e00d8c3a01084ee3148c5e31984fa04c800e0019de6014810a631866605280120129e2e272886226489821fe886a0c090ea116404b00d8c5201084fa13b8c3a3178c66047800e0019de60528132014810a631804e36b80722a48a9e2c580560c0804a4e88906036807d015c2e2164848d014c80a6468a960f483ea0e1882a0a9400704c885a042800601592660148429001c132216810a001926610a93f20fc8059001c85a04285360168402001405b1f39d61015c05620a881e6458402670405701584026c79b3664784f667c4057676882275a405320a881e67083f2654404f00d84fa003811e01081323198c5e30e8c5201c84ee014804e216810a017805610a80620168452110843e20a9c39018c85a04298ba20a881e638405f014803613e800e0108c5230e8c5e3198132047804e13b92661d19382231885a0428072017806208784520c482f6235866275c406313b807200d8c5e31984fa04c811e003804e30e9382231805e1d1885a04298ba63280620bd86f60c140632ff88d60c8405f1d1885a042805a09f82fe23598b9016c7460878255013c03613e800e0478c663178c3a314807213b8042779804e015c412153821e1148746095405313e804204c80363198c5e31484ee00e9de6115804f09c83ca00fc3d22a582026469e2e049821500ec2de06f403713b807200d8d66080834600d847252c403701c84ee01084fa0a283da005803609e845500dc07213b80160a28c4a3158132325985a3ab82de04240170058056058401f07986921d7801a14682025d0956e359868a088819e76584c218690da007840261b401b10281a262b40170ad80d2058400300580020068d1e00e4003005800230c803d000c03e013801a005813a04784ee00d8c5e13e83d200080ce2a58aa203a8bae240836a05099aa7489a2613d9d45013c036013801613c813a00083ee005801a0fa9bfa047805d013c01a00599126bf9b0e00d804e04e8385013c00213d811e67b403f006801600ec13a056403700680163158c4a056401b006801613b84fa77980360da800e17198a607b84a900dc01624384fa0038902013401b005801a3158c4a13a401b4f080161fe87f620f883a13b8c5200e84fa0b94017005862e005801a2439dca3108159006c0160da817e042890a006815a3108009005c036005803e31d8c722e9800d00fc03e06280360af403f005803616a85120069e127798b1e21e89ca2e981e631c80ba15e83162f581ea28b401b0569fb6782401700d810a0069e2600581527728369006c10a18180ca006882a761822900dc90a243836a00d818a002808e0054037243836a2429e26005818e081403302d807a04a401b18180020308179005c10a0038002005890e222815a05e8c2e0fe801a00d9afe044813d006c2f200099120d481120434017042800e0bc80020058c5a30b817a0fe83e6103801a00d9cfe7429afe2ed85f20d49cc26e28422066803222688d62379ce6684848658140370bc882200f9d1e03285f20d49cc66e3805a1088061006c3fa644999266585f221f997e5e280721db83a1005c10a00382f236b800216a815a00680820488c360fe81de03980160d283ce04080366669992636997e2b48b2210b876e1358ea21a88b6a071809e0268cce0db403704282f200d9cca74097661af81ca1db802a0b240372099a12730805210b876e01884d600d8ea269686a215781c674340e31068d89) (ReplayFast.packedGroup 4 0x5c11a3108c2235e807200180d60258172005822e00b800d00dc0067af80260028036011811a57484ad011c0060f785227e7816a109821251e403b00a80067af80260028c423088c4e00e8bf201c827278385820809db212b85d603d813e0e2815e01b83ba0ab826500acbee09a8fb607984ae02a802a7838582106820203d82c65ea841d00ac26a12b8fb6001802a4ca8c26175402b3ed826a12b80aa0009ebe009802218b9fb64c380b201c800600f809201982d61a4802a0e8403f01c80120008532003403b3318dc2363804200980060ac8009009cdae00e802636b8dca0098cc600f80260d79e0e2fc8042001836a1a3860a77a8072012403f009836a36b803e2fc8bee00180720119e0e09680423318d82357804a182853d012c23604b8525005c0160a28525011c96625880063598dda08080d60769fba34981f223f835900fc02636b8dc900ede22009c02636b804252c8dda0018069009c04236b804a0739e9a32580260cb86220dc8006132825e0d0803a30287fe23f964231e83da0b0828a2e083a61f481a6704403b36b804a0738c960118356009832e132825e07d9e9a1888372083803e0b083d601384ad009c04a009803a014836636b9e9a))) (ReplayFast.packedGroup 3 0x420008006002800e7af818a01c8172006400f0008006002818a16a8216166831602a81ad002c006000800a085800e0408031003c00a76c83d62a88a9608581fe000841a3628d8600185aa04d849e136859a00383c6042991a032801e2078229002c0021068d8a001855e00c400300a80720019ebe2fc80260028d7a3138c22310803a00d8016000816a0048eae05d9479005c02a2fc80067af80260028d7a3138c22310803a00d8016057803e00884ad)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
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
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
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
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  intro h8 h16 h70 h72 h78 h90 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u94 := (R u126 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 126)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25558 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 7 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1113,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1113,Z1113⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2810 u56 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z335 72),(R (zp true [19,62] [16] 1 0 (by decide)) u127 127),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1266,(zp true [19,41,47] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨(R u120 Z2092 120),(zp false [3,17,18] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3067,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,41] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1441 90),(zp true [22,35,47] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z993,(zp true [11,22,47] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1601,(zp false [3,20] [40] 1 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1163,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨Z1873,(zp false [23,53] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2877 120),(zp false [20,53,54] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1337 90),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2203 u110 110),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3103,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1459,(zp true [26,41,47] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,17,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 11 5 (by decide))⟩,⟨⟨Z1009,(zp true [11,31,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1627,(zp false [6,30] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,59] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1187,(R (R (zp true [19,21,62] [] 0 0 (by decide)) u86 86) u127 127),Z1187,Z1187⟩,⟨Z1964,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z1964,Z1964⟩,⟨bk49.2.2.2.1.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [22,38] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1371,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨Z896,(zp true [11,14,19] [] 0 0 (by decide)),Z896,Z896⟩,⟨(R Z1515 u94 94),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1032,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1032,Z1032⟩,⟨Z1656,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨(R u120 Z2660 120),(zp false [18,27,53] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(zp true [14,41] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1206,(zp true [19,31,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2044,(zp false [51,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u126 Z2984 126),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [28,31] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1413,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z1413,Z1413⟩,⟨bk43.2.2.1.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u126 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 126)⟩,⟨⟨Z967,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z967,Z967⟩,⟨Z1579,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1579,Z1579⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1068,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1068,Z1068⟩,⟨Z1742,(zp false [18,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.2.1.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 62 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1150,(zp true [14,28,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1843,(zp false [20,54] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨(R u120 Z2823 120),(zp false [20,30,33] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z346,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),Z346,Z346⟩,⟨(R Z1278 u26 26),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3077,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [31,59] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1446,(zp true [22,47,59] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨Z997,(zp true [11,26,38] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1609,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1609,Z1609⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,31] [16] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1168,(zp true [14,38,47] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1884,(zp false [23,63] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2881 120),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z463,(R (R (zp true [21,62] [16] 1 0 (by decide)) u86 86) u127 127),Z463,Z463⟩,⟨(R u90 Z1347 90),(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [30,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1468,(zp true [28,31,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 15 2 (by decide))⟩,⟨⟨Z1019,(zp true [11,35,38] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R u16 Z1633 16),(zp false [9,20] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2626,(zp false [18,20,51] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1191,(zp true [19,22,35] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z1969 u6 6),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2946,(zp false [23,33,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [22,47] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1391,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u86 86) u127 127),Z1391,Z1391⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 62 0 [63,58,54] (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [11,14,35] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1521,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1521,Z1521⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1037,(zp true [14,19,28] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨(R (R Z1672 u80 80) u94 94),(zp false [17,51] [46] 0 1 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u120 Z2666 120),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),(zp true [19,31,47] [] 0 0 (by decide)),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2049,(zp false [53,63] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2999,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z589,(zp true [28,41] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1421,(zp true [22,26,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u126 (R u120 (zu 63 1 [61,55,31] (by decide)) 120) 126)⟩,⟨⟨Z979,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z979,Z979⟩,⟨Z1583,(zp true [35,47,59] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,23,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R (R Z1779 u66 66) u102 102),(zp false [20,23] [46] 0 1 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk113.2.2.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 57 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [22] [16,32] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1155,(zp true [14,31,38] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1850,(zp false [20,63] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2868 120),(zp false [20,33,39] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u90 Z1284 90),(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3091,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z750,(zp true [35,38] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u90 Z1450 90),(zp true [26,28,47] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z1001,(zp true [11,28,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1619,(zp false [3,53] [46] 0 1 (by decide)),Z1619,Z1619⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,35] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1177,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1177,Z1177⟩,⟨Z1888,(zp false [27,30] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2885 120),(zp false [23,27,63] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [22,28] [16] 1 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [33,39,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1477,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1477,Z1477⟩,⟨Z2456,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,(zb 17 2 (by decide))⟩,⟨⟨Z1023,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z1023,Z1023⟩,⟨Z1638,(zp false [17,20] [40] 1 0 (by decide)),Z1638,Z1638⟩,⟨Z2648,(zp false [18,23,51] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [14,26] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1195,(zp true [19,26,31] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2015,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z2015,Z2015⟩,⟨(R Z2970 u26 26),(zp false [23,51,63] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1397,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),Z1397,Z1397⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z936,(zp true [11,14,47] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(zp true [31,38,59] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1042,(zp true [14,19,38] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R Z1676 u80 80),(zp false [17,63] [46] 0 1 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u120 Z2672 120),(zp false [18,30,33] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(zp true [19,35] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 Z1234 120),(zp true [19,35,38] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2060,(zp false [3,6,33] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk107.2.2.2.2.1.1,(zp false [27,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1431,(zp true [22,28,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z984,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z984,Z984⟩,⟨Z1587,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),Z1587,Z1587⟩,⟨bk49.1.2.2.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 29 2 (by decide))⟩,⟨⟨Z1097,(zp true [14,22,31] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1784,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zp true [11,19] [32] 0 1 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1159,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1159,Z1159⟩,⟨Z1859,(zp false [23,30] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2873 120),(zp false [20,39,51] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1299,(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),Z1299,Z1299⟩,⟨Z2177,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,⟨Z3099,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u90 Z1454 90),(zp true [26,31,47] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z1005,(zp true [11,31,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R Z1623 u127 127),(zp false [6,20] [40] 1 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.2.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1181,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1181,Z1181⟩,⟨bk45.1.1.2.2.2.2,(zp false [27,53] [46] 0 1 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u120 Z2889 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [22,35] [16] 1 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1360,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3186 126),(zp false [39,53,54] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [47,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1506,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1506,Z1506⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1028,(zp true [11,38,47] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1643,(zp false [17,23] [46] 0 0 (by decide)),Z1643,Z1643⟩,⟨Z2652,(zp false [18,24,51] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [14,35] [16] 1 0 (by decide)),Z175,Z175⟩,⟨Z1199,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1199,Z1199⟩,⟨Z2021,(zp false [30,63] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u90 Z2976 90),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z559,(zp true [26,38] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1408,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1408,Z1408⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨Z957,(zp true [11,19,26] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1575,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1575,Z1575⟩,⟨bk113.1.2.1.1.1,(zp false [17,23,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 24 1 (by decide))⟩,⟨⟨Z1063,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1063,Z1063⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [18,27] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2681,(zp false [18,51,53] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(zp true [19,47] [16] 1 0 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1244 72),(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u72 Z2082 72),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z3047 u127 127),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z618,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z618,Z618⟩,⟨(R Z1435 u26 26),(zp true [22,31,47] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.2.2.1,(zp false [6,17,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z989,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z989,Z989⟩,⟨Z1591,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1104,(zp true [14,26,28] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 62 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z1121 u6 6),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1833,(zp false [20,51] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2817 120),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z336 72),(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1267,(zp true [19,47,59] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u72 Z2093 72),(zp false [3,17,20] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z3070,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,47] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u90 Z1442 90),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2312 45),(zp false [6,20,30] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 0 5 (by decide))⟩,⟨⟨Z994,(zp true [11,26,28] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1603,(zp false [3,20] [46] 0 1 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1164,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1164,Z1164⟩,⟨Z1877,(zp false [23,53] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R u120 Z2878 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1341 90),(R (R (zp true [21,26,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2204 u110 110),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3104,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1464,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1464,Z1464⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 0 (by decide))⟩,⟨⟨Z1016,(zp true [11,31,59] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u16 Z1628 16),(zp false [6,51] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 39 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),Z141,Z141⟩,⟨Z1188,(zp true [19,22,26] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1965 u6 6),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1383,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1383,Z1383⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1516 u94 94),(zp true [31,35,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1033,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1033,Z1033⟩,⟨Z1658,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1658,Z1658⟩,⟨(R u120 Z2661 120),(zp false [18,27,63] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(zp true [14,47] [16] 1 0 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1212,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1212,Z1212⟩,⟨Z2046,(zp false [51,54] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z579,(zp true [28,35] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1418,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u86 86) u127 127),Z1418,Z1418⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u126 (zu 63 1 [61,59,47] (by decide)) 126)⟩,⟨⟨Z968,(zp true [11,19,41] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1580,(zp true [35,38,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1083,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1083,Z1083⟩,⟨Z1748,(zp false [18,54] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 54 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 62 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1151,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1151,Z1151⟩,⟨Z1844,(zp false [20,54] [46] 0 1 (by decide)),Z1844,Z1844⟩,⟨Z2832,(zp false [20,30,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z352 u69 69),(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1279 u26 26),(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3078,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1447,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1447,Z1447⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z998,(zp true [11,26,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1610,(zp false [3,39] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zp true [11,31] [16] 1 0 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1172,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1172,Z1172⟩,⟨Z1885,(zp false [23,63] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2882 120),(zp false [23,27,30] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z474,(R (R (zp true [21,62] [32] 0 1 (by decide)) u86 86) u127 127),Z474,Z474⟩,⟨(R u90 Z1348 90),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.1.2.2.2,(zp false [30,33,63] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z830,(zp true [38,41] [32] 0 1 (by decide)),Z830,Z830⟩,⟨Z1471,(zp true [28,31,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 15 4 (by decide))⟩,⟨⟨Z1020,(zp true [11,35,41] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1634,(zp false [9,23] [46] 0 1 (by decide)),Z1634,Z1634⟩,⟨Z2628,(zp false [18,23,27] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1192,(zp true [19,22,47] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2002,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2002,Z2002⟩,⟨Z2949,(zp false [23,33,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [22,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1393,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1393,Z1393⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 22 5 (by decide))⟩,⟨⟨Z1038,(zp true [14,19,31] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨(R Z1673 u94 94),(zp false [17,53] [40] 1 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u120 Z2667 120),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z315,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),Z315,Z315⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [19,31,59] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2050,(zp false [3,6,20] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk43.2.2.2.2.1.2,(zp false [27,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(zp true [28,47] [16] 1 0 (by decide)),Z605,Z605⟩,⟨Z1422,(zp true [22,26,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u126 (zu 63 1 [61,47,31] (by decide)) 126)⟩,⟨⟨Z980,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z980,Z980⟩,⟨Z1584,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1584,Z1584⟩,⟨bk49.1.2.2.1.1,(zp false [17,24,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 28 1 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u86 86) u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),(zp false [20,24] [40] 1 0 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,23,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [47] [16,32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1156,(zp true [14,31,41] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1853,(zp false [23,27] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2869 120),(zp false [20,33,51] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z385 72),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u90 Z1286 90),(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2155,(zp false [3,17,63] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3092,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z767,(zp true [35,47] [16] 1 0 (by decide)),Z767,Z767⟩,⟨(R u90 Z1451 90),(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 5 (by decide))⟩,⟨⟨Z1002,(zp true [11,28,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1620 u127 127),(zp false [3,63] [46] 0 1 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1178,(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),Z1178,Z1178⟩,⟨Z1889,(zp false [27,39] [40] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2886 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z489,(zp true [22,28] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [33,39,63] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [41,47] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1483,(zp true [28,41,47] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R Z2482 u110 110),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,(zb 17 3 (by decide))⟩,⟨⟨Z1024,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1024,Z1024⟩,⟨(R u16 Z1639 16),(zp false [17,20] [46] 0 1 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2649 u56 56),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [14,28] [32] 0 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1196,(zp true [19,26,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2017,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2017,Z2017⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [23,53,57] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1403,(R (R (R (zp true [21,37,62] [] 0 0 (by decide)) u86 86) u102 102) u127 127),Z1403,Z1403⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z941,(zp true [11,14,59] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1572,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk113.1.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 23 4 (by decide))⟩,⟨⟨Z1044,(zp true [14,19,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [18,20] [40] 1 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u120 Z2673 120),(zp false [18,30,39] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1235 72),(zp true [19,35,47] [] 0 0 (by decide)),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2072 u8 8) u56 56),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z615,(zp true [31,35] [16] 1 0 (by decide)),Z615,Z615⟩,⟨Z1432,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u120 (zu 63 1 [55,47,31] (by decide)) 120)⟩,⟨⟨Z985,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z985,Z985⟩,⟨Z1588,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 29 3 (by decide))⟩,⟨⟨Z1099,(zp true [14,22,38] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2734,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1160,(zp true [14,35,38] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1863,(zp false [23,33] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨(R u120 Z2874 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1306,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1306,Z1306⟩,⟨Z2178,(zp false [3,18,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3100,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u90 Z1455 90),(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk45.2.2.1.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z1006,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1006,Z1006⟩,⟨(R Z1624 u127 127),(zp false [6,20] [46] 0 1 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1182,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1182,Z1182⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [27,63] [46] 0 1 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R u120 Z2890 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [22,35] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1361,(R (zp true [21,31,59] [] 0 0 (by decide)) u86 86),Z1361,Z1361⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1507,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1507,Z1507⟩,⟨(R Z2486 u80 80),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1029,(zp true [11,41,47] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u16 Z1644 16),(zp false [17,23] [46] 0 1 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2653 u56 56),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,35] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1201,(zp true [19,28,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2022,(zp false [33,57] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u126 Z2978 126),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,(zp true [26,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1409,(R (R (zp true [21,38,62] [] 0 0 (by decide)) u86 86) u127 127),Z1409,Z1409⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨Z958,(zp true [11,19,28] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1576,(zp true [31,47,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 24 2 (by decide))⟩,⟨⟨Z1064,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1064,Z1064⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,51,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [19,47] [32] 0 1 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u120 Z1245 120),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2083 120),(zp false [3,9,30] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3052,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,38] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1436 u26 26),(zp true [22,31,59] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk45.2.1.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z990,(R (R (zp true [11,21,62] [] 0 0 (by decide)) u86 86) u127 127),Z990,Z990⟩,⟨Z1592,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1592,Z1592⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,27,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1106,(zp true [14,26,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2787,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩,(zb 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(m.conC 6 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z1148,(zp true [14,28,35] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1837,(zp false [20,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2819 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z343,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),Z343,Z343⟩,⟨(R Z1275 u26 26),(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 (R u72 Z2094 72) 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨Z3075,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,47] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u90 Z1443 90),(zp true [22,38,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.2.1.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z995,(zp true [11,26,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1604,(zp false [3,23] [46] 0 1 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1166,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1166,Z1166⟩,⟨Z1879,(zp false [23,54] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2879 120),(zp false [20,53,63] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z455,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z455,Z455⟩,⟨(R u90 Z1342 90),(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2206 u110 110),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1466,(zp true [28,31,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 2 (by decide))⟩,⟨⟨Z1017,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1017,Z1017⟩,⟨Z1630,(zp false [6,53] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z161,Z161⟩,⟨Z1189,(zp true [19,22,28] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1966 u6 6),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,41] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1385,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨(R Z905 u26 26),(zp true [11,14,28] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1517 u94 94),(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1035,(zp true [14,19,22] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1660,(zp false [17,30] [46] 0 1 (by decide)),Z1660,Z1660⟩,⟨Z2663,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(zp true [14,47] [32] 0 1 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1222 u8 8),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2047,(zp false [51,63] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u127 127),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u126 (zu 63 1 [61,59,31] (by decide)) 126)⟩,⟨⟨Z969,(zp true [11,19,47] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1581,(zp true [35,38,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u113 Z2521 113),(zp false [17,23,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 27 0 (by decide))⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1754,(zp false [18,63] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 62 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1152,(zp true [14,31,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1847,(zp false [20,57] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨(R Z2839 u127 127),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R (zp true [21,31] [16] 1 0 (by decide)) u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1281 90),(R (zp true [21,22,31] [] 0 0 (by decide)) u86 86),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3083,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3083,Z3083⟩⟩,⟨⟨Z724,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z724,Z724⟩,⟨Z1448,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),Z1448,Z1448⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z999,(zp true [11,26,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1612,(zp false [3,39] [46] 0 1 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,31] [32] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1175,(zp true [14,41,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1886,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u120 Z2883 120),(zp false [23,27,51] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [22,26] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1349 90),(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.1.2.2.1,(zp false [30,39,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [38,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1472,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1472,Z1472⟩,⟨Z2435,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1021,(zp true [11,35,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1636,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1636,Z1636⟩,⟨Z2637,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2637,Z2637⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [14,22] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1193,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1193,Z1193⟩,⟨Z2003,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2003,Z2003⟩,⟨Z2960,(zp false [23,39,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [22,59] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1394,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1394,Z1394⟩,⟨(R u107 Z2241 107),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u90 Z924 90),(zp true [11,14,38] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1040,(zp true [14,19,35] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R (R Z1674 u80 80) u94 94),(zp false [17,53] [46] 0 1 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2669,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨Z318,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),Z318,Z318⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2051,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨bk43.2.2.2.1.2.1,(zp false [27,33,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z612 u80 80),(zp true [28,47] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u120 (zu 63 1 [59,55,47] (by decide)) 120)⟩,⟨⟨Z981,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z981,Z981⟩,⟨Z1585,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨(R Z1094 u69 69),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R Z1781 u66 66),(zp false [20,27] [40] 1 0 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [47] [16,32] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1157,(zp true [14,31,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1856,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1856,Z1856⟩,⟨(R u120 Z2870 120),(zp false [20,33,53] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u72 Z386 72),(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1287 90),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2175,(zp false [3,18,20] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3093,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R Z772 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u90 Z1452 90),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.2.1.2.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z1003,(zp true [11,28,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R Z1621 u127 127),(zp false [6,17] [46] 0 1 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1179,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1179,Z1179⟩,⟨Z1890,(zp false [27,51] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2887 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [22,31] [16] 1 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [33,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [41,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1490,(zp true [28,47,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,18,23] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1025,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1025,Z1025⟩,⟨(R u16 Z1641 16),(zp false [17,23] [40] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2650 u56 56),(zp false [18,23,63] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [14,31] [16] 1 0 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1197,(zp true [19,26,47] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2018,(zp false [30,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [23,53,63] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1404,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1404,Z1404⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z944,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z944,Z944⟩,⟨Z1573,(zp true [31,41,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨Z1050,(zp true [14,19,47] [] 0 0 (by decide)),Z1050,Z1050⟩,⟨Z1678,(zp false [18,20] [46] 0 1 (by decide)),Z1678,Z1678⟩,⟨Z2674,(zp false [18,39,51] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨(R Z324 u8 8),(zp true [19,38] [16] 1 0 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u120 Z1236 120),(zp true [19,35,59] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2074 u8 8) u56 56),(zp false [3,6,54] [] 0 0 (by decide)),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z616 u80 80),(zp true [31,35] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1433,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1433,Z1433⟩,⟨bk107.2.2.1.1.1,(zp false [6,17,27] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z986,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z986,Z986⟩,⟨Z1589,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1100,(zp true [14,22,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk43.1.1.2.2.1.2,(zp false [20,30] [40] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [20,27,30] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1161,(zp true [14,35,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1864,(zp false [23,39] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨(R u120 Z2875 120),(zp false [20,39,54] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1335 90),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,(zp false [3,18,51] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3101,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3101,Z3101⟩⟩,⟨⟨Z776,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z776,Z776⟩,⟨Z1457,(zp true [26,35,47] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨bk45.2.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z1007,(zp true [11,31,38] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1625,(zp false [6,23] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1185,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1185,Z1185⟩,⟨Z1944,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z1944,Z1944⟩,⟨(R u120 Z2891 120),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [22,37] [16] 1 0 (by decide)) u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1362,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u127 127),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u126 (zu 61 1 [63,57,53] (by decide)) 126)⟩,⟨⟨Z883,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z883,Z883⟩,⟨(R Z1513 u94 94),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1030,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Z1030,Z1030⟩,⟨(R u16 Z1645 16),(zp false [17,27] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R Z2654 u56 56),(zp false [18,27,39] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z177,Z177⟩,⟨Z1202,(zp true [19,28,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2038,(zp false [39,53] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [24,30,53] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u16 Z570 16),(zp true [26,47] [32] 0 1 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1410,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1410,Z1410⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,30,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z959,(zp true [11,19,31] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1577,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1577,Z1577⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z1065,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,23,27] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [19,59] [16] 1 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u120 (R u72 Z1246 72) 120),(zp true [19,38,47] [] 0 0 (by decide)),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u72 Z2084 72),(zp false [3,9,39] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3057,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [31,38] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1439 u26 26),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.2.1.1.1.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨Z991,(zp true [11,22,31] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1599,(zp false [3,17] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1108,(zp true [14,26,35] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk107.1.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2806,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2806,Z2806⟩,(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 62 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1149,(zp true [14,28,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1841,(zp false [20,53] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2820 120),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z345,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),Z345,Z345⟩,⟨(R Z1276 u26 26),(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 (R u72 Z2095 72) 120),(zp false [3,17,27] [] 0 0 (by decide)),(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨Z3076,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,59] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1444,(zp true [22,41,47] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z996,(zp true [11,26,35] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1606,(zp false [3,27] [46] 0 1 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [11,28] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1167,(R (R (zp true [14,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1167,Z1167⟩,⟨Z1883,(zp false [23,57] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨(R u120 Z2880 120),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z459,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z459,Z459⟩,⟨(R u90 Z1343 90),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,20,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R (zp true [37,62] [16] 1 0 (by decide)) u102 102) u127 127),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1467,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z1018,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1018,Z1018⟩,⟨(R u16 Z1631 16),(zp false [6,54] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,19] [16] 1 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1190,(zp true [19,22,31] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R Z1967 u6 6),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2942,(zp false [23,33,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [22,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1388,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1388,Z1388⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) 126)⟩,⟨⟨Z906,(zp true [11,14,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1518,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1036,(zp true [14,19,26] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1669,(zp false [17,39] [46] 0 1 (by decide)),Z1669,Z1669⟩,⟨(R u120 Z2665 120),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1223 u56 56),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2048,(zp false [53,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u16 Z583 16),(zp true [28,38] [32] 0 1 (by decide)),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1420,(zp true [22,26,28] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u126 (R u120 (zu 63 1 [61,55,47] (by decide)) 120) 126)⟩,⟨⟨Z970,(zp true [11,19,59] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1582,(zp true [35,41,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2522,(zp false [17,23,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 27 1 (by decide))⟩,⟨⟨(R Z1090 u86 86),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1755,(zp false [20,23] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.1.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 62 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1154,Z1154⟩,⟨Z1849,(zp false [20,63] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2867 120),(zp false [20,30,63] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u90 Z1283 90),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3089,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1449,(zp true [26,28,31] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 6 0 (by decide))⟩,⟨⟨Z1000,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1000,Z1000⟩,⟨Z1615,(zp false [3,51] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1176,(zp true [14,47,59] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1887,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z1887,Z1887⟩,⟨(R u120 Z2884 120),(zp false [23,27,53] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [22,26] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1353 90),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),(zp false [3,20,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [30,51,63] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [38,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1473,(zp true [28,35,47] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨(R u16 Z2455 16),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1022,(zp true [11,35,59] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u16 Z1637 16),(zp false [17,18] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2643,(zp false [18,23,39] [] 0 0 (by decide)),Z2643,Z2643⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [14,26] [16] 1 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1194,(zp true [19,26,28] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2006,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [23,51,53] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,59] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1395,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1395,Z1395⟩,⟨Z2242,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(zp true [31,38,47] [] 0 0 (by decide)),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1041,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1041,Z1041⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [17,54] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u120 Z2671 120),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z320,(zp true [19,22] [16] 1 0 (by decide)),Z320,Z320⟩,⟨(R u72 Z1233 72),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2054,(zp false [3,6,30] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk43.2.2.2.2.2.1,(zp false [27,33,63] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(zp true [28,59] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(zp true [22,28,31] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,51,63] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩,⟨⟨Z983,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z983,Z983⟩,⟨Z1586,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1586,Z1586⟩,⟨bk49.1.2.1.2.1,(zp false [17,27,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 29 1 (by decide))⟩,⟨⟨Z1096,(zp true [14,22,28] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R (R Z1782 u66 66) u102 102),(zp false [20,27] [46] 0 1 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,23,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 57 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1158,(zp true [14,31,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1858,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1858,Z1858⟩,⟨(R u120 Z2871 120),(zp false [20,33,63] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u72 Z389 72),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1293,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨Z2176,(zp false [3,18,23] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3096,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z773 u80 80),(zp true [35,59] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u90 Z1453 90),(zp true [26,31,41] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [6,33,54] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(zb 9 4 (by decide))⟩,⟨⟨Z1004,(zp true [11,28,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R Z1622 u127 127),(zp false [6,18] [46] 0 1 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,38] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1180,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1180,Z1180⟩,⟨bk45.1.1.2.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2888 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [22,31] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [39,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [47,59] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1503,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [17,18,27] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1026,(zp true [11,38,41] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R u16 Z1642 16),(zp false [17,23] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2651 u56 56),(zp false [18,24,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(zp true [14,31] [32] 0 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1198,(zp true [19,26,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2020,(zp false [30,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u126 Z2973 126),(zp false [24,27,39] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1407,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1407,Z1407⟩,⟨bk43.2.1.2.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z945,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z945,Z945⟩,⟨Z1574,(zp true [31,41,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.1.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1057,(zp true [14,19,59] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,23] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2678,(zp false [18,39,57] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R Z325 u8 8),(zp true [19,41] [32] 0 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R u120 Z2081 120),(zp false [3,9,20] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1434 u26 26),(zp true [22,31,38] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2294,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2294,Z2294⟩,(m.conC 0 (by decide))⟩,⟨⟨Z988,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z988,Z988⟩,⟨Z1590,(zp true [41,47,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1102,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1102,Z1102⟩,⟨Z1807,(zp false [20,30] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [20,27,53] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [11,22] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1162,(zp true [14,35,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1866,(zp false [23,51] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨(R u120 Z2876 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u90 Z1336 90),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2202 u110 110),(zp false [3,18,53] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1458,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1458,Z1458⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 11 4 (by decide))⟩,⟨⟨Z1008,(zp true [11,31,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1626,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1626,Z1626⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1186,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1186,Z1186⟩,⟨Z1955,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1955,Z1955⟩,⟨(R u120 Z2892 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z512,(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),Z512,Z512⟩,⟨Z1365,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1365,Z1365⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) 126)⟩,⟨⟨Z895,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z895,Z895⟩,⟨(R Z1514 u94 94),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1031,(zp true [11,47,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1647,(zp false [17,27] [46] 0 1 (by decide)),Z1647,Z1647⟩,⟨(R u120 Z2659 120),(zp false [18,27,51] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(zp true [14,38] [32] 0 1 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1203,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1203,Z1203⟩,⟨Z2043,(zp false [39,63] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R u126 Z2983 126),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [26,59] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u86 86) u127 127),Z1411,Z1411⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z960,(zp true [11,19,35] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1578,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1578,Z1578⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1067,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1067,Z1067⟩,⟨Z1731,(zp false [18,51] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [19,59] [32] 0 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u120 (R u72 Z2085 72) 120),(zp false [3,9,53] [] 0 0 (by decide)),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨Z3063,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [31,41] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1440 90),(zp true [22,35,38] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk45.1.2.2.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z992,(zp true [11,22,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1600,(zp false [3,18] [46] 0 1 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1110,(zp true [14,26,38] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2807,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩,(m.conC 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
