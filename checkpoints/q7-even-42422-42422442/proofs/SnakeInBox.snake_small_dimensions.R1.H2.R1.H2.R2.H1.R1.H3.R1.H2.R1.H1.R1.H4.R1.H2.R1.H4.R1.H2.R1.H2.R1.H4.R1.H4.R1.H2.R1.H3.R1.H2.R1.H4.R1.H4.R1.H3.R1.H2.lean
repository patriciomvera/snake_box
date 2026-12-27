import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s35473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 8781587017975575740452) (lf 57349)) (node (lf 417827) (lf 1144052852273938499) (lf 417827) (lf 417827)) (node (lf 139101174472877) (lf 7822338327135587500096) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056415) (lf 1062965523690389572) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3260709) (lf 7010609521500759752752) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 7084306412609045069848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681115941660810297348) (lf 1062972116733624328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 801715504221143048) (lf 1990819) (lf 1990819))) (node (node (lf 44533509398537) (lf 3359067) (lf 8781587035567761784900) (lf 44533509398537)) (node (lf 1071961176731369614) (lf 7527136360068471586846) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13758980293) (lf 1004393987374891044) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 7674584206371291693076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 1144021517937393688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 8264979109117012951084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 1004406082808283184) (lf 1990867) (lf 1990867)) (node (lf 1675407238955302996) (lf 107762877497400) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 1335431) (lf 1040449) (lf 7674692302657953431590) (lf 1335431)) (node (lf 15369347237) (lf 7600815242275805528080) (lf 15369347237) (lf 15369347237)) (node (lf 69823216672799) (lf 8265069196502723313736) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1071986468652433516) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399556) (lf 3211569) (lf 9003074054247129382960) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 7084387477402337886232) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 1004406080526581774) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 8781496930589865377800) (lf 15638241477) (lf 15638241477))) (node (node (lf 11879587985) (lf 3309929) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 7600833269868454576168) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 1062972118612672548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 8560136008302017871892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269907) (lf 864785697394393132) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 9371873825534146887724) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 116010422566962) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 1071971071261786192) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8560081977201117233194) (lf 11074084997)) (node (lf 31338833174565) (lf 9297996761853464100880) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 9371954909019137376334) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 846764700003172360) (lf 2089183) (lf 2089183))) (node (node (lf 1679499) (lf 3178813) (lf 1062963868517138488) (lf 1679499)) (node (lf 11879686309) (lf 9298086838244058185752) (lf 11879686309) (lf 11879686309)) (node (lf 114912455598217) (lf 1004399483859370004) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 792721504877281294) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824083) (lf 9297996775047603634216) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 1044957720237375526) (lf 5436465225) (lf 5436465225)) (node (lf 7449976937) (lf 1098968479770247204) (lf 7449976937) (lf 7449976937))) (node (node (lf 1810621) (lf 1144021520219095098) (lf 1810621) (lf 1810621)) (node (lf 105015911276715) (lf 9298023804341949300790) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 122608700391480) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 765702100364902436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 7674701312056231444522) (lf 13355786375)) (node (lf 57728186064937) (lf 8265069165716397735952) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691421873) (lf 1004396184519131144) (lf 106115691421873) (lf 106115691421873)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187))) (node (node (lf 9961593089371192508422) (lf 3424585) (lf 8781695117560772362300) (lf 9961593089371192508422)) (node (lf 12819243151) (lf 7084324430306089467934) (lf 12819243151) (lf 12819243151)) (node (lf 99740291179273090748661770) (lf 122606687879206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638012073) (lf 8560136005003482988558) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080579607) (lf 1134996725959720976) (lf 2080579607) (lf 2080579607)) (node (lf 134153036513428) (lf 8265069178910537269288) (lf 134153036513428) (lf 134153036513428)) (node (lf 114912858316945) (lf 1004410480452206634) (lf 114912858316945) (lf 114912858316945)) (node (lf 860241) (lf 801737501433020464) (lf 860241) (lf 860241))) (node (node (lf 10805829777) (lf 1008916280780783688) (lf 10805829777) (lf 10805829777)) (node (lf 1423205656265465914) (lf 9371810782835944980538) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272265) (lf 1044957721713770556) (lf 15101272265) (lf 15101272265)) (node (lf 68727732019261) (lf 855774093315080228) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 90119) (lf 140204578889967) (lf 8781713118765142343716) (lf 90119)) (node (lf 1466531) (lf 8264825971336519286800) (lf 1466531) (lf 1466531)) (node (lf 2072765) (lf 7822347334334842257472) (lf 2072765) (lf 2072765)) (node (lf 1728667) (lf 1062965524495695952) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454791) (lf 3211559) (lf 8707709976285125509168) (lf 92918464454791)) (node (lf 10994520700901422022666) (lf 9371702677753190219800) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 125908377215173) (lf 950340894765252622) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 855758700152291336) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225023082331250702) (lf 3318163) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 35737416605737) (lf 9298023791147809767454) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832771277) (lf 1004399484933111844) (lf 14832771277) (lf 14832771277)) (node (lf 8389500973) (lf 8707610881700160389140) (lf 8389500973) (lf 8389500973))) (node (node (lf 88520954929289) (lf 878307491057238046) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 7527136367765052981292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632900) (lf 1004410480854859824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549861) (lf 855787294031331388) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 8389402689) (lf 9002857875967457067046) (lf 1597579)) (node (lf 10847144904496058220550) (lf 9371702673355143708688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691405471) (lf 9298167929425630068808) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 6272532570977943535624) (lf 16980353237) (lf 16980353237))) (node (node (lf 5033517067) (lf 3227955) (lf 8707709977384637136946) (lf 5033517067)) (node (lf 59926403964965) (lf 9371783742546483036184) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 1044951121556996110) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8560145008904202862600) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 3342701) (lf 114909770817673) (lf 114909770817673)) (node (lf 106114751766697) (lf 9371720700947792756776) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 1004396186532397094) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 8707745989688981749780) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12550660251) (lf 1135001675037114412) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 9298167914032467279916) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 1004407182454145074) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 1099005863165591656) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1613957) (lf 3293449) (lf 8707664936990316838954) (lf 1613957)) (node (lf 26940786663433) (lf 7600923328666862616592) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588751548574) (lf 9372081013107238862932) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709890896033) (lf 6125057697579801018376) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1417361) (lf 3244351) (lf 7674701321951836094524) (lf 1417361)) (node (lf 15906250925) (lf 9371954879332323426328) (lf 15906250925) (lf 15906250925)) (node (lf 119311039013001) (lf 950362885400789012) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 6936714440123032567822) (lf 16577781927) (lf 16577781927))) (node (node (lf 1243039678052057092) (lf 3416479) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685041829) (lf 7600923341861002149928) (lf 12685041829) (lf 12685041829)) (node (lf 5436465169) (lf 1098994318696153126) (lf 5436465169) (lf 5436465169)) (node (lf 909417) (lf 882796797167697958) (lf 909417) (lf 909417))) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 9298077847537477845046) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 129756532932664) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 8560054952304818077732) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 8707746001783609655338) (lf 11208417415)) (node (lf 92919941079177) (lf 9371900831738748370960) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304800) (lf 74772361183240) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925349) (lf 6494019600652427411464) (lf 1925349) (lf 1925349))) (node (node (lf 10671497359) (lf 3375437) (lf 9003083068043453907004) (lf 10671497359)) (node (lf 11476983951) (lf 9371720695450234617886) (lf 11476983951) (lf 11476983951)) (node (lf 13893197963) (lf 122607358967856) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 7674728318260832927758) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930803) (lf 9371900844932887904296) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 1044957720505810986) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577299093589848621104) (lf 882802294725836848) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 106113677910161) (lf 1144026468625399884) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187757) (lf 9371873833230728282170) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564270233) (lf 1071979319478042684) (lf 14564270233) (lf 14564270233)) (node (lf 8389369917) (lf 7010609514903689986084) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443547838) (lf 6936768496512700645414) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 6862900443329807499280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244511) (lf 8265096213702441074752) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 1098994321514725456) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111943) (lf 3326247) (lf 8707718983484380266544) (lf 110512261111943)) (node (lf 10994736881380117200906) (lf 7822194189957278826520) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8412634141899923931268) (lf 950352989393338382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1062924286098341896) (lf 7852630117) (lf 7852630117))) (node (node (lf 10805715087) (lf 3473761) (lf 10805715087) (lf 10805715087)) (node (lf 4362477613) (lf 9371900839435329765406) (lf 4362477613) (lf 4362477613)) (node (lf 15906611405) (lf 950363985986175012) (lf 15906611405) (lf 15906611405)) (node (lf 110016824868412175078228012) (lf 8707628896098669903892) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7969714099905612644488) (lf 1144021518340046878) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772715033) (lf 9298023798844391161900) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206597) (lf 1044951123838697520) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007269) (lf 1062952876890751036) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 8707800042780114944038) (lf 1409359877)) (node (lf 11342766215) (lf 9371720687753653223440) (lf 11342766215) (lf 11342766215)) (node (lf 140200686117047) (lf 9298113888429124780108) (lf 140200686117047) (lf 140200686117047)) (node (lf 2072797) (lf 8707502788712033533960) (lf 2072797) (lf 2072797))) (node (node (lf 1663115) (lf 3424567) (lf 936852081955274808) (lf 1663115)) (node (lf 59927477755949) (lf 8265006119719660945432) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 1071979316391034894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 8707800026287440527368) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 11289668611578869858322) (lf 7600878305864728363048) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125297806) (lf 122606687027238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 801730904363253796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269909) (lf 1144021519950659638) (lf 1269909) (lf 1269909)) (node (lf 67624193450027) (lf 7379535399074901999670) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777863) (lf 1044951123972915250) (lf 1777863) (lf 1777863)) (node (lf 16577896681) (lf 6494001601647080685604) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1105927) (lf 3408145) (lf 1062942977796014122) (lf 1105927)) (node (lf 57727112241161) (lf 9371810759746200797200) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 950340894362599432) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764448) (lf 6936714436824497684488) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1679493) (lf 3547567) (lf 7674728343549600366652) (lf 1679493)) (node (lf 8707709976289488486564) (lf 6862945487022662680606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7969930299079227113608) (lf 1004417076045676564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 6936741461720796839950) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220755) (lf 878285499884830736) (lf 1220755) (lf 1220755)) (node (lf 16443138213) (lf 9371810772940340330536) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395921) (lf 950357389318963242) (lf 53331750395921) (lf 53331750395921)) (node (lf 909361) (lf 801734202898137130) (lf 909361) (lf 909361))) (node (node (lf 88521357615247) (lf 1008911880586788928) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150619963546) (lf 9298167919530025418806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385241) (lf 134155384815672) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 6936768495413189017636) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133315338245) (lf 3408159) (lf 8781713122063677227050) (lf 40133315338245)) (node (lf 128104447402121) (lf 6198817661073102192664) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 950362884595482632) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 7674611221371986198536) (lf 1925351) (lf 1925351))) (node (node (lf 10671480967) (lf 3359055) (lf 8560226103384309628990) (lf 10671480967)) (node (lf 16040419471) (lf 8264961087021922041886) (lf 16040419471) (lf 16040419471)) (node (lf 59928820162629) (lf 122608298491966) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 765699907515662356) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 6863008545114027376684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8265082710607389065360) (lf 1071979318270083114) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846348531) (lf 1071953479075741744) (lf 16846348531) (lf 16846348531))) (node (node (lf 12953329809) (lf 1008922877850550356) (lf 12953329809) (lf 12953329809)) (node (lf 16980091067) (lf 9371954898024021098554) (lf 16980091067) (lf 16980091067)) (node (lf 614427) (lf 1004417078864248894) (lf 614427) (lf 614427)) (node (lf 139105067245805) (lf 8707709969688055742500) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335429) (lf 1040509) (lf 1044926379994841126) (lf 1335429)) (node (lf 125905692598437) (lf 6715371526736136437776) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956063) (lf 9371954901322555981888) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1071984269629177960) (lf 6241820749) (lf 6241820749))) (node (node (lf 6198790635083801870468) (lf 3260715) (lf 9002947953457562779696) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 7379517368183718068248) (lf 12550758539) (lf 12550758539)) (node (lf 5302198343) (lf 950357387439915022) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059465) (lf 3228003) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477585) (lf 6715389554328785485864) (lf 4362477585) (lf 4362477585)) (node (lf 61028331806735) (lf 950373881590972452) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 8707655917696434176020) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 972865490711117960) (lf 1008913530189774888) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1405154423445192728) (lf 9371846803936382615596) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9003002018649834406036) (lf 1071972721602969648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549845) (lf 936856485370658884) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 792726996664057898) (lf 4630683653)) (node (lf 15503515783) (lf 9371765723749927010320) (lf 15503515783) (lf 15503515783)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 738678308946083848) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3277113) (lf 936853181466918968) (lf 13624500363)) (node (lf 11611234469) (lf 8265042148516679974936) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 1004393986301149204) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8781695088973470040072) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319406406267060242) (lf 7084387486198430908456) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 1004410480183771174) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 936838893184614436) (lf 17114718439) (lf 17114718439))) (node (node (lf 1548449) (lf 1008913531397734458) (lf 1548449) (lf 1548449)) (node (lf 105016045559979) (lf 9371783759039157452854) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 116011093688376) (lf 2023635) (lf 2023635)) (node (lf 16510779608) (lf 8560036937906308562980) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 8560136020396645777450) (lf 4765048839)) (node (lf 31338833158153) (lf 8265042144118633463824) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 1004392885984198664) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 8781388844198808289288) (lf 876645) (lf 876645))) (node (node (lf 17043571204107) (lf 3260741) (lf 8560226102284798001212) (lf 17043571204107)) (node (lf 16040468651) (lf 7600815249972386922526) (lf 16040468651) (lf 16040468651)) (node (lf 8560262142083443753096) (lf 1062972117538930708) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 936826793187803150) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295441557) (lf 954852740864573456) (lf 14295441557) (lf 14295441557)) (node (lf 16443220117) (lf 9371846801737359360040) (lf 16443220117) (lf 16443220117)) (node (lf 5436416017) (lf 1004406082405629994) (lf 5436416017) (lf 5436416017)) (node (lf 7315726385) (lf 936842191719497770) (lf 7315726385) (lf 7315726385))) (node (node (lf 8191210140627843104910) (lf 1135012667535679552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 7600923351756606799930) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272277) (lf 1004410481660166204) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 8560081973902582349860) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40134926082057) (lf 3522847) (lf 855780690384846896) (lf 40134926082057)) (node (lf 128104984289417) (lf 9297870665461944008728) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663171) (lf 950373879711924232) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 7674638242969750470664) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3375445) (lf 8781695118660283990078) (lf 1187857)) (node (lf 16040583311) (lf 7379535385880762466334) (lf 16040583311) (lf 16040583311)) (node (lf 12249124504285802504266) (lf 129756533358700) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943819) (lf 936836693356052500) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 954870333587488792) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322675) (lf 9297978762848117375020) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229187940496) (lf 1004400585250062384) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 1044932980823097394) (lf 2007157) (lf 2007157))) (node (node (lf 8265006124671624741008) (lf 1135030264486920288) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 1071979319612260414) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 8707718976887310499876) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 9002947946860493013028) (lf 90117)) (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 8265060184905422045248) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1062972120760156228) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209030) (lf 3309861) (lf 7231970450385677025328) (lf 79791760605869320014209030)) (node (lf 1044931881915957384) (lf 7822176175558769311768) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 97926681115943859833552900) (lf 1071979315988381704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 6936777487219280986120) (lf 1597603) (lf 1597603))) (node (node (lf 1225005488064806920) (lf 3391835) (lf 9003056057440805912656) (lf 1225005488064806920)) (node (lf 1071961176731336846) (lf 7600923336363444011038) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15906480331) (lf 950352990869733412) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 8707601874500905631764) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988180) (lf 878294296917508126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855784546461073558) (lf 9297996777246626889772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728659) (lf 950363986791481392) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 114359947362360) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597575) (lf 8523620417) (lf 8560136018197622521894) (lf 1597575)) (node (lf 8412490009117514285188) (lf 7822176171160722800656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11732696719620923932726) (lf 9298086864632337252424) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16980386013) (lf 1099008065611399276) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3244337) (lf 7231970451485188653106) (lf 1138699)) (node (lf 33538393350187) (lf 7379535382582227583000) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 1004407180038225934) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 9002857859474782650376) (lf 15638241445) (lf 15638241445))) (node (node (lf 14027071633) (lf 3342697) (lf 14027071633) (lf 14027071633)) (node (lf 12953460905) (lf 7822194198753371848744) (lf 12953460905) (lf 12953460905)) (node (lf 131405666967755) (lf 1071972720797663268) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598572) (lf 8707709960891962720276) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269899) (lf 878307491996762156) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 8265096202707324796972) (lf 34638710399019) (lf 34638710399019)) (node (lf 680007) (lf 122607492333618) (lf 680007) (lf 680007)) (node (lf 2023655) (lf 1098992669026058320) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 8707655929791062081578) (lf 13221568645)) (node (lf 22542605918217) (lf 9371783738148436525072) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325175) (lf 9372081009808703979598) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 936836692550746120) (lf 1826975) (lf 1826975))) (node (node (lf 13758734475) (lf 3244349) (lf 1071971067906097208) (lf 13758734475)) (node (lf 130304007577765) (lf 9298113859841822457880) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 950357387842568212) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 846764700405825550) (lf 16577847527) (lf 16577847527))) (node (node (lf 46730922074117) (lf 3187075) (lf 46730922074117) (lf 46730922074117)) (node (lf 16308986035) (lf 9371783751342576058408) (lf 16308986035) (lf 16308986035)) (node (lf 44535523123217) (lf 1062965521677123622) (lf 44535523123217) (lf 44535523123217)) (node (lf 909421) (lf 765703206855852070) (lf 909421) (lf 909421))) (node (node (lf 990895282853200020) (lf 900825489529700416) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911211163) (lf 9371810780636921724982) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 116012436029496) (lf 2023623) (lf 2023623)) (node (lf 8523849851) (lf 6936741473815424745508) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 8560145027595900534826) (lf 10134610055)) (node (lf 57727649128457) (lf 9298086833846011674640) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691323553) (lf 950356287525617672) (lf 106115691323553) (lf 106115691323553)) (node (lf 876611) (lf 8560036922513145774088) (lf 876611) (lf 876611))) (node (node (lf 87420906365067) (lf 3457353) (lf 9003056046445689634876) (lf 87420906365067)) (node (lf 16040583345) (lf 7600833264370896437278) (lf 16040583345) (lf 16040583345)) (node (lf 13893214411) (lf 116009886548010) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 8707709957593427836942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 3691192343) (lf 3691192343)) (node (lf 134152365310100) (lf 9298086847040151207976) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573321) (lf 950373881993625642) (lf 123709085573321) (lf 123709085573321)) (node (lf 860209) (lf 96767761121328) (lf 860209) (lf 860209))) (node (node (lf 12953329823) (lf 1135017070347386952) (lf 12953329823) (lf 12953329823)) (node (lf 1423205656064114732) (lf 9371846811632964010042) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1843417) (lf 1062965523153518652) (lf 1843417) (lf 1843417)) (node (lf 8389566573) (lf 936838887815708708) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 155655) (lf 140204578824383) (lf 9003074047650059616292) (lf 155655)) (node (lf 1351717) (lf 9297843639466133225488) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 8265069192104676802624) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1062972121565462608) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3227943) (lf 8781496952580097933360) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 6862963498122637312024) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 125908377247941) (lf 122606285078542) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 882780298319167496) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605750792) (lf 3375457) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941055115281) (lf 9371810767442782191646) (lf 26941055115281) (lf 26941055115281)) (node (lf 15906513101) (lf 122606552809508) (lf 15906513101) (lf 15906513101)) (node (lf 7315497005) (lf 6494019607249497178132) (lf 7315497005) (lf 7315497005))) (node (node (lf 88520954912905) (lf 1008913529518686238) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220062870) (lf 7600923344060025405484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762089264516544363790356) (lf 936845485086998576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 882808891795603516) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 794689) (lf 8707718977986822127654) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117051) (lf 9372081006510169096264) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 639585917635510280) (lf 1810645) (lf 1810645))) (node (node (lf 1171595) (lf 3277107) (lf 8707718984583891894322) (lf 1171595)) (node (lf 59927477723179) (lf 7379562404179991855128) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259970569) (lf 1044957718626762766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 3285391) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 6863008542915004121128) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717255) (lf 950356289538883622) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413527748780) (lf 747687708834709540) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12550627475) (lf 1135014320024813612) (lf 12550627475) (lf 12550627475)) (node (lf 33539064422427) (lf 9371954890327439704108) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038938879508502) (lf 950367285460631602) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 1071986464424575084) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 846770192461004842) (lf 11074183301)) (node (lf 57727649128487) (lf 7822284257551779889168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 9372081019704308629600) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 6272631650169745866760) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1679505) (lf 3350935) (lf 8560145037491505184828) (lf 1679505)) (node (lf 12684992677) (lf 9372080980121890029592) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 1004407180440879124) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 7674584203072756809742) (lf 15503777959) (lf 15503777959))) (node (node (lf 1243039678253408260) (lf 3383707) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685041813) (lf 7822284270745919422504) (lf 12685041813) (lf 12685041813)) (node (lf 5436448841) (lf 1099000915765919782) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 936839992696242214) (lf 7449944145) (lf 7449944145))) (node (node (lf 10551960982613777399822) (lf 927848738507571264) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 8265069186607118663734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 129757338239032) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 8707628904894762926116) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 8707800044979138199594) (lf 13356032135)) (node (lf 128104447402149) (lf 9298167898639304491024) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305052832) (lf 116007603994632) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990885) (lf 765686707202113544) (lf 1990885) (lf 1990885))) (node (node (lf 13892722831) (lf 3391821) (lf 7674728344649111994430) (lf 13892722831)) (node (lf 16040419495) (lf 6863008537417445982238) (lf 16040419495) (lf 16040419495)) (node (lf 8634004080183119200394) (lf 14966587448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 8560226076996030562318) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 774708756306296856) (lf 10671562903) (lf 10671562903)) (node (lf 31339772796967) (lf 9298167911833444024360) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 1062965521945559082) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852679219) (lf 936845490254381104) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805780625) (lf 1135020366734786638) (lf 10805780625) (lf 10805780625)) (node (lf 12953559227) (lf 9298113878533520130106) (lf 12953559227) (lf 12953559227)) (node (lf 1777817) (lf 1098994320172548156) (lf 1777817) (lf 1777817)) (node (lf 68727329366077) (lf 7231970443788607258660) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 1148555359906676926) (lf 8560081975002093977638) (lf 1106053)) (node (lf 10773348921001831055364) (lf 7084261372214724771856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823350956091) (lf 9298113881832055013440) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 1062977069569114216) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3162411) (lf 7674728336952530599984) (lf 84122371432581)) (node (lf 12550774955) (lf 8264916047727113371672) (lf 12550774955) (lf 12550774955)) (node (lf 8412670170696942895236) (lf 1004396184921784334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1071931485487300616) (lf 7315693637) (lf 7315693637))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 3288702993) (lf 9298167906335885885470) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 1004407181514620964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 8781415872393642328084) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972865490711134356) (lf 878304193193394216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953443865) (lf 9371810775139363586092) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 1044957720908464176) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007253) (lf 1071960076145508412) (lf 2007253) (lf 2007253)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 9002947947960004640806) (lf 2483101701)) (node (lf 15503532199) (lf 6863008529720864587792) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 9371900864724097204300) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 666607515399782408) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3178809) (lf 1044938474622779448) (lf 10403045515)) (node (lf 59927477723173) (lf 9298023787849274884120) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 1098994317085540366) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 8781587002582412951560) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357227327522) (lf 8264961092519480180776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125265038) (lf 950362886608748582) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 90170691354660) (lf 17114718443) (lf 17114718443))) (node (node (lf 1548443) (lf 864793393975787578) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 7600896327959819272246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 1044957721042681906) (lf 2023641) (lf 2023641)) (node (lf 16443580633) (lf 747687701855387684) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1006706695) (lf 3440913) (lf 7010609518202224869418) (lf 1006706695)) (node (lf 31339370061861) (lf 7527172381168909221904) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 1004384089891045384) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714698912) (lf 7674584199774221926408) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1679533) (lf 3178821) (lf 8560172059089269456956) (lf 1679533)) (node (lf 11879669927) (lf 7084306415907579953182) (lf 11879669927) (lf 11879669927)) (node (lf 8560226109437932765320) (lf 1044951121959649300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 8707628892800135020558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268876933) (lf 878304191582781456) (lf 10268876933) (lf 10268876933)) (node (lf 16443138197) (lf 7822320299542938452008) (lf 16443138197) (lf 16443138197)) (node (lf 5436448785) (lf 116009885696042) (lf 5436448785) (lf 5436448785)) (node (lf 7449747505) (lf 93469226237994) (lf 7449747505) (lf 7449747505))) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224218816401005428890) (lf 9371954895824997842998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 950363987596787772) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 7010555471708161441828) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 22541666230281) (lf 3440927) (lf 9003074050948594499626) (lf 22541666230281)) (node (lf 97318121808009) (lf 6862900447727854010392) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 1004406080123928584) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887))) (node (node (lf 13892706439) (lf 3440975) (lf 8707800055974254477374) (lf 13892706439)) (node (lf 12819161231) (lf 9297978755151535980574) (lf 12819161231) (lf 12819161231)) (node (lf 59929625468997) (lf 116011631378500) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 792721505279934484) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159251) (lf 878307490654584856) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 7084369473998944649260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 941365585509941392) (lf 1098994318964588586) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 1098975076840013872) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100813457) (lf 1135023667417153620) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 9372080998813587701818) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608356753915930) (lf 1044957721847988286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527069) (lf 8781496945983028166692) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597573) (lf 8523849825) (lf 1062940778772758566) (lf 1597573)) (node (lf 11342749829) (lf 6862945479326081286160) (lf 11342749829) (lf 11342749829)) (node (lf 34638576148511) (lf 9372081002112122585152) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 1099005866588143720) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 8707908134668730171440) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 7527091320773662916632) (lf 15772115115) (lf 15772115115)) (node (lf 13893181639) (lf 116008006647822) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 7674692286165279014920) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715081) (lf 3178857) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132547092496) (lf 6862963506918730334248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028197556239) (lf 1004417077119418404) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 936830091722686484) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617518104) (lf 9298077842039919706156) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9002984002601856041108) (lf 1071979318672736304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1062957274937262148) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 6936768498711723900970) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 7084387473004291375120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866551) (lf 9298113889528636407886) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 765699906710355976) (lf 778271) (lf 778271))) (node (node (lf 1187979) (lf 3309881) (lf 936856480001851448) (lf 1187979)) (node (lf 130303739125925) (lf 9371846792941266337816) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 950352989795991572) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 8781713103371979554824) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 7527109343968265453608) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 950373881725190182) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 1044925284241702948) (lf 16040911055) (lf 16040911055))) (node (node (lf 1810593) (lf 1135009371618508858) (lf 1810593) (lf 1810593)) (node (lf 103916399648939) (lf 7379562420672666271798) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 122608163455032) (lf 1728663) (lf 1728663)) (node (lf 135256306680024) (lf 8707610890496253411364) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 9597689991) (lf 3195157) (lf 8707709972986590625834) (lf 9597689991)) (node (lf 57728185999397) (lf 9371846788543219826704) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 950350789967396872) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181))) (node (node (lf 17043571204103) (lf 3293509) (lf 8707800054874742849596) (lf 17043571204103)) (node (lf 12819243175) (lf 8264898036627138740254) (lf 12819243175) (lf 12819243175)) (node (lf 1663051) (lf 1098994317488193556) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 7010609502809062080526) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220741) (lf 954870333050617872) (lf 1220741) (lf 1220741)) (node (lf 16443023509) (lf 8265060171711282511912) (lf 16443023509) (lf 16443023509)) (node (lf 6510223377) (lf 950363986388828202) (lf 6510223377) (lf 6510223377)) (node (lf 893009) (lf 1044928582776586282) (lf 893009) (lf 893009))) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 7822284280641524072506) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368585) (lf 950373883201585212) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 8707655926492527198244) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 936845484885475376) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 9371657641756916432920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1613893) (lf 1004417075240370184) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3391829) (lf 8781713133058793504830) (lf 26939175854089)) (node (lf 855780697633505422) (lf 8264979101420431556638) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12249124504285802504260) (lf 129757338665068) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943787) (lf 1044923084413141012) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 1008913529116033048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 9371765739143089799212) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 116010288349232) (lf 696403) (lf 696403)) (node (lf 1675407238955417700) (lf 1062947379332612146) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 8265042170506912530496) (lf 1581245) (lf 1581245)) (node (lf 2056413) (lf 1099000917376532542) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 7674728330355460833316) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 155653) (lf 8523735103) (lf 8707908128071660404772) (lf 155653)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 9298077853035035983936) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1098994320709419076) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209028) (lf 3326245) (lf 7674692308155511570480) (lf 79791760605869320014209028)) (node (lf 1044931881915941000) (lf 8264898033328603856920) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 117111747322053) (lf 1098994316682887176) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 7674647250169005228040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023080250851336) (lf 3473755) (lf 8781713142954398154832) (lf 1225023080250851336)) (node (lf 1071961176328683662) (lf 7822284265248361283614) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 1004396186398179364) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 8781388850795878055956) (lf 7315742797) (lf 7315742797))) (node (node (lf 84628054252196339615170568) (lf 878304192522305566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220161190) (lf 9371783753541599313964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1744981) (lf 1004407182319927344) (lf 1744981) (lf 1744981)) (node (lf 2007283) (lf 127554087092280) (lf 2007283) (lf 2007283)))) (node (node (node (lf 1204363) (lf 1024097) (lf 8707709970787567370278) (lf 1204363)) (node (lf 10846928731713944436742) (lf 8264898028930557345808) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691405495) (lf 9371873840927309676616) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 1099008066416705644) (lf 1843421) (lf 1843421))) (node (node (lf 2885804043) (lf 3162419) (lf 7674692309255023198258) (lf 2885804043)) (node (lf 59926672416811) (lf 8264979098121896673304) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1004410478573158414) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 7231979435594699227144) (lf 16443613413) (lf 16443613413))) (node (node (lf 14027202705) (lf 3178861) (lf 14027202705) (lf 14027202705)) (node (lf 11879653521) (lf 8264916056523206393896) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967751) (lf 1071979317867429924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1067481769849749676) (lf 8781496937186935144468) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1532059) (lf 1008900885470511148) (lf 1532059) (lf 1532059)) (node (lf 34638710399003) (lf 9298113870836938735660) (lf 34638710399003) (lf 34638710399003)) (node (lf 679959) (lf 950362887414054962) (lf 679959) (lf 679959)) (node (lf 2023607) (lf 1062977066146562152) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1220741) (lf 3211529) (lf 9002803834970951778346) (lf 1220741)) (node (lf 57727112241189) (lf 7379562399781945344016) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551833759) (lf 9298167936022699835476) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1044923083607834632) (lf 1843297) (lf 1843297))) (node (node (lf 1187973) (lf 3277117) (lf 1071986461069115448) (lf 1187973)) (node (lf 12685025453) (lf 9371900836136794882072) (lf 12685025453) (lf 12685025453)) (node (lf 128106595131529) (lf 116008409301012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 936836692953399310) (lf 16040911047) (lf 16040911047))) (node (node (lf 1243006692703223812) (lf 3219847) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 133603213631667) (lf 7379562412976084877352) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 1062972118746890278) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 792724804620124198) (lf 7449976913) (lf 7449976913))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 8265042165009354391606) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 127557509644344) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 7010528450110397169700) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8707718980185845383210) (lf 11208351879)) (node (lf 57728185999369) (lf 8265096187314162008080) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305052832) (lf 1004399483054063624) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 3539273) (lf 8781713131959281877052) (lf 87420906365063)) (node (lf 16040468623) (lf 8264916051025648255006) (lf 16040468623) (lf 16040468623)) (node (lf 15772262603) (lf 122606956314666) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 8781496933888400261134) (lf 1925227) (lf 1925227))) (node (node (lf 2080563219) (lf 1144003925214478352) (lf 2080563219) (lf 2080563219)) (node (lf 134153036398740) (lf 9371873823335123632168) (lf 134153036398740) (lf 134153036398740)) (node (lf 114912858284177) (lf 1004417077522071594) (lf 114912858284177) (lf 114912858284177)) (node (lf 7047094321) (lf 846773497706807344) (lf 7047094321) (lf 7047094321))) (node (node (lf 15100813471) (lf 1144024269602144328) (lf 15100813471) (lf 15100813471)) (node (lf 1423205656265465900) (lf 8265069188806141919290) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101272217) (lf 1062972120223285308) (lf 15101272217) (lf 15101272217)) (node (lf 8389566525) (lf 1044925280483213348) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 155659) (lf 140204310388927) (lf 6936741474914936373286) (lf 155659)) (node (lf 10773096719422698307588) (lf 9371630615761105649680) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564735) (lf 9298086860234290741312) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1071972723750453328) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3260711) (lf 9002857881465015205936) (lf 92919001325703)) (node (lf 10994736873683535806474) (lf 7084324427007554584600) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670172896167502018) (lf 1004392886386851854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 936823494652919816) (lf 7047258181) (lf 7047258181))) (node (node (lf 1225023082331250696) (lf 3408225) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 3288703017) (lf 8265069173412979130398) (lf 3288703017) (lf 3288703017)) (node (lf 14832738501) (lf 950362886474530852) (lf 14832738501) (lf 14832738501)) (node (lf 59930162339885) (lf 6936741465019331723284) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 119307817394313) (lf 1134996726899245086) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953558569) (lf 7822284272944942678060) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 950373882396278832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072821) (lf 936852087324147772) (lf 2072821) (lf 2072821)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 7674728331454972461094) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 8264916043329066860560) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 8265069198701746569292) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 6936615357632695353352) (lf 16980353229) (lf 16980353229))) (node (node (lf 1269899) (lf 3309875) (lf 855787287454646328) (lf 1269899)) (node (lf 33538393350181) (lf 7600923333064909127704) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 1062965520066510862) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844690577) (lf 3441009) (lf 114910844690577) (lf 114910844690577)) (node (lf 864788446778294416) (lf 7084369471799921393704) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8781650092566125297862) (lf 1004399485067329574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 765702107344224292) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 12550627467) (lf 12550627467)) (node (lf 67624059232299) (lf 9372080991117006307372) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777875) (lf 1004410480989077554) (lf 1777875) (lf 1777875)) (node (lf 17114783927) (lf 1099008062188847212) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 855777391849963562) (lf 13221666949)) (node (lf 31338833174537) (lf 8265006115321614434320) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260921) (lf 122606955683882) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764496) (lf 6493992579054663139336) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13758734481) (lf 3375425) (lf 8707718990081450033212) (lf 13758734481)) (node (lf 15906218149) (lf 6346436652957855711262) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906121) (lf 1004410478975811604) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8707601871202370748430) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 16443220147) (lf 8265006128515753967656) (lf 16443220147) (lf 16443220147)) (node (lf 44535388905489) (lf 950356289807319082) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944113) (lf 1044926383753330726) (lf 7449944113) (lf 7449944113))) (node (node (lf 10551960982613777367054) (lf 954868685058244672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 9298086854736732602422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 130856849883192) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 8781415881189735350308) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 8707908131370195288106) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 9371954874934276915216) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624206496) (lf 74773166489608) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876163) (lf 6936741458422261956616) (lf 1876163) (lf 1876163))) (node (node (lf 10671480971) (lf 3457357) (lf 8560172060188781084734) (lf 10671480971)) (node (lf 12819193999) (lf 7084369466302363254814) (lf 12819193999) (lf 12819193999)) (node (lf 1679437) (lf 116011094507580) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 8707800029585975410702) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268893319) (lf 878296495538143256) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930791) (lf 9371954888128416448552) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085524113) (lf 1062972119015325738) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 1044931881311469616) (lf 16846332147) (lf 16846332147))) (node (node (lf 12953329817) (lf 1135020368882270286) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472891) (lf 9371900854828492554298) (lf 139101174472891) (lf 139101174472891)) (node (lf 761931) (lf 1099000917242314812) (lf 761931) (lf 761931)) (node (lf 68726792364093) (lf 7674692301558441803812) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1138821) (lf 1148553160883421374) (lf 6936777503711955402790) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9371657637358869921808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356211743) (lf 9371900858127027437632) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 1062977070374420584) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3195179) (lf 8707746005082144538672) (lf 110511187435657)) (node (lf 11611234443) (lf 9297933715856727310360) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 950356287928270862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1098953083654176776) (lf 7315693605) (lf 7315693605))) (node (node (lf 14026940559) (lf 3539297) (lf 14026940559) (lf 14026940559)) (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1004410480049553444) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 6936768486617095995412) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972861642219094152) (lf 864783498371137576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511056563710617518104) (lf 8265042159511796252716) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002018649834406084) (lf 1062965522348212272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 882809991307231294) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 12282290311) (lf 7084369458605781860368) (lf 12282290311) (lf 12282290311)) (node (lf 17114341567) (lf 9298167931624653324364) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 6936642379230459625480) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3211577) (lf 1062952873400696888) (lf 11476787339)) (node (lf 11879686315) (lf 9371810764144247308312) (lf 11879686315) (lf 11879686315)) (node (lf 128106595147973) (lf 116009215361044) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9002947931467330224136) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 9297978760649094119464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092016033906830) (lf 1004406082137194534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 846766900637040676) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319061) (lf 878307492936286266) (lf 1319061) (lf 1319061)) (node (lf 94905178124557991190806554) (lf 8264979114614571089974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777815) (lf 1062965522482430002) (lf 1777815) (lf 1777815)) (node (lf 135256306680024) (lf 6936723459416915230756) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 2617319431) (lf 3457297) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 26940786647049) (lf 7600959357463881646096) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592313) (lf 116009215262728) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976446263456) (lf 8560027915313891016712) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918828891648376964) (lf 3195205) (lf 8707746011679214305340) (lf 918828891648376964)) (node (lf 12819243179) (lf 7379454321087469649950) (lf 12819243179) (lf 12819243179)) (node (lf 8560262138234951729288) (lf 1044957719029415956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 6936768483318561112078) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253525) (lf 864780748316999696) (lf 1253525) (lf 1253525)) (node (lf 12684927125) (lf 8265042157312772997160) (lf 12684927125) (lf 12684927125)) (node (lf 6510223433) (lf 122606955462698) (lf 6510223433) (lf 6510223433)) (node (lf 893033) (lf 846770199171924010) (lf 893033) (lf 893033))) (node (node (lf 8191075032088930599054) (lf 1135012667535654947) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 9372080996614564446262) (lf 1548349) (lf 1548349)) (node (lf 6510288921) (lf 1004407183125233724) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 7231916400593078714404) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40133852274697) (lf 3473695) (lf 6936777509209513541680) (lf 40133852274697)) (node (lf 128104984289445) (lf 7084261376612771282968) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 1004407179635572744) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 792708304966385672) (lf 1892547) (lf 1892547))) (node (node (lf 13892837519) (lf 3457359) (lf 8781587032269226901566) (lf 13892837519)) (node (lf 16040583335) (lf 9371765731446508404766) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 116012436684880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 846764700808478740) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 7600878308063751618604) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322190992) (lf 1099000916034355242) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16846315699) (lf 882803394237464626) (lf 16846315699) (lf 16846315699))) (node (node (lf 15101075617) (lf 1144030866671910996) (lf 15101075617) (lf 15101075617)) (node (lf 139100906021037) (lf 7527172407557188288576) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827037) (lf 1062965523287736382) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 9002857874867945439268) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 8523849793) (lf 7010609516003201613862) (lf 1138823)) (node (lf 15369314469) (lf 7084306408210998558736) (lf 15369314469) (lf 15369314469)) (node (lf 69823216705591) (lf 7600977402648716738632) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 1099005867393450088) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 8781695110963702595632) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 9297978751853001097240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 122605076414478) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 8560136001704948105224) (lf 15906709733) (lf 15906709733))) (node (node (lf 11879456905) (lf 3211625) (lf 11879456905) (lf 11879456905)) (node (lf 11879686313) (lf 7084324435803647606824) (lf 11879686313) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 1044957720103157796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 7231970434992514236436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3959676955) (lf 1144006675268616232) (lf 3959676955) (lf 3959676955)) (node (lf 1405158271937216536) (lf 8265069181109560524844) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 9003002017000365523092) (lf 1098994319367241776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 1098986071956291652) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1122437) (lf 3318163) (lf 7231916403891613597738) (lf 1122437)) (node (lf 1384489) (lf 7527109330774125920272) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 9371900865823608832078) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 792721504474628104) (lf 1843423) (lf 1843423))) (node (node (lf 11611021451) (lf 3359035) (lf 1062957271447273528) (lf 11611021451)) (node (lf 12684992683) (lf 9298077831044803428376) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013061) (lf 1004396185324437524) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 738678309348737038) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7600896320263237877800) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 1004417077253636134) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 1062939682751217700) (lf 17114718415) (lf 17114718415))) (node (node (lf 1548437) (lf 1135014320964337722) (lf 1548437) (lf 1548437)) (node (lf 103916399583387) (lf 7600923349557583544374) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 122608297689144) (lf 1827015) (lf 1827015)) (node (lf 16510681304) (lf 8781397866791225835556) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 10134560903) (lf 3227925) (lf 8781496949281563050026) (lf 10134560903)) (node (lf 57727112224777) (lf 7600977371862391160848) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 1004393985495842824) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 747672308692598792) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3342661) (lf 8781587031169715273788) (lf 43432789811215)) (node (lf 11879637135) (lf 9297915704756752678942) (lf 11879637135) (lf 11879637135)) (node (lf 5302231115) (lf 116009483894820) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 7231970431693979353102) (lf 15638241449) (lf 15638241449))) (node (node (lf 1745045) (lf 1008895936393117712) (lf 1745045) (lf 1745045)) (node (lf 103366039732372) (lf 9298077839840896450600) (lf 103366039732372) (lf 103366039732372)) (node (lf 114912858317001) (lf 1004407181917274154) (lf 114912858317001) (lf 114912858317001)) (node (lf 892977) (lf 1062942981286101034) (lf 892977) (lf 892977))) (node (node (lf 8191210140077751713934) (lf 1144019869408149568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 8265006138411358617658) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1777877) (lf 1004417078730031164) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 9002803831672416895012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 1062946276330897456) (lf 79791760533807327459983364)) (node (lf 1044931881915957412) (lf 6346436649659320827928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 46734412161093) (lf 1044957718224109576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 8707655911099364409352) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3473749) (lf 8560226106682844512324) (lf 44531361898505)) (node (lf 1071961176731369638) (lf 9371783745845017919518) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323595) (lf 130856850292846) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1062937482922655764) (lf 16846250155) (lf 16846250155))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 7084387488397454164012) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 122607358115888) (lf 1745107) (lf 1745107)) (node (lf 1675403390463279188) (lf 103364830920760) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 950373883738456132) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 8707745998485074772004) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 548869) (lf 115457101795695841518534718) (lf 8781695104366632828964) (lf 548869)) (node (lf 1400995) (lf 7822104113566684741648) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 9371864829330008408128) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 1099000917779185732) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3162407) (lf 8560136023695180660784) (lf 84122371432583)) (node (lf 1400875) (lf 9297915701458217795608) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 1099000913752653832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 846751500763332616) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605750792) (lf 3539291) (lf 8781713156148537688168) (lf 10035389090457605750792)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 950356289404665892) (lf 14027432133) (lf 14027432133)) (node (lf 8389501005) (lf 6936723450620822208532) (lf 8389501005) (lf 8389501005))) (node (node (lf 10330573028832560988168) (lf 864780749256523806) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974220161174) (lf 7379562415175108132908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 129753110380600) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335435) (lf 1024065) (lf 8781496947082539794470) (lf 1335435)) (node (lf 10847144912192706764834) (lf 9297915697060171284496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575611) (lf 9371900862525073948744) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 720654014831771656) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885902347) (lf 3195187) (lf 8560136024794692288562) (lf 2885902347)) (node (lf 33538124898341) (lf 9297996766251510611992) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 1004417075643023374) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7674701293364533772296) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773257) (lf 3195245) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953460881) (lf 9297933724652820332584) (lf 12953460881) (lf 12953460881)) (node (lf 114912858267791) (lf 950352991003951142) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413930401964) (lf 7674728321559367811092) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671579283) (lf 1008913530458210348) (lf 10671579283) (lf 10671579283)) (node (lf 67624193466427) (lf 9371900847131911159852) (lf 67624193466427) (lf 67624193466427)) (node (lf 974919) (lf 1004406082942500914) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 1071984265401319528) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1351813) (lf 3260681) (lf 7674647268860702900266) (lf 1351813)) (node (lf 31339370061863) (lf 7527136352371890192400) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 1062937482117349384) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11611021445) (lf 3211583) (lf 7231979464182001549372) (lf 11611021445)) (node (lf 130304812916909) (lf 9298167903037351002136) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668971721) (lf 122605479067668) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 6272631653468280750094) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 7527136365566029725736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 1071979318001647654) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976881) (lf 846768000148668454) (lf 7449976881) (lf 7449976881))) (node (node (lf 10551960965571011592206) (lf 918839888039215168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 9371846809433940754486) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 127558314950712) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 7674611236765148987428) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 7674728333653995716650) (lf 13355835527)) (node (lf 97318121824421) (lf 9298113855443775946768) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115624304816) (lf 950357387037261832) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892581) (lf 8781397851398063046664) (lf 1892581) (lf 1892581))) (node (node (lf 9731956871) (lf 3342667) (lf 9003074060844199149628) (lf 9731956871)) (node (lf 12819194023) (lf 9297933719155262193694) (lf 12819194023) (lf 12819194023)) (node (lf 15772278987) (lf 116010289201200) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 7674701296663068655630) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 1144021517400522768) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 1044951123436044330) (lf 123709085573265) (lf 123709085573265)) (node (lf 663601) (lf 855780696961564720) (lf 663601) (lf 663601))) (node (node (lf 106113677910169) (lf 1008918479804039244) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559227) (lf 9298086856935755857978) (lf 12953559227) (lf 12953559227)) (node (lf 1777865) (lf 1071972722408276028) (lf 1777865) (lf 1777865)) (node (lf 8389500989) (lf 1062939679261130788) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 548883) (lf 1148555360443678942) (lf 8707628905994274553894) (lf 548883)) (node (lf 10773348923201055662114) (lf 6198817656675055681552) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244535) (lf 9371873836529263165504) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 1071979320820219984) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3309863) (lf 7674701315354766327856) (lf 110511187370119)) (node (lf 90068884532266470469812234) (lf 7379472332187444281368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7822338331541218279556) (lf 1004393985898496014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1044909887320424456) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956873) (lf 3440993) (lf 9731956873) (lf 9731956873)) (node (lf 35737416605713) (lf 9371873817837565493278) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480325) (lf 1004406082002976804) (lf 15906480325) (lf 15906480325)) (node (lf 68726792233005) (lf 7674611227969055965204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 720660063086346376) (lf 1135014319085289502) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953558553) (lf 8265006130714777223212) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 1004417077924724784) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 1044938478381236284) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8707745999584586399782) (lf 1089541)) (node (lf 12282306727) (lf 9297933711458680799248) (lf 12282306727) (lf 12282306727)) (node (lf 106115691372703) (lf 8265096220299510841420) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 7674485120582419595272) (lf 1810637) (lf 1810637))) (node (node (lf 1400971) (lf 3326259) (lf 882808885621522488) (lf 1400971)) (node (lf 59926672416805) (lf 7822284261949826400280) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 1062972117136277518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1466419) (lf 7527091329569755938856) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 116009617260582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 792723705108496420) (lf 8523735119) (lf 8523735119))) (node (node (lf 1319067) (lf 1144014371850010678) (lf 1319067) (lf 1319067)) (node (lf 34638576115755) (lf 7084387493895012302902) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 950373882530496562) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 6272640672762163413028) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 936842186350592042) (lf 13221798021)) (node (lf 57728185999399) (lf 9298023783451228373008) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260913) (lf 1004380791356112904) (lf 35738356260913) (lf 35738356260913)) (node (lf 8302034753247350751392) (lf 738665109437841416) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1417349) (lf 3440961) (lf 8781505966376422457404) (lf 1417349)) (node (lf 15906349229) (lf 6715371534432717832222) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 950373880517230612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 6936723447322287325198) (lf 1908841) (lf 1908841))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 9298023796645367906344) (lf 12013838485) (lf 12013838485)) (node (lf 6510223437) (lf 1004399485335765034) (lf 6510223437) (lf 6510223437)) (node (lf 909393) (lf 792727003643379754) (lf 909393) (lf 909393))) (node (node (lf 86441664369572064459407374) (lf 954870336271843392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 9371873831031705026614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 134154579509304) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 792723698129174564) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 3359007) (lf 8781695107665167712298) (lf 1122313)) (node (lf 128104984289447) (lf 9372080975723843518480) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115489988768) (lf 122604673761288) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876131) (lf 7231889363602151653384) (lf 1876131) (lf 1876131))) (node (node (lf 13892706443) (lf 3539277) (lf 8707746012778725933118) (lf 13892706443)) (node (lf 16040583339) (lf 7600878300367170224158) (lf 16040583339) (lf 16040583339)) (node (lf 59928551710789) (lf 122608164274236) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 738678309751390228) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 12282175639) (lf 12282175639)) (node (lf 34638307680295) (lf 9372080988917983051816) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 1071972721200316458) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 1062946279820984368) (lf 16443662515) (lf 16443662515))) (node (node (lf 15100813465) (lf 1144027568137027662) (lf 15100813465) (lf 15100813465)) (node (lf 1548475) (lf 9298167921729048674362) (lf 1548475) (lf 1548475)) (node (lf 761883) (lf 1004410481794383934) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 8560136017098110894116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 9408965512754617893054) (lf 846767993437749286) (lf 1204357)) (node (lf 11611218085) (lf 6346436645261274316816) (lf 11611218085) (lf 11611218085)) (node (lf 69823350956087) (lf 9298167925027583557696) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389402717) (lf 1071984268823871592) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261243017) (lf 3244331) (lf 8707800048277673082928) (lf 110512261243017)) (node (lf 15772000427) (lf 9371720692151699734552) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 1004399483456716814) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7010609499510527197192) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520417992841) (lf 3195235) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288670225) (lf 9372080983420424912926) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139655) (lf 936838888017231908) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307900154029) (lf 7674638249566820237332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972865490711134344) (lf 1008898686447255592) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1405158271937331240) (lf 9298059827641410191404) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8117540287063797563540) (lf 1062972119417978928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549861) (lf 936853186835775550) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 8781695105466144456742) (lf 2483200005)) (node (lf 15503646887) (lf 8264961079325340647440) (lf 15503646887) (lf 15503646887)) (node (lf 140200686117023) (lf 9371954907919625748556) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3227961) (lf 1071960072789655608) (lf 11476885643)) (node (lf 130304007577771) (lf 7822320290746845429784) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 950350790772703252) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 9371765736944066543656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1712209) (lf 1004407181648838694) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 882795697656070180) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12684894357) (lf 900827140340645946) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559987) (lf 9297996782744185028662) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 1071979318806954034) (lf 1728711) (lf 1728711)) (node (lf 16510779624) (lf 7674593222366639472676) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 7674692304856976687146) (lf 2617368583)) (node (lf 57727649128485) (lf 7822320286348798918672) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010417) (lf 950349690455752712) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3227973) (lf 8781532987974186729532) (lf 1171471)) (node (lf 11879669903) (lf 7527028273677414498334) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443769480) (lf 1062965520469164052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257833) (lf 855761998687174670) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295441557) (lf 878307490117713936) (lf 14295441557) (lf 14295441557)) (node (lf 16443220133) (lf 9298059825442386935848) (lf 16443220133) (lf 16443220133)) (node (lf 53331750363153) (lf 950362886877184042) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315726417) (lf 882798996190953514) (lf 7315726417) (lf 7315726417))) (node (node (lf 8191210140627843104918) (lf 1135012670153392192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 7379562422871689527354) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973286937) (lf 950367286131720252) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 7674638258362913259556) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 846773490995888176) (lf 40134926016521)) (node (lf 128104447385737) (lf 7379409281792660979736) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630403) (lf 950367282642059272) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 6936768480020026228744) (lf 1892515) (lf 1892515))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 8707908142365311565886) (lf 7600770206283894702214)) (node (lf 16040386703) (lf 7084387480700872769566) (lf 16040386703) (lf 16040386703)) (node (lf 12249124497688531386436) (lf 122609506451536) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16846282987) (lf 882793497827508244) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282224791) (lf 918841536568459288) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 950357389721616432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056519836713138) (lf 936846589766008882) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 106113677861009) (lf 1135030262339436640) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980091067) (lf 7600959383852160712768) (lf 16980091067) (lf 16980091067)) (node (lf 1810643) (lf 1062972120357503038) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 7674701308757696561188) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204359) (lf 1040481) (lf 7231970444888118886438) (lf 1204359)) (node (lf 11611185285) (lf 7527028265980833103888) (lf 11611185285) (lf 11611185285)) (node (lf 69823216705567) (lf 8265060189303468556360) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 1071986467847127148) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3178801) (lf 8781713125362212110384) (lf 7379454317793767399558)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 950362884998135822) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 8707709954294892953608) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026940553) (lf 3260777) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 7379472340983537303592) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465358) (lf 1062965521542905892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 7674692292762348781588) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 1144021519011135528) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 9298086849239174463532) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 1099000916437008432) (lf 729159) (lf 729159)) (node (lf 2023667) (lf 1062963872007028816) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 7674638261661448142890) (lf 10000343173)) (node (lf 26940786663461) (lf 8264979093723850162192) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325179) (lf 9298167932724164952142) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 87970057486344) (lf 1827023) (lf 1827023))) (node (node (lf 1417355) (lf 3391803) (lf 1044949469739221048) (lf 1417355)) (node (lf 15906218155) (lf 7822347312344609701912) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 950356288330924052) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 765699907113009166) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 8264979106917989695528) (lf 16308953267) (lf 16308953267)) (node (lf 44535523155985) (lf 1044951123167608870) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 1071946882005975076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1810581) (lf 1144016570873266234) (lf 1810581) (lf 1810581)) (node (lf 138001394393259) (lf 8265006136212335362102) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 116011630624824) (lf 2023647) (lf 2023647)) (node (lf 16376463576) (lf 6494019616045590200356) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 9002857878166480322602) (lf 11208302727)) (node (lf 31339370061833) (lf 8265060158517142978576) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 950352988990685192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183))) (node (node (lf 9961376916589078724614) (lf 3408201) (lf 8707908141265799938108) (lf 9961376916589078724614)) (node (lf 16040468647) (lf 9371702681051725103134) (lf 16040468647) (lf 16040468647)) (node (lf 7181279307) (lf 122606553661476) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 7674692289463813898254) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1237015) (lf 1237015)) (node (lf 134153036513444) (lf 9371864816135868874792) (lf 134153036513444) (lf 134153036513444)) (node (lf 123709085573325) (lf 950367284923760682) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315529777) (lf 1098971778305130538) (lf 7315529777) (lf 7315529777))) (node (node (lf 10805829785) (lf 1144021520621748288) (lf 10805829785) (lf 10805829785)) (node (lf 11658900736126696767532) (lf 9298023806540972556346) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564368537) (lf 1044951124644003900) (lf 14564368537) (lf 14564368537)) (node (lf 8389615677) (lf 846766893926121508) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 1071953475719856176) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 6862945483724127797272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 1062965519663857672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8781442887394336833544) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3424599) (lf 8707800059272789360708) (lf 44533509398543)) (node (lf 1071953479747289230) (lf 7379562407478526738462) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14027432139) (lf 134154579869812) (lf 14027432139) (lf 14027432139)) (node (lf 15772246187) (lf 6936714443421567451156) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 1135014318682636312) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 7600896322462261133356) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 950362887279837232) (lf 1728707) (lf 1728707)) (node (lf 13724936101522781798484) (lf 104464342564920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 352291) (lf 1144052852273938467) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1004417079266902084) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8707800041680603316260) (lf 9335178535360133824700) (lf 9335178535360133824700)))))))
set_option maxRecDepth 524288 in
private def p35473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46be1738e60a35b02bc1f781c10366454414e86fd0c2146ae20481c10366463c39451a98372390a8d3c475092b143c24a51a588e21a5c2c38482a2df0d5c75a49258406249414f916f124a0a7c48f8e79040619a43548eb1054a0ac47388e9b015e0fbc14e486d92862292420c187108221b2492c9251d19468e3bf8149234320f449d4801915224fc44b47f98ff217ec400519b8fca0f928c6c0670b91461623a8494a2ef1aec371493991b224de4958938924b247c73c91771d36115c8c28eb5008e466c15c82cd1ce23ac40ff87eb124a38dc1a78e85075246348be83de924b247c8bb8e9b008e466c16691851d6a3ac43f582210d220ae473886e903fe24dc2c285871d5611d424a84ed0e2224944178893231a0a341d180a51d4e38bc17c9110926f247c73c91771d36115c023919b059a24da8cfc2f51d4d24de8c28eb522ee3a6c75887eb0d221e0449b919d906e230c1f2519b923e39e410182230d461aa475787591d6145de8c28eb5123e39e41018c7906aa38dc74680470596088c8ab86a31d563abc2c3826122ee2c8a41cc76b11b220e449c877ca30b461415c9170a333080c8b751858d5a080c8b78e7103fe247c73c83571d3646148c68893105e3a34460845707b9461673883a9230924a641f8928a32f250c4435195906e222a8c9c6e905154646390918f8de21bcc308518d853e46328a5c3bb2295463614586e9059a3ac28c5c88922c7251444a491f923e458c16d8ea6a2c7247c8c6918b22c546360ff916aa31745ac8bfc3a3075e45e47425163a2c638dc160891f04ce455c755918b1d6a161c34b8203008e088c3548eb122fe463474d83491d0a1dac8c3877d114a250c499518d9c6e161c34b8e8d089a1fac3c08937106e230c1f0517f8d523ac4333918b1d6a247c1338e8d04060d9c1b4823b1d0a019416983491c5e39c474d80a5055611343f5917f07bd462e48f826723130b048b8c2030d5a45ba8b5c2d31ce1247e48f8eb522d645c28c3c133066145ee3fa8722a2d745ac753891f1d6a45ec1d0918586a23a128bdce6122d63a9c8bd8e711d1a11341b681fd05b20b5c7598e2f0d6e015c116888b106e23248c1c805084545ee1608e8d22d63a9c730836d123e3ad435681fd22c638dc10183a3008e088c11e827506a23abc74286b5026645ea8bfc28922fb45b4460517b8662229c4198889044d45ae48f8eb522d645c61ab8e9aa2d7247c75a86ad1cc207f48b18e3705823a3410182d51ce2011c111827506a23abc74286b502660dac1d48331114e20cc444823d229e0b847174927914a250c459491f9cc20b04101891f124e3abc13a9170924f45ac74283491d361f94746868b22c638dc12786b5124e1b4c252917b0f0224e441c88d922fa45fa8c0c475009e1abc248517f858245fc3aa8eb0a2ff1aa439286ef0e923aca8bed1631c6e13b48be8eab08e200e4241517d8eaa143c758517b8b0a161c755917588ea013c3578492924f3a34345836d1d4e45ac74291631c6e24744198927126a1e043bd85850b0e19847558475009e1abc24a84ed06923a6c2878eb10e220aac16a8e70a2971bd414e491f9cc245ac74291631c6e3a348ba823d04ea3abc34586b522f616142c38eab08ea013c3578493094a0d24369891f107222e48a58396a2f739848ba82751d5e3a34345823d22d63a141a48e9b22960e5c45a8833126a1f943c0517986923a6a8bbc5dd0b3545d68b18e3705823a348ab8eab08e21a5c01c858722ea3abc8bb87810fba45e4443882f11a6120c27687070e4e3ac28bcce8d049e1ad4430c1fd044d20f641e8860a2ef093c35a81fd126620bc4438226a2eb0b048b9c20322e31a8c8b7c047044545b64a18892a2d707f48b18e3705823a34099876b06d60cd4452882f126645ac8ab8eab0d2e161c3be516b9d1a0dac0fe876b22c638dc0998335114e20cc444823d04ea3abc35a8226a2d322248b3c945114d1366100824f06d613628b2c1211c85458e0da8e4289b313648b0c00b0669457e1698e60a2bb16d41c5515b8bb64566315859891af24fc46b51578406013c3578222a2ab24fc43f51538d2a00dc10a51518dfe02e414e4919906e2464332472b8c3e176432747278e4e19a4395514f83fe015c114514d909e45264a5886e94ab29542ac854b229129568a691490a7a29528a6c5530a92307285cd14d21721144858514d88aa1164864514b9d361164746514994ba1504529514780aa1ad411448e39262238a8a2c63d0bc215b432740e581ca07528a1c24b047e39528a0c63d0987178c32841d5833e075225ac4c3096a172289fcd891b0e172289ed1310e7d44ee1e991398fb21f5c34244d98d6a08aa269c4d90b62134a89bc4750b261aac24a513588ea141c357815d092944ce34586d2a2631be437b8610a25f17a40ca512d8342068c016512b929223ea894c4e90a69449e0ac8194a24b18fc24d84e30aba14ba1fac7cf05260fd41e851238faa204a890c63d0ad21884326511f830e0f36437894b10c9066643b89131299063e0cc85b5031d0ef61de80b705390f2e1e6860f07954476338866701960324392511b8e261c6434251198e2a1c6c34251178e961d1486f5115833e075a889c167039144467598eb10e8e39e2887c0ad01621842886c1ff07460a2a885c1fb04214426349869b2011) (ReplayFast.packedGroup 6 0x466e375919aa3731bac8fe44b5a3de398416e8e2f056a39c405291ef1cc20b1474d84b505b646e28dec3e11ca607ec8ff51b9853e0f8472981fb1d4e0e8c1448897127e21fc107869505923ac225ace8d07c2394c1628e9b23de39848dc82b51ce20a7c10481fb04b63abc36082db1d4e11341d18289112e224c49f894310fe230425a83df00760b247558eb108ea1a843f591bd0d0947be15a8e71053e3a341f08e53048247bc1708e2f2403015c0fd92010452195c32e820f23d247f2900c1fb110e22244a1894510f62254107865923f947be1f08e5304820a7c0fd8ea706da0b1474d91ef128621ec8ffc20f226e083434a8eb5092a3ac28ced19d10fd231649588c4a3a328944128a26a3730ad4738829f1d1a0f8472981fb0dca0b241628eb11d361a548dc8e610482083c43d8943110e224c8e88ea723360b8c75951fd814a0a328cdc6b7233547461b691d0a3733a341f08e53058a3a6c1648eb10d2a1b9415a8e71053e07ec8fe821500060b6c753844d074646e414751fd853e21ec4a1889323fa029416e8e2ea3fb1b941f08e5303f60a3225ac29f1d1a0f8472981fb042a083434782411d5e12d473051fb8c3e16628fcc5e70dc21eea8fbc1fb0482089a8fac3e11ca60b4c16a8e611d4e09048db51f38c621fea8f8c94310f6084a8f7c887112647428f6c3e11ca60a9c0fd910d05123acc05282e51c5d47ae32e822ca3d345b443d48db9212236a8f3d19710f5479643d894311260f8472981fb05c6478e8e1828aa3c307ec10a51df8a06144430851dd893a135a8edc5010c21476635a86d2a3ab0f8472982b323a9475e15382b31ce2475675880af0dea471a8e9c057045947461d1828b05121974004822ca3971ba438851c7856a0a728e0c49f005946c62388587090146be0fd82a1014a0a2444b893f10fe08528cfc6eb233e0a2a48fc0a5123d467e44b893f10fe083a8bfc01f068d45e60529178a21b1bac886517987c2394c15681fb051a247c37583a3233e3aca8a5c20907c2394c14f82a1055e39c475880af229545be0de8e36892b1a941f08e53005e00ec01b8eab1c6e11d42c98494a26f07ec34c820e927b224c443828b051219740048228924b21fc49f88c307b9247e0fd82a1051120fe34f86e2896b1b0410283e11ca607ec63c8c7b042a083434386990d3608f475a8eab0dc61ec425a837b00d208ea41bc06b047520ce02691368f7f20fc49e43e187c224941358eaf123e1d8c73c47b78f6e16cc3df482f8dde1c8a0d6c1ad035600b21f0d1af1cc239c40ff83e1124a08f47468837105e3a141b58227111220cc44a88a722de3a6c1d491c10cc20a2a8b7d1af1ce207fc1aa8e3702660cd43b5916e905f249411e91af1ce207fc730891f106e3a348bc8ea706da089c443882f118239e422983e106920d448bf91caa2f3247c7468e792362115c8bc51b1906e46bc7308e7107c2249411e83491d360d4475a91b11d621ba43f5919b105e23041f251b198f6080c492891f05061a8c8d886bb0dde471c39191d10e4a18b41a487faa3a3182c3e5880b0d0a1cfc23b82f90a5d46c6759891f0ea239e28cdc1ff110e224c114916180120a3241bc65f124a46bc7308e7103fe08f48cd91611d360d241aa8e851c6e20dc09980092361458673086b71d6619748d78e7103fe0f848e8828b051a45fc05291611d4d474648f8e791d1a115c8cd8925047a224c41788b3072d466e8d78e8d0cba398435b8eb306da3a9c73881ff07c2466c4178893051a02948b051cf8c5a1fea8cdce8d1cc20dac74283491d360d4475a88c1123e39e422b83e123354726759916185f238ba41bd1af1cc239c40ff83e1124a08f432e865f051a225444b8833106e3a3444488a906d6458411251c38dd63aca8dcc893105e46d646083dca3630cd48b48224905b20b400851af924a08f448f8e791d1a46bc22b84531d363a9c1aa8357069238dc75a8e8502661dac10091b51cc20dac19a88a7106622248d88226a35f46e475391af015e07f48dc8ea71d1a249411e891f05de0bb471791bf110e20bc46091c9222146e67468925047a470c41788872371472e74d8eb50fca0f7a8e1c0af1182249410e91c707c2247c73c82032396268c8e48eb122221d6437d8eaf053a1aec342834304d610347468e6106da470c5b951c9924a08748e383e104061bd414e8723073e1f741f891c8a397230448f91cb239e1bec88851cf9182471c1f08203053a47361cf83e707ba3a6a8e5c925043a471c10186f5053a1c8c3ee83e1073e0fb48e4c3df1d35471e10b8924a38b06ac1e751c38f520e128e0c1fd06d60cca8dfd1b700ae3a9c8d88228a37b1dbc75a51bb8d521c8a8d9c1fd044e08a41b780571d4e0bb471743e1853e249448f8e79040646a474d82a3056239c475880af0dea0a741cf83e11d6a0d6c1a88e371d1a3a1409991bb236639828ddc201124a08f41b58331114e20cc44491b7044e3a9c8d8c6b705de3aca1f0c29f23523a6c48f8e7905623ac41518e711d1a02bc37a8203053a0e7c492823d07c220bc44388a523623a141e08ea7237346dc8da8e60a36f07f41b68227044a1adc02b8eb305e238ba8dac925123e39e48d9c26b05d63abc3a68eb2a36308043b591b106650f8648f8e7908ae02bc37a8203053a0e7c46087e507c146c61b4836b1d4e)) (q (ReplayFast.packedGroup 6 0xb6416f82e51ce2398471783af00ae02941488897127e222c11382248feb197c0038ea700d63a141f08e5303f61adc73082d305ba39c471783af014a0a4444b893f096b22a41994215842a3ac433284b51d6519960038ea700d63a141f08e5303f60b6416f82e51ce23984717866506de015c44b9195045919960fd83af0552464a211c0071d4e01ac742836923ea115473883af084512d610a87431d61085624a80071d4e01ac74283e11ca607ec1638e9b074208541538e7105ae0b4c16c8e2f1cc23acc02b836f045a221c4458943127e21ec464829f042645948b5823d065908560358e8507c2394c0038ea7074207ec10a887b1286221c449828b1d5e39c473082d706de474c71742c7858e1a943fa87230de21c9c63c8c7b0366477a1e0c22d00120a421ddc3e10782394a003c00707c2394c1dd83c19cf2094c74643bb896a001a113c2411d19001e1f08e5303f6001c73082db05ce0bd41798e791ce23acc71782a12372225c49f887f2379001e1f08e53044e39c40038eb105520eea003c3c1000e3a6a1e0c2271ce20f8472982a70775001e00383bb844e39c41f08e53237a480443d8e2f12860be48cd8eb2800f089c738806b1d0a0f8472981fb053e0a8473c82e105c638bc75986eb0d6e453c44388891286251443d891707763ad434c876b0426001c33243bb87c2394c0fd8c7918f6125435282130d3646ac2878eaa87731fd475a422780d63a141f08e53040e0b541778e791d661adc8d98887128621ec8de82ad055e3a6c75883b9124901ae1f08e5303f63a340358e7904a60f048b7887b1286221c1dd8e61044e3a9c8888e7105da46fc7175111844e3a9c1dd8e61078245bc43d89431d1a0f84729806b1cf2094c8cd92012391089e1dd8e61078245bc43d89431126221c74683e11ca601ac73c825303f60db48db8227044a39c432e9160927b011401643c180d639e41f08e53055a452c74d43bb80d60eec10483c11ce20bac88889258dea02bc15f829c878301ac73c83e11ca60a848b7887b1286224c8bf82f71c5e45e490743bb9d1a0f84729806b1cf20e7c1e08ea708a624f473883bb1d360ab4492916ea3530db435b91f6927b3a340358e79073e0f84729825303f60a848d4916f10f6250c449893d0512398405282f71c5d47363fa86a50e5146a6035917f9cf21d44759516f9d1a0f84729806b1cf2094c8de43c1873e3a341f08e5300d639e412981fb078239c415091bd10f6250c44991e31d1a0f84729806b1cf2094c73882a1237a21ec4a181fb05ea24f473040b7816e1842035c20922fe01ac8eb920e80d701ac16a916f1ce1460e1a687b6a2df45bc8de887b1286224c03582e323860f8472981fb05c2481a8bfd16f00d60f84729839f07820edc7388e9b054e47948de516f80d612d674683e11ca6090416d8e6086fb1a943fd406b86fa01ac1f08e5318f231ec0d291a91d360acc1538eb11ce20f248ef9165096a3a341f08e5303f602bc06a802f00923aac34d82d323ea3984443824123e145ae22591829d5f0b4c8f68e7080d701ac225837d073e3abc1f38e9b124a46f2757c39f1d1a0f8472982411cc20b4c738917f1126250c4608eaea2bf179c2e44eaf88964732035cea7096a3a3410483e11ca631e463d915f22d645bc1a58e9b089a2dcc58e839106da096c5468e611d5e17ac360823b05be01ac0348eb30b921e844028b92a2df0f8472984b51d4e457c8b5916f1d6a1a641be839f1d1a07ec71b8365006e0eec10a8e7110f6250c449917f163a2c6420a838f159a29f40b5919f8bd606528bfce8d07c2394c0fd82411cc20b7471780a5051145be746820907c2394c1a683531d3611345b98b1d07220db412d8a8d1cc23abc2f581950d8205b411d516b86760df28afc37d073e0f8472981fb047a480c738915f1cc2482c49e515f847a480c738837d073e0f8472981fb04de3abc34782df233e3aca1becea7096a3a34104837d047a46a474d844d23ae46f443d8943110e0c8c5be83a323fd2a2e37891de86fb45ac75384b51d1a08241f08e5303f64754120915f1cc239c416e8e2f014a0df474d844d23ae0e8c54582890722225416f89451d66231c8c1437d9d1a0f8472982411cc2096c75786c106fa45bc758869d0dc6179c3b9c34d0f710df6104877306fa45fc11d51d59d4e12d410491d51ce24834907d1a91d3548368eb83a31635475674691f50412480c8ea8e9b110e250c43d83e11ca607ec1a6834b1d6a38dc34c80370425482e4a1887b237945ae753820924163a6c8eb916b241a39c4901915f9d1a0f84729824122bd483610491d71d1a113425a83e11ca607ec63c8c7b07462c6c120825b1cc23abc36082dd1c5e029414482df112a3acc4a288c7241a0d9c8c1520d841208ec00f806b00d20d1c2f587730b9145ae191820924163a6c8eb8e8d1d4e113425a8b7d074639c48b5823d240746f443d8943110e480a8b5ce8d096a08248b591d787c2475c729516b889a0f847298b1d16fa09041d1916b1cc1482e2f5834d06961ee42e38194a41307ec45988b9128624ac4438881044e089432b8001042545be1f08e531d1a07ec1208e6105ba38bc90482d31ce21ba4052828d112e24fc43f915322dd48261f08e53055245aa903d1fd1c5d481622a8394a40747d474651ffa3ea39c28f7c3670731) (q (ReplayFast.packedGroup 6 0x1ee28e1c6410f42204258fc78b163d2ca62be862916510e16271861087070e0c2e38384a2ff19048bf412f8f321662073c0e7025d024e0498087005946fe32087c90f5a10c4408515b8afa456a45fc949117d46f601e80d4a36f1ccc8d651b382aa06948cd51ad8f4e1eac34251598afa45628d5c155233718c420481c291eb24c447a517f8f9220428bdc075030d2ca60ac859890cf44e4433442f833e10ba592c5810c21219e21c83cf07a20d144334b198d821b8a0a9cb1908762c940a9881f165145e63e587faa2df1e943dc48c987da23228b5c07503012c8e2e985570c8d2c7e3148598963b03ac8924b1b8afa47ea43cc8d110f12c6658e815310422ca2566c60f0ff522c64a088b094fb243c434c94110d1285e3d1879f0d09251e31887cf07ee1fea464c7cf0ff5054e0a986410f42251c58e842b16361ee42da85eb0bba178c2f38a7d16462c9458f86130c6a155458c836f1216252c43781e303e22b3450b819d02c20724464840d10292c6631a916916322b340ce8161039222941b74b19a2d22b34320840d0836205423688fb163145a6320843703ae183c408418382c6106c0c151658c8210dc88a48a5914a21ba0c1c5d50c6a06740c181c8a2c31f4c3e88684a29716043e88776a22315f431385989d6b15f42cc4eb3890a1652757c16710ed3aae34e87229d0b3dfc22b8f66964f15f42ca494782a6251c4138b271cf318c41e649478f42251a738c1f30ca13986377822c9c6f1f241e6c4090ff5060e1e681828143058443b409f813e004c0504c798f922c8631187fa928f1f24593815310521ee42f18b24922f1aec489c69d0dc523ee16f838a91bf1b3c3de48958e661ce434241538f1a2c9c0a988271639130e3c287910d09054e261815316521e84320842b1636237c40a840d086e10c45668b190c760674889886f087607b40f8894b164a29f444a8a1691bf130c46f81e31599237e0a98b2908562c6c261863b087607b40f88b2514fa285c0b088c910de252c44ac90b0ab60dbc4128613112923260ce863b038e037439e8b208987054c59486411192130c59248cd86760f2a464c78d104a2c9a463c6310ff922ae19d83ce914f17ac0c948a59296242a217c643085e05dc0eb40e582ea039244acb230f162c9a3fac1ef0c4a070a395c1ef110d054e3fa872b02a5224e0b4816d00591cae21d872b164910ee31e85e30875038e07180c50059219e14d8684887707d443342278876089a0a9c81d163905360a9814d00590f0631e83c0911718f443348878c7a130e31284c290ff25244a348778c7610440ce81c890cf18943284837896620c647d894911bd1fd63c68b268e571e3440d8b268d9723ec4a4886688571f543d08641085620421e0c5e30781199635d880e8cc705bc0c944b581ba042a24ac7830f121a12211c91310ed0f063118650877f21bc4a588cc877b18f439543bb8f420ee63c985dd0f710dbe2ea8646842300ec10842c78d961b242e442278faa08563d6881080d708143658836800f01ac74283e11ca607ec63c8c7b042a39e41138007053e0a8415782ad1ce23ac474d82070dea24941de83bf23be06f471b803702660b1c1b7821310f6250c45283370ed6473475a436f98f631e410a8e7907c2394c00382af1d620a8473882ad1d360a7c10386f5077a24941df91df0d0e1a641dc8728858f08541dd4007842a39e40038ea700d63a141f08e531d1a0da41298453237a21f44a288b5072d0af6436887a845b1a743924227800e3a9c0358e85075e39c410383a11d360af463c8c7b235908560038ea700d63a141f08e5303f6085475a86990ed60b1c1d78e7105ae0b4c16c8e2f1cc23acc02b836f0d6e08b444388891286251443d88a7066a00141138212858f01ac74282151d6a1dac1f08e53000e3a9c0fd82c71ce20f0473082dd0fea38bc0528291112e24fc454887f06650f061638e7100d63a1410a8eb50ed60f8472980071d4e07ec1b78333115624ac4468899084638bc1728eb30dd61adc1e04423814a015c8f58290858f01ac74282151d6a1dac1f08e53000e3a9c0fd82d705a60b647178e611d660dbc02b86b7066645a4116421587c2394c24a82150d0e1a6c34a8eab1d620b1c15b86f50a1e1c92163c495042a001c753806b1d0a0f847298e71075e108c71782dd1cc20b1c1b78897127e12d2163c0071d4e01ac74283af07c2394c24a82150d2a3ac48f682c71d3512d632d81fb0969108e0038ea700d63a1473883af0cc63acc1f08e53092a07ec0528291112e225449f89451d1a222c46388050845198e24a82150cae001c753806b1d0a0f8472981fb05b20b7c1728e711cc238bc1d7836f00ae0294116918b052112560038ea700d63a141f08e5303f61b9432e87f51cc20dbc24a8eb305b20b943328e711c5e3ac41d78057014a1a941168889128a225414491ed053e45ec74d449580d63a140038ea70fea39841b7865d0cc61b941f08e5303f61bac3738e711d62081c16b82b7092a38bc02b822d111225144188893073e0e8414e8e9b0146004409983591c6d224e1f08e5303f61fd4730865d00d63a140038ea706de1bac73882d71c5e015c1168889128a229c33083328feb0b4c16f91c31ce108560038ea700d63a1410a87f510ff0da474647f5800e3a9c0358e8507c2394c0fd87f51d66) (ReplayFast.packedGroup 6 0x14dc570816101ba495447084b10d9e2ca2912c05b0135250606e894091bf26840f288de97231e4c3dc4b238faa204246fd225172248f44d08ae111be2e2c2af8b890c3a20645c987a116462e245468b870bae49145158075247a192c29b847d24331ef436788310ef21ee246fca8d02c248945c385d7248a28ac03a8b91247a268432585370932037492a921911c2237c258522590de1b8491e89a11722192c90c87bca3cb2044407840d0e5a2e3e0e6851f134723d443a49a1a47a49145c781f90c86067c4a2863123ca15dc2bc84e3134216b49128610934318c443789a113461e343db87b90dae1b742dc92030c21497e3fe87fb0c221a943798724a4bb1f343fc86a70e49496e28580d4a3af1de48eb47a989ca144a19fc7a9067e1dda923c623248d496614c83d0a4af443c06a523da4a648aa418c4b3106216220b9c1732479495643988f31281494e3129246a4a300f406a801d0135493e24d852ea49b480c3fd51e58bce21bc3708b8f103e47943de524b8086123a924c6a50e45250e0bc8942a48f178c32648fd88fa162c27a88eb91d623f2257c61908fa12bc2c55245a456490e2f189318c4a24c2920c171005948fe2f386e122a7454c26a523d867a04f291dc6ab092148e6271852ca46f189432952358be21472919c171027948c63e48812a44f178432651fd8d4212428f1c22f0715471e30f85d90c99464e3e4880ea30f0cec1c151538b861eea889d11323c61f245c951478b861ef28a1c22f070544d6310864c9ce31a842464b238b322e3253ec61f0ca1252e1c88a7c929301842e44945972220945c7494382e600b24a0c637244d12262be8488927f011c89a49358c6a2c8a108c69b042124c631e8e709257081c8e3492383fa47f2484c249228508061009186920f09448a3490583fe464a481c1fb22a5072e31d81ca844b07f4112433984020ce219ac20106690cce1008332866f080419b433184020cc2114c1fd04510a360ff828c851307fc144428f83fe0a3a145c1ff05150a460ff829088ff11c423f448188e21202241c4710905083e0fd820e8a3b18dc28e458d8af616322c4c57b0b11073e31d81ce838f18ec0e341cd8c760732403c639100d148631b85208a3f18dc28f421383f6084a106c1fb0419004649f801090bb24fc42e48b7927e22da476c945126923564a288d490b7251442d487d928a21f2475c93111d9215649888548b5725042d54835929220d2473c94911d5232e4a588e6917b252c45e44e191961382480c8cb1245237646588dc909b242442648499212212245cc92b1171217e495885e905b250c41645f3920e17ca47fc9050be5239e48085f2906b240c2f945ab91fe16aa270c8e709c1004641a8010a45f1ad4115c1fd045548b60b381c98c760722759c5d50c8f18d432346278bb6189c7595215833e077c0b581d68ccb190433251b98bd647da8b2c1e322c9469601c91a4a2a307fc8dc40e58c8603920eac64303a9448e3209122a25318fc894448d88ea1232249c47509251dde2c08776827b160c09e42238406088a11dc2050475194e31e86528ca318f4328464f8c7a193a326c63d0c9916762be859c8b2f15f42cb459b8afa166a275c47909d5123e23a848e892311d4248452f8c7e14ba32ac63d0ca90a76103829c8a6318fc298452d8c7e14b2299c63f0a6514d631f8534902f190440b480f8c82203a409c6411025394e1f08e52868f08241a341db8c86076a88ac6432229075e32181d683b3190c0ec48118c82204240ac6411029452e2f09214885f078c21751218f92470a73fc7a7229524961038924951f081c8a848f18bc244820c8c02d029a05a40c8486fa4562a34312863d0bc619440f28ae102c2054c7388a2b00e61934196831710de2e1c04f86d11cf623c41c88b7323fe1e943dc869f0dc619c435d87231cfe1d0c73e48f182a6189431e85e31ce228ac18b8a8d00e60cb4326865103ca2b840b08a8f10df18ec29b863d2242158c5c48b8b09ba0374085884f129621bc47881c7039a147c0ce840d0e5a20145be91231725077632181dca4572e3c412881f17222e4c71bc6310f1a38da2ccc5dd0b3148a631885e70f1a10243dc87b70ff61e8c36d92028b3318ac2be815d0b31489e0e385f10a3916663c9859894fb058c1b7c5d50c6a061c53e836ea44b1f2440f8b92a44700f404c52218252027a332c7ab0cc904be315857d02ba04ba90fc0bb0059487636784b2a43712ec2e452198f4220645c952178b0e367290ac63d0c4215a432752138d461b8a257c831095d4846271920d8c42157c289520b8f6a1fdc36787030ed1481e31d81610391480e3e687cb0d0923864a088e0915324fc45451ff8f4a47ee3c687b8a3ef1e943de4b298f1a1eda2cac5df1651085632184450429162e2bd858a8913165475984890e4947d637791aca3e312642584b1f8bba2c7a8f6c7bd0d7e17228f5c7a10f71444e31d91e322262e4c20691c291a30d7c4688360a3cb1e845c9483b8022242441d4b298f322ca28f1c63b0842444a113c641044d475e2bd813f0b192346025822290af234442b485390d2214a733ceb91cb2091473351d5929623c21f8c7cf07e2474e3c687faa39b1aec39f4a8f82a6027c73a807300ee2a3a467c869119d2c7e2be8b1e9d6715f4759492f926224ba8e4c5b50b8e)))) (q (q (ReplayFast.packedGroup 6 0x46dc40952eb8c16144a90fc0c5243d4b9e0f192e6a5d3033c0165233911611fa0d3c1a724654b9e31892e682e305c488a52e788064b960cf81c288d707c423552e398820374536492190922482970c5290ae94b7e26e851ea5bb0a4c1e552db8c16204a920c17524814b6607481d8a5a3188496852d78b6616d48b452d5886e2042969c03d24494b462b58652a59f19e43925269a4d2073a944c61908fa4a22964d2c917e14b3615082af055a416a965c2a705524222964c41b162923f60269184895f186426e84af0eaa23f2263c4c7096e1722963c6bf0d7a1722962c52f05f214b2948c69f25214b0e23e858aa583029414452bf884e4af614983d0a573458c45052b1914a108a43fc87f10e14a8e039810aa53b02d401652918d3a1fe25ccc6e117314a3e3e487a10ff6203c3168a8ca3771bd48dd526993461482915c05f244546fe23c861092db10b42334941884e119a45bc3fb08cd108e3098646844f06dc0fa81b71522108c113894115264a3c5ca81e315ca25b40db8b77237e2eac0b0855900ea100c3ee922b170228ac0ce841f0f8e21c44398875117e21a442a8181030e04fc3c68361065e0ecc45b83e4a457100c958496d80ea078c5728161080618c44d289a712da2eac1f88b81145621cc43481870722054c3c687b70ff645fe36e8b718dae480a4a0c227084606dc4a091bf16fe089c0db8423128246fc5b88ba7903e2e9a5b8c1b7044e108c4a091bf0c26207c5cc92910aaa01d449a891510ae100c2168b7092832a444a04b7f903e2a5a4a0c81f25664ad494e8b99174e2e145bd85550c2649a45c44227884606dc11389a7152626945d4928f172a078c03a855915ca0fec40c8bab12821e845bb84312546119c40a85b511f52dd636e87b6928310ac5c08b8910ea21541fd843516e1089e2118a91036e45fc2d9922b104a207c3098a95172e2eb42aa81e303e210ac3238ae7145e242c8a491d5044e25025b8c467060e04324a0c16112822dfc5b88b75033a481c20692b896ff2e245bf92bb886a4ae639e8814a2ff108c54881b72456209440f8613172e2eb42aa81e30856191c8bf8ae71706242c5bc914917114a8e3d292a2a56f1aec8b052a388624a56408881523d61ef43e987d1245b1aec34f8684916f230c45b92a3072d45fe21887ad0f7a1ee440a86bb0d3e1b8c5d1c3fb254925ae8b0880e929b106c0ce890b229248b2211c5e7152206dc94a896b15262e8c94781e30c62100c572896d1756108c8ff8b768847058431d857b0f3a10841f88b8114561f1c4398875084616ac42a894d092e201c396874f0ea21cbc5ce878d0ff61fe430587cd0a6a14b406b855d02161c9403786db0d4e13524b6c9a5134e45fa4b5c81f23fe4adc4b5896d152e45fe21a917ea56f2a4495992b5174e4a4494e8b7b170a184c2ad819d0836191c4529206a56b1e3495652b38c620fc2958c425034a1f3c45552af8db21b7c34251f5846209ea8bfd2ad08061f2431887fd0d4a45fc8fa8812a55b1f2431884030ff54aae35292a98dde1a1294aca91036e4a545d489a91356207c5d687a10f7a1b5436d9161086a204294ac8251032269c54989a5251e2eac0f187a108562b943de8b8102c21b8436a86db033a054c94a807316ee106c1c8911f24594a9e20692a58646119a113c16108621eb41138815170606740e380dd0e7a2e7a951c31700e604325bec0dd16fa147a950c6e10f794a7e3708152a53b078c574529b8be213e294cc29b07a14a5e06e81c6a52b10c48b08810a527235c23f4a2b833a28aa948c1f114612a2e272862f0a2606bc5454a91a5222a442ea8ba2a52317442e68a92a51f07c4516522b974a20945d1494b80e6252a445c8dd110906de91581b70bca222c0db81ef24554a3639b87310d094a2e3538490a513162447584faa50f1f144655113a226071a942c6ab09194a0e0b6809ca5031f5440b527f893614b293ec08d02da467a93dc1eb012a063a93cc79f0eed49de024848ea4eb171c0c9527381a200b2938c0490d56124a937c0dd039503c60ee80ed81da03c4016526d8c5e44b40e1494189322502935c7a10f7949a64528646a4cf1f24932c7a1101d498e2d885c50329498636e8684a4bf1abc8c2525d8aa2191a92ac0dd0209491630985cd0c8e245442b8104a47b23d448852198b1644ac4868646a22716a428e4b9389a2135c3508b8d809246125c5c155031d2e2620d8b87833a48b20c8c16d03212df62f881c696e7126c2ba4ae18e721ccc24a4a8d8dde1c9253ec5d914f9237e2e18534836f06dc46f83c1245520de23e8619106e162a515c41f240d26860248490928b02ac06a486f89320374437925491bf06dc443894490df2384258479b8bc21942324c043013506de4d081e524c2237c91e89a10c9619243cd8b8d163e1e2c0db8b2724ba1fea3cdca8d15c249149308b8911be48f44d086490c7a14dc51585d10c3221bc5c3807508fa2e2c2dc879b0f4a1e845b98b9308422e3c5be819d0f8e444c439842311c225342598749100d2e3e0d283f70f9e497a5c5ca8d248a28ac03a85d1247a192c29b921890df49845c48a8d02c248f44d0864b0a6e4914515886f0ac61b845c587bd09ba03743d287a116e62e4c210872f171d49864d081e5247a26842b48b870abe2e2c24c8a8d0bae4914515807511be) (ReplayFast.packedGroup 6 0x1d646904ad78c7e19043a391cd1a49283e0888cde91474c3c58540c38572030a165c4211655056631f863d1442151451240c3a672085c30186010c7a0b3416582c1268a030c6c08159141e228c1e98d7907522cfa507c6430c7a2b6c31f8b610236289406e8c9701564d0a0acc2cd0582030c6cb82cb1b024d1499c82170c7e180432185f502b2283c1a888a30ffe367c08d87eb15ba289c06e8b62941f360431f86030c020f4c6bc83a925722cf450d8123019a363c29d8b3a914731946cb8d810c0217042fa85af069e0d4466087ff1b3e35f40ca87eb1431056616682c10186365c1658d81268a4ce410b829f0c7e18f42e086430b5e325c08880ab01ee014402d80651a5a283c9a9889f02b22b5c1b382251112458c451890482b319040ac8b42913f180c300863d0b82190c2d783d3257e227a56bcd810c06180456b840d074610841e88b2a95af31946c086010b8217d42d78b350752206c6bc834f1afa06543fe8cc1143305fc5434a0f8582325c05586430c7e044407b805b0596085c5078ad7165e2864069816708424d040e685992292288c6d3c90b08452cbe6c0863d0b82190c2d78b5f1436228e20f83a91b0a35e4216889f869e06540fc40c385820b2c1669339042e227c06188a315ae2cbc6d38a1896bf180c3009356965f2b5c507863f02ce10840e68875229223d448580d316be2cbc5104b5f965e287c9a0861509ba191c2cf851c965f048c0888caf0ebe329a56bc63f0c822d945148123019a04448938b5e941f18fc3218ad9141e048c0668111224e2b5a50cc63f14322cc409180cd02222cbc893c53b194d228e06182170c7a032451240c3913e4d1416082cb059a085c31e88a3018606740ac841f039621e44a7881f224e2ccc300863d0bea1ff45b5881d12da2d32893c63f0c7a2d843e3879d0e5e201a6d3c6010bea208c40d87fd12da2d3a0acc19d0c7e190431e85c10b5e2db45b28547224e2cdc0ac890b122a452442b81cb038e04141d183af02c201bc6d38a89069e06520acc6410c7a2db430085f508462da49a785d515121e4c0ac51278c8218f45b6863f16ca151c2e085af171221d48a4885512160414037842316d24d6c2ea912715114d6e320863d16da18fc5b285470c0217d49a7c6470c2e1ff45b744238b9a108a061c2cb042e18fc30186010c8218f42fa85af01862db45b28b430a8e0f4c1e8833b069e0d442068b371d6a059c9a78b6881870b2c10b86030c0216fc31e85af01862cfc1e9935986a21ee2061c0f905960b3410b821f040618fc30186010b7e18f42e08b35081a10841e88b3d13262cac2a3838707160cf411a802d0156030c2ba8ca6a6af0cec1e94b35966a4d5c40d8b40a6af18042fa87fc966b18fc30186010bea16bc1e9833b069e0d443ff8eb510362d8c59a8b670a8e059c9a7c5cd084622940e648a3842e0b341659352913f4d1416582cd2672085c44f811b11464d3c9a9c6430c7a2b6c3208adf0c0217d440d87fd15b94d3e31f86010c8218f42fa80dd16ca2d8440d87fd16c54ae631f864315a2037459e48a385960b34320863d145228949a988231439227e9a280a505960b3499c829f269e112c9ab80f925720c6c32e86e90dd6228c44f8de51c4246548b6914f051235141d182f51bed4d5e99c9345269e0b2c16682170c7e18f49a980ff01f60f849aac0d30ae94d4e22580a5053e180c30092b906364afc32e86e90dd6228c50d8de5232a0e8c8a7933da67a37da9a8ca29144a206c513534f8c7a170432185af019207e49a6c15503294d169a2933ea6970dac59a5345842e18fc31e80d3019202fc9a293498aea35929a3c90111214d1631f8643268203fc0808c9318c24d0e02d80f6a68318fc31e8a25144214ec50f533f85720b046a7533d9c420bd46a2533b814a4ae695c831aa6730b341608cfb0eba33a299bd1e905194cce9998dc71afa095c68553358bd61ef2999d3331b26096c684533384a6098468e53318982460295cd2b9051930762a78c1ca65f14f42a08c1e983b15142aa8c1ca65b1bbc39053298bba18a43c58b268b3713143508043092505662f5815922224ca42cd52898b9e4a2209bc69d0d4a1ed2059c137016600b2995c6dd0f754ca63d2816f0f760654993c0430d4213142484fab8dea1aa415d87249f4f3eac7b887591f4d4c960f68468a033055c2cb4e55a0323f947dc824d1ca9406680c824104b2398a80cce8f04864062991c6290c5a46127d8c6a70d561fe272dce5b04ae092c1318e489cb73ec412e82451cb53ec67d88e4ca6434c8482c8fef0542421a990d32105460ab47e453219fb20a9c820531f894a11fa98ec365263704e41a35319823e15d298bc24504963f4298ac7c9118d4c4e2858574a123062c04c50818042008c8d64fd39fa642047fc82b11fd1420615682af21993f4e7e9909105664202988c6a904454c3e1948466a61b45b4145530ba6160ebc1d09058a617432c1d49062a613043442b891483af079c0eb530797124ac62e692b0a60b157c326530382fe0432980c2a91df93ec61288fb0a5ff147c97ec5ed0c8d4bee20187f8a5f3204c40a87ab22c14bde3158b26a5eb17ec2fe83d0a5e708cc36644e989d200b2978c6f309d54bbe02280490b2d05c634e827e81cb46b440a40e3833e03940b880e303b14bb68b091b79022)) (q (ReplayFast.packedGroup 6 0x18f42b743b180de18fc2de863d0b5e1294268850b0aea03e4091811500fe014c64540a3853e1b9c01d869b0e06028c3a683b081470a7c3a988330a16033431f86431aca31ec3759151051a329c0519342906718fc31e86430ea615bc6b28c7b0dd645441468ca701461c46087934287631b9c252848108fe15ec30c86330e221bac8a8828b051a002405480a7224e1d4c27c88e911960ec41d68dd519420bcc69a471198c235a426588fc8dcf20cc3758d608cb700bc024850f0d4e469c248865b0e9a1b9a017c20d005e083a373c6a70092143c2488b3d0dd6469c43d888122da217c14680030dce0574388465b8e9a2cf437580330cb647a4106465b80660834440888310be21243a6865b167b35a425f88fd8ea6359232dc4a50b0a0a3432d800900fe04040ae8cd5097e3342419cd611bb24544146910d194a00246f7912705e634e2373c0490a1e469c24885850cb631842628d688cb70a340068148805f1a64347869b0cb61964343802f0006001401980370dce0a3444b88a9106637646668e0706a636b41d483369067143c2488711106638749938c868e23314c2628cd48dcf358465e8d750a1e164c47e43218e223852165c6e7056a0b143738cd910f645b4165829f06422d8c59e92011766328c1728df897670b8c1708cb0967b2cf45774b639aba0b8c6b84b3d853e029414686e905924cf2190ccd910f645b48cb829f06421bac8a8828d0012449c577caef05c20b6c6474aef99460b7469b46e785960b14061829f1b0a2bbc1688d4f0dce21ec8cb916d167a366c17a82f91a5a480464b4b3d8dd645441468c9700120bcc8938d2c95df0b2c6c282c5053e0afc6cb8695041e21ec8cb82ed05ce0bbc64b8d2d1b360b3e02b91268597180c300840d257a0b3c15a82ca9307015c11242cb859e0b1414f82bf1b2e1a54107887b232e0b2c696898306da35f24c1c861044a1adc02b8d9b05e2325a451c63f0c82190c57742cb857e365c05782070c7e190432182eb05d2366c64b82cb130608bc59e88a315df2d8c587841d15dd2d8e31f8641083e106c5e748a38c8214646c788a3083e106c06e8ce9024628e2451c40d0c82190c3978af5081e228a59ec6410c862cf44028afc967b19046748b3d16c60374519842114852d8e31f864117d210845d94b3d82461d146c749838c7e2d8c4c192b9167a286c28c8ce90246363a4c1cd810c7e19041d08d79067a260c20f8b65133e037401680c71451260e321898325d12d8e11d86c10e82364a567c41f159d0b2e6cb8d810c7e180432085f5003e08d411882cb074235e41a3876f1b3e1ffc3f58b6f0e5e2d8a165c6410c862b441658b42859f0b14061829f059e36041688d4f07461b9c43d919722da44346cd828b0512197400480a50452325c17b8d2c8dcf07ec2de85bf0b8216bc108820d226e44fc01b8d9f0a1e20cc66042cf858a1b9c1674cd983f60a7c108820d041e00cc01b868f0d321a549a282c90e211b9e14f86410c860c7418f83210dce21ec107869526720e8c56bcb3915a2283e20c8b428e23320466c8e251c06164c2cd46e78dd6465c8b69151221a0a34650800905ba449c69a432186420a7c31f863d1ab20b246b686950dce083c44289290fce1c44276874526910b3e162829f141e2b5c1678d690d1e083c43d919705ca324c16f8b351a514c3602b8228859f0a7c98680d724020b7c16482cf0dd23512986d30d05920b9465753458592385299cc2c91bc94c3614f87030dd20b7c17282ce95af0a7c6b88e191bd20b2434783a31c42083c374930c941f0b1414f8ad71ae237a416483a31c421ba434a8a0ea61b4c3443d4ad7853e18fc32086bb15ba1cfc16f82e50dca0b3c6b68d2919261a5402b820f10f6465c112836d1aa90b3e1678caf19421a541d18a0f851647a410742cf814a48041468d45112e1a548aa820e858b030c301860115ae34141678a0f1a4a4ce4684831d058a0c8417182e51a1e0f446898c8d07464ae450d533995ba0c1c9ab4add8d7618fc32086ef0e7d283e682863f0c0618043208add1a26283c684831d058a343c1e883a316861cbc59e4a0f8e5a18fc321830706020bf40558065141e03da56ec29f1a0a2b743a88d0895bb0b6c56e86b71a01449e35b8228859f03240618d1d269e0b3c061863d0c864ce2167d12715ae030c31f86410c7a4d149a982cf0e064d6c5b68b651452151c9aa8d1aa6b70c749abc40505a14d4e68e934f863e4d3a9a2c0c31a3a0c846848759268a0b3a893c0c31a3a2b5c8938d2105924d3e3b18d088e2f1c5c342534583ee337a167c0c3059e348299cc1f919bd0b3e1648d09059e343c31f863d0b82190c2d78d0b08ae033c06480bf01a64ce45698b4d169228745a3853b01ba337c68d8c8d03f206d42b880f7011e065299ccd091a1e342c22b8d1d0c7e18f4321827d050a08c407b8c8d19be07e40c5809706ca15c43528d1b092203fc99c8d14a68302ac07b5339894e2912893cd1d0e06449c2028d0ea24f341414f86030c020f54168831d063e4ce41e88d13224e0e8c59c533985c62b743598d24a24f0f5468286030c02190c1e88d13074610645684add85b60b8c1708d011a4a32348a7918b22a12b5e06182bf056a3484684829715ae2b7259dc0c903f12b7615f8d1d056a2b746844b3580ae2cbe35a822895bb) (q (ReplayFast.packedGroup 6 0xe2448f8d7905ce0bd464b8d4f1b360f7e1ef83a917ba206c5f048018c82190c63e8d811b0a35f46c98449049e09941b38d2d18ca0bcc17382f506ea062c64b8d4f1b3635e44008cc098fb19043218c7d03162d7c224836725720bcc17382f506ea37c466382611bc236cc6b48cd5100232aa663cdbb198e32746aa8da3100304cc8a883a910020cc295cd2b91a62092c6e352b9848e09846a04b5f9b7a09846f9489f880a180c30085bf0b5e0a4c1e98b5f06a21eec30084050c060a4c1e98b5f069e0d44110821f26720d041a18209005e08f42fa82cd0ffe070c05f80c91676227c9a292b9005a1a1435d9318a68b19c433d802d011e1b8a6eccdd919d14ae6320863d13be276c40d89d296bf1804202860305260f4c1a1820916be0e7c017823d053e16fc2d7933305a2389495c869d268a1b0411d801300461a1437287b90f26469c59d8d1519be1a6c01d91e110f645b41458d4f04aa31829a2c711268908e633a823900594d1656e931905fe4cf6360823aa6731804202860305260f4c2df85af18a62cec9ac92b8a633017c02d82fea5731804202860305260f4c5af802f047a16fc2e085af26663894360823b00be06541a987b88cb710143018601081a4af4202865b197a10342df85c125720e2c1c38205046a0cf406792e9817e00b295cc6410c8626d44ef841f131144fe582847d15fd34562de85bf0b8216bc68a913f04a637028f4ca150822290a8bec0dd191532f63208643197a45f447e82cb85962c2a8beccbd0c82190c5768bc3226f107c5d7510da2a2225c8aa89029c4b38846be8d09048234b2710ce211a02094c6984e21848e08fc6854e1d9a6e31d4705c6c11c0f017c11d4e038dd20a3265cccc7048e32e26f8ce1904c237326f6d17d07c50f7e8a88899118a0f7c1d183a91b0a0dd46bc4dd999c2091c6754dd18b7e17041c54d4b9ba2091c6a54c7d9bda376463e4ded84c6097c6e34db79032190431e88271b6d3766130826318dd2cee31e8643167522ae3018601115536de4128c189b5b36b46f687e31bc935d66ba82470fce372a6d6c7e70fca38926bac7e71b2d35b618f84669ac317d42d7834f06a23ad269ed1e7059d196e32d8d81089a35f266cc72f0a8a33f40968e0e99a308cc13e4ccd8ed61dea65ec643197a2bae20c841708262baa65ec6410c8632f45dc841115e932f63208643081e105457e4ca591821f941f14c8788b2116c6be4c818c7a190c0aa81f898f70a4c1e94c5d99de11646754c5399de33a422b8cea989f008c3424b639b7611746c04ad78c82190c56b86410c862d8c5698bb3883e2d425b1c6410c86104459ec41315bd247e2df86410b82190c22482f3071123f6210841d15ed232e320863d16d620745b64833969e20945a6432180aa449a165c41b17c10b1622482db071105661b68860805f101401740c3814a0a32051c82b1042209c625402f81860b14165802f06420a7c019820d10f6465c8b6887d1142056415f80a28763015411540a387620c6c22d80a2876303ec1d882f10eba38821d8c83319610566037830703f60a7c16888fd1196247c56e827f02b21bbc56e863f0c8218f439f86b10762241c3b28d3d0a163384091857482b32b74037863f0b7a18f42d78b6302b20334088811509ae33dc60e932f16c105660ac8b3c96c703e40808b3d8c8618fc05580f700a21bbc320863d0e7e1ac41148d3d0a164b8248fc63f0c8218f43218de91a8e0154112822906ce1974145839f074637e4224844b063603e40808bb2919718fc32188cb0156019407b80f905ee0bcc18d8de9089e37e2465c6410c86232c6f48cb101f6247c18d839f07520e8c2258db71bf20dd422448fd9ab235c456e8d69120e34a417a82f71aba324c22780fb06350c8601782cb060e0b14061832105a20a7c59e8d71190623f414f8711196248046a3803d0c7e18f45b18e190eca2ece9898e0e96c7017c138809d0996383c07f81588e2318fc3218710967b18fc3218add167a35a463e8b630e2232aa5b1cadd2402232c6a04b3d8d1e083c43d916d167a31846398b63189e480448f8c5d07460bd463a4b638c7a1d94003850b022a4b8259ec63f0c86232c5b18b3d0e2302ac3884b638c7e18f42859318967b1d946b28ca7240234f2465c6ef0c7e1904363873e86430afc01782cb058a0a7c465832110f6465c4198c8311fb046c67e48cb853e18fc31e832110f6465c4198c831c421d643af8e191c1e132c2bb48338c7e190437d82eb0e7e0bc435886bb07621d64657930d1a890ec66a0930d1955028e31f86411bca37a43ac86fb0e7e1aec6f0402f85960b1401782bf01460ec43a3883319010ec61d8874719010c860fd8211041a083c89b80370d1e1a5419043b1823e0ec2419c63f0c7a1d1c3a683b10aee132c70a46e7836a0d7232dc44f08a636ea051c2bf01460ec63a987471c15028e14f8033041a220c42482bf0146129406983b101f2045403f874700a632ba1d8c63f0c7a15d2051c0d3106500be16282cb060e030c14f82d1005e21ec441919722da236c424865b0dce1a6c01d80a30762232c25488fd0a1620ca47ecd651bba1bac8a8910d051a329c6f88009224e0bcc69e48cb8c7e190c23f84ed1066232c07c80fb0202329c05580f700a201948938d3c919701fc3a980091aca1bac14648338c7e) (ReplayFast.packedGroup 6 0xb4c6b84a3f864e103431f863d083e108451f8be5176a1cbc06e8dd105be0b7465842c5881a00bc31f86030c02190431e828707a232ac1628327159e0e8c5988cd917e228fc5f28b81084203745da8cc1191933663018601081a0a1c1e88acf074616fc32085af103e20948fd8bf299ab207c5c24ccb854e0aac66f8ad719f5331e31f863d2625330616e8dd09663190431e864315fa207c57d4acf9662328416283270c7e190431e8dbb159e2cac9718c738b7e19042d78c7301ba20948fd8a6e98e718fc2df86410b5e20948fd8c42965716fc320863d0c8616bc58a8af7904a47ec58b4acf8c061804206828707a232ac56782df100a37a256cc63f0c861cbc56c4acf881a00bc3218dd11a6a0db457b8acf16552cc63018601081a0a1c1e88cab005e18fc32082e505ba37a46e88d351b760db457b8b370e5e2cc257bc24d0482093c6398d0f16023782162c6030c02103414383d10b7e170465e838b005e062c0db86030c02103414383d119560b7c16e8c8d15ee0e8c6f482c5100a32e631f86410c862c2c60780dd14a10b1631f864119720b146074cb98c7e190c20f872f16052bde31f86410c7a190c5f08af717ba2f6406e8cd91475323665082a70556323456b8cae995710342df85c10646478c65e4c9788c633f262ec27504450b1628c8cef025a37720c5c2c503163172627c2d307a1062e1628c4f0315321e17a828298fb082410383d2989f0484627802f08960cb2162c3ef058931663808684920f07f44834337a3ce084a15ec2bd066d2d7e5af83ce98a70474915480180be02621a5c2a11a1d0b161a582c510020c946278c5c919733bc6458ce119ca232c66f4c4f889616fc31e85c10c8616bc64081f9032a09e43de48cb854e4802400c34b03150b161a582c503150dd66f28d81055e343a162c44b10020b141ba834b119600bc22586010bea1fec1a98c590c0617d40e14375889620041a585bf0b5e31f462982c505b60dd462783510f750dd6400844b069631f462982c5081a00bc8b9837498fb0d2c0c5844b005e3166090832c989f313c62c8d1d0482350262cc24f04b63402627cd311b8e0914685480186962002539ca731bee24946ae82a71a262b5e023931094e70aac1598d5d1a2602bc14e80470cd2088a3b9c77319bd196e32d82128ee733a41508ce4869716fc2d78773037233ac0dc834b0896117467882c519d10dd6320864319e2337c675844904820dd4670434b889616fc2e0840d197a0e2c1c3822f06962b5c6278a73072606e46754c4f8b8216bc0dc819294e71904539841908222aa2539c6410c8629cc2098a7a96c7190432185f50b5e47fc1f8844891971904465882310522dba5afc2d507a52cee0ce920696031a8c13b89878082088a48fc2711c150b162df86410b82190c162489f90b62112400c8011baa11646de480188a211546dd465b9092220a1efc6710e490a5613c832c805f00bc18f829504720a54017831f1b6e190431e88211056312a14ac02f080a18042fa8294867b337c670824119d50a5616487fc847336dc320863d182e207c60d408f852e0a5411c8c4f047500be2df85af0f7a196c101808f0b7e16bc017823d0c0217fc400842d067a1b0417382f50476008c166870109861ee219ec3df1a5a023c400842d1afa196c2df85af0f720d446bc836b005e101419e808f23f6180430192bf059a4cfc6ba83a9176d0f7e32d82cd07bd046631f863d099604642bb43df805e1d741ef4801811e1014233465b811e1014017823d26663894360865b00be25b411d465b8cb62004684825918c9200612f825318b1196e6be8d0b04aa31ba2b8c4cb01390f7e6e582471a890cf611e8d811b76098412f82471bc231cc7058d34811f227c32186410cb615c46c28449080a36040478c53005e0a7c31e833d1c4a0b9c17982f506ea353c64b8d9b07be35e22b8c89f0cb600bc400833d0ae1200632086430892247c5af433d880a023c629865b10020cf46784801811e3764017433d8b7e16bc11b82e705ea1ee410186010bfe0cf426182cd0e0115c6202889f0cb600bc9998e25123e15c417382f305ea0dd4168835f0d4a1e4c4c3835d008a469c4008d14930f1d44692480184a61a6c01d8dbb1aaa32746d183a9235d15c66de82531a25023e0478b3a867b190431e85af1955023e202808f0317321c5b1408f805e196c44f829f080a200448f85c10b5e0cf49a686430c7e2c0c31e8b071312261c30185f50b5e062c0b9811b142600f4069854725d24c9c580808f0b2e15c489f8dfe923f08f43208643089231f46c2433d853e00bc202865b113e200411e86410c86247c19e844918fb36f4123825f1c390cf601785bf0b8232e4104833d18fa36f41c5825304be08d46898c75043e35841a8834f25d2166c4e78dfb1996161c6f74cb98b8216bc9a685c10b7e0e2411a8205080a180c320863d0b5e062c1ae8173043e4ba4655c9df13a6206c8ff89da98fb00bc2e085af06ea38846b08351069e352c0ca8cb90b3633042c38cab0e2231f2660cdc1048e34e2655c63f1812037408d8a4a98fb323c1238c9c923f0a7c01784050cb6227c400863f0c82170432185af1b023614224891f06ea38946b08351069e367c0ca8cc10b3636242c38c090236292c38880dd192d247e32186411b0a11242df863d0b82))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8432089f9003615fc0158477004603e42cc83fb15de0ca44cc8099062e2bdc4f085e70b9205ec2188d6c93c326644f086e30da20c7c73d43298f420ca4370809b15ee10d498743298f7a179c04d832915ef089c391870907b23a7a194c21706520a12577c07500e627844cc89f18bce4a824f3c47526521e344f886310812251c3fd87f913721f244fe882113a6078c0f881ed0f6e262c4af897b02c228ac2e8887110e644ac43489e715ee04fc0c0806f00ea2bba57bc01b00560d841b28347044609d44b649e7881211d499489f10f1a1c7c4f38af7027e0b341b24af78c32174423a858b030211f40378aef80e6278491f899888c31a1423089d31042209c4fe8e3713f12b3e3c691f288c31a145678aef15ee118456c4af7805611a458189fd103227e418f8af6960710ac218834695ef11a4015878d0ff21c9431683f1085a0d1a577c685159e2b64230831f064610d446889fd0f1a20644fc4ae38f1a0d7c16187f895b30fec2344acf8d0a11bc236843513fa206420189f894e7272423e89ce925702bc4954a3fa65a1c84378880e946f159c0f98652946b187c2cb4a218b26124a465c43f164522ae36b926091471aec37b8684831708e408c846f0316046411c85f583da11ba0c5c02f0bea062c2df85af1722089a319c4930a2517d611c8119067a0d2c28dc3a708cd0d2e28d834b1ab20ab4682434b85460d2a28dcd811a120a9c6a743a7884e24921bac013003a035219ec375067a0ab41598d96867b34241588d20858b0c4c50e412f80921a9c8d3411982320c9c11c4119858a046417182db031600bc321812f1a8e0cf46e68b0d19fa118c569433d82320b8c0978c970c6504be162811905aa04bc017833d08c618fc31e83a70a350cf6321818b0c6600bc162833d0c0217d402382230d521ab43ff8dad161118ce017811905aa0b84162818b036e18cc19e812f0c7e180431e85f511460374605804704461aa435687ff10363032451c12f023218f40c58a4d10362d8c527433d82320b8416a82db0472118c46581190472118c16d833c8c67323464942c5864608e208cc1190473062c30085f523a608e208cc12f023200bc31f8643064618cc6de88a3058a34dc16f82d31bf222ac3978ae29147054c56c88ab05b237e2319c323064e0464097802f0c6622ac16c82d705a637e46518d37114618fc31e8a2101ba207c5b04a218e5e2882455cdd50c0618041e88a728c670c8c01781530c66228e1628dbc8c6718fc31e8d3705be37e428dc72f103e2e72097c119005e180c30086410c7a04bc19383230a3637546de863311460f44539815317560b146398aee914736f41918327005e190431e82d705a6328c69b8c73058a2db2319cdd50c061804320864315be2ba41628a73189e34da28dc12f06460c9c017863f0c82118c16a82e11656146c6498c8d146245f45d0451b805e190431e8c7317560e9e6778ccb19c90e9606e8ade858b093c120824d1be6344c5808c74825f04640c5812f058a0b546518cb9024233c2162c12f005e062c0db83a51972324c1628c8c874b190431f8c0f0c7a146c60c42c58c8218fc607863d18320c945288cb90a8e328465382ab198e32ba097c02f031606dc08c86030c0219042fa82e105ae35746ea83d1054e2f8468983a907b236a460d83510ff504660c586030c0216fc2e0840d058a046409783a5074e0b5c1e8838b19790e9e0c58641023218fc0978c0f0c7a30643218b0b058a0c1c01785f50b5e0e9c31988a314a2151c5988ca7190202bc08488551222108c60a92ef0b2e141c06a48a38c66048464546338316046409786410c7e303c31e8c191972146e2a28121024a33da1d3c18b058a04640978c931972048467243a58c8218fc60782df05ba0b4c6498d7119721464672812d1ac904be162812f023210340c5863f0c06180432183a516060e9c65e8aed07a20b6414c851b14ea18cc1928ad307221cbc6e646338c8618f40fc8a3e8a370554321863d03162c1c31f8b03060e00bc2e085af032a064c0378127142600f42a3810d01aa21544888423160a1e4c88843a7881a37421d2c119081a062c2df85c1071610343018601197a0f4416c82d70c7a10845df863f177a1cbc2a28cfd1962383c06e812d1469046651b881f023104be16f82d3100a35c208cc8ab146e0c9c162802f0c7e18cc32086430b5e046416f82dd05a635646268d71192631cc57e8b0f15d20e941d383d90a36146458b812f1622184c41a890d08450466193840d0c82374457b88a31472151c56783230c820b5c6b28d551a520db459b824d049e318408c8d689473290c20d8a38966345f416b8ce4914718fc32088a317d122ae51b8b3111562bde2df86410c8616bc57b48ab9662180c300840d07a20b4c16b88ab146e0c9c567c5bf0c8216bc567882523f62f52567cc73159d2cc640f8a36961b0934120824f190634945808e18947f33ac1b68ce0946f0c9c162840d0c7e180c300863d0c8628fc45583d105b20b5c1698b31146e2c34578872f1a8e0db46e64a378c7e18f42108bcb146e1cbc06e8cb0966318fc320863d0c862c545368c4117a60374567cc8f06da327251fc327081a18fc320863d0c8628fc58a8a6d259231045e980dd1ba20b741698c92947f103431f863d0c8628fc57d8b0d083a1cbc5788dd105be) (ReplayFast.packedGroup 6 0x16dc3084fbd89ca0a6c3804a398ad628e27dcd1d516f93e1e687832c9da7108489b43f387e6070a64dcdc31af603fc64d4ecd857235d2477c29f24ad13e62a988ef09f137ee2f08dfa9d6b1bfc2754e8581b620b243fc87f1711399e06e81089cc716e44074b1b8bb22c6a72dc5e10936158c2684e4788ee4702712c54d021923be084885711dd38863e783d107ea0a6c392466b8bb24bbc3354e1d817e250a27cc5530e1613e270cd14d0211383e18e81b69a130c746844e0b86260432694d28d101d14fe31d853e8b471eb4407453f89ba037429f8d29038e168c6ffc83510e137ee2b1864c9bf313740424d09845e34226fbc83b111d37ce3028534858f0b1c11d4b0d8cfe19ec23c8b0c9be309cc8c44a07950601dc5034def809e497a6f0c853021537661868f6e93c31a944f04dd5a63a0d7a6e8c62b0b3a456c6be89a09b9b19bc33e87249b97439c85082ad201519ae2ec8b1b247628d22f6c1b10c2113ee33592ce89ef13dc2f684fa9b8f371c20f841b17a5371e5f88421176937060ce87c5076936f625f91fc9b7706943ea83d09b6f1db43ed4a398ace13aa519ca39083e10845194db380b602626d4cda91f0d36b616687269b533bf40bf8e469b4708d41c54d9f856a35d25c6c6ab17190de60b0929686ef0de41bb85c89b2f1eb440a4d9385921c9a2d7c5af0c2136163208a8f015e18443e9829c9afb1a94353859c9af319ac33c8720954b0f645524cab8c7632aa24fc49f09ad35d605780d49a5b18ac8ad8d2c8947128c29a4d698f921ff2081c85502053586079802c978f12743664bb1976228ac5e34d5d8b6645720b9c1a102e5355619d83cb05720d726a7d29b240d352e52180dd17d1351e19d83cb06ba02bc02380d4826b067c88a81d9015604d25b9c4d516e6134a6a2c1ed171535061368d3980be027269bc5310a6a126c2bc4d31846e4582696d1810b39177e101835c82af177c0ab45db82fe0412244c5db09112ee618a8319144d2bd620a841117712bae5758af515f934a626e80dd038e268c28e4d2590a60432690c3150622054a63dc40b034a1f3c63d4d1d8872461a2cbc6250bb2165a5d0cae9174203745184d159fb613848214d0f887e1f546874d139b2a384c3a68e1e9a1f06941f992bc9a173b8c76682a71da5342610b827a9a0b341483290ab07524332682cd0520b60e848244d05875e0e8c85440c788ee15fc2e440bd817a031c016481785be0b6c40b41918b6a0642680c2d505a60e2a67ec341027b05a409e4cfba1063f54159909499e316b42dd819299d716cc93a4ce182da01b266cc209040a0e22665d083211a161c78a4af588222bd2660c4d709a21a848c24cbd80b632e601e809c996310bc31585df02ae1aac9778490995f068410483470cfe44b264ecc9d19361722530c5530a9e14f453040858af6186441a4083810600040424cab833a4a1a653c4430f5a05bc8f14ca386ca0d743b78346994303bc8944c9785320a4c06a415782ae4562649c4090ff9323e2b2924e991b1894646453381d61cf42994c8d8bb2057475a41758c324b0a09ac175026a00b257ac40f08262bd241bc5cf106d278637a89e0852b04ac14a48fd882e23f2645c545265d320e01f909089c30a84965447388e61382640c3fd17c928de3128a3694431aac5104c5384da314a63ac6212609075e0b581d698e7178c8f5421183f60842630c5cd0c264862626c625189928d62ec8a3489d314cc29884a309d1313e0cf81df038531360f99144835306a432187cf0c5a18422cbc15d0b2d113e742844d089e3d8a620c1e1033e4b625f2c78d0ff12f2e83590970546436a195c1f106552e462ee92f6885f18ac2174b6388ea11e49064b318bb2187c5934b2b88f211dc2b380eb0a5d0cae19583f987f211ba588c2e308d124264848e6704a209747de4b0d8fb61842582c63f13712c0e139822295c7183c3fe49099d7240dc12190068653396c19489091f72095473149f5863e25b21b7c07306dd27ce3078e7887870f0c30849bd8a9a4a224dcc63108f215fc4dc458d883e49ba217c5df20310ca672d8e7b1fb2090c80940958d0a0ca4412882b103e02542178e3713bd10be342858d256a10bc4fa49ad8bd647fa468c27511a110be3c687b707fa251c4d689bd13224b9c0f1842f263611bc1af8ae313d309d48b949bd8f1a0ff431887fb0c02251c4e0819d0f1a1edc1fe8423121645245c489b123fe2bdc2f389810dc64a9c90349ad8ab6153c4b380cb13d1163623a9328812b276c50187a1077227cc04a85b50bce278c2aa858d22ca263a2c6c42b137a1e84211890b086a452440a8b89135a0e1c1c5822f05be1b8c8c18466812b27cc21589bd0c821e842bf802b08ee008c2e491eb0ef22c0c4c78b05012a05ec2188ad8812b184c2e68af7135a2e2443891492256242c2c68647027e15542ad818f13c602544b14b05931e057c4f9842b137a19043d0802b00462c140bd843103e220544b1872d0ab6108c485873d229247545be89ec960b07dc57b8963135a156c9834b03886e078c56c4af78bd615fc23b87a502de1722230d2b103910ca6342832908c12bbe31889b893cf05dc1c549e1856e1c924dcc7cf034a1842194c9e713f2209c40c89d313fa07b44e9832903c6262a194c9d3065207c44af4329838a25ec4e9842b1372)) (q (ReplayFast.packedGroup 6 0x78407146278b9e20c22a3c6272292242c0c087a1038a191407c81f90baa151c2ad86470846185c2cc8c3a8a8f03742a391e28c4f06043d08161084a21ac313819d1676071c20680dd102a20443e888250bce1e844f589ed112a1b6c3de46278f42189a435c1810f42071432280f903f205842128627033a2e240e380dd0372156c32280f90aee20946118bcd00ea21aa313c55b0c4e20945f3462782c203740e381cd0bde1034759881512161cb47dc45d38c2e24d228ec8df102906060e2864501f207e40c0881f0a3a20942ad8acb0ba6189c2f38ac50846242c8a48b8923fe2a7a2e9c4030ab6174c8a4890b0846166456245d39576156c5c48a9f085a48f42338a89060e01dc91a8ac52612108a28ec81f0302071432280f903f2174c20188e30c4e26bc983855b2292242c43a88550bce17542118c3d01ba14748fe84970ea21d243a1810b00de01cc5b486e10646135c26a8505213526be2f38161033a2e240e380d701ba44948ff8bce91c7071432280f903f2174c40f8181089610942ad859911c621d48a488551216108c61380751c15238e2ad840302c2067407c862f0c8a2e2459d81c71762103406b80dd11c6138c640878d08ce1c4c38c87fb0f6e1f2c4d787a523fe16c42da88fb0a6926be4d889af0d0a228c250853491c715dc5e7886ba47a176e04f80068ba717540b0881f030206742ed859910d6071c8a4890b0ab6174a435c0d701ba449496145db903e06040e2864501f207e42ad85db00ea1664965890b122a452442b8b3b081a0fec95292b88bb7209461545d38846191c30b8c488b4f1b543da436f8ba60dba245c5a7100d0dbe2ab80dd25fd06060e2864501f207e4212881f155217540c08be30bce20945f984030ab6189c5f6861308464bf45f491250936157406b836f0bb50606212881f155217540b089bf1382071432280f903f2112c317855700ea20945f9840303022fb4211891510ae382a0c0cb1f0bba1e2c994813f0ff611ec2458181240621ac3d188e3243a1ed2983d12524b24b24982c2f908cd189e3c58626976301d40398bb1247a2d6291ac5dd26090dbe1b7806f246a2d0a97ec90b25fa10342ad80dd0c260dbc9528b429d0b036474253058f1645ba8a3c5b1228d4ba66db87db0eea0d8290cc82b103e294263ec1a50f9e0fdc63e862f0b7216fc3d1879f0c2226e488d84e5243143d687a90f30e8243c290cc4950ffd1096212862f07e1369e40f855b181e369c60a50ab8a8e369e97e8da68a3f0374855851e8be31cb42f84425919610922f8c811081a03742a392190b42167c8f285f124d1109621281ed25d14bfe24c851ca5fb151c2d452f79056304a977c82b18194ba641592bea5cf2ff44118c2aa50310fc9404b538f461ef2511ca2300ea2d4a971c23305054b6636a87bc8ac31cf42b04425884a0714322844b019607e2465c7a111954b3e4128ab2a57f207c4128c1a884b032c32281c503f210ac21252358dc2135a212c62f084a0fc46aac825103e2b2a212c1c50c8a07e41f58427254a4514317859907e2119c2128307257e355491a92cb904a207c2ad842318914b2689282e524b148d62cc85d5122a215c412881f0ab6382c5ea8075246935562ea85471aaa191c2118617103e3122961c825103e310a95fc825103e29ba95ec4e30945061e03981869297156c4a551118bba444295cc0d3021a0c5c1898152884b109419d83eb07960e0c16984669c17034c70582269aab245442b8d54a563361c30841878722061a91ac161121e21a40d2862f246a061c2ed839101ae2d948928b58a46b01bc0398b65133e2d6431f84e30bce496424d855d0e761cd426b86db1649176e0b0891510ae243c43485db030d0dbe2ea8161122a215c487886900e6176c1b745a9a3aa452406e81cd039616a491a527582c20732433c43924ea219a8aec56522b94a9e35482170e494a6e2d684ce9d9b011c7664d4fa292239c6a751bf8afe46fa944c5550ab6291282fd0e720be0a9484645df8412177a2b0c0eb0ac24a1e2718530a4ab217c46c4fd58b0616041a34e6789c63f5429a4d558a8e399a04bc097225d351e6aa8d46927b0a6449e43858c7e0e126b0c54724a903be0778d60a4ff143c3fc5275846e0c0a937c8d5123949864a1838a82e705440b94b7d96fa16a429045db8bb6060292ec075000d4966271855d24fd48fe3d387ab2236324a91ec42d254948ae03a810a8a3b21d48a488f512164bf428e5219901e2044396840d23fa072c2f785f10c8e48f428f520d8c2a4972592c68522722c92903c5ef0c8d444e06e9112a3c721d48a488f512164bfc39691e2a3fb21d48a488f512164bfa8f1c43510293746204879902ba37443fc40e7864a039a0ccc199039d47060d69259005946be1548f54a34f00cc8c3c695042528860268a20941f1abc24948a58822283a0d5c8a51675053e0a781aa95eb106457a5183882210645f1517d8f322c6a8b2c2490641114e22684531ec93e262278f88a2bb126c29951458412081c1e5513f9f62461289bc065047544a635386a5164d42ae47b8879038d42a63388722a123016c0164cfd82c2059c54e41ab835633f2824c50724ed410e8a6810a9c3338640e5458d833a163281bc69b23c14066312901387de06940e15007a21e13aa242c8950b4510be242842e9fab) (q (ReplayFast.packedGroup 6 0x29a603985d1223e2cea533d12d2355299612c824d1f69189e2a6847d0c4d292e24c854301ba49a24adc68522721e141a19278924f0e644938ca692b300c434584ab0b0e120493786d28fef00cc1d891e7221510a62148fff0d263fea214c69b0d2a43fa1f3c3e7084e4a92205c42903c611a20ebc42703ad079e0f38a65081610ec52541e7903e29a42058a4b104a4ad453341d787f64c9209ac15b026900fe21b81e702d6075c0ed91690b6600fa232c43303c61192205c40b10562992205c40b104e299a205c40b104229a2205cf8912b625643e492650c461e842f18ae10e6631e43fb840b026e1c9291fc217247b22ac13e522b8abe4a1a905c6252415487631285e32417079432852078bc649aa449c1ed23c6033c05f8892a3fb05ac8f1c155114d3e267c48a6923c6208452546bd8ff61edc3dc86bd2405478e7c48a690876207c5324ae38c622b8a8eac71f080d3e267c487c912b625645708e789f131f244ac895b0c6248fc8c94c598c460fc232cc5e30f421ed2229c5bb0b5a0652227c7910d3a1eda15ecf89089e114c7be42898f422052001c2890516000c00686590cc20af48f04a578afe1604302860718b124e634b893894474afc60c8819182d281e5038a2300f201cc52b4a07940e2ada8d1c6a10925030e37480c28cab45b448245e58bca19528d0c29f0e4924e62c391b112721e028bdc76b0266468a457c8af0f7e1f8c3bd51138566240a882c6e9051d01a6035823b00d2172269ecd3d04253ee63a887670eba441267ac03b055233d2705c5350ae5369e00e8015013935867b2823f1e8d33de00e8015013133d634a91e110f645b4374892299b3336401b803b1e39336677f80391fd532f66d9805b242a03da657c133028d329e3b583348d331a6401b8212987b1a3c10940b386d602ca61dc2410425002611480090519309e30781dc9847059c0e64c098bae45ea5f6c6150aa23aca5f5c1932506063a5f4c2a923951dfe09985870ed6051c8d0877e97cf051c92a848297c704cc0a24b7397622dcc2bc4bdb893a13525e7c02900360352013c027003203525e6c6310de21bcc30881b30ff52ec62f385e30af12e3e27385348167465c43683b10cbe0cd201fc1970326016c01f80b2826b06d409a4b7d8d1a241c57ac47f11aa2222575cf3505423d520acc24702b12b0637e829c953f100c0f686310f1a1fec30791aa93e733d467b8610939b10c43d685dd252926be312864c922317ac3dc48bd833e0762376cf411dde161c79b46178c621f3c1fb87fc880f101c5f245d3a3aa452488945578aae48aa2d4c62503ea19422cac1e522291636255847e88e703e4944855917f50ece314878b1191072e4f991aa838f067420881ca8303071c0c081ed07661654212855b0845109640f8c14876706040f692be838f071c07c890b22920ecc0f68425171216343d085d30be205bc23985a88be320945e045d3838e16343e4873d24c916a62f5816f0e7a329c2d28155197206522d2c0f3257916361d981ed121645242128b890bd64afc8ff881f178512160b787a519b110961d985eb03da244449781c7084a26d44d984850ab616342cfc82517bd16363d0862f0f92034c93281b70e5a1cc439b8313092a482a242c425076607b440f8be088e7449492c82f705f20e2a1dac7ad0e7a110c40a43b3830219140e280f903f2071c1b7c7a12575071e2ad882b06de071c2c685f103da13b424283b31216108c4d743b3833a1e848a488bd1712072c0e48bbd01b2057c2d2844322420e1c606832f0c2e1f1465583b507661bb41ec8472890b07b42069121104a3032217d16109090dbe21281c70be207b44158bd8838f20ac06e858d0f4217c42f581ed085e06740e385a90396242c1b7859f08461cb44078599139e27345fc85a193d61ef20e3c42f033a03742c687a10be207b42069121153e108c40a872d0b3e071c2d086470c2e1664609442f8be207b42128a9f08462f6c2ca842f17be174c5eb4a9f8b1a1e8449a890a93d71b6c36a9160935f30242ca842f181a174c5fb458d8be207b42c6882b135d11ce239889d051926be40f8c0e905320a420f8411181d20a65ec841917d116362f881ed084a20a42ca858d084626bc560882b1b4d26be5f6882317b5163606e85f10bd607b44858915229216a442b840d135e06745c4858d0822071c5e1815f0f4a0e2c1178b51062e042c037934c937f1cbc5f0482981ba17c40f689bf08462a7c56089eb06de2bac2178af5104620a46244af59826206c60a4aeba5ce206c4148bfe9583107c208859918292a7e4df842301ba17c40f68425153e16645f6841917b52a7e4f5836f153e10bc5f68bdb103a2faa54fcbe310364b9a4f5c1cd0396168490349bf8be207b448585a9135e104495f49af921616a4206891510ae17c42f581ed084a26bc0b787a5070e1ee41a9819500de35824d7caf51da62f822f8c55b030219140e280f903f24ad42a385f1104a2b022f8c1810f4226bc3e485f124c926be0c087a1126a242c21185470b322094561459f90ea47f447a859f0a4124d606e914923aa16a420688150e5a2df22a3c0f90c8a07140be81f903024ad40be81810c8a071407c81f90f424aec2a348e3834a32ba46fcaf515d505d62e7817490d7043c65e408f840a023a257c541095d20c63188b8e81c7) (ReplayFast.packedGroup 6 0x124c88891809443013c35784930b0a28841a88ef11ea200c40bf8133195e02cc42c4efd8f7e13347968ebf04ea3d6c1338f430d6a32f471d80550d123d4c11e803509563bf47aa88ed1ebe33361ad83511de23d440bf8133123b0204059884291db12ac34487eb12b21b4c778891d069e23b46668f509dfb38ec25580351b4f0d541ab8ef11ebe369c8d84ebf899a3cb414f8ebf22e63d6a75fccbd1c761334796829f22ae3d5c38184ab1d7e0d6c7af83551eaa3d4c3f582650ff22d5a75fccbd1c761334796829f22ae3d5c25580350f7e33947784da786ae3d7c2c38da699cb455c7ab869323123d7c2c391b111b224dc6d38f550fd61e023dfcf4f05623d540de84cd1e5a011c7a782b11eaa0d5c7af8691197a38ec778803119ca3d5c507858506923d447a981330ed605fc3df814699cb13347968f4f05623d541ab8f5f0d22161c6728da790720d247a84ce5806213347968f4f05623d541ab8f5f0d2246943878f53069205fc3bf8f50997b1334796829f16023d6c65e87591e9d32f62668f2d053e010457582730d5a1abc7af8f57023a369c04f80d502fa05542768ef11607469401c858719c916361708cbc899b0aa43818ce9099a00dc58144cd85521c0c6748b0304163ccc154858d1c760abc7a786950e0633a409f84cd10f62204441919710be236c7bd8efd04b63afc25282a90b1a38ec34a87030e161d5c23f8f5909823e6a75fc11d007a45ec1368f430d6a3afc04d805104513afe1368f430d6a00f40be808d235e02ac9868ebea35f0fbc5f181451ea204c40058209005a48bc33f8367068d45ee08e803d013a014402f8b2f1e853dee34a82a9055e3d3c2c68e3b04163ccc266888311b6047401e870304f23dec8bd85eb17d545ee154858d1c761a541058703094a1314265917b1eb213c423f4f7b807a0a7c04f8cf7094a131406a917b09da11fa266c11d007a084c61d823d04b63d0c7ad891f00be314c0b7809d099a064a490c4c11962026a2c6c20b1e660964381892122f600cc15482af1e9e1a5467491a710f62204441885f11b621247bd847f0b1a12947ad8b03234a3d7c34f834d1ea204cc0598f43163309bc58c4f7b84b200cc67481bd1ef605fc0a2814b001611f4040492185521c0c67491af124206f47bd817f1ea52486154870319d22c0c15486950e0601240198921042546be12c8f5292432204441885f109246bc252814b0b0a468c2478efd0a0e24828d7c0812337002c0a2517b9f363cda799cf3305523d4a8adcf2d1e7a0aac79a4f9b9f360aa47ab4f7ba6023bc277ecf5b05523e92696c6a119df0124248915b230933a667482b3235d33a67ae82a71f212c0e0de8ef095d701045814921895a3d62431c6d312420202394d3470da51c3638688630e5233a493582a315d533a6204877299cb49540a548cf894a026a3b9c29f0e4d1ca64318773053e1c346718f4f1e5a0ab47aa81bd038206cc7788037231e233c39486870d3a1a943538f5b1ebe3d5c12b858704262204441885f11b6052c8d8817d094a12ac9288e3a919f0ab42048f5490c7218c14f870d008e1aa406a8ce519c622b639387250c621f348874863853e011c06a870d15ae218c0de81bf119e0a8c6748ce71159233e14f8ad719da33bc456d10f0de24a9a431c29f008e03540d1870d23361c9a386c70d115a3d7415182a11f223cf40de80471dfa0d5c7d68d2d0692497c7bd8f9b02661dac34b8587007205243dfc8630f7e1df2456c2b1055e0a947968f55008e06f477883571a5a3d7c34883491ea222b4387925f1eae161c41c91a4915b3bc46968f5f16ba497c7ab470d9e9e3dbc15482ab1e5e3d9402381bd1de64a84456870d06920d5c7b08f731a5a233c5aec587007245ea456c1bd008e10241fd8349115a30147b08f6306d60e3c1c68f45157a2d74134818ea5430d5c3f18f72915b3bcc1a483571ec23dcc6968133194e22b446d91a5119f497c7b445e5919e117a0f7c1ef0bc949fe2f387a5254146ce01e809aa35749042e44e178932150c2904dd18e8e1d6470b4a679afe1fac6ce47998116487a3cbc6310f3205742ce840924fe37420e5c4090c6205548d991ab0396063c30781a10f2e00f43fe8ca314ce0b34046822296471e84591451da5b61472965c79322214b0e2f391ea880f446420352bf886a17ac94a52bd88be0efc05043c183e60f028fec0751812117408541df83be47f25b8c78d08121fe473c844f16e21eda95cc5e30f7134a60ae915889d71be427548a7886a11a20cbc5e70f4247ac3de87910f0a27ac69441918bce1ef2049c6a10f69021e2f580bb018a06440438093029a05a445341918322065a947c209040a0e0a941c81f10322daa2c6c68d0b19002635b86eb001149e616482c11ffd19768cb916d229e1974491526f8b7a16c42e285b7258e09e425d86e29dd7077c0ea4e2f9dd638bc2558ee8a4d73d3c7b282a71e5d470634e8720816f2a3c37a80b70539086e1428283043608c48e05269836e0ff43c68c81089e207c9478ae8a2d3089c2364d21862e291a162cd21036e0c3416243f3834a0fca8afc16d129132c6658848ea153199c854511f840a081c17f51178dc61e948af4f899f123f0e88b90d90e82436a7c4d0dd21c21d5c87244e19f124b34270903a9f133f447f882a51f852b862ee86290d79)))) (q (q (ReplayFast.packedGroup 6 0x65c0f4803f246a2e9a0f4c44b0b0a07661138403038310b42344197807e207c5bd403f9c6e1dec1a48355007e07040db403f935226ac3d0803f145e065c573843703d24b5c94a419783b226a44d585450aaa2e7c0cb8b9683b300fc517842b170626a44d585850846242c8a48b8916f210c42258363064e45a201fc7a10c2616142ad803f15ce108c485893525762e7a01fc7a1089626a44d58437007e4b5454a82270b423acc0ec846d172e245406b830710ae155a1a4c35506921dec3c6882b255a06da3bdc3551c6e2ea2387c023005605ec06345e5871e179460445a18f42179c2d0469194ca397a313c3fb08dd13360aa83fb0bbd0ec63d08289256e20421aac82506aa1f744d389a5038206dc1b1c7a1257d0d563ee835508861eb46cb928f038206dc41289a7139a4a5411385b511f611b21aac8250fba26944d38b771526058c0e081b7085610d43d08b8105124a5495d872d0bce17745ce8b95044e4b5c2368ae5064e067420d8a4b14590d262cc8ba483b7058c0c341d983b607642e3860f25a90ce630c8626830b1b2c0c241c1904e20ac5d4418f80ea3784604414783e648da06fc6150c8d02ce02b914f01be213444740ad8dde4922007c1ff0522225c4548919001e0ce203ec5071b7900162668005015a0ec479b8f33054a3cbc381915b053e051c79c80b3023a044c71c8ebd00a603e40de80cb1dde05fc018818f00f601f413284a51e7606ce35089a0831f06f4777803102fe211442d8be31e620d34696818e816702b4266829f0e06456c00282a51e5e3ccc1d88f37028e3ce4059818f8eae3cea059c4cd000a02b4381915b1e660ec479b829f054a3cbc0d98f31009206f42048363016638e426282790b36027c2c78bea81673bbc09982a51e5e01bc0bf8031031e2f8c42c80b30e1225f20d9c1471e7211d466f8cdd04120d2479d86a1038206cc2ce877511461d1479f4349828e1d5c79c41478092337c66e81250a0e36f406a8f3b038206f41f780250156443c777870f1d7a12942608e3902fe00c4132805301022114423885b11722f8c798877523de0d1a056c3b1000a0a9405681471ed23e041ab8f9d037a3bdc1a48f7502661dac3488355115e0cd21aac36906d63e5416d8f48828f02b400282a5099a0a7c027915706aa0d5c11e83490ef63d8c7b98ef31ec21a443b581330efa3dac3ab8f6d04ee09ac71e8f4502fe00c43df8055108621640408147094a1614507477d809e0a7c8ab823d0a0e460492f93310e1a12942c28e3d01f21df40bf8083109224ea3bdc29f0d5e0d248ab823d06ae0d5457582670efe20e47c18f771f46394c77c877b1e9520e62838cee8eff0a7c8ab826704ea1abc5758349047a0d5c1aa87571df63ea47bc8e451f0a3d343bdc17f02660dac49340ad8762001415282ab053e3e2c7b2915704ea3e3c05687571f1918ae0bf8031010102b602381250a0e497c06a893f0c5602b40e1470f891e48ec58d85788b3b01248ed92568907049419643b1890601bc1d88005099a1c3c799877f031e3bbc0bf82a51e5e00d4238859d069a3cc409980b310b20512059c77b1d7a0b74795824d016516767778f410b3a1bb638591a48b3b11ec3768f411dde05fc349859d10721f8c561483991b224dc3ee87808eff06f41d8477b83fe0294029882c8e1f120c3aa83b10ef606f41ab8fa91f0a00d477d817f0e1e0d247bc470f8b0e1a4c387477b89060ec400282a5053e0d5401a869322e60d5c13a83491ec63bcc7b98f6102fe161c387c1330efe1c3c5f344838eaa0ec400282a5053e1dec2418e3d13d23912241c29f16020d5c7d4835506923bec2418f788ef7133471c84cd0eaa3cec14f800507620a947978279023a0fec196472999d64cd22cec1c10b39120e2c380390d2620e4241870f16b90e6e45c839a8b1b00f408e80ab10d60b942c6925901a90ec600282a505561334381915b1eca0ec4139827504ce39047c78f4709b312ac01a870b16f90ec638184cd22b60014155829f22e61d547c740059ea61ca47ab8693076212942668f2d123a133479683b1094a1ca47ab869311da32bc7af829f1eaa011c8b982b10fd6088c7ad8f4f0cce32f4778834f1ea21dac3bd89331276465c43688db09b23d0c385847f000a00d46538e3b06ce381a65ec03919c932be14f917091db1ca47ab83b1094a1334796823d195e3d541588f4f04e6099c71d8f43006a015466684cd1e5a32bc7aa82b11e9e09d47ad82671e861ad43948f5704e638ec11e88ed1ebd32be3948f570d260ec425284cd123a3cb2510c039236124766d3835500723bc2394c4cd1e5a0a7c35787291c762c045758a208e533d4c2668f2d053e455c11e83b1094a1ca47af835b06ae0d447788f551ea200c40bf82b102663d3c1338f4300aa2472394c4cd1e5a0a7c8ab87291e86099c1358a219e9e1d647ad47298d221334796829f22ae08f41d884a500aa1ca4778803102fe0204421884b12021efc7a883491eaa0ac47a7827523b23d6a3dfc13301651ca634884cd1e5a0a7c8ab823d076212941aa834f1eaa3d44158836b1e9e09d47ad86b50e5248ba1d8c4cd1e5a32f471d87bf1d7e08f413a82671eb63d0c7a986890d6a3bf47ab86af009e124c2c28a211ebe32bc1aa834f1eaa3d443f5836b0f020ec47bdd197126532be02786af1442) (ReplayFast.packedGroup 6 0x2c11249ef9ab60db41208209044a015c02a8c9118be27b601e857f0b0602ac84849e993c6347c1558d0293c70acc1538d6a939f33240bf8c70939b32fc0bf8c628b5f16b42d749cb8f7e210a4e4c9c90aa6153c52c49c994a6156c60f49b98b86203429649b797fa11f460947f78d6e1fda4d5c87d135300cc10649a7844a462c48243c3878a0f0a246c48d213a1d5484f448d8e861d2484d4093891a4a1404949a589563ac24d0c4ab0901266e8ce91e0927300e449c4993806a2df2257c499095d264634a8be8931f0a94061498b857646ea4c2c6ef1d55260634b8a2092ff2cac014497d858227a24bdc2cd15ad02e605c8eb492f32d8c0144867a23e219a2e7c3ef1a8d13e618984f8895f173c25749778c7e399a073c57f1619022604480e68cd7187c335497188323b4a4b7c42d123d254e3d186c1266925460bf8080927f3f941288fb2926b3a443a18e92802b005414e49159f4e24543a3874d1f4924567b787411ed923b634a8d3c8e1f48241ca402990de10ec4b780290e1e261443789151322262431e89b9103a263a387c86f0e1e23b449a88bd122a277a49ac70f117a21bc476863d10322542476c70f10de00a421d89b48e1f21bc01488ed0e1e208449f89c10c7a2bdc4b885e3126a24c44a949358f4a03742a48319126a213c085807300ea264c93f89b68e1f21bc4b7893f0e1e00a441089c08e1f178c31e87a10e561c3a49fc8cb10de18f44bb8821127d25de3ee891c922b1f5448a4975800a3dba4b7d21d10dd25a614f8d7492a326e44ed493f9372280a205c3eb081524ee21a8288926f1b448f8493382c229a247dd057207e0ab47e3479b8c4a1e6a47ac0dd1c3123a61c78c088a7f28d41ad8b30842b111410a8177184d14ee38f8c808a7303743e3854902bd0de60ce837881d3078407481d4891710d46b643c1886a119a014c86f0e5600a41e0843b243a26221e0c02911da122c29c92470a6e10ec4b9853b0782255a29dc4752652273c30c816109ba0674290851f0f821f1c396926513bd14e621d853a89eb14e427a453b93b606744b987c50c3a148492189568a43058429f448b833a00a4476853b01ba148421d897302c2152494b887511ea2154478848a8a7714842f18621087623a44ab452188762722245c9c5093201d429087510215057e43c894f10ea23d4397841f09161482014c8ed08ea00a4499853b0822067443785e3104e24dc2c4897f12de4ca492387a511f625e429b815f10ee21c4498895101ba24fc49d8976927f067431b84dd010a1f043e391e5130124ee47889751042292c4c0872d24cd24de014893310de1cac1b385e30c7a1c3c3d088f990422602474c56b0c991626395886e89eb18742bd847d0b9e32ac47488f909ea1f8c2c44933905600a40ef921d12f5249e413897e923b20844138a02923320844c8453b9056262c014872b12d100a633d867f0d0619d43368029243a0252014c8270cf619fc34186750cda00a404a40df8a76037a014c91d014221d442a887310d223b4410817d0c7a178c92989310a6e00a450189630f42037448c870f13c649fc4cd8bb9254500a648e80230052178c49880f7082223b4410844b073e38dc4b380dd23fe11244d8838f1dad2476410898f1c6e264248cc16101ba47f248ac63d0c4a06948df48fb8f4a031a476c8bd139623b441089ee91db22f44e58e37104e27b2063c63d0bc6031a468cce922b522f621d886e915f19b404a486f8cfe1a0c336867b108f19d404a4839845e0cb23cbc40308cd07a60b081e88eff188c326477da31e3aaa3bdc68b095628822d4c507196106162e7818502e9155e72882491f6911b62f191fe886f184427f92568863111c620416b82d63baa1d9c2e505c622f20a9d1e7120d00fe0a9803f0bc616a441081b686e3035c70c43638bae45aa1a4c4451b2d089e2f085a883d3175c03a886e82a7054c11381e9007e1e3463941e9836e00fc2f1920b03d2209c57341e9807e31cc2f187a10f7a1b3c3bc81b70e56494c498834918ea158c0f48827152a28bc5cb807506721e4c5d24349807e1cac2f1893124a614dc3d087bd104e2a545178b9f02c20c6406e8935109e219408591fd00e64a7c5cb422782a606dc11388271759089e01f85e324162ba43958a9702c2054c0db893114622ca43c689470f722e143d2841101422dec224831910e60e3c83c8869065a30245cc41e9904e2e6a0e5d1c716621a8425f86e282a710ec01fc15303d200fa0cbc4cb0af100fe0cb8363134e269401f815303960d24113436382a626b401f41e9953e00fe01f81e8869307b40a9403f807e0d8a0a9c03f02a60d241b1c825103e2eb21aac1f108dd0d260a981e9975200fc40c8baa82a707a40a98227836e00fc4108baa83d3054c0cbc82b036d054e22581e9032e054c4d283fd08de0d9c3c68c810f6e113c0ec8187128e4c6c1a38365002e31720c3c8d106bd054e1fe846f032e0d9c01f8b7f0f1a32043db81d9044e17541d98b1f030e4c6c0a9827506bd089e1fe803f0f1a32040ec87b708de065c1b38a91030e054c13a836506be251c98d41d98f96473c27d418787fa11bc1938b7f0722058c1fe8469081a11bc225843305aa109c9348cd517123df47a98873075221a4458818706e21e7451841978896065c5bb923503b107a63cb8226832f)) (q (ReplayFast.packedGroup 6 0xdac3c68bc08cbf32ec0fb80011aae1a2c6a68d5308ae16ec2d68c5f032a05fc3c68ab283ef355c3458d4d1aa6115c2be812f1abe04b4681897b059a000465d85bb0b5a35cc41e85870d2e2abc3c08194800332ec0968d030c0e15f42dd85f70b5a00041a88d730cbe20f44308d5f0b0e1a5c0fb82cd12f61e040ca87fb15851e0611e812d1a06080c4f68b0104d232446b38d27166a3dec3c041f7997604b4681800106a235cc32f883d10c2357c2c38d570d163534303857d0bee35ac3ff82b1158600fc67881f7042e079c18b8b6690c304b4681868b1a9a15f46f7812f0a0e35ac3af8d62907b354c2be85b90b5a05fc62f883d1abe166c3dd483d99c605fc62f811b02fa35cc0968d03008e355c3458d4d0c0e15f42fb8587107a35ac3ff82b1007e085c04c8b6700be091c693483d8d1635340968d03040605fc62f89ed1922338c08d857d0b0e079c07f8d6302fa0b342859251094a24e232fcd7307431f946ab4001997635441d08001047a354c225812d1a06080c0bf8c5f13da09a413b8c911a4e359c1b58335966a08ae44688b9072d00061d0823d197635440998d53089620f4693836b072a22cc45a919710da216c19a8be30cbe0004115483d874208f46a88cbb1aa61a2c6a6812d1a0609a462f803117c620f445d886087430e844e5cd57025a340c4bd87e71ad50e860968d030c0e17dc4bd87fd0c0e18241e98cbb1aa6355c3458d4d0b7216ec2d683a10f7a272c4b78c5f032a097c50c49cb9aa2354c3458d4d0b7216ec6938389048e4d2a1d0cd511aa616e42dd8d5b070e0da41d08bb692a3085c01f491b848e0dac59648638b7616b49a648178afa16dc2d684d509ae141c6f7468b825a340c160812d1a061a2c8c48a2118be04b4681868b06b632ec018823d04ce09d46938d531ace015435a88171abe12ac4a88843232e08ac1b583511aa1205e02a812d1a060d6c65d80310afa45d4252835112a2272c6a8468b944204b4681857d0b6e16b46b9881710c608f413382751a4e354c6b3868b123637bc8ba850709ad246e6b386b518be01540968d031abe12ac369891b232e08ac1b5834f1aa1218e0968d03009616e42d682230d461eea40bcd531442317c65d8031025a340c2be85bb0b5a05fc0ca8817047a099c13a8d271ace015435a868b12b2357c8ba84a510c5205e5108c5f02fe04b468186070c0a15f42db85b922ae357c2c38a83049a349c16e82df102e35bc29a8ac50e5e2afa510c12d1a060b040968d030b7216b45758b01141f1ab43dd454da34a15344c049bf894a027a4c9c5f70b5a1932450c6bb137d20a62be8a20876f090c69e431b8956264a107c80f05c62042096c12d1aa5082e0dc8650825b0edc69386571aae04b46a68457055a094c105820f10fa2284414831a937f16042bf869d255120a66a6851919220bdc3a88d6e8a3303e407d80ff18be358c01e805f04e215c2107c12d1a9a094c32b8d57055a083410785190d2a35aa105c12d1a9a195c6ab82ad041620a4168803e905320a467145198afa00ec28c48298afa04bc4148c5f1ace357c1db8d2700be04b46a682530cae355c156868f041e220445c803d023606d465d89bf094a026c4f1c17d10c126fe0968d4d04a6195c6ab82ad0d1e083c44188db076e349c10285810afe1d344c08d6f1ae61b1c95548299ace04b46a686571aae0ab42be8a0f095614660978d5e825b195c1db8d270c12181c30285b70b7216ec16f881705ba0b6c6b785351922356c0ee83d1025a0c9c28c89bf10522bf24dfc8051a9514660968327063e182432b8607076e349c16d83d10b760b740ee8d5b192216dc30282df0a6a35bc2dc88171aae16042c185ad074235441a38519083e2e844f1874f1ac6142c8ff8d928a330edc69385810c12195c30382db07a2160c6ab8d5b074235441a382350b760b740ee85b70c0a0b7c29a8d6f0b72205c28c8805161d14660968327064616ec1db8d2705ba182416d81dd19220b7c6b785b90c0e205c28c8d6310522b7c12d82591ace317c2658cb890530edc69382df1ade0b6c4028d5a825b195c6ab83b71a4e0b6c6ad844d0c12181c1e885bb05ba077464885b70c0a0b7c29a8d6f0b72205c4df812d100a2c2a096c829083e338c28c80dd1ac604b452849bf937e2f62510c4a5095612b46af90491ac5283e0198253041a220c42483b71a4e1d345018d6f05ee3242501c05301f601fa430c45d0739195e0dc8ce2876f15f4510865714060b84507886106d6354432b858106ce160c1a383b71aae0e7c44088c51459280e507865710c20dac6a8858106ce160c1a383b71aae0e7c44088c5140628b66a68457055a0f72501c241141e280c6af803b192234f46b782e30cad2186507887b232e195c1208861044a1adc02b8d6f05f23242501c8851202220c42482410afa01245178d63145a359c2cd91a318be1294019805512a2280a517c0490afa01f42838d67091e1ad425286d2945b15f409787571ad5283e507857d1441195e2be865714431a6c34a8d5f025e35aa32bc657111221f4507cc3b006e280e65d89ef836a338a32bcd5b06da09042be89ef10da21ec501922f0456359c32b8c3b007600cc6af859b18bd280e120857d0002015461d8c3d18be1a6c6b3859b1abd27be6ad836d048221846ad836d0482197c4f78d51066a) (q (ReplayFast.packedGroup 6 0x2be42098adf142a01cc53d4af995f2338c5084d47968a29d2696cd2d114a460c20c807914f534b65a28ab5083e2a82693c19d1bfd345637e87da9a0700147c84cf18e121c2c55e4cef8e121c2c60248e58e5e23925a2cb45143a01e45224b4580ea01cc5a24219843200fa675c2431a0d2a6e54c847d153533a634d821299cb01d403b8a8899c701d403b8a7e8b5301242d444e996fe13a2570c7912655288e3ec8fbc93431a344d040a38146288a541c033150506663eb819880fb012403e421b8f5a086a456c0bf11591efe3c58ae082bf1f1c0af408783d6021a2a1c24d0f7d02ce05280b283b307643fc41e98a8607a226bce4709ad29ee554841114f5337e22380e499ab11dc23c882281cb03948db4ccd8bba1ed20abc79302ad32f622185a3251e225265dc41517a932e644a92649963156492e4caf9cfe2252655c7a50f75329e2be91292321324641588271869317e2258b19104e311262ec52f00512b368c78722921b17f4566445f921a0d7a1dfc3bf08bd31063d292b8987b2e3c2b949e781560bfa486d1d706b920fe3dc883f0f791eb6102820304f51c7636884b28e2f1c7438b445f8612117a06fc90d01bd11163d6844513cd30ce8c98715235930c609184d0985f13fc284861086b30d641ad84e185a2138244ac73d0052225222fc38d08bd309e8b09264983f09647e84c01863a00fa5f5c82714d52fa64138bee97cf209c5054bd98bce1ed249bc541126d15ae2b5913491cb14f496f4841847e3fb2380c93700f2210447244e789ce1c025dbc03d09a92eb62b9864c91e71e8442bc137147d12c669b8574893317e430587fa82ef06743e3841f02ed042e2ac85d700ea03740f487490ab2126470b88f311ee238442b84b10ec6042a5d3d0b5055e3f7a3cbc31f085a1e5a507c779122124f63518a0e884b10945d348238a6a00a2212c82308490ff61fe878d239224f25d5ca170b912e9e4158c149633209497b493d8f4a47fc3c68c810f6e119c1c585e7089e2c623bbcba7185e1ddc40f8c328eef2e9c6178777104a30c23bbc77712792ea631281e50ca52e9e3bb843b180124f695a8c008eef208461988271c6e30c22e7c43907de05cc3bb85cf127a23325d2c2451cb90f0e05c83c2926f175c03c89369743081c104842707952e7e00c80210bd6179c04d4a35946a2e7628391c69737091480b4b95892a1fe25c2c5fd07a523ee47d8b95054e2e125cacb951fd92e66088846e972f16c42d986cc972b23ec1518fd6970b415c150908497072e045c182a7055a3d3a5c1cf2f05463cb25c0cf351eaa0a847b24b7f88ee11e4296802889c300fc2708b7f17020a8c1588fca97033f6c1558fbe96ff138496682b31a292df61a091c495f702bc578c92515821ff220ecdc715e22bec20e8b1496f702bc14e4b7980762dde34d8d3c8f0f1e1c7ef904b054241da3c3c78720720ab47e04787854e0a8c7e746298c521f2c3c387fa8c6f18dc6fc4b63942e1ee227bc54b08fa13da5aec0051eb92cb63d291c907152cae3a88806870f16ec2dc8386964f0a4c01f47ab8e721eac94041918f420642587c19302d2328a56ac07515a92c36514881f14492c1640f8a2895ef1e6c2b948e386ba328c0e1801f11c5287e50f8707144d2ba62ad854f143d2b9e4128b6e8eef0cec11a83828883182c405853483330d0c3bb41778a5a14bc39680d70332201a078c177088203c2572c495240639e256bc5b92262285a55fc8ab0f6d2a5e2f591fa952b2a5407f81011c4d2a5671e80fd1d812a4e294857295231aa41618aeb0a0a0b0c8ba915704ea135a541c68f04ba442a1efc66707bd29a635182750dc5292e24a91f29463179c2684a2f80524bb439f4a2d9d2e39b41d78e8281cb1f443e9889501c91f8e75187e31d3d22ee45d8e5e8f1f1774516878f0f6928b6350869f164d28863d085e318e61a7c3de4a198d5a458245dc8bb204527be98590a682e31aa40b849e385a2138401f49cb9cee094484348bb84ba3ed245acb05005122ce2f5916e90c321843a3875f1c19218670f87531c1120f6260924a902f015c6fb478199ae388c2c38e008d170aec01f465f8fd6386a32bc2070b0215fc37a86a90d090a5e14b803e87bb116c1ee451984962cd21d0c5810afe48b2110c6071cc5087e110803e83ef087c01f412d8fd631c2000c65713de355c3458d4d0002115c6a940019aae07dc000812d1a06146410b81b707b232ec30486070b7616b46a9865f1ace2c0462f819502fe0e843c08aa08cbf354c2be868b1a9a355c000812d1a06146410b81b7056235ac09781f70fba16dc2d686cf0cbe205c26788298a1636b240bc519047a1a2c6a6812d1a06080c4f68c9104d2349c59a888d1172222446a857d1aae000410b81b7056235ac0978d5f102e129c6b1811f0a16278c92848178afa1a2c6a68d57000204b46818519042e06dc1588d6b025e357c0fb83d9197618243038bd713021e061e983511ae5197e3678d53197604b468185bb0b5a317c0ca881702fe20a45554519939607de0008d570d1635340968d030c0e17dc0fb8d6b0562354c22b81b7042e1ff43458d4d025a340c101857f0b062d3c130824704be359c6938c5f00be27b405e8c910a32293a0fbc12d1a0625ec0008d570d1635342dc85bb1aa6115c0fb83511aa2197c1348d270712) (ReplayFast.packedGroup 6 0x1a26344868f1fe13d567aa90de9ef743647f6825d1d353de679a8f47048a3e3a7bbce511d3e0aa47364f5d9eba3d2279bcf3721b53dd67ba8fef1ca209947ef4f759eea096412d8e9c9eeb42cc12e8e869ebf414c7f482a921993d7612782451fbd3d6e4be8f4da3121eda50cc7a124ca1edc8a386cd143122ee7a688ba9eaf0b841444f339e6640927aacfef055241627a9d1b912a608ea7a6cf4d048a09447284e639cc62a1a7a8cee31e9f3b241548ed09e9b3fbc74e824320453d268118fb504b6405a7a1c24121693d068108e5f01fa3b3a79bd05705523fb2799cfb50552403277dc7cb2522228a57ac2ef01c92b5e0d791311df9207640c882115651cd60d7913c852741dc233824f05ea4042073cefb07820a4c7a08af50526207477d873517ca1a8c35d8d7f1b023cdc37185e708ce11bc21381af0376039c56b91311e661ee279bc3550d7617d46bf8d8104ee41dc233846f1cee109c17c81b5035e06ec76a8f15227a44c40bf8f3701fa421429192e91b253bee1498efb1e83421c3aa90889df72bd4149881d1afe42246c087350d761a8c571873d0e6600a477d8f3325861b8a77dc6e11c763bea571c0a315c61fe43188783226202526accc91180a209460149e397ca028a40ed0890e6a278c37d82ef103a1d5484386bb1ab21fe43c48f3f8f06025240ec9e305de422405786fb103a2c8c39e829d01a615d477dc75b21093afe1218e769c7715bc06585769b6f41dc808836b20e92a4e1348c86831b03f476a4189831a06242e447358406081c4f1429397ca0a4a32cc659047e092c7f746599f6a095c811429395ea0a4c065862f0e6a178c3288c7524a610ec4bc863d01a6030427f81af007e0b145498db711961ccc14e89e31df6080c30887d122c23d0c35686589b6f1cfc89e86fb1df52a4e35d86c30f791cd6069803f15260f043ae8f3f1e920c4c1868de31bca13fc9a886e108ce11bc2bb8427036a364c39a92e89527034c05182c50e7a3cfc7a486e10aed29ee8b98ebe85272bd41498a7b2486494c39e87390e6600a42b98a9313c63ccc6394a938e7a00a43d0820705de204407289eb0f22196253dc29315ea2a4c40e8a7b019245cc79f4a9395ea0a4c39e85751e9129ee53d925324861cf42b986e11e7d29ee39e875d0ece3cfc86d86e10add20764f186fb015e0324465829c8fc71cf42ba466b94a2206452742939e7e2a4c57a86bb05261a8c8b99177005e19ac3128dfb0f361cfc0d78f408cd70a4c35191770bce45cc01782030d76028c2378467037606bc21380e715ae1ee47a08f3285271aec4f186fb05d60bbc178873f1ab2189439585e30876490c9298dfb24161944162807d244219ac8bb81b50526155c34f881d0fc629ec71d4d5988ce028a549cf3f15ea356431285e30ca206d4929924308761cac3708a931b6e09dc3ae8ee31e4642d474f845d01f605fc5024db795ea356492992430dc215cc29187350dba1aec31285e30ca206bc31e89e3040e3d3414980e70eba378c6db4f4d815e081c14e8bcf164936de6db86109ab3028c1aa846f08ce06ec0d781ed05de278c1018f4d190e1edc3568217007e2f3c9288d5915ae27c27a6c6e10af23d263ae876721b53d0e10188ab1e8344c43ae8de29e7f1d7479dc76321bd3cde5068a0b10362822799c20309853cc632191aa83ab49040ea41dda4820772796c5af1e5716e43de4efd8376401c6c94d599bca0a946ac4c87990e119a77dcde3054a00026d3cda71d3603fc7164e459c8a3b0a335ca7d036a19aa77cc76d078a3452400c04110013bde06991729de303dc031918c9ddf07cc9684db7a2721bf46db8b629dd7032401f4d978886365a2d9c5b10b661b344b54edb80ba02640c4846e9daf40a480f85871e0d089e3958227013d3b4e24a8a170f7a16c43664ec1813a027c2f5915e9d7f088c75ec6ad0f6d3ad611991609d63098c12490229cff16646f7406380c603da733c2471d0d2d9e0808f8c8fc738d43f18ea31d32161c5b34b5780ea2d5a731ca8510362a2272ecdeb1bae161c6644e53a2da0022722c0fb1c81358e11a8d629c773b6c07d8e969c4f389c74e825f2165389e13182611d0d387e17984669c2f0abc86f4e079c0e39441318fee9c0f095c12a8e9c8aaf155c12a823f1cbd37e625285729bef0bb48664de18d661adc8114dc781a600fa411c477104536b625284909b4f040407d8ede9b2706ec0d786109aeb081c89c8ac095eb2bd48448d738e86422a6b7c17f17c52bd63ae875121c9231e9489203118d287679181b51f2120765148a1d103a289a433c69b0076090c02a84a915ea449a0d6c69d040e017c48f82e9007a24940d6886694a7132c5294d6b80be09c42b84a2f85ea28ba3bdc69911161dea2b8c03d023e15c235cc55b0d71359e318861715f5358e0b9802c9abf1aa41618aea8cbb197443d821094a71aec13b92128d73153c2aa8a5280b31ae402c82289ab7300c608847d17f5355e14f80d49a8f01cc6a34d53807a36ca6a8c29f065935363118d689917322c610854b18592b562a58a5e94ef28145558077150129c656a8a7700ee29c256ac07315a9352e52c80791449351e03a8b549a5b01e452c4ab9941201dc55c4d21807a495a671c31f08dd28462f588f290af1e845d888568827104c5084af99a422d1a53dcd2d1a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20845b64cf19ace0474571cae30e9e04946784d6799ea018a6aac825149d33d6164832c99e304747ae4ac995923902648c78511292eae713908720ee099473b4b119c0e3f4473b825d210d06366d3818d1ced2b9e4f188b295933b0c07e8f8c94333b8c1528ed0831b063484249499c8a3d9202ec05d129106266c08d7f0311278e3d887b324363b024e5c9cb0496092474e49cf939e092473349cf9cee093483b418983123d924ddc241047e41da4a1c5571d7e3f42463caeb16023af245dcf351e8e09047be483f8bba179c8ba420f8f42083a093c8bb024e3de21d7c369075e2eba419d26705c64482411cb4d103e2d42361d1310d86202439f47a9a5062b9c5b646899066209c4158b6a8cef028c2ffc2df05b60a221c2c6a30f6d0dbe351917681cf18bc1c2409d888e07e2031c0e700c6034c04e897d06de17fc4be82030f6e1ab43c68785112a028a2ffc0d1064629ea04ec0e7013a0b4c073809d05be018c069803f01ce032c04e85ff06de19dc16e8d6b19aa3ddc46382db05124c941148f8708d205fc41145ff865a09bc16f836e8737222443e8c3a84533554563881915910276073809d04520b641b7c51d0b4908a604e822901ce0c8c03180d3007e032c2768f331eaa1a2435a836f05c60b949928f5113761d542838ff120b64354122803b229e0c6c4448f7711aa4c7c04f436f807e14747aa409d8452039c1918be500c6030406580d101a618bc1b7820705b20b5416b828919aa4c9404e8677192213fc73185ff19aa11a41cd81b5035e1b5436d84e51aea10da2ffcde50e8637a2272c9cf1b710e6e71d85350b62170c35f883e813b032c317809d2446027c02e80610bce1b6c26285130c0a17fc2728baa86df08a4073832300c6032c4f182e30f521e841b7881100520e6c23481ed2446027c01089ea8737018c069803f1e66039c1728f5100ae0b8c1148f770d223d7c2258f8708d20db40da82251f2a22340bf839a8f53278c35d80e705c6018c1148323019618bc4a1846903da027c96484cb098a1ea439f494380c6034c01f80e705c608a41918f770d22250a4f1c22901ce0c8c0318677013a24ec031822901ce0c8c069803f1eee324467a82e112872f94114806301a63e7401f4823836a3e523c4d2c922790276265809c8b4b437c3a190e0813b032c068809d0b4a38ea114c06301a600fc06584ed01ce0cb43c4823d1e662f9405189431ea2015c53287fd1eaa26ec34486b50e921d5428382291fe2439486a888900761cf446a931f0aed1ff636e87fd0cfe11e444a882292870b947ab47fd8dae1b741d882e3184d018e07380630ffa099c7ad47fd80c6039c3fe82c112fa080c1928323179e1edc356878d0f0a028c44a8a188ffb039c7ad80628a3b1d243aa90e480c7039c4f181250aea15e424d894300c60c7c19182df05b60b4c16e803f1942147425880d50bf2182c3068045007a1ff47ca81c31eee07b47c38f9b04b205fc6788ff093c7018c4f180e6918f081436088c693c70b7c33b494380c6039c16f82db0512278a031c06301ce0c7c191832706ea359c2bc85750936250c01e922301aa07b45888ca09287039c03183271ace15e42ba849b17620c7c5e7802712860b6416a82d71b3e12c45c780490c1618345478f8516e60f3c36d8685142e1dbc3dc494380c6039c1938d670aea0dbc4a1831f007e0c8c7bb8fa305c61a447cec8d1036a3e727d1c0e700c60c7c01f8f77064e359c2bc857509360dbc4a183231922328406a804519ea0b847cecf951f3711a47c381ed02fe398a7cacf0d1dfe0aa47914f87a09642d41548fde9acf039c0318327063e0dd401f83230cee0b6417182e51ea2359c01f8f370d223ddc57480fd1449359e99292229287039c0318327063e0dd45e78027007e0c8c31887f90ffa1f3454f878b1ace12545c692231f0a3cdc4a186bb0ced3e162bc86d516e53d767c28e9a99eb3d741824a6594ca209c41589f694cb274441289d6939315644e4406380c6039c09285790aea126c5f280a30e7a0a2493282e108811a465328691202d299667a824314ca3f7a67ace5104823a1a648cae30e863fc481282431d3d2b8e8138ff304863a82031c0e70f12018c192831d004e2f3c01f8f371376039c1928ae301461b5c37086dd14aa1cf46134ae38c6245fc3fe406380c626ee67a89438eb61d8486f406381ce1e24031894301922b8c0518f870cee0b8c39e80290db60ec41048c9114c2436c82b90c9214a1c1c1d789ba992332444e34ae381ce18c498a87fd0f9a182c36a867705ca493c39f46778cee1d3c3ad90e49287039c7ca878985b20ad405782d51ace028c40991231581018e7cd80c900c61e2405189430e7a3e724a1c94301cd1e260318f9b019218c498a87f90ffa181c30087891f123d247ce873b15c62654410899c9f3b295467ad0db0eaa4362031cf9b019e02fc06480e70366018c051894305ca1cf452a8fed2042436c82b90d119ea3b7a4a1d2650512182c170853114aa19de86e874321b5018e30b8631262a1fe43fe92910f621ecc30386010c161b8c8bb91ed0cea19dc35f9241128614b4031844906093e6e0738f95807e0cb409088d09ebb118c4684a19840628627a4cf491eba42cc1208fee9f0b3fb412190209f073fcc154905c9f033e0486984ad1d313e0625384a91d39) (ReplayFast.packedGroup 6 0x5405181d905ae335437a8207124a0e9438c850b2236140c50b86cd137216dc57743a58e4a1a944a341899da61eda00ac0b300c606241d283a7131618b428d898b05761a7437a84fd0dae088c1f88014939f262c1f88924874f02cc0318fab03110e964be8188845b12543dc418980c602cc0c4851b01660e940c482d719aa018c15b86f5045a1a74391862d04f2081c49283a7023a1f3c46481a5079e1dbc34286d51b4d06260318189057e02ca0c4c3a500c61a7405986f50e4a13f436b86d50f461afc4e780cb058a062404f49cf80c602cc34e84fd0dae0e9408e832c937337a43a78ddc906302bc8de43a590620e94031851b016519fe33f809490630e942ab827b104513f605186f5040e076404a43a580c61a7405986f5040e0adc16b822d0e4633540ec868511561b5435f8831074a13f429a83270aed0e9603180b30dea0adc391832703530b5c943869105aa28945868ddb21ba3b7c8648805124a140c5b281a9074920c6059820700c61bd415b869d0e46076416b8cd511560cb45718822816702cc41882171371272e99a89f1013526e605980631372357c4e5846f14220bfc35482030e4e2b6c39149bb9376273a56dc50b0a1e27b43888a8a937326e449d89ca9373284456d8b3313720a0c3d44b338166018c4e5832312f52b6e0598063059a2b6c50880630e4e142c29341d183a2207c7134a119652272c41880b304ea0d540598063059a20c436b80b300c607641018047142233545b84a898f3e02524e5c06301661aa454489ca96571e144884ae9859a02ac92d49cb8146190411092650bf6183c1668acc9373272c4dc901095132a245944adf892a480c8f94a8980c62a2416680b295132a2417f80630166076441886d715be080c08a8b7f16e12b7e0238a10951302cc0318a8901462ca456dc97d01652a2616186a90c82088493392650bf6183c5664a1184060b3405580d50a162dfc88d49cfa1161d2484349bb8ea21d8c87049b993963ac472f496b939e397c80b825f2021092e125902304c2405a125c247049642ca418c06312f602ca296c97b00c50df629689b9094225aa115c0c90e4d05c6066822a816705c405982ff02220324115cb81007d05c6059837d10620df493287d100c61bc493380b304560bfc53281710a162dfc91e41718f4223cc5088a3f0bce4b4c0b84831886a0bf21bec37d016608ac13d827d007a4c6437086e78bea026a293c6e70a4d0df61be80a30166018c38f850b007e23ec373c74f0ece422a293d0850ea243721bec0a300c608ac05982ff01560df438d871505fa09ec13e9319007a065c37086d70c622dfc04d85eb1c0e08242428c7b03be11221bec0d5007a09ea059c22b064a02ca0e8ca6f104a389a059c0b305c20a2411580b3063a018c05581d10a1615d42bc8bb101aa149c3708049176d074605980ab04560c8c051831d00c638ec0e881f90bd606d4227927d01ee18fc1be8503247220c413c926286fb03545b0803d0b7606520e8cb7f063a0c8c05181d905c2018c0e8837d0e261b9c031850f0a22190c0519215151122ee3b0874f21c11b9e5bf88ab04121b9a418c281228e016c29680f68ffb0c6c86c437d9b9a2dc2059ccd504560c8c03180b3106629943fe88ba816708ac18e832300c6028c059850b03a712c44dd86310c160df2059c22b063a0c8c05183051c7602cc0fc81b503a609e48dc9335106211220e9d19f0b8e2a5a059c06304560c7419180a303b238ec059830503a6190c0b58631036a2c7c0978a898502113c8a387b70fe22a242818f2d23bd2a265b0929b24a102ce32181c50646028c66a831d047a09e434e86d7036a02cc5b085df223502ce6998c71193e00046f38ddb0d6e03f405948318b7216fc63e883083b31e0c0ec49bb8e4a267637984b091771e84140844f0f7a2e7c2d9422b917608ac4dd8b9905fd215e2858856917708ac45d89bb00c60bfc17e80d7015610d4216842708661ea45868a890e3e1c6c58687a9081a1efc5b68b3316b62b6c59f879d0aa62e243e3819d10f238644a78b2a8f7f2ba440f899f133a2cdc5a18adf0f7e059c0ce846116d12a26031803f06962d545c780d5007a2a24650c44f16c12e3e28588fb06261d3c8454b618e4a18c40d7918e96ab34346bf82a100012c1692c80f69513018c3868e411eca142c5b3422b93760c9c45d89bb0456018c164858d12760c143d48a2508c6367c2858f8c84572a243db8a89117626ec031893b0f521e2c115812f0a162dca544c8bb1376018c164893b0f521a741158cc70a161c942ba8579153e1bcc378849b19422e3c06a82e1008a11a46c98de71ba613944028a88845722ec4dd893b0f5226ec45d844b24ce38ec2318a251d364324858902121ba0c841b6822a944b2c1451285490aa615645b08b5b25922d52582c55b160922ee45d85571ac222ec2ab8cf1137538ee7c6874f1f25389e536881914d522ee03188bb1375381e24a86bc9b4f2a7c04f4d9f85920dd454f922291770b24348858d060a118c45d4d81818205349364d618236358479a4cf1807a0bfc2fa8db2937726ec3449267104526ee67885572632250e32c85570ae221064208767202226ec7e84841a10a210481046598cb2404498b90868aaf250c2ab901098671c6c6194d67892a4932678ccf10d1220cc411c8231056)) (q (ReplayFast.packedGroup 6 0x245a125c2050d821b8c2f3831c8167159464785e7016617e47034021864a0082117c8bb0e924372115ce6d054239420cbc03513410086010822a82e3113c613402180c60054010817123261b241028cd50f4e446c61987c90b4648c41108641046210fc0cb87250de605aa0cbc6a90d4a37520b8c021002a018c377844f024f1b1c102873d145d03a61028ade8043005410280630462032401f802119aa0d54051812701d21bd437986f106962d540b5c197243d03a60318015046600841aa80a319aa08bc10284952392251c074892508920c02093c26b1651008606480150466081403186ef05ea11ac05181d9115e005411980630dde1cfc10280c905ea0bac010846b0146076401f84950d0a126407b852f02462e0207bc5b10b8604da066c4950f6d008613586a9046608143778a930033028c79f87b6802b018c01080f7019a005467a816a802b005400c827d00c5033607b802100321a2403180cd02d625ec093416b8042006407b87fd0d11033600a8063019a00661258063002a006401080f7106605c40b586bb0d3a25ec377873d0052210413d8ade82e305c4125c02101ee018c4bd80191066196413d87c9002a1bbc39e87390052292a0b8c0191066448400a82f9002a018c07b86bb0d3a25ec01086ef049602cc06481d91cc21a14103827b02e2155a125c69d0a16092a13dc9951056265a07bc063002a1bbc07b827b05920e9a13dc0f700c6006413d88570f7e018c07b801504fb1bbc8e080d3130909ee07b822b80c606ce065822a819b1bbc8e080cd130906a60d4882b17d506a66aa8a4c81ef006441980f682d7142c3f140f781ee006432087c900c61c7c01f80150dde0f0438c816b0e7a00a41038af482e3046c0b840f780c6005437780190f920f0413e801500321cf40d480630dde1f241e0827b0c821a74730829f057e06cc17c80ab1022171c2dc908101ee3bf488a41b3847a1b840d98a55204243447f68edf0cba415a0d4c27b0f7e00540d4806287834a9c31691d284f7018c2858019002a1f8c03180150dde142c953811f04fe06a60648e60832f18c40d0861082d72d542818d93170102de2ef84c28043006403180150dde4ad4010831f0e46113c03140618f422f62010c3c10033006405180211651006600c81a906a9008600a80190192018c34e80cb1519006603180b7089e06a400a86ef00322ca413e82cd0e4500660318015016e06a400c816b0042142c0cb402180c6005437786bb0e7e02dc0d4801902d61b8401e846705f202cc0108503258a01843734021889e1c842fa802082d7119c17c86ef190e09ec3d682cd254e26140ec850b016622aa00cc16b014602dc031801500321c7c2428b2900de4b8417c80d70a36028c37093272652272485c90d11ab64914212448580c6006416681a904f602da0b5c0a3035202dc03180150dde113c59486bb0dc2006438f82bf059a15e417d827b016605ac010431d892a2d8a0b5c63102d6359c104848518f61122010c03d0136008456f4019802a018c05b81a901462ca435d844f0dde076454680950a16006434187ad0146076401f8063089e146c0d480b7002a1bbc35d86e104ee22ac27e88fb0042082404d83130ab2156c2428db7178906a600a82e5035108b640f89dc835302dc19180a3063a0c9428d80151652018c377827915ba1aec730873f0a06142c29785b10b8616dc3dc87f11b262b2205bc015016e06a4982822c8a5b436474d84ab21a108b60d480b70a5a208c2ab805b128506a6464822d035125ae3c5812e8f7f1efc3b38761210d232611680b70ffb14b432c47bfa10a1d8c86c4293983a322a116c22d00c60054377869d0d76245c39f8b1d04970324546422d845a06a41168293016e092c00a43a580c625240c6850b16e604bc0da8b1e845b0a4c05b8063002a1bbc34e8add0d76245c39f849b224a1c841d2896b00c6005437780b705261aec39f8917224a1a743908a8d0f2e179c15f82fb081a10cc21387bf1332265c544822c874b1a740cb80b30a5e17e4302860b1ace1fec00c8edb13c50a4e05b806310460a4c031897b00c6005437786bb0e7e245c8928823016e155c0cb8840816f005417288c9064e018c1d288c9002a1bbc4e78f49161a1ea451287fd1b4e02dc6cf92c9266a1e8c39f47fd802a018c16487fd089e2a323fec4ed0a1e142c8688e9b0ffa3d024e7c6a905862ca439140b799ee0b2401e80d50a1e142c05b48c9874a018c4bd8cf5024e208a1d2c063002a1bbc34e86bb122e1cfc96482c915190a4e4bd86588497092c1499086816f027c91185e700c2133a059c47708f2317200ac0151276005411086410166018c1d282bb05123eac4c5862d0f9210fc05b43a5802a02cc14482ed002a0e9403180b30dea081c66a88c924ca1f4491e48c9874a018c05986f511921a2432c82bf1d5523269338014874b02cc00a82d505110056059801500c606261d2898a802b062400a827d002a062432c801503532ca43d441898352062419380a2831302cc03182d719aa005437a8207031106a60598063056e1bd40d483a7889e1c8a0d4c1a900c602cc1d2cfab0c5a273a0d4c3a70646018c05982b7074e0b5c66a80150dea081c49283a50e32142c31688c90352285c24a8bc71b4d062622781888a374864526882114d90e9e03180b3056e) (q (ReplayFast.packedGroup 6 0x42a448942cba59e16641f781910596167c4128b4f1782304c58481630c26252c0ce841b149e11842a78545180a158460642cb8322166410585f10d122c643098825129610c4527419187f60644165820b14ca1edc3c882bc8597064410586dd14ca0af615e83b5005107a63c2833e83230fec0c8820b13a2274c3d081e90f6e1ef43c28791112a0b2c93241e98322082c1dd8c111562274c4e88c170d9e1b5c37086dd184e2fec1d38b0707de2f7439e8c0b06fe07a460180cb14990e9e10581910dba27444e98cde83230fec0c883ef0b3d06461dd83a70be22c64209819107824b3a209c6e1259e17c41e0c163104a2c245fe841b033a155423043a784160f043c88a65074d0f0610587b714ca1b741d3c82513b6337a13fc23304fd042618980dd09ba042427c884f0bde174a1d2c0311add0c7618e866a8417178c312820a86731b3c3bc833886ff137427a437b80ea38921bcc0d702110c965ff881917f90c76410882714dd0bce4138aca85973ad42d942bd8886039213ec161082a1792074c8df01d109ee40e8ab4846f0de48a6823684971cec979423ba466084a11bc549096908be2a9855917e908ae30e819d0a41076606e8aec83a734c41c141cf82fe38f20d6cad317662ce2074c0e905962f0a0b8c06b14a1057e58484211781049e0ce815f039d01ae0358a1281d325c407440f78a821c02074c8fd15d9033620c8412819319c433987da812b105c20c8af280d7107c51d40699c7a3da42558f6c80c733945ac40198a9e291a00ac01500320b740318015003201ac0878d53040a27b401e871100d205bc57391b880d3043c6a98953226d018e064801500320bdc0668d97014601a400a80cd046e01ac031897b0192006417b8d9710462c4434e86e30bce1e9417482050f721e0c04a8715007e0b141158c1f0f0d0336031806b12f6005400c82f3019201941029137267a199c33a8b1101ca208a064c0191c3e0052059cf810a5901ae00c801505ee01ac13889ba80d7005400c82f305ee0a24059806900c601ac14286e102d6028c28d8b7f01920af42398e9b16ce4212064c019002a0ba4031844f01921c5401f8631035e2d541a5918e819308cc074406b802a09ac00c82f705e60a2403580b3802a006417992a480d3005400c82f7022a149a010c1a507a1006600c8021002a0b7c16d8069051201ae59480a28043005400c82db004200549928c5280430064034802100c60c7c393850b064625ec00a82df0bfe1ea445d8f7a8043018c00c832312f601a47ba92b500320c8c18f801505be01a40108063144a01ac285822f21b101ae03181d300d6376c6ee8ca1038101ae1ef83750475006600a802100d20064035805f1ea6488a035c063003201a4010897b16220324059806a8193008403187a9035a4742035c3a516190066034801500d61edc031844f04d208cc01082050192006466a81710146033490187f30f06446488d86f5007e074c4dc8b551a41006622782050dde049c00c40c980d200540358063089e08c4010820508de119c17a8cd5007a272c2dc85bf142e1bcc3788d9280d701ac00a82330042081403181d901ee499c28d80c9031907660108063014606a40d6c857031903de00a82f500d601a40109121074a146a035c015046601a46438285002a0814031844f19aa309c0108b2903a220a40c6406981ee018c34e8015004201a416f8cd500d60cb433b8715049501ae03180f7002a1b0403482df0d3a1b8c010806b00be357c265926f123e0704641811906ba0dec88b8de70e9e376a035c06300d20c7c0d6872701ee0054360869d0dc607642878511146216dc2de806b0efa06bc0e041d980c601a418f81ad0a161c9a0d6c01500c603dc360869d0dc6179c0d691ff123d06b600a806905be1b0407b80630d3a1b8c18f8021040a33540ec911b03a60dd499e9235038204bc51885b70b7a2d82034c06301ee0054360869d00420814034827d19aa309c051851b0192063402f81ad007a247c91189b906020dfc459827b13c60b146bf40c999aa142c0e984b10e2a032213ec6c10d3a081437781270cfe092c051406980c603dc00a86c10d3a1b8c010820512da01ac99e891f0026008c0348c2704fa063451881d12646480c4b587fa84fb0054031869d01ee25b4034802104fa142c4ce872084fb25b499e80230a1609ec1ba4069a67a008c360869d0dc6179c10286ef11422b7450b806881ef03dc18e8cd5002a09c413780630d3a1b0401082050dc2309c13e851a863b03dc00a827104de018c34e86c10042081437781270cfe028c28d831d1ace06343168bb081ef0054137846705ea10d407b422b845639da07bc01504e209bc01080630dc203dc0e8827d831a05ae285857881ef1b8466a801504de018c34e86c10042081456f87130af2149a010c021002a0b7c09281211c75032624a84988043008403181b30167499c00a82f522410086031802112f6005406480b301461ea4393850b0a1e140c07b816b1622046c237416b8d821a743718eab0dea0c04216896f00d628c207bc6ef0d8e1cfc39180f70a5d02ce00a8021019200fc594806312f60814360869d0dc6179c0ec80b319aa1a1490186f50de62d541a5827d046a05aa13ec6c100d21ec45e640b38d3a1b0437780b30e7d09ee38a871b049502ce36382050166) (ReplayFast.packedGroup 6 0x320438a871b06be10ec423802f1902100431883f10f1a0d0c15d821708ce10341f4813f0e2a1c6c73c835f0b322ca429d8a9f08762b9491486bd1df61b042bc83ef013e172c17f800701ae281c0d58a7102ce076c55c8a8482cf13d43238c611216452493a81cd02ce2a6a0d5c02f153e100431883f10f1a0d0c10b835f2452027c21d853b0af2119c71b83ef000e320438d86bd0b9610342cc81ab1a9612520d5c4f5084a191c20a81ab09310fa61f4836487df0fbc35c8ad514b10fe636b92e287d30b343fc43798a722cea1b9c2c90ff10d0e8bc8404865b00bc2008ce2863f410c93a40d3a51e034a168c17d047a01cc2ed41db82fa351c2ed41c5819e3872069cd6324c100be1ff89f501a600ba0bbc0dd11c9034e0fa83f8805f00bc069848b08be2f42069c48b005e2094281405982860504008402f8ba605dc245802f18961e7431c89f914d627dc1ff829f08962c4c0b384210b32224c6228ac70af617441f48bef0f8e2cec438887310ea21e400a912b10d222c42d58855129e0f940ed8497100e230c5b5872d232a085c02c83730a721d443a7832f187e0de419685350c32138c61a402f8ba6206418f8599005e07140bb848b07fe2c545368c470c3617440698c370aa60d0c20e8bf10ac221c443988bf225621a40ed8b6d042e0cb41978fd51b820a1c1688d79068e10140d08791232206ec67143438b32311c2e889fb13fa0c7c1ff81a5084e4b740ef83430682033c05f802d0a5a16f45b6452d94da14b428bc0731a4a076a0e2c48b038a0fe618f83f8892b28244af895d112507160f6822882ef0ffc2e18177091611120bbc48b063e0714412859907d205dc40f84950a8e0fe20bbc5d502ce18d45378a331482079c3ce819d0f8e28ac2bd861308c221cc2d385ab0a6e136c24b851702ee298a2dec231247d12565f984951871071618f81c509160ffc22583e9104a16642f785df08de16f456181812292173455e890b241917be505896112c6224a2f2c81f1871177e1ff81ed0bd605541fc82c1067d122e1ff848a8ba70ffc2e1c31f08c916f65538a7917122a722d3c63b1a4e2cea2d1c757210d159636b8b5288ef11dc23a84ce893f024424f4561962a2e245e945418d960d8a0e5c79307721edc3d181ca8a5f1e8c2f392d88a5b0c5c536452790322fc2281c81917a513f6105846889f3242c5f644f58c2a184c3bb44b58e2a446450b85a68933207c5064495929a2fb2242c49d094215ca235cb57144d104e049801487db109c1f6878d165232041f8890d0825101e4d6878d152e1e7c20287a323920d7c1b0919f068e2c04015840687d3109c1f4445f903e2f52222c825103e2c5a218c09316f9109640f8a1488331e441b2441780ee1c7200cc55b00310d7e104820306bd105640f8a4287d30fa46b644138c5a4a44710410997aa0e445b740cd8a7a0422035c0cd00d5103e02189208813011c53d42f78b720bda202c0931ba90fee0498ca287df03e44e443d5822a2ba21e0c2691001043e0878d52877f024c46643a784161fd21b0c09306c10d96049836486bf024c1af435d81260d721bfc20b18f10d3604985de8317024c0c54239812608e208cc0930231086e049821a8693404c471433f8cc62c3a0c3c093030d0cb6049845e85ef16b43de42cb8f4647b215ec0c1115907a65488dee81eb090c3fb40ed81ea00a407641df8fb24a620e9c81f17e5024e20480928323058423040f79a2a1842049c09304160fec051409383220cb410580f7158e074c0c8832d04162f4404981e916d5024e0498191065a082c1f78bef01ee2b1c0ef8b130822101401f83d505ed07a6196820b032203dc56385eb13f227dc0f440f7865a082c0c88093080a00fc18883ef17de27dc1ea80f71626104416592bd16d60e3c18482bd17a103de07b832d041606445e88093071e0644196820b07de2fbc207844703723dfa0f4c7a115c24cd436b81e9184d0cb6413809286131e445ba42f7877e3aba165c41106120e4c95e41919056024e1fd80930322074e0b781b923c506460e9809304160f541658c17177e2c1c3d081908597074c04983ef02aa16644128bc117be2c246098167033a106c230855b0aaa293c93d8bfc836f1e441d84191880a0fbc2cc81b717ba304430d887f0f8a1c240c842158b0e3da20f4c7a1165622520e9c1df0125064650787ee82572c64608409387f6082c0e989d301260644095840503d22d340db830d182e1c245588bfb06fe365a0e9d2cf0322024c2cc882513b62d3c60986130256074c5fe81e98bce07a465541d38aaa3acc48788e1126e0ed4606412b88864a3c3c8834d03a604aa0f4c443251e1b6c4f5812b83d232f207bc44506920bdc10a40938322082c1658ab1065a082c5df8b07169a1014105859918220fbc5ee8391083624cc526816313a6274404985e70b42499439c8733098647aa049c1b7061a305c3848c110f422fec03c837f0512499419f860b05c203dc60585610a6a14c43938d5b0b6204ac0498eac86ff1b44396873d181624dc2a088e1125a1da219fcc17036e30441868bfb00f21c24932860b01ee302c2b080eb0e4e356c2989095107a39f207bc5d101ed0cb60c8820b05961014218832d0416274c4e88cdf0db61e44030432d865a2d340db830d182e1c245588bfb00f21b4404f8e7d1cf6)))) (q (q (ReplayFast.packedGroup 6 0x94672a854710da15fc12882651f6521b62bf8e551c9e093c72448579c9e0ab473a433390ae21b41998e4c90db0abc1588e5090af39f472b82ad1d3d19861598fd686670acc73b433182a2056c015428f805e383c5a7400da2da21b41988333001a198414748478dd60294148484181560194016483d9c2a384c308483998ca318c30848339b124ac235ec6bb0d7920c63c6836489d7148c27545cd8c8244c4932455b9196028a253c4ab094e3a322a2c54b17f511ce2f3856e8033151400c84728a8b153c2a98a4c8033156c2a292590031156e60192590a8b15146058549149915162ad85451491037e2e6863701bd04de09b878687ef1f3c1fb8020905f1bec14e48298d52122240fc6a90fc5204634991ca900325ec3548203035e06ec8c792a70f4e17bc8ef47fd849a40423fbc8950ced1fd631880931ad11b7610584258f1a00a2203d2b302aa101c594403f884a00fa14fc29f0db91fce14f8af08fdf0a7c5bd40d5853e03523f1c29f105d138e14f84e2838b071401f47d9a5ba00fa017c02f007d1f3614f89448f930a7c85447c3853e231a1bac29f06e91efe14f88308f630a7c4c347ad853e4662204c29f081119fe14f867e8ceb19d401f47a7853e2b323cfd1d5007d1e6614f8afa87bf0a7c1ef4797853e3aaa162c29f05891e5614f8838886f0a7c21b478b853e26123c3c29f15191e0e14f8aea8b1b0a7c2c64483853e120a056c29f0159167614f859c830f0a7c0c3477da4f200fa1f9c3f3007d1c9e14f8ac0804f0a7c0134725853e492227dc29f09f51c8e14f8dcc8e2b0a7c6c240bd817a00fa314c29f16010a5614f82948c3f0a7c8b9408f811e00fa2ecc29f24a1141614f9156896b0a7c54743f587ea00fa166c2cd007d0b0e161803e85730ae401f42c1858200fa164c2c9007d0afe15f803e819f033c01f42b7856e00fa15ac2b5007d088e14f8222853b0a7c14e4489853e1c8a212c7cb0fe21c52026d1c70c3e17641058b1f0f164ca43148725084a1fe402687cd0a0a4a2c25a84888e4b082c7d8879516611c7e104820302aa0d7238ec42700411c6e19186d08e2f113c3c685ef1cf1070604981c08e2b1c6c25a471381da0752388c4391b451ae606886b88543000438882a305423432388cd7f054e341a380c41501d11b9e80e8e97218e432c26c90cc8dbb01140d891df24ad1b46017917112f64bea364c6d10d92426a368c2a3056241b2365d0f720c60aac86546c98556410206ac11f19ee03521e3d1971ca504ee09d83c707f517b60df85ec8d8f436c7f682af2109196e0bf82590cb602020d5c1ab1f223cd41578f648d7b1bec2de414f8f861f1c5f7401b8036053a0e2c01b0389034e00d80d2896b006c25a40ef803603ba217c01b085d06de00d81b686fb006c1be40b7803602da35cc01b1b011a1600d8d628b67006c2d9468380364be233fc01b1ae919ee00d8f3083ab006c0ea41dd8036077233bc01b184d19d600d87168cdb006c5ca45cf8036173a335c01b142d198e00d8abe81e3006c07840e5803603922d0c01b0b410ec600d83b08cb3006c5b8421b8036086a323c01b0f31021e00d80868c73006c4ad4635803627aa30dc01b243d185600d8b24826b006c09a40bd803602f2309c01b114517e600d88aa81c7006c07145f580364aba2f8c01b251917be00d92028bbf006c91444c38036130a0a6c01b0299176e00d91ac8bab006c89645d3803644e22e1c01b227516f600d8684805b006c01645899c963ebc1268fc08aff0acc2bf8e91048239922bfc2590486406a2b0c561200a0a9c836456185660aac7e445478a8e096c5cd45479f6a093c7ef453b8a763fbc70b90868a7714ec15682b3213514ee80282b11fb114e6155903c8a5b3fd480582b11fb911ce94484731499149e6c39217197d125600d92412229074e24a882503a5140e0498fde89eb0b04133919889c7006c85487230cfa1bbc6134499954a2b1a24ac52717dd122e01b814a88f31c2c3848bc888ef346468d861088eb298423a85450a92297a23aca6114ba156c616442584162c82210c09320b102fe05f803e882b189410581e525c90ed6687803e818f17ec975402b8036081c94e402980361fe422786230bc61af200dc01b10dd008e0498354803725fc00d8589117a25cc4938589003622f44b98e3711f1006e2c480290056008c4378625018e21bc2f1920b08ea00a4437801b1cb622f41da8957138a277c03a8559000e157c20a881913b510564c484750052396c4e289df265222d453989b5083e3a942368448876b21bc00d8415076a20844b343b588ea00a472d8919076a20844f243b5876a0e4c1c78821133e34244d843b582c200a431f84790afe20846048865229202844e08aef1239031e3d09141018e07941da817a8833129c754401b8bc61624014801b0046026404d85630dc211da20ac67b0cda105439187250a16491c4374415979e25e443741db83b6340a1f5c3eb1281101622d8014880342b47f082a720990ffe2859134829f053c060927287d31e4449e836486e7087420c432d8e861d2487b432ba06a090c75b42bb8ea21d74883421785563b1a0edc97505462d720d5c1ab055a0acc7b741ab9e5e0ac479e4167974e41da031c063145100be195802f03c60cb2017c02f08021e341b9802f0f2e00bc3c68e790f96) (ReplayFast.packedGroup 6 0x20fbc0930016022c4a880bd00820d44101858303fe46244f68cbf1b0e35dc6ca8c95026600e423883a9014a441444b801100a211720a4c00d10b102f61608d7e8117002c1a88093094a080c30486070b060c1c05e864700020f4c4f681491166254404581f7099614646648dd7193e378c6ed80390d26263c2789293112d14660498001060e22cc017835105ee14641d48dab1b6a32646d78da109e203fc22b8a468a33024c00083071166254401786070c120d441e982f70a32115c6df8dc3193637242788a3c8a332ce418b8a3a83ef0c1c0a488b3005e07dc28c8cd3198a330c1d483a68a33080c4f685270a3236c43ac8db48a3300bc2db85b90b7616b41d4851919520e9c64e4519875200bc9608897115246541008817074e146469748179b8a0dac69f4527840601042c1805f08bb02fc01643a788ae098459c41f79bbe1d646f14149840627b40ff82cd12f60a8c31482691992375c6ef8da5193e34cc01c84710266029440b8518817b191c00585ad0b6e134426a83070d5a024c10180bd029222d43d688a107aa09ac17f4149812631c46dc825f09ca16ec897802f12a2117454040bd80020a8c0fb8951005e181c304800b06a2024c1e985bb225e0bdc1018583059a3bac05e80ab040a00b402883a70292097c22b8527150205fc66b4149854600bc6978da104920ea40a48a1a8a4f115c57c878d0e0e20421d3c2a318ce31fc6358c5b0752091c1b589a6817b002c2d685b709aa000415182030d5a0b340fb8581017e22bc36085bd0dca02f43ae8c7e817b0a8c3ae8cad1b9203ec12f84572675025e30485f70385002e04b800b0c8e00046ce80931bd60a8c4a8802f19b616ec05e8c85225e373c12f817f08ae2a020a4c319167102f604b800b1c0a191c0008d9d012637ac15182cd1c461a4c66d8039094a080c4f68cb3131e225c46b847f09e2384426587591c35025e3238001008e024c17b84a50c1216dc2d6897d058213542678d5f04e603541d3801505562502005c647094a025c2938cbf1b0e260401c88d311b2465c42f80bd197e024c45a897b047a052c0a4800b1af6273431482691b222cbc69540bd997e024c6bf82cd1b2a1fac49c40978c8e000404982f70406181c2fb80971bae0a8c01782cd12a21ffc70087eb017a244c408cbb9128a0c5c5a74097812612944088cc91cba260401c88dd1096025c44e812319d9227610185830b6e16b426884cf0c52022a04bc57d03ce191c023809305ee12942dd889d116a1f3418586a912f61e1c64f8a03012e0bfc1e08c70913b15f40178951128520463238001008e024c17b82030c0e17dc151802f059a254405e87ff0f02161c3f58913128e27b4644898f113a24a440884f10eb2333c2658cd2928f160c628894501f632241028cb704922ee45a74945943e0c5452749138b0616dc2d6808b09a2048c489464781260bdc10186090b0616dc2fb85ad1d9a070c3238c30817b25444a2408b811602f24a2c02f0afa250c77581e692870c5c18c8b4a85ef371c49e82f68e8f378c6bf87471bcd25067008e2319ae1f9449c493d8dc2187a49bc2750f79238e4718cec925b0bac19445438a8621641d248fb9ae2366c1518de88ec323ec3b09320924f2dac1ec8b3e923b024c5c14801805e200404987730c6224741af83df0ff617bc3548631128e10b41a14801923a00bc3b9863107be024c3fd84690c0e18040da880106c924763c6891c924324848c78d8f05463592490c0010546363248ec773005d1e9e3d387e31b3123f606888fc92330a4c47c48fd818200b235cc57511f9133626686b8922f2c5c1ec8afc915b22b474344a7895a129c85d4005800a36a2489ccf3196a161c67f490d80ba0262464c7270c2122be2dd85b70b0622ba036c5b10b6a01b22c4d0b121820acc7f145479146162404f84cb0ac2151c12788c8918f231c7af42179a163d3c15982168b13228c348857f11d6162412682ab1f7523f623a88f99e6e23e415582b31f8d23e683582a71ffd031e2bb80c691d7392c1558e56842f085c68548e591a200ba471c2a719b9237e354804b0445233683890e5054e402209ac135082915862b08f54804b0b542344017804a005c6ab48c984b63eec1558fae918f231c15582a71ff1231e7e282b320c921460fa846e817302e497884e082eb05d447584f6909f213c6a788508e23116400a468186ea488a0ccc681033117363e985cc85a303e416844178ab2105a0bcc1790e211026204802e91271dd44494841807640da102c20510811af610386bc87ab011c1ea4345887245142e983cf03be0d142de48bf84121dbc2de471786be1c5a10dc431043522f60dd8ad68693024c1a44127883e049a1bec37d0d050cfe049833e830f0d7c0c340b7812602da342c2050d0922ee2fd8b84916b0004459c8b305460aac6ca48b39afe0a946f148b19c5a0aac71448af80da00b2319c7ef096a19a431948ad9d220aac73548ab968a29da451cf8711463f04159905091470a9c1558fe691270f2468a488b9116341c68f82b11a19222e44582ad05663652445cde3055e35fa43fc9e90002378c1548d0c890f140424386148cff19fc2ce483d9a8635243f58d328cbf181c302883d0cbe377a437ca951ed63b1407d8e428333130c0cc486d91162602330c661212d056e0ad81510059)) (q (ReplayFast.packedGroup 6 0x494c2f180d7248615942978d51030d0dae3e9820e843f494c2f180d7248631cc09687a118ea087c40a926505c21f4c22084850985087e639812d03ef1cc439b84c281af1894639812d01ae1e143c8889481af087c10580d709c202bc2f1864d0f42205494092650e4e0bb46e381f6857712343b182ba83ef49943059243025a1e842f18a210f7a168433b86bf1c15035e2f187a10f7a31cc356812d07620e242f1864d2282490c3c2838d0b7a17e433286bb0d7e14bc30580d705da14d477b857281af31cc3c9812d0d5a1e142f192430876087c8a0864d07120e342de852f22ea0ec435d84470c824b1c36085f9081a14dc1b587a1008e1eb4760816d1b8e0bfc06b81f7074222ac57c83a70e0e1d4475d43a795f222ac40889b71d590e8610f836b2486209c5dc41f784160e841d381f711550e9e73e87e71ced0e860fb88ab15662c2418f8a4e83ef082c0fb8459211211646b941f783ee1d0c83e416d82da05a44f3802c871b19043e985cd0c1a364a1c4c21f18e604b410585810442481c34f83a10d7a07a445a895100160dba1c3c5e30f790dae1058d4c843f31cc2f183ff043d0d5e73b87fd20ed0bde8418e77210e0c6c808421f8f1a23ca0fbd07f08b642da0f4c6fb0dde13820c3cdc70ae504b63129141036a0d3208fc12d140a047c5f3412d825a10ec504412d823e2094505411f81da38dc506411580b600b2076c803011e146c047880304160c7441089550849023e02584030c62023c368878d25660d0c21683fc812f1e341af8658811f012c04786d719021e3438b408f9652012e21d880303a100362dc85ad12fa00346f887ba801b023c0dc8863011e0b044be8047040606d404b800d0556000416980af05ae22ba006c08f036a25f4025800d0afa002c8ba8e011b92384c63f8cd7095605fc55b4097801a15f400591751bae31c42728ddf09562ada047c11f0126025a025c2c3001616e42d687bd0f7229a43c687c8801b024c006897b011e0c8c025408f85861aa400586050b6e142c09283d50f0e382a025c04b0c1217dc04789930386003435484f5008e357c025845305860484101858303f203b445780c10f1a1dca025c00d0586237c1ad85b90b5a09d43dd400d801a0d44047400d8406182430380470096003408a809307a60f3c16980af05c222ba006c1bd0019012e025811f86b6023e2dc85ad12fa1eea025c08f000225f42be800b22ea0454229811f1c02372466b8db50f02384c63f8357095605fc02583a91545047e16080930556012a08acdf106c1023e160804704060b4c057892b05ae19a43c188ae809725f42be800b22ea16e42dd8db91cba375c6d28ddf0d5a37c427a845318e213941c48d3309560dac54c400d8c12181c5af400b812615f40058def011e371c0058505022a09d4025800d1b2904562db857d0b5a002c0f48505022a1b6432b41158afa04bc45a408f8016013c2be8def0406023c28285830b5a0304283849f0059023e2be800b1b8e37ba045c57d025d012e0058505060e013c2be8def0d5e080c2c085830b5a22d428380af005a127c35e8860801b002c2828703009e15f46f786af040616042c185ad116a141c0578d8d005a127c35e87451b31002e30486070126002c1ad834f011600bc4a88115011e012c0fb811f1afe35dc53382b900020f4c1d48bdf16820f8c1c6800d1181047e049800b06b60d3c045808f009607dc381821f040618242c085f7023e061c130825f048e197c41e86c10b7a04b417b829714ad04b60968c8485ef247c17a8386830f047c047804b0116254401782f7030e1c1c5a341878126002c1ad834f0116023c02583a703ed047e17b809300160d6c1a7808b12a2023c02581f7005e0ae4000811f074e2d3a08fc02f04c2097c1d38c05023e061c6d58db118ce13c42658dae823f375c08f8c7109e2132c6ed43a788ae06d467641f79b72373c6d087eb030e0ae40004187875205261f186551181023e045800b06b6024c30385f7059a1ffa025c00b069e16e42dd804b070e0e2404782e70001023e005834f00960d9c08a808b06b6024c0a4808f059a37220a4cd9d1afe35dc1d4800d1949023e005834f0126012c045808f059a378a08fc5b90b5a1eea047c367011e0b346da408f88ae0ea400691b480970454045821f12a200bc005834f06b6024c10186090c0e012c00083d3059a378c6ca8dc91b6a115c1d483af074e2f7c5d78df51c261b541b58a5705ea20f2025c1150116087c4a8802f00160d3c02580930d16378c6ca8dc91b6a115c047891b1a85023e2c08583011d045604582c0817b1a8c0c3408b8016012c04982f7040616dc2d6808b017a22d476680af113a045408f88af09aa0356135861e817b002c02582f70b6e16b44be84d5099e09cc0aa80d48117002c2db85ad11be022c13a8d5f09a9022e00582f70b6e16b404584d5099e06d408f8ecd0e19022e00588df05ee080c2db85ad0c52228413584d11f560f5417f400b8b6e16b400586ad03ee135404586e10f59022e0458093017a2544017800b0b7607dc897808b06a2024c30486070c8e462400083d31af632fc6bb8c63139a0ea45508a7f071a05241d241f783ee0b3400581f71abe1ab417b82030b6e16e43d8862904d21e1c366865713da0bfa0fbc00b0d5a024c0fb87830c8e22d20fbc1f70c8e) (q (ReplayFast.packedGroup 6 0x34346eb8c9f1bce2de46994201836a20c20f3c5b70dde0f540058c3c839f3bcc0e78f628223024c3788ace8107024c50c8ed480ff024c1009087006a01bc23d807f024604440598ee11406211446a8981070901fe04986970ef20804843847b008e135c82c82a521be01fc3e681b517223b8479080fb03cd01fe049803500de11ec101850b09da4364059810108fe23744258083140601fc0bf8ee100a23c84055815a89af024c0238969036a13b426b8f20840308041338f4c8403024c29881b50126408c2a190e304023b8402a80351e42161c0a58859232e0b3c11290e106da0b8c865454381260d6c1a88f210a86429a100c09300aa048402382e10f9a432c27681b506da0b5c790817f16060894871888906a2459c85389ef040114c60bf8385836a3c820edc0931f1d018603080930ff2028c3d080e3101e0bbc04987f901461e844078641002a14c427088b50c8e011c3f286630d7e1a840d483850f6e24448fc827715662ff40ed8cb1035e12121c2c09309c2011c1c2466381261fe42ad453181261fe410780a280c3024c3fc80e314ca028c2fd86070c16183c030880b0faa1f4c3e887150cc61b1c6a88093018a032c09281130a620e1448c46c78126138430f82ba8d7f024c00a83d707750e161c282228d43024c3fc80a30d42038a35cc09303b51a86049880b0c820bbc17187330e7a22d40658efd03b5021e38f80868357024c0d5466f812623422ffc561035511ae2358a86849f093c72a85ff174a393a2ffc25d127d045601e80ab0229167e08e8d5089d713fc27545558cde19f43908518876f024c15980331dbe0edc81044ada1ba0acc800441b9e3a3c1c79084d91e450ec6283804912d10dbe352821a851332ec58b428580ea08da119cf051e260a9c792421b8dea12220dbc28304660a1410e85d30435039613a87b681c701e405140618c6a018206fc69f0c2501e603c91210712035c532879101c901e63db9121071206dc06b8a6507622c6404980151056209407191c30fa20a2437b8b230d9e184c31a85f906de1a1c3508bfd0d12031c2aa80df1612371c90a8d59156626dc03c883702863bac4cd85791ff5037e412882b01ae2f7c3e080df1b8e35621d8d1c30bf61e843c783b11999037e0ce80df0e7a30321c4c093005e038c063820b0406470c3e882890dee0e220dbc0e323861f4414486f7036e00bc04980c70406082c1c4c663081106de04980d7224229948e1828908360e246e38eeb1ab206a42a984ad036e0dbc1b244ada242035c0d48d59002a166453284ad0af21edc85c8779182e30445fd87e7137912b62d091c28713038c063804707120a248e180d72242299407180c706de3af4111436f8fa21bdc31a85f906dd106e06b912114ca038c8e187d105121bdc20d80c706b6198c3db85a106dd106e06b9121002a299407187a12386371c77581b51ab206a42a9841b176215e431a87bc88373e7c7cb87e708a2305a1ddc82b17d1038e07182cd01ae4484071802f23860a2437b84ad089e1c82071d1210d7d031e8e182890dee2c8c3f780d7002a448459184e1118e114406383bb01c6106c2cf8bdc88372c8c89083bb07b22c2420d8bc101ca17fc3c88b2c81c7038c6a8830901c90eee4d983d913ad031e8e187d10512031c27080d708d204840da802706ca1e442f886b8818f032c8e187d101ae0a241dd8469036a0d341b285a10f2249c42f880c68d7f113c27144ad9b8e024c0518b23124a142c14486ef09121e2c06583091aa21d8220cc4191d4e43ac25590f08833106475284ad21d910662548418896b12d446444cd9a2637446c887411b31023604684cc8d2719a43d6468b98fe0ac46384665a07e0aac842465585620aac78546478caa191a330c2a31ce5197e78882a31e3119662d186c905620aac3ab903e8b4719643af85a28cb343643ac90848caf422486f874d21c9191e82f86472141195682f82b1054641ca323c2ab2089135e0bf8b028123013c41f92cb22ea024437084d68c431d5c3b290888c0b2ae40398d2c855f0abc6e5452d8faa1c9a157c52d05660abc846400f8ed6003a127ce5504b6093a2a2c54f0a89173659e8ad083cf161c0f345ad94a61aec0f4873e8ac302bc25a87271b25149e3a1874920090bee02d805f05f620bc181403f8ff200fc3fd451b86260c441d04315862a0c5c1d045198406081c27044fd8a161dca0dec1bd11a23002251c6c70cc20ac41568ffe884b15242ac8bf681df03bc251802c80c7018c2128a5b00e62aea278cee309e23b7227ac0ef09d103c60cf80f0887f10fc6dd44e5808e1f320b8c8cd08060aac1598fcc80d701ac8f4817089a303440608684899f1f3c393449f8376463c8ef8efc891b3ddc47582b3054e39ca212c06319ca10921c3c7a5070d057e0af8c1a890b06ec21b445b9dc23b3c45884d91db9115e7db82b32061114e5a883db16dd109603c811e88073e0c46643ff81261c4207bc4b501ed0ff616986cc87a718c430b87f2875f027c4558006874f348c4028d10874303b4528438d812615820dcce51037238e2127c24f04ca39221c4c203043a039218dd0df063643521b5c0af05aa204c8918726843f07d440086210a16194a105c2030d5a03920ecc20b10a1061e0fa84fc81af10ec06b412d83b22ef206bc0d718e604b410f836b0986) (ReplayFast.packedGroup 6 0x453c791888f006205fc4248081094a12ac05a404b812614c40158e9f006e354400c9025216a093400490e51fe20a0401982e305ca4334771836d01fa260c86d888900fa21f486a869b187500de0498019204a42d412680550012439416c905b05823fc401b90df00963b8c17090cd06da08944d588888097024c32e80fd21aa01f486d4041812600ac74f8019204a002487284ed05ca3b8c18d80fd0a0e436a01bc153150500ae049800921ca006481285310056354417182e5047a09e486690b51dc6437c22a836d066900ae049800921ca0b6482d82c101260024872802b05ca3b8a015c0931fe242d412092008033024c00482df21c9002604985310012023401580370032099c3238d50806f00ac04680090a6200dc133804a806f024c027402b812600dc86d90250056019200cc0932112023401b90db00121cb429880ff02020c3c0238ee31d3e3e4405584e500b6010400c81ef03ca2c14912404b80963542015c093022e3a7c01b90db00563e440da8f23006242d408fc17f00f5045e04680090e5a14c411382731aa102d68c090d4811b024c01b90db00120b04032c753211100de0498037009f1d448444041805e010410180ab09ca013c92c93430866078c24a404f812621ac91281ed011900de049802b001200dc139827504ce42d474f90df204a378402a8321111e2244424890100ca013c86a868d09561b4a027c0930056002402786af092218ac791835b2266439a032c093001200dc1398e9f04ce409413a84ed0a0e0c6a02fc17f0731012e049802b001214c436880150096035c514402b805608f401bc0090a620b043318d508057024c85a80930012011c844802b047a1cb42988de31bca098412f824721be3a7c81285810782247c69c83010bd205bc25d83810b9100ae049800900563a7c049823d0a6200dc84482c1016a354201bc093008e08f4131824921be4094032933d02e60812015c23d001214c40208db301261cac00a400981263fc402f8009006e00ac74f805b012608f42b890df04b642d2015c09304aa090c0154037812637946f1853100be002401b84e10156135c08f8e9f0a32045408b805b05da43340b490250d6e42247f88dc7081e4354108887b232e056485a4117807a06d43df81af0ac212141e481a7027a4d0c2ae8116823f024c0b4902500be00dc84480091fe214c40199165023e2224021887d058d064e6c983c90ac105a6049805f006e0ba4270411f812600dc84480091fe245948f38270816b024c11f403781263fc401b8e9f0066002402f853105ba4094190888910fa09c416380438a0e01243e640378126017c02d8009006e437c13c8570806f024c396851c8013024c02f8ff1216a002412982410057422416e90248013024c02f811f1d3e42d402d8ff10a62378c6f281bd1e4600dc00480b5052a0b3c34c820d0426439c343869b21aa13142cd80430c9216442c7802b02d24b1c0c981af0cfd0b3e049805f05d240947f8887b232e46a46fb429581263f0a004c0931fe206f47918037023e3a7c3968f8901261cb427082270a62002413c887b1aa20832004c09322da465c02f872d0a62416c270822705ba09e48128d51001106f6049805f023e3a7c049805b036a0554198810f037a1382106c093041a3fc2136c033078e21ec106411f8126047c84490db01263fc402f82dd204a090c019829500f508fe21d801480f70c84447884900aa02042ac807a80bf09b402f80932112047e049823e80bf024c771826d2112017c74f80fb1fe20954019805309c214c408f817d00f6211443e827107620b1e67490d4823f024c771826d2112017c74f80fb0a62047c14ad0b5012605fc50e427181262a0c10890df00fa435202fc09304da422402f823f8ea6436a02fc09304da1cb402f823f04e2195a11fc09300be08f413684e11dc63fc4298902500ae449c444887d052a024c844821121aa01f479d405f812609b48448ee31fe214c402f902500ae08fc893888910fa0b1c10890d5098216a404f42c781263fc41369089204a08fc77184e10a620a561d88b7921a9017e049803d04da138405785190a62378c6f2805f1a72488c01684c9097205a416387a50b9109b60498ee31fe214c42c28e9f007a09b415a905b22a2225c8aa91950e9e436c14a90251ad6350486f84c1216a1a3c86a825b0076442a14ac0931e860b3a136c0930e5a161474f82270b3e09b413c8f88844f024c11382790a3a437a136c0930b0a3a7c7718ff10a620a542cf90df047a09b434790250d420dd420786968d43024c11e8ee3204a3fc42838697a1aa00ec69e458580de024c77186631fe23a7c34b80fd21b6161415a905b22a2225c8aa8a8321be01f442090d48b0b024c74f8ee30cc61a5c07e90db1fe200cc2988d510b0a024c11e826f00fa40945bb90d48b0b024c7f88ee31d3e198c34b80fd1f2214c46a8823d036a3c8c86d803300a6437c34790b502fe084c32d8881094a12ac42f90d5091616148244697812614c400a80d709ae080418e46638126191e00a81f51f21089e0498531044e00522c0c61f0571145628a873e8a871a7c45f45318126135c0f9801489af024c7c8449181261294255849121a9045e02d8117236511fe08891a0853f024c1a582a1053d11ee04985810542081c37a85bc87ab364c48e43858126))))) (q (q (q (ReplayFast.packedGroup 6 0x39b2056c0931c59023e0498ec280af024c83b402581263a1a00ac09309c2222c19e85fe800b0054191802512f6001200ac025002a025c3684015812600140128627035e20042858925002a1aa4317802f103e20a449080930ece1d3c47d87a6804b024c0478025005e001440082a1009e015c313408f924a0012012c005124a009202bc50b0a1e062c0da8a8b0e4a0d92012c323012600144008057004a031c07b813f08d202b405e808f038208a43d481d308be10cc1c88183088903de400862f01a207041a440c78126009445340bd817a024c00a802f07b20014400805703a5023e0498015000a200402b802f011e0f640e980bd886a0e22047c025011e02b60aa85eb067d023e0498015004a2b6419380051002015c2cc8c45005e12642068bef124e29ac2198b1312660e440e08168804b024c00a80051002015c017846303da078c0128499124e023c1ec8b130712312c20f84010722030406881690f4a034a047c38903a5009604981e303e2118c00a80051002015c017844b004a0f6440d8389122e0604521402583e2118c002880100ae00bc2258025036a0d341b286a5015a1a0c0c0808f14dd00960f18463000a200402b802f131a06d41b286a5015a1a0c2224005812600bc0128c81017a0464002846303c6053c0638445012600bc00a8463118e0c8c063815903e207b422581d3083e29bc0c086811596123403980f682b3024c0f181f103da00bc22583d91036290c5a18afd155201cc0c086810919053e05e8323081100160498469017a053c4be8119190200bc0ac8435000905664be81550e51001611487c30f6e0d6c002414f82a6046604980bd05aa11a401787ef0cd20b545d187ad05a604640da856106ba16ec2dc838b1fa9045e049811700123c341528f14817b024c31381e3017a00520a6c09320960a9483b40bd8126320401288b706aa11bc2cc81ed081a00bc2258435085a074c0e8844503020f6405e85510bc904ee09d86611cf904ee15582b11cd1045e32a865e81ef2d0c1ec8b6e817b0f640ce8cfd039211848a4877709f22b0a03cc3a5113e18aa012c079004a024c3188799005d0096049802508de024c0128079005e02f40c58158817b024c0f88025005e166403c87ef1d9a05bc0d781bb008e1bec37e846705da25dc15d86e10aee18ca012c02f00f2046405e800d0ac2009205ec079017a03dc1b240bd80f202f41ae80f7836a00960498024817b024c3c2811900f20d4c05e87a5004a00bc2b085bb1a0102f6049802f05b204ec7ea82d5127603dc0dd846880f300bc03c866f012601e40178c81029e1f0c00a8d45093200141ad834f017a1eda03cc02f1902053c23181e300f2045c0728408822f024c017814f1902118c0f1807906a2082c08b897d03a61b2c3aa8d04822f045c20440798126231c03c801503a60f640a6414f812600bc232835508de119c00a81ed036a10342168435021e32040e8849902d2074c18983d91626312c59d814f0f3a21d443c8855129e201c3a1874f2606197a0b7c6930fdd043e08782ab054641f20b4cbd107b22ed20acc88b0ac1054e04988e4829b312c20f8b12822f450c20e410fa0720ac482840578e36013e100809300ae045c027846901a2062c6e3862d085a0d241a181b10fe2043c8ef404f8f9e013a08bcdc701961e341b28097036a354448e410f91c6000202bc09300ad03fe0498be481c341a41538ffc816b06b445285cc8137024c7c6408d81820344389406b8126142c27040658942092a02bc8d11b8d013e049871c80973f8c82790c31db23c6c88690c08083152447a40378126155a015c0931e6500660a6813c8013024c29880410826035c00c843b00564334035800921ca012c28d908905b200da025c0930a62010420980d7003210ec01590cd00d606941fa831c8057024c0208531082610ec00c80d70742178c015800921ca378c6f2804b08920d9c3d282e305f20bd4177851921123b8c812905b0622015c05281c5044a1724444888f0d8a458c426892301c21b9428a404b812614c4209843b0032035c1d08625005600248728de31bca0e7c0d2913105c60be417a82ef21123b8c812905b06224b0402b80a5112e226c8ca884d261a038435885148083024c02084128057024c209801900124394298802b005e035c18a908905c64334025806b03ca0eca025c09300124394209801901ae14c4015802f062a422416c82e3006f0fdc18e402b812608f42098531061a422421d8d508033024c00a80930096006484480371dc63e440d7802b0c9603ec74f803d0e56002487285311bc637940278065013615cc02e8809185d019604980371dc600ac00c908901f63a7c2658f3a809f024c00c908901f63a7c015800921ca16b479d404b812600248728de31bca189400c9089006e3b8c7c881af226200ac32580fb1d3e00f439585190a62148c2af8dfb0e7a1cec30892210bb2026c02e87710b7a08642708c970cda345201bc093006e01060f28f90806f024c015800921ca14a431285311bc6379405584eb1f22192c0d78d930d863bc2015c0930032422400490e521b603fc0808ee31d3e104c395810f05e2138413b862121bd0066049864701260064812800921ca14c416c905b09ae00ac74f8055216a093401b8d51009609d402390df00821ad43e68ee3036a) (ReplayFast.packedGroup 6 0x14051812b11e6077c0e8858518020be20f0c2ef05f1077e00280a301c6202c09588f30f421904532893703be074402381e103d61d74704873d117907ae00281bb212e36342e18d93117a443c775852b0cf607e20f0c005014604ac4798f9f0eba3daa0efc041080a0ffc83d41d1800a0bbc071412b800a028c46580050bce16c405181d102560fbc299829283b31e443c285f124ca182c1be412b800a179c2ee927703a2028c3d08d5901c6104c09581df147e1aa434e879106121a240f081d90fca400c8818257048a426416d903283c33fec87e8257048a424c16d902c825700142f385dd24ee07446ac84130fce076409583ff217504ae00285e70bba49dc0e88d5908261f9c0ec8f990bd6172c0f0812a83bf00142f385dd24ee07446ac841321fe430422c81de83b300142ee85e7136e317c23e81d883c30014071840d0eaa1c1c60b8bdf15662ff4211890b121e45244708b3b09662c2403a81e10351077e0028d5b104a26da0e8cbb103a203aa0ecc82b1851075e4158ac683a3001405185e70e7a15ba075c0050146038c93281d10b6211cc075844083a3001405192650c1e17ec47980bb1dd6049409180610a5a0d640e1418b800a028c53285750af2062c2d0926482f7001405188f301c629940bd85750af2126c0c592650c6a110417082ba8317001405187a114ca1cc439b84c30f7105ee0028689014623cc09280051dd6048c6778dd882af001405180e3088e00140518413104a2f741ec88f300821f9c3f287e90fbe3564583819d1dd600145838ab1014629940d481f90a423eb40fb8c0a8083001405187a114ca17ac020815507d232448f54041800a028c932860f0bf6055c09581870bd623cc071840d02f6055424881c303d606a42ba8fb9031620945ee8b0718160674020418b800a038c2068c1725de42ac584417b800a028c2f588f301c629940aa92650c1e182c2fd81c303d634dc17082ed05760be431a86a302f5061e002855a82f715e41be40238b02404a002c005064e008c002415386da0da40e44005800a07d40bd832302a6076416a818682f7087c002402f9d960acc7764005805e0f9c002402f800a0fac00283ed02f60c140178005084e075c56c81a503be1024191842b04b606d416982d903160d9405b852f08261ea404f857f03a208a41d38073185e39643a782d082f700140eb802f084e2b640d28305049a077c20483230856096c0da82d309ae1a041ba80170816104c19d817b0f52074411482510afe01cc0c583650f661a7c31c8c57258d0c160178005084e075c56c81a5064610ac12d81b507920d7212dc1df08d2096c30386010f9e10243d481d1045201cc246858d18a6027c34083050a5e1e22204c44f0911075e0eb8004874f027c1d3806318ad0996298810f0d92099409d432388122e8c2138005064607621fccb9d0a7d066628e85a4816717e41fc866b0331024e04980b28bb3024c32c45a38126168a256c0930959106e049841a8b9b024c3454233812608ca2e1c0930cc91556049855489e3024c278445b8126116a2d2c0930b491476049851c8807024c20145bb81261d1a157c093055d1466049851887a7024c1e945ad8126222a17bc09305ed16a6049913e86af024c1ab403f812600fa0f4c09303d110fe049843e8a8f024c2a3459f812621fa2cdc09311691236049848c84a3024c128434581260d120b8c09302e1164604988a28b13024c2c440b9812602e22c7c09311590636049818c8667024c1994585812623e22c0c093117515de04988c68ae7024c365457181261e622aec0930dcd128e04984a28043024c0104557812628b2202c093080914ee049853a8053024c01441678126059a2a8c0930d21152604987d883bf024c0ef453181262eaa294c0931621148e04989488a2b024c66544f98126340a270c0931dad135e0498ba08993024c66c44c581263e2225dc093228912860498d04842f024c10b4499812633ea1a5c093069512560498bca8923024c627433d81260cf2242c093264111be0498fd288d3024c97a4467812642e2232c0930b85118e0498fb488c3024c69a445f8126377a225c093204511160498fee8877024c76e4435812642ba219c0931d3110b60499054883b024c841440f8126428a200c0931f150fd604990d287a3024c80f43cf812643421e5c0931bad0f1e0498ede8783024c86b43b3812643721d0c09321150e660498ea08723024c874438b812643821c4c0931dc90e0604990ce86ab024c85b434981263e4a1a1c093204d0cfe0498efe866b024c686433181263fca18dc0931fd50c3e0498fe8861b024c79a42f98126138217ac0931e390b3e0498ef4858f024c78a42a1812635fa14ac0931c6909de0498e8284e3024c78f4263812633b2130c09318e1070e04981c284b7024c1e8424d81260f3a125c093193d09260499074848f024c74b424381263a72120c093210d08fe04990e2844f024c859421981264232108c0931d4508360498ff48417024c808420181263f420f8c093210907be049902083db024c7f641e381263c820e9c0931d9d072604990148383024c7a341bd8126405a0d6c0931cbd069e0498f648307024c7834181812639020b7c093216105a60498f7c82b3024c73b414f81263b2208cc093079503de0499056818f024c81d40bd8126)) (q (ReplayFast.packedGroup 6 0x9c417883b305d207bc02a9165111e2124315816e86af051c076804d062615640f8414786ae051c209414d80120f2c08b817f02990f7e62684128797056415280bc86af104c0918886810f021c02b429d8c46104a130c261079612ac22f425f83e6104a12cceef0825094e3a183a080f30b1c124807900ad014605784b50ac201420edc18103b612ac200409182b2024412042318bc226ba0e7c1cf0462056412c82008463097c12981b8839f0094281825500ad068e0f183f50b0e08fa0b4d14b077a2e4a095c35712fa1542048c4ab08390226775847f0365014602385190bfa1824301860f034606840d285d5053a19a43d6840700a206c403e8089012223ba028c1b10346069414e86690f5a011c28c85d5046208f4028882f02d2073c7a28f691de638f47b89127006a222442d8be302963d841a8812a859f082c1d091271112216c5f1814b04920d4428a416982d2013418980ed189a00fa0b4c1a3034a0a7433487ad008e2e2c28c85d50c1a068441780ef094a05a416780cb0112490c2b742cf90060f7a0b4c41f0562102c2048169059e05fc0c0441f9b521024205c31301d9102625280cb011215bc18880d70441101e0d18047034a0a7433487ad0a3217541188282880b0e641e084ab07150ffe0d683d10956112a1f8c41d0a724252049c4d301260132131cce704c60ac467c420f84460f64107431d89560132076c0ed1c6e0c72076c03f01da259436e831d87da0c721f7c43d02690fb606b803e87d7178402643e9888e04d21f3c4a7217d057e0b9816c800b00140af4315800a0c521efc0050a350f26002845284f7001413d412d800a04b21ddc00511550ee60028700858b001416240a3800a028a074c00501d102d600280b4863b001418e43af800a20721d3c00519dd0df6002879486e300142414239800a08e21afc00513ad0d6600289d8867700144ea4327800a35420fcc00503f10c960028bc2864700145e04305800a301a176c005138d0b460028c0e853300145564293800a2d2212dc0051829095e0028aae84a30014606424d800a304a122c005180908be0028ad2845b00145a74229800a2d42111c005156508860028ab4843f00145404215800a2ce2107c005154107de00289dc83eb001460d41eb800a2c220efc005161507760028a7483b3001422441d7800a30620e8c00517c106a60028bde83232e5c8ee40778c4a00fa031c04d00c601dc076418b8eda1dd41b0418789a601320abc7a30d9902e605f80b8809b00fc06b8157007e01340148c2a809b209c02640d3887212ec0698d1d09a2173a0abc821009900a63c6835f00510136026803e81a71e9421c83bf05320314069404d800a178c026893114890136026815701f2178c3128bac809b001406b8325000a035c5ff804d0f3a11b45dd404d800a487457f8c5917ae06740ab8bf50e562aac06b8bff145621c431d87c71386107c0268bf9010a136c2e8857b146e29141178879129e21cc0b088070b561cb43a8849706e214d20abc0d7000a0c940ab855f248d055e002815701ae2ffa0abc005243a2bfc7778a450e562aac0ab842502c203740938bd70c4a20641f88bfc82f70f64004416d819e11720abc00517ee055461080d7104230920aac645007d04de0b188e882573dcc10a8ef281d70afc43582fe81c7067c0ee409d834a119204bc95106c9021e0bf81a7036a0b1a030c2c70a2a04cc1a88248809701ec1e8404182c2302201fc0050096027401f87910d3a018201fc0050082027402580a309c601843d9864114ca00fc04b8087044219dc36b86c1258e1a24065800524ca1684307860b044216643178d5101a249c438a87ad02da151c2894087800a010402580a309c6021c030409d800a03ac01f804101461e8499a80e301960272075c0050082028c02587b7007e299406080970f22138c3c280eb0ce21fda075c7910f420a74261866f0d721eb449b82670e7216ca04bc0050082156a043ca651921012e6e3803e808300fc3cf803f01fe4acc04b87190c5a03441118571009d00fe2098041010e03ac09588210bce00fc1eb813700962fc209bc7a124ce04dc3fa403f81d604ac4108087008218c471b85e713f600fa095c82b01d7010471b80eb0082021c2ef8005045903ae002808713a2177c020403f8f1a00fa04fc6410442203c8c785da810f021c71b8040810f010404383ef0af2025c20380051046001404f80ea810f021c77540eb875e001c4158604810f010407f878d0e460f7c73c844f0bdd012e9598041800a3564020854f000a012c6ac80410aa606a4051853d0a96209c61f915d1851012e0028d590082154c0d480a30a8a14f42a7915d1815010600280a3025623cc0718041080a0ffc0758155010e062c0e8907b041e0b846a8880b05aa0b0402540eb800a028c0718447030e00140208d59014620ac41381d71626058453283bb10ee06742cc887118be055c3c2879101d630fc31b87c1197103ae00287910f0a04ac0518a6503b217c4075818a82af0014051812b23d501060028157030e2f7c60b80410146038c20685991632111c0028ab3182e2c240ce819082af001441280a3025623cc3d08a6523d61ef434f81870772055c93286770b421b5c7388d5b02f643fc3a1910083a30014051812b0f4229940e892650fa61f442fc87bc83a3) (q (ReplayFast.packedGroup 6 0x60c0de817f0ac20e94245829b0392138436b8542806300cc21d807b03a500b6076808f036a00c400486f50d3a4684276804501fa053c0168388808b13241e781ed03de0ecc5bb83c680631c0c01881ed08520edc1d9403181fa053c1c484f1005b10ec43381d2802f002c0908125018d003e038800b0102022400783990782005c0168121069100b634e869b00660c9c01b823d09da142c02b83b2802f01c400783c107320224040800b01260e2c20281250a1609740268037005a1a9411980ab0721003e044808100e2002c0188433017a1a6c37580450126090c27e81250a161acc00b84fb006e1a94108808306fa0b6c16e8025048e0fdc0568347014a09dc2ab8369001d020e018800b00e202040228051812604941408326809734f4056404580e210cc01d869b00160114193823d04de00940d68d3d042602b443d82e1232e46a41234045801604840c0403181120204038800b008a024c01880510d3a00cc193823d04de00dc276808300960f3c0f7869b00aa0e6c893404b8066020c0bf804b00661a6c02bc4a9047500c60448071008a024c040800b01aa1a6c0288327047a09bc02b84a9009a01c4049869d006e144401840578066015c0f740c7a46e104a022c08900e2142c01b86a5008a031c06ac2f5036a1002063c13f06c901160408089001604942858043064e08f401b86a5008a04fc06380ab0e9208fa063c00b0a1600dc27e829d1afa1a9409280ed008601c42528075095605ac0d1872b06fe095c4108ac4808b010c0388045009a12ac0f181b503b50116038850b006e1a9402184130bc2454a016c50b002e0dd439181b5008a00b43e680b10f3612c2055c86d0d3102260448402813708c4026408186620204044c74300110206038831b0372002c0408093088a049428586b3064e00dc11e86a5041a0c340da8959067d0206040804303d9020634e80350112053c08982dd064e08f41868503036a0202044c0fd00c203b2041c16f086a0d5443381bc80f70c8434d8336809f1e1c02787e280a3104c2f1805080e3026c02680ab0016020c0448507064e08f4076807b0012031c16c82d305ae0354256920f03da07bc1e3807111d90356026855901d9031e07685590b09026e04485070a1a00c2047c09b01fa023a05dc00d1b2502ae0448413012323c41fc9174811339fc024808312d201ec076848d0f9a085c07e8585001236f43aa838c810f002426282d90b0a1d5c1c640838092020c1ef8259091d020e005812504be0ef42094081867e047c2314031a44e104a005c00b006201ee353850f006d01e626a804c8063104c005803100c21a7404986a50d5206cc088911d017618f46268a3906fe159c026873f04c202442028aef0e9a2494242406181960222028c56b0efe1dca018c03124a6104a018c0ed001600c40218313012210740058043048208040ac85290a161dcc08891a10d4a08640288d57008a1dec16340518016142c3b9811123421a9410c87dd01da02ac29181b512720b1a021c50b0d3a00de8d081110ee500c6005850b008e1aa46ab82392342079c15e400b828e002c01b823900a200c406a810100860244026807900c201ec7664079820200dc11c8051006203540218091009a002c0a3807b09c9018608080c7010602940ac8053028e03b429181ff008600dc11c8051006203540da806104ca04040ac80530086107401a80370472014401880d50122021c040406182b2107401a84710482210c422882d11aa01840cb40438202056401b800b028e03b40218507076214142918083230237bc11e81b500a6129425e915906a201e2028c14701da0a842e6859b01f6092c17885ba8063014435c8051006e011c0058147036a06ec0d78437020200c409582830a0904ae120820b00120f2c26c841c806300241e581010416015408b8031006e002c28c807d0d4604ac0a6818b0c260b3a080c1470815014601b80470016051c076851907623b34276862f00a20a6c0d284370fae04042fc861e82030c4c17b4037828e03b418981cf028e16b419e82f9006e069c163810106660804019800b076203b40c688811106217c46d8253032209245f1807502cd064636080ed0a861bfc0c9819084a70b1c20e80090dda0aba0d3c0ed036a0646174852282cf080401982c7031a220442f800904021a540198167010e466c32d418d8012461c100410180120be401b82eb07421d0429d40378016051c17c83b1020201340488333041600dc0768009031a06d429182f104a50636076804d00ea0b1c100803305f200248d3887b1102465c42f814b17c61454124869f0ede1af419083a082030ccc10580550012080434a8033028e0be405784a50202355c02282c70cb6059a080c00b00f715a4209400b828e03b40c68271034e06d4004800b06660be408082f1058e08041d082e900621a5401b820b00af0cdc190400b828e03b413881a7035e06ec0da8357094a002428c800b047206441e58117020200c4185861f04d604ac02b814d0416015403d80790c560e841a888452262086446a85f50a9a062c2ce841c8617051c0768271034e08e40c885d90011069e0c08101034d06461ab814701da063427282f1035e0ba4317800b0a32014414d893d01260644243427186ae12940a380ed031a00240f8920f01360c2c15281b501ee) (ReplayFast.packedGroup 6 0x19c433c82f90cea0444334804b036206fc00380190b06007c32191908033006402581b5037e19f4338867905f2011433a8eeb0362033c05f86f10de607a407784750aea27ca00cc2f90de61bc402581bf036216bc0da8650800f19e400c8007009606d433e867105f2011433a8eeb019e02fc37981e9060207540ec80d701da12c4437404b80ee0114067867d05f2006400386f10de607a4334804b035e00fc31e84151b26160c0288205009e0bf2028c301009f027c0ec401f803e160c9a0863f2321012e0e181a1033e00fc02280cf0032001c0f4804f040a012c17e404f8032001c0f483010097035c0ec404585f21bc437986710cd2012a01bc03d2632175200cc0370032247201bc0770ce219f417c8019034a19a404e839f0de21bcc0f486e507e616bc1a9813902da08e469493190bda04bc000828b112e455462a804519b9006611c81a5037600dc33e82f90de61bc42d78019073e04440f486e51b26329c2c18001025e05b41459319112e22648aa88c5009e21040228c76809f341c1ee8334808b26a44208255106500de17c86f10de619c4334847b0696184200cc2f90de219c4334862f1b8e143c03580cb053e070c23d834b1515001e3388669000e06941a2400785f2044433c86710cd219f421786f10de60064003862f1b8e11ec1a580a31b26194a003c66905f207a401b80bf019e011433e800702e60452003c66905f200dc0308019022219f41b386f10de607a40278007003e160c6c986430c7e4d02003c1af037616bc067816d09ea0814033800714aa11d4660863d194d001e0d781bb000e11dc11c81af037616bc6c98ca71a76383409780f50d3637f2027c66905f200dc0678061003219f40f4817302da13d41028067009e001c7ac8f6b1f423ce47a5825504d9013e52a84750bc205a2025c47b06960f5200cc2f90a1619a437886f303d2018466380191b26012c17f804f01e62bdc2ba404f8cfa044427e815e80970be408884fd019e02fc34240198cfa0be408884fd019e02fc334806101da006428586790ce210bc1b386f10de607a42c1857d02da03c4077812f046a4c642ba872b009e08d417e840d26320c648fa804a809f18242fb8d2b1a0e36646c388390d3603d2025c215043e0a4c11783790451006617c86790ce219a433e842f00c20c5411e82f9022207a433e866900c213f466380bf019e0714025868505fa013c0759319244627b408a84b90bd217541bb8018809f08f4338866906521b8c3d284c71a5633ac631404b819e011634282fe804f00fc0d582f9015e0f4c0da836501ae0114199800b04720be42d6856105361cac013851909861e14025804f0daa0eec03183db08d5013e29d85e306660be492983b1058a12645ed831c809717e413f404584720be42d6856105361cac0138519007a178c015879109861e14335890d008717e4668402b836a0d92013c0150a32009c30d82f9015e056c1a0835c804f0314065801f0356046c091800b0666128c2cc802b009a49dc25484990562009a015c2f9015e146472385e71981009e24c82ad1ff9005e4d290fe801f10640c3400b804e005c005800f12fa0662013c00b00e2003c4be80930d52142c01b401780e2002c007897d0126005c354850b0f0d005e0058071001e25f4049812505c60b9416c832704ce08f4004845b002e10cc05e81ad04861ba40528b351112458c46a82910aae0d441a782110dda0a5200bc00b001e01c44be8093024a0c9c13382d900120b8c2ae8031001a13e411c8027017617ec30780170ce61f2c3ba87d1227a104c1c18153242211e200bc00b001e01c44be809305b213e40158239006202ec37b82e30406225400b8351023203fc3ed4031816213aa00bc071001e002c4be8093024a0c9c11e82d904ce002427c8027006201c4005800f12fa024c092832704ce002416c82e508b613e402982e30aba005c19781b506c1005e038800b001e25f40498125064e099c0048027047a005c46988dd232e212c48383ff039218ac1a78182804f009c1134017802e00c61fa807f047d005e004801707a2103c483836d069e223420d88b900bd00ae005800f00e225f40498125043a0c9a013c43509b206f200bc4d9032e07241a784e0801f002c00782df0016003c16c8031008612340158055002e1614092837101da009c11e82e30dbe16442bb804d06da01d4112888d1172481200bc00b001e0b640188043091a01c400480170952013427c8121064e1b7c013c00b001e0b64021848d0b3e002435d807101da0b9410b82e30b2203f42bb858509f2009c28484130c7a484406b8734804f010c01381bb008a11541d340458d7617bc64940438d3a013a018c00b00e2014200bc31b055210b2007c00b00e2005c049800f015e066427e850b053a133c4f083cc805b142427f81930385005e00780710016005c193823d04de00b421981b9073206b401d869b05ae012a016c00b002e0c9c137823d001e01c416a82d7005a010c018833107820e24884835506860e04019805306da0cdc1124031864e08f413782d50062140c231830f06420db4186888d036a22e402f833e80630c9c11e826f05ae00b4021800900620704190888910fa469a018c327047a09bc16b802d0086002434a803300620e1469e8327047a010c00491a71102217c0da826f08c2)))) (q (q (ReplayFast.packedGroup 6 0x3471f4003806a010c01280231d22000c735802102460acc727827505b23a3c3a08e928043000c73582b50069000e0118e91004a017c72780210d56000c44b9155222638cc2c980530eb63a32001c00300463a4401282ab009e22040618054809f008c748805f1c9e0094889804e80ab38ac012803500c20e8c02a4061918a008c7488025055600d4183804318d231b488280a701520f8c3f087ed020623fa001c0231d22017c727802505563a041d480028043008c02f8e4f1d2200941558e8b00c2008474780230eaa3a42010c209004600d449a80df05c60082030ce810752210443d916d0005017e0118e91004a0aac16080348047015c01a802500be0b0c1ad898b1cd600341a88e810752008c0ad405f8d4a00d402f8e6b01de0ada02fce4f006a009415382c880430a1c01280211d1101561708e88809f0d4c7194035809e00d474987511ce9013e74787631ce9010e00c80431cd6009402b804f1cea03f4158898b1d21013e02780431cd6047c16c8e8d1d261d1474886f5018d013e74780431cd6015416c804f1d25015610380251cea03f41588e91124a25ec0db82e70505013e08f874b1d19010e01282870032163c15182a71cea393c08f897d01d23a34747874b1d2500f601282a7110a24a41648e910fd6264201ace3f007a00d40188c6f18d6364c0da834d01be0d9201ace75006a1d74748403d9cea1d9c7464035817e0b32010c02102d100ce01985b5241600fa019c595007d00be038803e805b30044a88007012e1e1402180b6803f31640ad4013964e056a006c03f24a60484091800d036a06bc0dd81e5002603ac2f1834d0c7a0c243c285650b7a007c2cf913102e21d0c3a4838d04f200ca00fc5e30aca0c2406b823d04ea0d441c3846503b2056c00f84a10eaa15ca009c1b50242048c0728364801f00f407c801d0255003602b8121024606d4006835d0202224c1b2876f05a6003c140803f0c7a0b5416b82d9040e06bc09a8013005a17e403d92530dfe04b403f8034805b02bc10380d111fa22bc2188560802718f40578207002601b409588af005a26ba007c03f0c7a00340908123036a0b5416b82d305b2081c02b805f04f206bc0dd8135020204ec2ac836506ba03c4449800f185e192c795400fa45644d46ae806b0b1243d40178061022100360908123015e06d416a82d705a6081c006827304ea011c09580e3035e003c300860b0326013c0929263027a338447e404f85a60b540908123015e011c00682d905ae06d41398275001e1c9c0dd812b0312081c02a864b009e1ab4072404f815e1c9c300800d040e174c02782ca80ab182c28986af0112174c05e809302ad003e0578047035e081c071812b0016039c01a84ff0a02061c007855907c2046c08a8075089a00fc395829901ba077201ac1bb035e16bc6c985c10c7a065409240338242048c11e800b04de01f40b5803520363eec81782a70066403c67482d5110206d481588b91e1211340bf839c806b0484091823d04de01f40b5800b02de03840908123001601f411e826f02d605bc2c8805503fa11c401a816d05c60b840b88217224e2224446888f10fa458c45c80a519d23f2a052c00b054e0294423883b073e014409881b507f63c0c1b3817f072905b601a8121024605bc2c88055047a15dc1b6816d044905be0908123047a0b6416a81b502de05cc01a816c82e701541908225218a0db487d416fa1de3ff485e8f2906da11340bf870e82db222443e8121024608f40b68ce91fcd05b6090888d1172222443e8123047a33a47fc836d089a0e5a0b5c48d1cae3ab473282d705b21a6c01d8e311a7a3aea0b4c3a302b5059e31283eb0c9d058e91b803e82bf221c01f415d810e00fa0a7c625010e053a0adc03f01ae056c413882100ae2fca02cc38f02c601d40c7827d030a036406d805907c5056e06b81d11032015c0d4415981ba05dc4d18c22829f0fac0a7405980b2230a0a9c0870c4a178c076864e829f01dc327414d87de10f425d414787d6482a09dc3eb00e2193209cc7c5045503e607c88ce825b03e46fc409981f20262095c0f91aad04a607c89be824b03e40fc412381f20c9a076c56701d9032e06580ec82430484076411f824a03b208ec12901d9021e0f980ec80d7021c035411b87ce061a08cc1af093d04567178186805f00bc1e34113851207d2088c45703dd040616c836a81ff007417d40fd90ae002a07dc057041d03d609d800a81e7015c1e4405f80be0ad2029c04900a503c602b836e81bf1db406f40ef80ae086a075c05709f903a602b881e81ab015c1d340c780ae1e5a062c0570ee502fe02b878a817b129424940bb894a123a026c4bf009902d6260804c815b1b5402640ab8db60132051c4b70099027e265804c813b12f40264093893a0132047c5e323ee0ce4620408982ba28d2041c073063d020644b9155108101fe2db8df280f71b840264077809a15b407640718ad20132027c5c70b8a013a035c5a30011019e364800904820a9421040638e5600fa030c44d06da04b202fc11d0f7d015e014803e80a7141c8c2405187ae002a027c2d907f9012e2e18494808b158c0264007852e001a01bc5d70a82162a00fc40d01d2450c05a40199dd603b2003c2f90de21bcc0f4867d008a001c98c803702da160c11c80770c21001e0228eeb0cfa) (ReplayFast.packedGroup 6 0x6d40aa800f03ae00642cc825b0e5608842e881f700e20c94028802d045101460118553062e145a00fc155001e38dc00f81d6802f1b3c00b8186805f00d42cb4029804600bc0a7813f095d005615083a91aed003e031800f1006015c13d400f807e008c0af880303ca021c01480510bc6206492981eb001e011404f825123ee0c8c0028158801f057c043805103ca00a440c835f02fa04a403b823d009606d4007828f002a001c261809680a3008c0af808700a2018403a85d702c200a40f2880310320d7c0358065145621cc470886906c604fc2cc802d049a02a4116406b813a026c189807d1cf9019601183590676178c312864d00ea05842a98035002601c40028599049a186423e8037086639bc0a1814107ca23048b68e85120a213c0824061804601440b0802902be021c2a9862503ca200c1f588190c9a011412884dd0e5e05dc06e80cd0a3e23dc0938035033621e402e81cd015a02ac035800480bb451c03c40518052057c0f2881903d5012e3d186d700c9011e0228166804700fc0118047011a024436e4047904200fc02b802301ae022a018c63d0c4a021c00c809d0622194c076811f04c61ae402f8f668047209c011402f810e189400c81c3013a01b4024402387da2064049401d8d4a025200ac00b110e021c312872b002a193401783ea802b221c00580870e5600bc443864b00160b34022809f057600c4795800b059a0aec4438087035e011c312872b0c7a364c361805d12a20262005c887010e019c0d78047082a1894395863d013a0054189801d015e02c42cd804b022e364c325800b004618a402282bb0d861ef2005c087062602740338047002a02bc025859b0162015c395800b01ea0144030802702fe043a028c09d00ae01b402881eb044602340668075008a0942054c47d082d005600a812a814f005405c40a5802a155204ec0150189026e00a80d480bf005402f4095802a1c82049c0150609024600a82ec811b0054122408b802a30e2033c03f0ab214dc04d40338066019a007c015001d000e1c980730005005600a9253007d0186030815a811318e40ad407f829a056a038c0d302b501ae1a2815a80d30e7c1dc40678a92056a02fc3c302b5016e80c815a80a7174c0ad404f8536056a024c1a502b500ce21c815a802b00546e3402f92a204a2013c27b075e0bca00dc04f00a608b200ac03f003601f42858519019601c42af872b0626005403f841503ca054404640158e5601c406880c100fa142c28c80cb01f2016c00a81e503a9005600d807d0e56032c068807101f203fc28580c10abe00bc31e85090bc6076400a8629004e01743d782bb0e6a1942017c3130e5614641f4807f01f200bc00a80ff0c52203415d402f8e5618f407c80150c52009c02e864b122a20bc35c40278b3620bc266401b81a201f4285851909fe142406581a50036009c314803f0c7a01c42af872b025203e4134802f006610fc3d5829b043a1852019c14d0e5618f42f18032805f016c284807d0b7200bc3619319078a0c0a019c31301f205e402480570b3613346ca82ef0e1200146c1402f8b72017a013c07d0a16009a00dc50b00fa009c00d843d0065006e03480890a1601f404586670cd20aec01780d1018201f4285851909fe0bc417588af00c21cfc065855f0a4a0494670801a805f142c283807d01ea019c03583f1095600ba045c2390112069403e850b0a3213fc28487ad01224b8c045409180fa142c15d4089834a01f4285851909fe14243518ef70472022428c86bb0117185437d859b226101a60d2807d0a16146428481c306b601a43518ef7069e00fc2af808b195e1aec8e686fb08c9022e28c8089944602ca034c03f0a0e01f40658071062601a203fc00b00ae056c02883d903d603ec142825080fb00340af407784a207ac085822280db1c240bd406b8626032a030c6410faa364a02fc5bf185d01361df815a8093017407c40439b8e00fc0248035009a36b405d86ab00860ef2026c03f07d600d44d74043836a2c6a01ec2e303c100d601e8063006a00fc03b804d016a0084021805f00c201ac16d82d300d900160028095022501b60cc806d00fa1d5475d825d201101f688390f91d7241bc3f38451074601cc111861702b501b63a48743065a3adc8368451100a0e8c039815b076a0882035c9090e921d0c195852680c3017c16f824e80bf0aec49682f88087010c01e8035007e0114038863d009a027401086250ca2017c00382bb05f23bf402481b5035e2c9c03080d7019244f202fc035007e02743128651009206d402f4061963e16a202fcc01006a00fc03880d700aa45f42d44055809e0a3c029c8190451013e410882716dd010e01f8035013a01342be85b900e22e343da403d806a00fc038808b0c4a011431e809d025e29f409781b5035e04648ac87f1194d00d601f8507009236b405d86ab19190096022803e804703e408e4021807e00844a881cb1bdd0086048803e8007008401a82c1004200d400182b51cd5000e0118e91009e3a4c3a28e8d0e823a3c0018e95004a1fac7278021006a0c1c0218c6918da01f4745884110f6220401e916d118a13cc277915107c6041c1d683ab10aa23fa027c035009e0b8c744404f80463a440018e95004a1fac010803505b20b947358e2b074637b4061402380420b2401a4021806a)) (q (ReplayFast.packedGroup 5 0x1861bd802280b702840074053803e2802028c01f13fd013e18c800e80970f5c00740498622003a023c451001d011622c800e8087007c5ea403d8e16008a01dc54b004500e600f8c42806f007c624402d803e2dba012c821001d005e00f8b168023009401f9247007e2ea4007801f002200fc06b8821162d0046008815d02c500460b181b5006e005c0b18011001a0b02008c00f0046007c2a9831903e2362c84b8f170e160084849847109de13cc01c82b9207e0524011800f03fe1c2c31d819d075a00b441a80db01b221c47018877112e05940084037802e0274166402d801e18ec0ce81c7075a37fa00bc163005a00340218016805b008c00b8553005a010a00bc01f001e008c2a98163063218ec00b81f121263f5c01684710d3607ec01d8037007a40fc0da8f17108221ec440888322da217c46288db07c610440ce83ad1c320364742828d02ca137c43b887110ea021442a848106f6052a01ec0230aa600b415f40378046007c00785530632005c8498fd7007607ec238802d03e2058c84b8519019e06d478b911310f6220446283e3082206748478e19007a3a1409884f4802f058c00680450592008c2a98163001a005c1e781ed078e002406c8705056a03dc040828c802f008c2a98163001a005c7fd8ee921fe03640118705036a0ad47939067266e240a00bc163001a005c00f83e3118623048aa916d108200da00bc00f0046154c18c8411033a38640238023001e154c7ff803b03f611c40b1800d108221ec742816510ee21d4497885522da0c6408682b500de012400b91510ed1011e0078411008e0b54011800f09e613bc06c819d0822154c0b1800d0c7606d40248e03075a225c8aa885d1082345c78085f30b4e00e443c814502ca21da024c023001e154c0b181b5001a033c208804708e23f1c78781fb0076210443d8e85026204cc8238209007a13a2023c0230aa6058c0068ee71fee43cc06c884110f645b415a8e0320c1011600780230aa60b8423340378046154c3be82b5120a3f1a016c09d0945007e413800f801e00fc06b801f0b32096a00fc023001e00fc06b805703ea18743838887010e1cac1109253005a0b440228075243a077c0b0801f08fa00dc09f808f064a01a45c3887111ce13da016c023007e035c007872b044248740ef801f110e021c09c805703e900a601185530105007e1f68023005a003c00f81f50e0e0274004815503ae1cac110859904b61744014807f03be01c4192805101e60334168804b062618940fb82390092011c02d8373001a014c0448d950c22013c37c84e6808f008c09f81b502ea011a014c00f02a600a4168402d82be) (q (ReplayFast.packedGroup 4 0x11c022807f000e003c020885300c1000e0008019001a01d4012804f007e00ec06b921d002e014c0288003006e008c0218069003e21948a4805a800700fc01792528003001401f800700220fb400080250071000600683ed007e053c000806f009e019c005802501ba08dc18f8013081a01340324001807e002c0008c01001a000c06b8054801b00fc39580d7004d000e01f8003029d001e01280d7002d00160a3803e8003002c052803f029e013c1f586250c7a193401a800500020a840e287a50b92028c02e4001807e0fac31280010ca2001402280470056004400580a7000e00fc0a7804f0c4a18f400e81af1af641e417c861108863be2002c03f01ae0094005803f07d6189432680352416053c027872b0022001401380170072017406e807b005200b2000c03f029e013c1f5872b0016008400680d700ba01ec00080151cea009c039801a802b00fc395802500c6009a000c03f07d6189432680a3015a01ec351800b0406053c027863d18820d4401984c3038a0a5c88b801500010036160800b807e004431283eb00160034328400b8c4a18f404e803d0012012c0248f6f1b2a06d4023800b08de017c17c400f8062003a001c003001d008e0478022803f003c011801f00b101a609b800e800b007c0024065803e044a031c01f0211) (ReplayFast.packedGroup 0 0x57001a000c04e803d0012012c024803f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35473 : (runProg 6 (evenMask 217) (s35473,get4 s35473 0) p35473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3210 u128 128),Z7476,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1560,Z5762,Z1560,Z1560⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3493,Z7652,Z165⟩,⟨(R Z1039 u92 92),Z4942,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R Z6829 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z372,Z3733,Z7820,Z372⟩,⟨(R u87 Z1198 87),Z5269,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1976 70),Z6296,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,Z7196,Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),Z4120,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,Z5459,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6460,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z7355 u16 16) u92 92),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3273 56) 64),Z7533,(R u65 Z26 65)⟩,⟨(R u90 Z927 90),Z4792,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1591,Z5797,Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6692,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z193,Z3546,Z7683,Z193⟩,⟨Z1096,Z5002,Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z6136,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z6853,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3799,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u87 Z1230 87),Z5320,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2021,Z6336,Z2021,Z2021⟩,⟨(R Z2781 u120 120),Z7260,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4330,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,Z5493,Z1467,Z1467⟩,⟨(R u43 Z2214 43),(R Z6494 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7385 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7573,(R u65 Z64 65)⟩,⟨Z991,Z4857,Z991,Z991⟩,⟨(R u87 Z1615 87),Z5846,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3598,(R Z7755 u92 92),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1133 70),Z5040,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1876,Z6188,Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R Z7056 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,⟨(R u90 Z1286 90),Z5371,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u56 Z2055 56),Z6384,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2841 56),(R Z7305 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4552,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1503,Z5670,Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R Z6544 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R Z7413 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,Z7606,(R u65 Z118 65)⟩,⟨Z1007,Z4884,Z1007,Z1007⟩,⟨Z1653,Z5980,Z1653,Z1653⟩,⟨(R u49 Z2499 49),Z6800,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3654,Z7788,(R Z323 u23 23)⟩,⟨(R u87 Z1182 87),Z5212,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1913,(R Z6240 u16 16),Z1913,Z1913⟩,⟨(R u124 Z2674 124),Z7140,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4042,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5398,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2079,Z6424,Z2079,Z2079⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7332 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u78 Z805 78),Z4604,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5716,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6584,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3167,(R Z7445 u92 92),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3248,Z7483,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4746,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5768,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z173,Z3500,Z7656,Z173⟩,⟨(R Z1063 u23 23),Z4951,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1771,Z6102,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z6840 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3756,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨(R u70 Z1984 70),Z6304,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u56 Z2749 56),Z7211,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z596,Z4216,Z596,Z596⟩,⟨(R Z1410 u92 92),Z5465,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2176,Z6468,Z2176,Z2176⟩,⟨(R u124 Z2983 124),(R Z7362 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3280 64),Z7537,(R u65 Z30 65)⟩,⟨(R Z959 u23 23),Z4798,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1601,Z5809,Z1601,Z1601⟩,⟨(R u109 Z2361 109),Z6735,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,Z7701,(R u1 Z213 1)⟩,⟨Z1102,Z5011,Z1102,Z1102⟩,⟨Z1850,Z6150,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,Z3817,Z397,Z397⟩,⟨Z1238,Z5326,Z1238,Z1238⟩,⟨Z2032,Z6352,Z2032,Z2032⟩,⟨Z2785,Z7274,Z2785,Z2785⟩⟩,⟨⟨(R u109 Z660 109),Z4362,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,Z5501,Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z6504,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R Z7390 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3357,Z7584,(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,Z4861,Z995,Z995⟩,⟨Z1621,Z5862,Z1621,Z1621⟩,⟨Z2476,Z6779,Z2476,Z2476⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3609,Z7770,(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1137 70),Z5050,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1881,Z6198,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z7073,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3875,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),Z5375,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u56 Z2059 56),Z6394,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7313 u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5685,Z1510,Z1510⟩,⟨(R u107 Z2241 107),(R Z6554 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),Z7418,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7614,(R u65 Z128 65)⟩,⟨Z1018,Z4893,Z1018,Z1018⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5989 u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),Z6806,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3671,Z7794,(R u87 Z334 87)⟩,⟨(R u87 Z1186 87),Z5221,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1931 109),(R Z6248 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z7152,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4056,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1361,Z5407,Z1361,Z1361⟩,⟨Z2086,Z6432,Z2086,Z2086⟩,⟨(R u56 Z2863 56),(R Z7336 u16 16),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1547,Z5737,Z1547,Z1547⟩,⟨(R u107 Z2277 107),Z6592,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3174 64),Z7453,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u128 128),Z7503,(R u1 Z18 1)⟩,⟨Z906,Z4773,Z906,Z906⟩,⟨Z1575,Z5774,Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z6666,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z177,Z3506,Z7663,Z177⟩,⟨(R Z1068 u23 23),Z4960,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1780,Z6118,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R Z6844 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 Z381 70),Z3761,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u56 Z1216 56),Z5302,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u70 Z1989 70),Z6318,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2759,Z7223,Z2759,Z2759⟩⟩,⟨⟨Z613,Z4252,Z613,Z613⟩,⟨Z1421,Z5471,Z1421,Z1421⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7366 u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z7553,(R u1 Z37 1)⟩,⟨(R u87 Z968 87),Z4812,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1605,Z5826,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6744,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3575,(R Z7735 u92 92),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1110,Z5016,Z1110,Z1110⟩,⟨Z1862,Z6160,Z1862,Z1862⟩,⟨Z2575,Z6870,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R Z1275 u26 26),Z5356,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2046,(R Z6364 u92 92),Z2046,Z2046⟩,⟨Z2827,(R Z7296 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4512,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1481,Z5654,Z1481,Z1481⟩,⟨(R u107 Z2228 107),Z6514,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3080 124),Z7399,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z88,Z3393,(R Z7593 u92 92),Z88⟩,⟨Z999,Z4867,Z999,Z999⟩,⟨(R u64 Z1629 64),Z5962,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2484 u128 128),Z6784,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3620,Z7776,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1143,Z5197,Z1143,Z1143⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R u56 Z2647 56),Z7098,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3976,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1342 90),Z5381,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2064,Z6406,Z2064,Z2064⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7321 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z752,Z4570,Z752,Z752⟩,⟨Z1516,Z5700,Z1516,Z1516⟩,⟨(R u43 Z2246 43),(R Z6564 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),Z7425,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z154,Z3462,Z7627,Z154⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5994,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3680,Z7803,(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),Z5253,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1955,(R Z6264 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z7175 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4080,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2097,Z6440,Z2097,Z2097⟩,⟨(R u113 Z2930 113),(R Z7340 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z817 78),Z4676,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u90 Z1552 90),Z5746,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2310 45),Z6608,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3189,Z7457,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u56 Z3266 56) 64),(R Z7526 u92 92),(R u65 Z22 65)⟩,⟨Z922,Z4787,Z922,Z922⟩,⟨Z1582,Z5782,Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z6680,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z188,Z3522,Z7676,Z188⟩,⟨(R u87 Z1082 87),Z4993,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z1789 43),Z6126,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z386,Z3769,Z386,Z386⟩,⟨(R u56 Z1221 56),Z5315,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2006,Z6326,Z2006,Z2006⟩,⟨Z2777,Z7234,Z2777,Z2777⟩⟩,⟨⟨(R Z617 u92 92),Z4296,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5480,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2204,Z6482,Z2204,Z2204⟩,⟨(R u90 Z2991 90),(R Z7377 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,(R Z7568 u92 92),(R u1 Z44 1)⟩,⟨(R u87 Z981 87),Z4848,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1609 87),Z5837,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3585,(R Z7742 u92 92),(R u65 Z239 65)⟩,⟨(R u70 Z1127 70),Z5024,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1870,Z6180,Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z6875,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5363,Z1280,Z1280⟩,⟨Z2050,Z6376,Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R Z7301 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4536,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1494,Z5662,Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R Z6534 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7406,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,Z7600,(R u1 Z104 1)⟩,⟨Z1003,Z4871,Z1003,Z1003⟩,⟨(R u64 Z1638 64),Z5972,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2491 49),Z6790,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z302,Z3637,Z7782,Z302⟩,⟨(R u87 Z1178 87),Z5201,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1889,Z6220,Z1889,Z1889⟩,⟨Z2664,(R Z7131 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u90 Z501 90),Z4026,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1352 90),Z5389,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u56 Z2068 56),Z6416,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2853 56),(R Z7326 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z774,Z4583,Z774,Z774⟩,⟨Z1528,Z5710,Z1528,Z1528⟩,⟨(R u107 Z2269 107),Z6576,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),Z7429,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z161,Z3467,(R Z7644 u92 92),Z161⟩,⟨Z1034,Z4935,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6006,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6823,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3707,Z7809,Z353⟩,⟨(R u87 Z1194 87),Z5259,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1967 u6 6),(R Z6278 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2719 113),(R Z7182 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4100,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1399,Z5452,Z1399,Z1399⟩,⟨(R Z2101 u120 120),Z6452,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2946,(R Z7348 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z828,Z4704,Z828,Z828⟩,⟨(R u90 Z1556 90),Z5755,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2315 109),Z6620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),Z7464,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,Z7477,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1561 78),Z5763,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2321 109),Z6640,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z166,Z3495,Z7653,Z166⟩,⟨(R Z1040 u92 92),Z4946,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6830,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3735,Z7835,(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1199 87),Z5270,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u70 Z1979 70),Z6298,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z7198,Z2734,Z2734⟩⟩,⟨⟨(R Z588 u16 16),Z4192,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1407 u92 92),Z5462,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6462,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2973 124),(R (R Z7356 u16 16) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3274 64),Z7534,(R u65 Z27 65)⟩,⟨Z932,Z4793,Z932,Z932⟩,⟨(R Z1594 u23 23),Z5800,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2358 109),Z6694,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3547,Z7698,Z194⟩,⟨Z1097,Z5003,Z1097,Z1097⟩,⟨(R u107 Z1828 107),Z6140,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6854,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3800,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u87 Z1232 87),Z5321,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2025,Z6338,Z2025,Z2025⟩,⟨(R Z2782 u120 120),Z7261,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4332,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,Z5494,Z1468,Z1468⟩,⟨(R u43 Z2216 43),(R Z6496 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7386 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7574,(R u65 Z65 65)⟩,⟨Z992,Z4858,Z992,Z992⟩,⟨(R u87 Z1616 87),Z5852,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3601,(R Z7756 u92 92),(R u70 Z283 70)⟩,⟨Z1134,Z5045,Z1134,Z1134⟩,⟨Z1877,Z6190,Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R Z7059 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,⟨(R u90 Z1287 90),Z5372,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2056,Z6386,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7307 u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u78 Z720 78),Z4554,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1506,Z5671,Z1506,Z1506⟩,⟨(R u107 Z2238 107),(R Z6546 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3108 45),Z7414,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,Z7607,(R u65 Z125 65)⟩,⟨Z1008,Z4887,Z1008,Z1008⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨(R u49 Z2500 49),Z6801,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z328,Z3656,Z7789,Z328⟩,⟨(R u87 Z1183 87),Z5215,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1918 109),(R Z6242 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u120 120),Z7141,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4044,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5401,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2080,Z6426,Z2080,Z2080⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (R Z7333 u16 16) u92 92),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u78 Z806 78),Z4616,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5724,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6586,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u64 Z3169 64),(R Z7447 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3252,Z7484,(R u1 Z9 1)⟩,⟨Z883,Z4749,Z883,Z883⟩,⟨(R u78 Z1565 78),Z5769,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2325 109),Z6660,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3501,Z7657,Z174⟩,⟨(R Z1064 u23 23),Z4955,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1774,(R Z6108 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6841 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3758,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1213,Z5276,Z1213,Z1213⟩,⟨(R u70 Z1985 70),(R Z6312 u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2750 56),Z7215,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z602,Z4236,Z602,Z602⟩,⟨(R Z1411 u92 92),Z5466,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2177,Z6469,Z2177,Z2177⟩,⟨(R u124 Z2984 124),(R Z7363 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z3284 56) 64),Z7542,(R u65 Z32 65)⟩,⟨Z960,Z4803,Z960,Z960⟩,⟨Z1602,Z5816,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6738 u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3559,Z7708,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1104,Z5012,Z1104,Z1104⟩,⟨Z1853,Z6152,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,Z3823,Z398,Z398⟩,⟨Z1241,Z5352,Z1241,Z1241⟩,⟨Z2034,Z6354,Z2034,Z2034⟩,⟨(R Z2786 u120 120),(R Z7293 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4364,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1474,Z5502,Z1474,Z1474⟩,⟨(R u43 Z2225 43),Z6506,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),(R Z7392 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z7588 u92 92),(R u65 Z69 65)⟩,⟨Z996,Z4862,Z996,Z996⟩,⟨Z1625,Z5868,Z1625,Z1625⟩,⟨Z2479,Z6780,Z2479,Z2479⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3613,Z7771,(R u78 (R u70 Z288 70) 78)⟩,⟨(R u70 Z1138 70),Z5056,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1882,Z6204,Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z7076,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3881,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),Z5376,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u56 Z2061 56),Z6396,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),(R Z7314 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z748 u16 16),Z4564,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,Z5688,Z1513,Z1513⟩,⟨Z2242,(R Z6556 u92 92),Z2242,Z2242⟩,⟨(R u109 Z3137 109),Z7419,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,Z7619,(R u65 Z130 65)⟩,⟨Z1019,Z4896,Z1019,Z1019⟩,⟨(R Z1675 u128 128),(R Z5990 u92 92),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2508 113),(R Z6808 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3672,Z7797,(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z5247,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1939,(R (R Z6256 u16 16) u92 92),Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z7158,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4062,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1362,Z5410,Z1362,Z1362⟩,⟨Z2090,Z6434,Z2090,Z2090⟩,⟨(R u49 Z2902 49),(R Z7337 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z814 78),Z4666,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u78 Z1548 78),Z5741,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6594,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3176,Z7454,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3261 u128 128),Z7507,(R u65 Z19 65)⟩,⟨(R Z907 u26 26),Z4774,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1576,Z5777,Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3517,Z7667,Z178⟩,⟨(R u87 Z1070 87),Z4961,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1781,Z6120,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6845 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3763,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u56 Z1217 56),Z5305,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1990,Z6320,Z1990,Z1990⟩,⟨Z2768,Z7224,Z2768,Z2768⟩⟩,⟨⟨(R Z614 u92 92),Z4272,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1430,Z5472,Z1430,Z1430⟩,⟨Z2201,Z6476,Z2201,Z2201⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7367 u16 16),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3320,Z7555,(R u1 Z38 1)⟩,⟨(R u87 Z969 87),Z4838,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1606 87),Z5827,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2382,(R Z6754 u92 92),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z231 65),Z3581,(R Z7736 u92 92),(R u65 Z231 65)⟩,⟨Z1113,Z5019,Z1113,Z1113⟩,⟨Z1863,Z6162,Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6871,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1276 u26 26),Z5358,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2047,Z6366,Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R Z7297 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4514,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1489,Z5656,Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z6516,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3092 124),(R Z7401 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3394,Z7597,(R u1 Z89 1)⟩,⟨Z1000,Z4868,Z1000,Z1000⟩,⟨Z1630,Z5964,Z1630,Z1630⟩,⟨(R Z2485 u128 128),Z6787,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3632,Z7777,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1175 87),Z5198,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1886,Z6214,Z1886,Z1886⟩,⟨(R Z2652 u60 60),Z7103,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u78 Z496 78),Z4008,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1343 90),Z5384,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2065 56),(R Z6410 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2850 56),(R (R Z7322 u16 16) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z753,Z4572,Z753,Z753⟩,⟨Z1517,Z5701,Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z6570,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z7426,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z158,Z3463,Z7628,Z158⟩,⟨Z1027,Z4926,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5996,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),Z6814,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3683,Z7804,(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),Z5256,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1960,(R Z6266 u16 16),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R Z7176 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4084,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨(R Z2098 u120 120),Z6442,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2934 113),(R Z7341 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z818 78),Z4688,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u78 Z1553 78),Z5752,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2312 45),Z6612,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3201,Z7458,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3267 64),(R Z7527 u92 92),(R u65 Z23 65)⟩,⟨(R u90 Z923 90),Z4788,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1584,Z5788,Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6682,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z189,Z3524,Z7678,Z189⟩,⟨(R u87 Z1083 87),Z4994,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1815 107),(R Z6130 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3793,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1222 u23 23),Z5316,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2012,Z6328,Z2012,Z2012⟩,⟨Z2778,(R Z7251 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R Z1438 u60 60),Z5486,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2205,Z6484,Z2205,Z2205⟩,⟨Z2999,(R Z7379 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,Z7569,(R u1 Z45 1)⟩,⟨Z986,Z4849,Z986,Z986⟩,⟨Z1611,Z5841,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3586,(R Z7748 u92 92),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1128,Z5028,Z1128,Z1128⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6878,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1281 90),Z5365,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,Z6378,Z2051,Z2051⟩,⟨(R u87 Z2832 87),(R Z7302 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4546,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1497,Z5663,Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R Z6536 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7407,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3413,Z7601,(R u65 Z115 65)⟩,⟨Z1004,Z4875,Z1004,Z1004⟩,⟨(R u64 Z1640 64),Z5974,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2492 49),Z6794,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z305,Z3639,Z7783,Z305⟩,⟨(R u87 Z1179 87),Z5203,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1890,Z6226,Z1890,Z1890⟩,⟨(R u124 Z2668 124),Z7137,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4028,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),Z5392,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u56 Z2069 56),Z6418,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7327 u16 16),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z775,Z4584,Z775,Z775⟩,⟨Z1534,Z5711,Z1534,Z1534⟩,⟨(R u107 Z2270 107),Z6578,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3153,Z7430,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z162,Z3488,(R Z7646 u92 92),Z162⟩,⟨(R Z1036 u92 92),Z4936,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1731,Z6008,Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6824,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3708,Z7812,Z359⟩,⟨(R u87 Z1195 87),Z5263,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z1969 u6 6),(R Z6280 u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2720 113),(R Z7183 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,Z4104,Z559,Z559⟩,⟨Z1400,Z5453,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7349 u16 16),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5756,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),Z7468,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3220 64),Z7479,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5766,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2322 109),Z6646,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z167,Z3496,Z7654,Z167⟩,⟨(R Z1041 u92 92),Z4947,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1768,Z6022,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3738,Z7837,(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1200 87),Z5271,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1981,Z6300,Z1981,Z1981⟩,⟨(R u56 Z2737 56),Z7199,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z589,Z4212,Z589,Z589⟩,⟨(R Z1408 u92 92),Z5463,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2155,Z6464,Z2155,Z2155⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u56 Z3278 56) 64),Z7535,(R u65 Z28 65)⟩,⟨(R Z957 u23 23),Z4794,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1599,Z5801,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6696,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,Z7699,(R u1 Z206 1)⟩,⟨Z1099,Z5007,Z1099,Z1099⟩,⟨Z1837,Z6144,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6856,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3810,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u87 Z1233 87),Z5322,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2028,Z6340,Z2028,Z2028⟩,⟨(R Z2783 u120 120),Z7262,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4350,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1469,Z5497,Z1469,Z1469⟩,⟨(R u43 Z2218 43),Z6498,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7388 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,Z7576,(R u70 (R u65 Z66 65) 70)⟩,⟨Z993,Z4859,Z993,Z993⟩,⟨Z1617,Z5855,Z1617,Z1617⟩,⟨Z2435,(R Z6774 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3602,(R Z7763 u92 92),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1135 70),Z5046,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1879,(R Z6194 u92 92),Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7062 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3868,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1293,Z5373,Z1293,Z1293⟩,⟨(R u56 Z2057 56),Z6388,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2843 56),(R Z7308 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1507,Z5675,Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R Z6550 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),Z7415,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7608,(R u65 Z126 65)⟩,⟨Z1009,Z4889,Z1009,Z1009⟩,⟨(R Z1672 u92 92),Z5984,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2505 49),Z6802,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3660,Z7791,Z331⟩,⟨(R u87 Z1184 87),Z5217,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1924 109),(R Z6244 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,Z7142,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z525 43),Z4046,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5402,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨Z2082,Z6428,Z2082,Z2082⟩,⟨(R u56 Z2859 56),(R Z7334 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z807 78),Z4620,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5733,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6588,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3171 64),(R Z7448 u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3255,Z7492,(R u1 Z12 1)⟩,⟨(R Z904 u26 26),Z4750,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1572,Z5772,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3503,Z7658,Z175⟩,⟨(R Z1065 u23 23),Z4956,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1778,Z6112,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R Z6842 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3759,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u56 Z1214 56),Z5293,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u70 Z1987 70),Z6314,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2753,Z7218,Z2753,Z2753⟩⟩,⟨⟨Z609,Z4246,Z609,Z609⟩,⟨Z1418,Z5467,Z1418,Z1418⟩,⟨Z2178,Z6470,Z2178,Z2178⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7364 u16 16),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7546,(R u65 Z34 65)⟩,⟨(R Z962 u23 23),Z4808,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1603 87),Z5818,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2363 109),Z6739,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3560,(R Z7733 u92 92),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1106,Z5014,Z1106,Z1106⟩,⟨Z1856,Z6154,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z399,Z3828,Z399,Z399⟩,⟨(R Z1253 u120 120),Z5353,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2043,Z6356,Z2043,Z2043⟩,⟨Z2787,(R Z7294 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),Z4508,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1475,Z5508,Z1475,Z1475⟩,⟨(R u107 Z2226 107),Z6508,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3044 107),(R Z7393 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R Z7589 u92 92),(R u65 Z70 65)⟩,⟨Z997,Z4863,Z997,Z997⟩,⟨Z1626,Z5902,Z1626,Z1626⟩,⟨(R Z2482 u128 128),Z6781,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u70 Z289 70),Z3614,Z7772,(R u70 Z289 70)⟩,⟨(R u70 Z1140 70),Z5193,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1883,Z6208,Z1883,Z1883⟩,⟨Z2626,Z7078,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z486 78),Z3885,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1340 90),Z5377,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2062,Z6402,Z2062,Z2062⟩,⟨(R u56 Z2847 56),(R Z7315 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z749 u16 16),Z4566,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,Z5691,Z1514,Z1514⟩,⟨(R u43 Z2243 43),(R Z6560 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),Z7420,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z7623,Z139⟩,⟨Z1021,Z4897,Z1021,Z1021⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5991 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3675,Z7798,(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z5248,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1943,(R Z6258 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2700 49),Z7159,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4064,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1365,Z5411,Z1365,Z1365⟩,⟨Z2093,Z6436,Z2093,Z2093⟩,⟨(R u113 Z2924 113),(R Z7338 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z815 78),Z4668,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1549,Z5742,Z1549,Z1549⟩,⟨(R u45 Z2299 45),Z6596,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3178,Z7455,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3262 u128 128),Z7513,(R u65 Z20 65)⟩,⟨(R Z908 u26 26),Z4783,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1578,Z5778,Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3519,Z7669,Z185⟩,⟨(R u87 Z1071 87),Z4964,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z6846 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3764,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u56 Z1219 56),Z5306,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1996,Z6324,Z1996,Z1996⟩,⟨Z2769,Z7229,Z2769,Z2769⟩⟩,⟨⟨(R Z615 u92 92),Z4274,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1434 u26 26),Z5476,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2202,Z6478,Z2202,Z2202⟩,⟨Z2989,(R Z7370 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,Z7557,(R u1 Z39 1)⟩,⟨(R u87 Z979 87),Z4839,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1607 87),Z5830,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6755,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R Z7737 u92 92),(R u65 Z232 65)⟩,⟨(R u70 Z1124 70),Z5020,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1866,(R Z6170 u16 16),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6872,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u26 26),Z5361,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,Z6368,Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R Z7298 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4516,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1492,Z5658,Z1492,Z1492⟩,⟨(R u107 Z2230 107),Z6518,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7402,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3395,Z7598,(R u1 Z91 1)⟩,⟨Z1001,Z4869,Z1001,Z1001⟩,⟨(R u64 Z1632 64),(R Z5966 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2486 u128 128),Z6788,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u70 Z296 70),Z3633,Z7778,(R u70 Z296 70)⟩,⟨(R u87 Z1176 87),Z5199,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1887,Z6216,Z1887,Z1887⟩,⟨(R u124 Z2662 124),Z7109,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4010,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1350 90),Z5385,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u56 Z2066 56),(R Z6412 u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7323 u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z772,Z4581,Z772,Z772⟩,⟨Z1519,Z5707,Z1519,Z1519⟩,⟨(R u43 Z2249 43),Z6572,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),Z7427,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z159,Z3464,Z7634,Z159⟩,⟨Z1028,Z4927,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6000,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6819 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3684,Z7805,(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),Z5257,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,(R Z6270 u16 16),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7179 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4088,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,Z5447,Z1397,Z1397⟩,⟨(R Z2099 u120 120),Z6444,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2937 113),(R Z7346 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z819 78),Z4692,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1554,Z5753,Z1554,Z1554⟩,⟨(R u109 Z2313 109),Z6614,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,Z7459,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3268 64),Z7531,(R u65 Z24 65)⟩,⟨(R u90 Z924 90),Z4789,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1585,Z5789,Z1585,Z1585⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z190,Z3525,Z7679,Z190⟩,⟨Z1093,Z5000,Z1093,Z1093⟩,⟨(R u107 Z1818 107),(R Z6132 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3794,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u87 Z1228 87),Z5317,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2779,Z7258,Z2779,Z2779⟩⟩,⟨⟨(R u45 Z634 45),Z4310,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5489,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2206,Z6486,Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R Z7381 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3326,Z7571,(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,Z4851,Z989,Z989⟩,⟨(R u87 Z1612 87),Z5842,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3589,(R Z7750 u92 92),(R u70 Z276 70)⟩,⟨(R u70 Z1129 70),Z5034,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1874,Z6184,Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R Z7053 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3849,Z455,Z455⟩,⟨(R u90 Z1283 90),Z5366,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2052 56),Z6380,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2833 87),(R Z7303 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4548,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1500,Z5665,Z1500,Z1500⟩,⟨(R u107 Z2235 107),(R Z6540 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7408,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3415,Z7602,(R u65 Z116 65)⟩,⟨Z1005,Z4876,Z1005,Z1005⟩,⟨(R u64 Z1643 64),Z5976,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2495 49),(R Z6796 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3641,Z7784,Z309⟩,⟨(R u87 Z1180 87),Z5206,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1892 45),(R Z6234 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2669 124),Z7138,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4030,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5395,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2076,Z6420,Z2076,Z2076⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7328 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z776,Z4586,Z776,Z776⟩,⟨(R (R Z1540 u14 14) u26 26),Z5712,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6580,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z163,Z3489,(R Z7648 u92 92),Z163⟩,⟨(R Z1037 u92 92),Z4937,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1742,Z6012,Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6825,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3712,Z7818,Z360⟩,⟨(R u87 Z1196 87),Z5267,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1972,(R Z6284 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z7184 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R Z7353 u16 16) u92 92),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 Z1558 90),Z5759,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2317 109),Z6630,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),Z7470,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3237,Z7480,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4745,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1563 90),Z5767,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2323 109),Z6648,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3498,Z7655,Z172⟩,⟨Z1042,Z4950,Z1042,Z1042⟩,⟨Z1769,Z6024,Z1769,Z1769⟩,⟨Z2522,(R Z6839 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R Z376 u6 6),Z3741,Z7843,(R Z376 u6 6)⟩,⟨Z1201,Z5272,Z1201,Z1201⟩,⟨(R u70 Z1982 70),Z6302,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2748 56),Z7206,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4214,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1409 u92 92),Z5464,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨Z2978,(R (R Z7358 u16 16) u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z3279 56) 64),Z7536,(R u65 Z29 65)⟩,⟨(R Z958 u23 23),Z4797,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1600 87),Z5806,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),(R Z6732 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3555,Z7700,(R u1 Z211 1)⟩,⟨Z1100,Z5010,Z1100,Z1100⟩,⟨Z1849,Z6148,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z396,Z3811,Z396,Z396⟩,⟨(R u87 Z1235 87),Z5325,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2029,Z6350,Z2029,Z2029⟩,⟨(R Z2784 u120 120),Z7272,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4352,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1470,Z5498,Z1470,Z1470⟩,⟨(R u43 Z2222 43),Z6500,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R Z7389 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3355,Z7582,(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z4860,Z994,Z994⟩,⟨(R u87 Z1618 87),Z5856,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R Z6775 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 Z285 70),Z3608,Z7769,(R u70 Z285 70)⟩,⟨Z1136,Z5049,Z1136,Z1136⟩,⟨Z1880,(R Z6196 u92 92),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7069,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3874,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1306,Z5374,Z1306,Z1306⟩,⟨Z2058,Z6392,Z2058,Z2058⟩,⟨(R u56 Z2844 56),(R Z7311 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4558,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,Z5679,Z1509,Z1509⟩,⟨(R u107 Z2240 107),(R Z6552 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),Z7417,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7612,(R u65 Z127 65)⟩,⟨Z1016,Z4892,Z1016,Z1016⟩,⟨(R (R Z1673 u92 92) u128 128),Z5986,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2506 113),Z6803,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3670,Z7792,(R u87 Z332 87)⟩,⟨(R u87 Z1185 87),Z5220,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1930 109),(R Z6246 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z7146,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4048,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5406,Z1360,Z1360⟩,⟨Z2084,Z6430,Z2084,Z2084⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7335 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z809,Z4632,Z809,Z809⟩,⟨(R u90 Z1546 90),Z5736,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6590,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u64 Z3173 64),(R Z7449 u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3258 u128 128),Z7497,(R u1 Z16 1)⟩,⟨(R Z905 u26 26),Z4768,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1573,Z5773,Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z6664,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3505,Z7661,Z176⟩,⟨Z1067,Z4957,Z1067,Z1067⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z6843 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3760,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1215,Z5297,Z1215,Z1215⟩,⟨(R u70 Z1988 70),Z6316,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2754,Z7221,Z2754,Z2754⟩⟩,⟨⟨(R Z612 u92 92),Z4248,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1419,Z5468,Z1419,Z1419⟩,⟨Z2195,Z6472,Z2195,Z2195⟩,⟨(R u124 Z2986 124),(R Z7365 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7548,Z35⟩,⟨(R u87 Z967 87),Z4811,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1604,Z5823,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6742,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3561,(R Z7734 u92 92),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨Z1858,Z6156,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z404,Z3829,Z404,Z404⟩,⟨Z1254,Z5355,Z1254,Z1254⟩,⟨Z2044,(R Z6362 u92 92),Z2044,Z2044⟩,⟨(R u56 Z2795 56),(R Z7295 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4510,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1477,Z5653,Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z6510,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),Z7398,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R Z7591 u92 92),(R u65 Z71 65)⟩,⟨Z998,Z4866,Z998,Z998⟩,⟨Z1627,Z5960,Z1627,Z1627⟩,⟨Z2483,(R Z6783 u92 92),Z2483,Z2483⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3616,Z7773,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u70 Z1141 70),Z5196,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1884,Z6210,Z1884,Z1884⟩,⟨Z2628,Z7086,Z2628,Z2628⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1341 90),Z5380,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2063 56),Z6404,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7320 u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z750,Z4568,Z750,Z750⟩,⟨Z1515,Z5692,Z1515,Z1515⟩,⟨(R u43 Z2244 43),(R Z6562 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3141 109),(R Z7424 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7624,Z141⟩,⟨Z1022,Z4903,Z1022,Z1022⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5992 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),Z6811,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3679,Z7799,(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),Z5251,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1949,(R Z6260 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z7173 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4076,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1371,Z5417,Z1371,Z1371⟩,⟨(R Z2096 u120 120),Z6438,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2928 113),(R Z7339 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z816 78),Z4672,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5745,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2301 45),Z6604,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,Z7456,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3263,(R Z7522 u92 92),(R u65 Z21 65)⟩,⟨(R u90 Z920 90),Z4784,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1579,Z5781,Z1579,Z1579⟩,⟨(R u45 Z2332 45),Z6678,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z187,Z3521,Z7674,Z187⟩,⟨(R u87 Z1072 87),Z4965,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1784,Z6124,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z384,Z3767,Z384,Z384⟩,⟨(R u56 Z1220 56),Z5312,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1997,Z6325,Z1997,Z1997⟩,⟨Z2770,Z7232,Z2770,Z2770⟩⟩,⟨⟨(R Z616 u92 92),Z4294,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5479,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2203,Z6480,Z2203,Z2203⟩,⟨(R u90 Z2990 90),(R Z7371 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3322,Z7558,(R u1 Z43 1)⟩,⟨(R u87 Z980 87),Z4844,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1608,Z5831,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6758,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3583,(R Z7738 u92 92),(R u65 Z237 65)⟩,⟨Z1125,Z5023,Z1125,Z1125⟩,⟨Z1869,Z6178,Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z6874,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1279 u26 26),Z5362,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2049,Z6372,Z2049,Z2049⟩,⟨Z2830,(R Z7300 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z709 78),Z4520,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1493,Z5661,Z1493,Z1493⟩,⟨(R u107 Z2232 107),Z6524,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7405,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,Z7599,(R u1 Z100 1)⟩,⟨Z1002,Z4870,Z1002,Z1002⟩,⟨Z1636,Z5970,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6789,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3635,Z7779,Z300⟩,⟨(R u87 Z1177 87),Z5200,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1888,Z6218,Z1888,Z1888⟩,⟨(R u124 Z2663 124),(R Z7129 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4012,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1351 90),Z5388,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2067,Z6414,Z2067,Z2067⟩,⟨(R u56 Z2852 56),(R Z7325 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z773,Z4582,Z773,Z773⟩,⟨Z1521,Z5708,Z1521,Z1521⟩,⟨(R u43 Z2251 43),Z6574,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),Z7428,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z160,Z3465,(R Z7643 u92 92),Z160⟩,⟨Z1031,Z4928,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6002,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z6820,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z348,Z3688,Z7808,Z348⟩,⟨(R u87 Z1193 87),Z5258,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1966 u6 6),(R Z6272 u16 16),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2718 113),(R Z7181 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4092,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,Z5449,Z1398,Z1398⟩,⟨(R Z2100 u120 120),Z6450,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2942,(R Z7347 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z820,Z4702,Z820,Z820⟩,⟨(R u78 Z1555 78),Z5754,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2314 109),Z6616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),Z7462,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u56 Z3272 56) 64),Z7532,(R u65 Z25 65)⟩,⟨(R u90 Z926 90),Z4791,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1588,Z5791,Z1588,Z1588⟩,⟨(R u109 Z2356 109),Z6690,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3545,Z7682,Z192⟩,⟨Z1095,Z5001,Z1095,Z1095⟩,⟨(R u107 Z1819 107),Z6134,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6852,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3797,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u87 Z1229 87),Z5318,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2020,Z6334,Z2020,Z2020⟩,⟨Z2780,Z7259,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4312,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,Z5492,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z6488,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7384 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,Z7572,(R u65 Z63 65)⟩,⟨Z990,Z4854,Z990,Z990⟩,⟨(R u87 Z1613 87),Z5845,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6769 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3591,(R Z7754 u92 92),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1131 70),Z5036,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1875,Z6186,Z1875,Z1875⟩,⟨(R u113 Z2604 113),(R Z7055 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u90 Z1284 90),Z5368,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨(R Z2834 u120 120),(R Z7304 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4550,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1501,Z5667,Z1501,Z1501⟩,⟨(R u107 Z2236 107),(R Z6542 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7411,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,Z7603,(R u65 Z117 65)⟩,⟨Z1006,Z4878,Z1006,Z1006⟩,⟨(R Z1646 u16 16),Z5978,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2496 49),Z6797,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3653,Z7787,(R Z321 u23 23)⟩,⟨(R u87 Z1181 87),Z5207,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z1898 45),(R Z6236 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,Z7139,Z2670,Z2670⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨(R (R u90 Z1355 90) u92 92),Z5396,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,⟨(R u56 Z2856 56),(R Z7330 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z804 78),Z4588,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1541 u26 26),Z5715,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2272 107),Z6582,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3162 64),(R Z7444 u92 92),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z164,Z3491,(R Z7649 u92 92),Z164⟩,⟨Z1038,Z4941,Z1038,Z1038⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6826,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3719,Z7819,Z363⟩,⟨(R u87 Z1197 87),Z5268,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1973 70),(R Z6286 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2726 113),Z7193,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,⟨Z1403,Z5457,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6458,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2971 u26 26),(R (R Z7354 u16 16) u92 92),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4729,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1559 78),Z5760,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),Z6632,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7475,Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35473 ok35473)
