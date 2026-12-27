import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s29186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1324087979878400006) (lf 837753097467166744) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772278987) (lf 8265006135112823734324) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 1062937482520002574) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061901273685835922) (lf 927828389891653660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192721) (lf 8265060184905422045248) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 1062942981286101034) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940553) (lf 12215148598) (lf 14026940553) (lf 14026940553)) (node (lf 855786745484361882) (lf 1080976068271767580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 122606553661476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 9002803834970951778346) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 1144021520621748288) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042054213) (lf 112162400469046) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843423) (lf 122608297689144) (lf 1843423) (lf 1843423)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 109961363914776) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 7527109351664846848054) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145161) (lf 792721505279934484) (lf 16175145161) (lf 16175145161))) (node (node (lf 9664807044) (lf 1144021517400522768) (lf 9664807044) (lf 9664807044)) (node (lf 134702322573477) (lf 16643981340) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 9372062987713613070400) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194345) (lf 127554087092280) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496389) (lf 14228676692) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738356244535) (lf 100066161770526) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272265) (lf 129757338665068) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 855780690384846896) (lf 2056315) (lf 2056315))) (node (node (lf 12550660251) (lf 1144046259834699888) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1099005866588143720) (lf 942187) (lf 942187)) (lf 3457297))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 352293) (lf 7822239225953552613400) (lf 352293) (lf 352293)) (node (lf 100949364644900102929465358) (lf 7822347328837284118582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 8781415872393642328084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431691) (lf 102265520603164) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407757334) (lf 918834384642424860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 8855446074954330406990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 7010528450110397169700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 864791194952532022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117023) (lf 8264961087021922041886) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827037) (lf 950357389318963242) (lf 1827037) (lf 1827037)) (node (lf 2007261) (lf 8707908134668730171440) (lf 2007261) (lf 2007261))) (node (node (lf 105014032031887) (lf 98965710602256) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 116561923440716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069)) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 13745036271621) (lf 13745036271621)) (node (lf 92484965266054652776169490) (lf 7822320290746845429784) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523155985) (lf 9371846811632964010042) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 882795697656070180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44533509398537) (lf 10603487262) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279119897) (lf 900825483422728220) (lf 66524279119897) (lf 66524279119897)) (node (lf 974871) (lf 1098994316682887176) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 1098968476816965668) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282159251) (lf 918841539252813888) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669808) (lf 9371954882630858309662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 1004407182319927344) (lf 6510321749) (lf 6510321749)) (lf 2089153)) (node (node (lf 1008911880453079184) (lf 7084387473004291375120) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 136355548954736) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 936823494652919816) (lf 15906676901) (lf 15906676901)) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 1080947480969052184) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162629) (lf 7600959377255090946100) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500755017) (lf 8560027918612425900046) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 3557187621) (lf 1116979577059786780) (lf 3557187621) (lf 3557187621)) (node (lf 132505178595533) (lf 7822347334334842257472) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 96767761121328) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773257) (lf 12483584058) (lf 97317584773257) (lf 97317584773257)) (node (lf 1126002723126591642) (lf 1080977167783411740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901717) (lf 116010289201200) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 8560145027595900534826) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 972861642219094152) (lf 1080973874818842696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115941660810297348) (lf 131953610063926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 134154579509304) (lf 1843297) (lf 1843297)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 123155503644696) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906513101) (lf 7379562420672666271798) (lf 15906513101) (lf 15906513101)) (node (lf 7449976939) (lf 1062937482922655764) (lf 7449976939) (lf 7449976939))) (node (node (lf 13691338884) (lf 878304192119652376) (lf 13691338884) (lf 13691338884)) (node (lf 134152566751380) (lf 864790088797028380) (lf 134152566751380) (lf 134152566751380)) (node (lf 8855446076609906933904) (lf 8265069196502723313736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177961) (lf 936856485370658884) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509573) (lf 16644595832) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956087) (lf 112160789856286) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711884953) (lf 1004396186398179364) (lf 16711884953) (lf 16711884953)) (node (lf 13946306040905086091322) (lf 7674701315354766327856) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 1279072873654468628) (lf 810727101253779472) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 123158187999296) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 720657313366704136) (lf 1990885) (lf 1990885)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 892965) (lf 7379535382582227583000) (lf 892965) (lf 892965)) (node (lf 131405666967695) (lf 9371954895824997842998) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144652) (lf 8707655917696434176020) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113810124955787) (lf 109964249595932) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220161174) (lf 1080963973643681820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704470204565) (lf 9372062998708729348180) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 8781415881189735350308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 9150422816960100646942) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 9003083061446384140336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843072142) (lf 109960827043856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874311) (lf 116562057658446) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 6494019600652427411464) (lf 7047258149) (lf 7047258149)) (lf 3326245))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102816619602099) (lf 8265096191712208519192) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192783) (lf 9371954898024021098554) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 1098968479770247204) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731956873) (lf 819744752982736926) (lf 9731956873) (lf 9731956873)) (node (lf 11511308769138242387992) (lf 1008911876090232860) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1777863) (lf 1004396184921784334) (lf 1777863) (lf 1777863)) (node (lf 9150688575524852891828) (lf 8707800041680603316260) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6715326495144419672198) (lf 954868679756480547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460897) (lf 105565196386356) (lf 12953460897) (lf 12953460897)) (node (lf 6241820701) (lf 1004417077924724784) (lf 6241820701) (lf 6241820701)) (lf 2040049)) (node (node (lf 352291) (lf 7527136352371890192400) (lf 352291) (lf 352291)) (node (lf 7969930299079227113608) (lf 7084369478396991160372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 6862900447727854010392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802504266) (lf 8265069185507607035956) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13282196222757368004680) (lf 8707628892800135020558) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1663115) (lf 810737552788455440) (lf 1663115) (lf 1663115)) (node (lf 3825639461) (lf 12482723868) (lf 3825639461) (lf 3825639461)) (node (lf 114912858284177) (lf 8265096213702441074752) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 1044931881311469616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 483381) (lf 1144030862041055260) (lf 483381) (lf 483381)) (node (lf 6510288921) (lf 14966587448) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 8560172049193664806954) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080612379) (lf 954875284275494988) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 109963645616186) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 1044951125180874820) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 6715425574329711493144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906611405) (lf 8265006136212335362102) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 6493992585651732906004) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270731) (lf 1080971123154092056) (lf 43431850270731) (lf 43431850270731)) (node (lf 31339772796967) (lf 954862082686615580) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 9371900862525073948744) (lf 679955) (lf 679955)) (node (lf 16174948529) (lf 1071971071261786192) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216705567) (lf 131951999451166) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 1062972118612672548) (lf 761883) (lf 761883)) (node (lf 2056379) (lf 7674728336952530599984) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777399830) (lf 900799095143366672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302181895) (lf 112163608428616) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 792721504474628104) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 7379562404179991855128) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191291231262545068174) (lf 7822284280641524072506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 1098959680723943444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927820697673220230) (lf 116559171977244) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737953558581) (lf 900822184887795740) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 950352988990685192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114419) (lf 7674638258362913259556) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691175955) (lf 900827140340645946) (lf 3691175955) (lf 3691175955)) (node (lf 1144019871287689374) (lf 7600923336363444011038) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1728715) (lf 1062965521945559082) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 8707908145663846449220) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 136349106503696) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333745221) (lf 139651802185806) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (lf 3309863))) (node (node (node (lf 10268778631) (lf 3506553) (lf 10268778631) (lf 10268778631)) (node (lf 133603213615283) (lf 9150666008041444212760) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418185) (lf 7600959383852160712768) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 1062940782262845478) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520417992841) (lf 954870333990141982) (lf 88520417992841) (lf 88520417992841)) (node (lf 3959840811) (lf 918844280247222300) (lf 3959840811) (lf 3959840811)) (node (lf 2023635) (lf 116009215361044) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 6494019617145101828134) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573011789929414664) (lf 1008911880586788928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 581699) (lf 116560312827956) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 1062972119417978928) (lf 1843421) (lf 1843421)) (lf 1974465)) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443753096) (lf 7084387492795500675124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 11879637129) (lf 98966247473176) (lf 11879637129) (lf 11879637129)) (node (lf 14027432139) (lf 9150666023434607001652) (lf 14027432139) (lf 14027432139)) (node (lf 15638257865) (lf 9002803819577788989454) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 11476885643) (lf 11476885643)) (node (lf 3557072917) (lf 13825064988) (lf 3557072917) (lf 3557072917)) (node (lf 132505178579145) (lf 8855446067257749012544) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 97867272749106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362510365) (lf 1117024657037197340) (lf 4362510365) (lf 4362510365)) (node (lf 15101272277) (lf 116012436684880) (lf 15101272277) (lf 15101272277)) (node (lf 16712114409) (lf 8707908131370195288106) (lf 16712114409) (lf 16712114409))) (node (node (lf 2080595987) (lf 1080980471888609364) (lf 2080595987) (lf 2080595987)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 1062972121565462608) (lf 15101206689) (lf 15101206689)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 128654337392778) (lf 9150395792063801491480) (lf 128654337392778) (lf 128654337392778)) (node (lf 43435743043599) (lf 7600959378354602573878) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 8781388850795878055956) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794823) (lf 1597468) (lf 43432789794823) (lf 43432789794823)) (node (lf 65424767508519) (lf 1144013269854748700) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 1071986464424575084) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 918841538447507508) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 6863008537417445982238) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 1062965521677123622) (lf 1007691) (lf 1007691)) (node (lf 2056437) (lf 8560226095687728234544) (lf 2056437) (lf 2056437))) (node (node (lf 88521357615247) (lf 1116971880478375952) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 131954818023496) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1062937482117349384) (lf 1925315) (lf 1925315)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607889) (lf 8265006119719660945432) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 131952334995484) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 1008908577555300380) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 950373879711924232) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 9002803831672416895012) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 4362592313) (lf 9371846796239801221150) (lf 4362592313) (lf 4362592313)) (node (lf 1663131) (lf 950357389721616432) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863905425) (lf 8264952072126085890064) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 8560081958509419560968) (lf 15638241477) (lf 15638241477)) (lf 3195187))) (node (node (node (lf 9731907717) (lf 3244411) (lf 9731907717) (lf 9731907717)) (node (lf 6863008549520194945170) (lf 819741997224149020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 9150485886046581620800) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144045712696983758) (lf 855777398426681386) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817679) (lf 12080930868) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015911211163) (lf 1080973869248479260) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 1004399483859370004) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 7674638261661448142890) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560971784) (lf 1116998271643877440) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1613893) (lf 139650057355316) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 116010422566962) (lf 794719) (lf 794719)) (lf 16175079617)) (node (node (lf 12148056197) (lf 711652306021744664) (lf 12148056197) (lf 12148056197)) (node (lf 5167996939) (lf 7379562419573154644020) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 747685508603494414) (lf 16577847527) (lf 16577847527)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 1324114369164140578) (lf 864774695634042904) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893197963) (lf 8855301945472603127860) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 1071944681774759950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (node (lf 1482805) (lf 954849988058529820) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 8855355995265201438784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1071950180540858410) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (node (lf 1126004372998078634) (lf 1144026463994478620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 116009618112550) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 855777391849963562) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 918844288233209928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042086981) (lf 113261912113206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 116011630624824) (lf 1827023) (lf 1827023)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815433) (lf 112160387203096) (lf 15637815433) (lf 15637815433)) (node (lf 14027432133) (lf 8264979114614571089974) (lf 14027432133) (lf 14027432133)) (node (lf 16712016073) (lf 87970862792724) (lf 16712016073) (lf 16712016073))) (node (node (lf 112159850840196) (lf 107212584484888) (lf 112159850840196) (lf 112159850840196)) (node (lf 134702322458773) (lf 17046683676) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 7600977402648716738632) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194321) (lf 129753110380600) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738356244511) (lf 102265185058846) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272217) (lf 130856850292846) (lf 15101272217) (lf 15101272217)) (node (lf 8523833459) (lf 882802288551723056) (lf 8523833459) (lf 8523833459))) (node (node (lf 12550627475) (lf 83572547584016) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 112163071557696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1071986467847127148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 892971) (lf 9150404799263056248856) (lf 892971) (lf 892971)) (node (lf 100949364644900102929432590) (lf 8265096208204882935862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 6567833605142233874452) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 107214866432028) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730988573316399126) (lf 927841584031383580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 9150593983432754987092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7674611236765148987428) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 878307492667850806) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911309471) (lf 9371765731446508404766) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 116009885696042) (lf 1810643) (lf 1810643)) (node (lf 1941725) (lf 8781695110963702595632) (lf 1941725) (lf 1941725))) (node (node (lf 8191075032088930599054) (lf 100065222246416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319406406334308386) (lf 8265042148516679974936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412361) (lf 8265069188806141919290) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 936838893184614436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1225005488064806920) (lf 10603749406) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 66524816023577) (lf 918839882200645660) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038938879508502) (lf 122606285078542) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 8707718976887310499876) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 927847081589604387) (lf 10671546503) (lf 10671546503)) (node (lf 106115691323553) (lf 9372062969021915398174) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321741) (lf 950367285326413872) (lf 6510321741) (lf 6510321741)) (lf 17114800369)) (node (node (lf 1008911880453030032) (lf 8264979093723850162192) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107668906181) (lf 139654083887216) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 7674701293364533772296) (lf 16443547845) (lf 16443547845)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 1116976278524887064) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947140) (lf 8855337974269622157364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 8707601871202370748430) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171595) (lf 107215269134371) (lf 1171595) (lf 1171595)) (node (lf 3557187605) (lf 1144001175226662940) (lf 3557187605) (lf 3557187605)) (node (lf 114912858316945) (lf 8265069192104676802624) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695729) (lf 855780696961564720) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844690577) (lf 12482797626) (lf 114910844690577) (lf 114910844690577)) (node (lf 9224227823600260169882) (lf 1008922871206674460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 122607358967856) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 8707718980185845383210) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972865490711134344) (lf 1144024267454660680) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115943859833552900) (lf 136351656640566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1062972120357503038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 131951596797976) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255283307) (lf 1071944682177413140) (lf 8255283307) (lf 8255283307))) (node (node (lf 13691388036) (lf 878307490654584856) (lf 13691388036) (lf 13691388036)) (node (lf 1098977826827436180) (lf 900818886352863260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609772716176) (lf 8855365006862502707272) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177937) (lf 1062957274937262148) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956063) (lf 113260301500446) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 950356289404665892) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 8560145030894435418160) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 819734300642738192) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 131954281152576) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 7674512142180183867400) (lf 1876163) (lf 1876163)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 8264979098121896673304) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 7379562422871689527354) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873101) (lf 8781442893991406600212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124955783) (lf 112161125400604) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107986125593821334) (lf 1116992771199516700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406084) (lf 9372063005305799114848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724918087124272316468) (lf 792723698129174564) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2080579607) (lf 1080971125167358006) (lf 2080579607) (lf 2080579607)) (node (lf 864796144299327646) (lf 9371783745845017919518) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827019) (lf 950373881993625642) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 855781789896474674) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 116557896908816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 123159127523406) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (lf 3162407))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617462112403) (lf 9150539907251877609496) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 9372026955618059157562) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 765703206855852070) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715087) (lf 878301993499017246) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 1080969471201902620) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 950356287928270862) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1253401) (lf 1253401)) (node (lf 106115624206496) (lf 109963242962996) (lf 106115624206496) (lf 106115624206496)) (node (lf 6241755165) (lf 1044951123838697520) (lf 6241755165) (lf 6241755165)) (lf 2040033)) (node (node (lf 417827) (lf 7600923328666862616592) (lf 417827) (lf 417827)) (node (lf 8560226109437932765320) (lf 7379517383576880857140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 8707800026287440527368) (lf 7047274567) (lf 7047274567)) (lf 3326265)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 7084261376612771282968) (lf 11879637157) (lf 11879637157)) (node (lf 12249124504285601153092) (lf 8855392017465150701620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175145191) (lf 8781415869095107444750) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403045515) (lf 878300893047848976) (lf 10403045515) (lf 10403045515)) (node (lf 3825639445) (lf 12885426204) (lf 3825639445) (lf 3825639445)) (node (lf 123709085573265) (lf 8855392024062220468288) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 1062946279820984368) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (node (lf 3959857181) (lf 1080987063388209180) (lf 3959857181) (lf 3959857181)) (node (lf 8120901705) (lf 116011228725310) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 8707746001783609655338) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1946378259) (lf 1080976073842098252) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 112162668904506) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 1062965523690389572) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 129205167022219) (lf 7084360455804573614104) (lf 129205167022219) (lf 129205167022219)) (node (lf 8707854109071898132676) (lf 8855301946572114755638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 6567779561946705330196) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 1144021517937393688) (lf 17043571204103) (lf 17043571204103)) (node (lf 34638441930791) (lf 1008905279020367900) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 8855446071655795523656) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 1062977066146562152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672799) (lf 136350046027806) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 950352991003951142) (lf 680011) (lf 680011)) (node (lf 17114816699) (lf 8560172052492199690288) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399822) (lf 927820693310242832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 113263120072776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 87970057486344) (lf 1892547) (lf 1892547)) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 12953460881) (lf 7527136356769936703512) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297806) (lf 8265006138411358617658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 7674728321559367811092) (lf 16175177933) (lf 16175177933))) (node (node (lf 927828394321764490) (lf 116561319460892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339772813337) (lf 918836583665713180) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 950356287525617672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320629) (lf 8560081973902582349860) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691241495) (lf 954870335869190202) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287656606) (lf 7822284265248361283614) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056403) (lf 1071972721200316458) (lf 2056403) (lf 2056403)) (node (lf 17114816751) (lf 9003074065242245660740) (lf 17114816751) (lf 17114816751))) (node (node (lf 106113677910161) (lf 139647641436176) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 792708304966385672) (lf 6778560549) (lf 6778560549)) (lf 3326247))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (node (lf 133602810945683) (lf 9372026936926361485336) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535388905489) (lf 7822320312737077985344) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796814) (lf 792727003643379754) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015049) (lf 1080971123556745246) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 927851479636181020) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 122606285127700) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 792726996664057898) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832560988180) (lf 1008913531800387648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 1071972721602969648) (lf 14832804045) (lf 14832804045)) (lf 1843393)) (node (node (lf 1466531) (lf 7527172381168909221904) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 720657313769357326) (lf 16577798375) (lf 16577798375)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 15637815463) (lf 100065759117336) (lf 15637815463) (lf 15637815463)) (node (lf 130305886871749) (lf 9372062981116543303732) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016101) (lf 8560226076996030562318) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 7852171301) (lf 14227767324) (lf 7852171301) (lf 7852171301)) (node (lf 114912724066449) (lf 9371954901322555981888) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 855781796473192498) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 13691805772) (lf 1220629) (lf 1220629)) (node (lf 532509) (lf 1144046255204073500) (lf 532509) (lf 532509)) (node (lf 14564368585) (lf 127554087092307) (lf 14564368585) (lf 14564368585)) (node (lf 16712114393) (lf 8781713122063677227050) (lf 16712114393) (lf 16712114393))) (node (node (lf 3959676955) (lf 1144030866671910996) (lf 3959676955) (lf 3959676955)) (node (lf 125907840311429) (lf 131953878499386) (lf 125907840311429) (lf 125907840311429)) (node (lf 8302034753247350751392) (lf 1071972723750453328) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326217))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 1053944578863022218) (lf 9371756720948718764056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197523471) (lf 7822320307239519846454) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 9002749779680795328532) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593089371192508422) (lf 107214463729692) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638307680295) (lf 837769590141796380) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1099008062188847212) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 1080971125033140276) (lf 117110136316053) (lf 117110136316053)) (node (lf 140200686117051) (lf 7084369466302363254814) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 1098994318696153126) (lf 614427) (lf 614427)) (node (lf 2056429) (lf 8707800048277673082928) (lf 2056429) (lf 2056429))) (node (node (lf 105014166282395) (lf 1143993478645252112) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503843527) (lf 136352864600136) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1098966279136378888) (lf 1925283) (lf 1925283)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685136) (lf 8855301930079440338968) (lf 131954281685136) (lf 131954281685136)) (node (lf 44535523156041) (lf 7600959380553625829434) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 765702107344224292) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 26939175854089) (lf 131954482479132) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136281) (lf 1080966172666970140) (lf 66524279136281) (lf 66524279136281)) (node (lf 778263) (lf 936823495659749384) (lf 778263) (lf 778263)) (node (lf 16712114357) (lf 801730897383931940) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 900825489529700416) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 9150539910550412492830) (lf 4362592305) (lf 4362592305)) (node (lf 2056347) (lf 116010288349232) (lf 2056347) (lf 2056347)) (node (lf 2089209) (lf 8781713156148537688168) (lf 2089209) (lf 2089209))) (node (node (lf 864779649745617040) (lf 6863008529720864587792) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485877768) (lf 131956428636256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 8707655911099364409352) (lf 15638241445) (lf 15638241445)) (lf 3277107))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 8929061901273753084066) (lf 837756396002066460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62128917192777) (lf 9371846814931498893376) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 882798996190953514) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 12080144436) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528610987) (lf 1117002666804314140) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 1044951121959649300) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 8560081977201117233194) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 1116999922857476160) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734412161093) (lf 102266795671606) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 1044951123972915250) (lf 778319) (lf 778319)) (lf 1144050660901912768)) (node (node (lf 15369412773) (lf 10200776728) (lf 15369412773) (lf 15369412773)) (node (lf 13893214411) (lf 7527136372163099492404) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 792721504877281294) (lf 16040911047) (lf 16040911047)) (lf 3227973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 900803493189877784) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634004080183119200394) (lf 9150449850652492824628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1098966279539032078) (lf 1908841) (lf 1908841))) (node (node (lf 13490135177) (lf 3473791) (lf 13490135177) (lf 13490135177)) (node (lf 3825639475) (lf 1008893184392282140) (lf 3825639475) (lf 3825639475)) (node (lf 114912858317001) (lf 9150503900445091135552) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 1098971778305130538) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027071633) (lf 13087719478) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998078618) (lf 954876376337989660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 116009886548010) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363702) (lf 936842186350592042) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969714099905612644488) (lf 927851487487967304) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412128261) (lf 116560447045686) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089183) (lf 127557509644344) (lf 2089183) (lf 2089183)) (lf 3227907))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 113259898847256) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306960662733) (lf 9150422830154240180278) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 936836693356052500) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112159850840196) (lf 878288798956634136) (lf 112159850840196) (lf 112159850840196)) (node (lf 99517749035156) (lf 819754091852234780) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966728) (lf 8265060189303468556360) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194289) (lf 134151156957240) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956091) (lf 105563719991326) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885001) (lf 134154579869812) (lf 16711885001) (lf 16711885001)) (node (lf 8523833451) (lf 936845484885475376) (lf 8523833451) (lf 8523833451))) (node (node (lf 12550627467) (lf 711647907975233552) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 113262583201856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1099008065611399276) (lf 1892581) (lf 1892581)) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 401445) (lf 9371765728147973521432) (lf 401445) (lf 401445)) (node (lf 100949364644899552838074382) (lf 9371900852629469298742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722662989) (lf 792714902036152340) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113809185431687) (lf 105564055535644) (lf 113809185431687) (lf 113809185431687)) (node (lf 855784546461073558) (lf 954863182198259740) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974708232082422267924) (lf 9150666041026793046100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306159701) (lf 8560054952304818077732) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 900827140072210486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866551) (lf 7084387480700872769566) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 950363986388828202) (lf 1810635) (lf 1810635)) (node (lf 137455329968348) (lf 8781713125362212110384) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 8191210140627843104918) (lf 102264245534736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 131955086458956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031301390908245950482) (lf 9150485864056349065240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434569) (lf 8855364999165921312826) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584176538450182222) (lf 1062939682751217700) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1225023082331250702) (lf 13087522846) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 11511056563710617616408) (lf 927847081589604380) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777875) (lf 1004392886386851854) (lf 1777875) (lf 1777875)) (node (lf 16443547829) (lf 8560172045895129923620) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282224791) (lf 927847087293972544) (lf 12282224791) (lf 12282224791)) (node (lf 12953575601) (lf 100067638165556) (lf 12953575601) (lf 12953575601)) (node (lf 6510321693) (lf 1004410480854859824) (lf 6510321693) (lf 6510321693)) (lf 17114800321)) (node (node (lf 303139) (lf 9371783738148436525072) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 139654620758136) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813)) (lf 3178809)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 1143997876691763224) (lf 15503515783) (lf 15503515783)) (node (lf 12249052440094493458500) (lf 9150485879449511854132) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13282196226605860044900) (lf 8781388847497343172622) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1269899) (lf 107212047613968) (lf 1269899) (lf 1269899)) (node (lf 7852171315) (lf 12080021532) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573321) (lf 8855365002464456196160) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 882802294725836848) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674638256168252850312) (lf 13087752250) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 532539) (lf 1080980466318344220) (lf 532539) (lf 532539)) (node (lf 6510288969) (lf 97867272970290) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 9002866885365735079978) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711117960) (lf 1144024269602144328) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 117111747322053) (lf 139650191573046) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1071972722542493758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 127555161342088) (lf 136349643374616) (lf 127555161342088) (lf 127555161342088)) (node (lf 14832738501) (lf 7600923349557583544374) (lf 14832738501) (lf 14832738501)) (node (lf 7449960491) (lf 1098966279941685268) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 134152566636692) (lf 918833285130780700) (lf 134152566636692) (lf 134152566636692)) (node (lf 696403) (lf 8855392028460266979400) (lf 696403) (lf 696403)) (node (lf 16175177905) (lf 1044949473497514064) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980840614172431630340) (lf 17046986878) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576148511) (lf 116558836432926) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 1004399484933111844) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 8707718983484380266544) (lf 2056435) (lf 2056435))) (node (node (lf 34636696838159) (lf 837748699420655632) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528711) (lf 136352327729216) (lf 4899528711) (lf 4899528711)) (node (lf 1876131) (lf 738678308946083848) (lf 1876131) (lf 1876131)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 7583834161) (lf 9150422813661565763608) (lf 7583834161) (lf 7583834161)) (node (lf 131405532717199) (lf 7527136375461634375738) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726093) (lf 801722101290909716) (lf 15906726093) (lf 15906726093))) (node (node (lf 711647915559436422) (lf 112163272884252) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1107989974220062870) (lf 1144014369366392860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8117540287063797563540) (lf 9372063014101892137072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724904574675183108148) (lf 7010555471708161441828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910023) (lf 1144021519950659638) (lf 1677910023) (lf 1677910023)) (node (lf 1144019871287689398) (lf 7379562407478526738462) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056415) (lf 1004417077522071594) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 1098976173398360114) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521357598865) (lf 123154966773776) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 7674611221371986198536) (lf 7315693637) (lf 7315693637)) (lf 3211559))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (node (lf 133602945179827) (lf 9371900836136794882072) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434513) (lf 9372062984415078187066) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773452495) (lf 792724804620124198) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456911) (lf 878307491057238046) (lf 11879456911) (lf 11879456911)) (node (lf 4228341811) (lf 1116998268757737500) (lf 4228341811) (lf 4228341811)) (node (lf 1777815) (lf 1004407180038225934) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 8781695104366632828964) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759285257) (lf 954868679756505152) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 112162266251316) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 1044957720908464176) (lf 15101305045) (lf 15101305045)) (lf 2040001)) (node (node (lf 1351843) (lf 8265006115321614434320) (lf 1351843) (lf 1351843)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 8781587002582412951560) (lf 7047274535) (lf 7047274535)) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 7822131139562495524888) (lf 11208532105) (lf 11208532105)) (node (lf 12249124504285802504260) (lf 9371900851529957670964) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136904835915977) (lf 9002776797980024717326) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 11476787339) (lf 11476787339)) (node (lf 7852204085) (lf 13422362652) (lf 7852204085) (lf 7852204085)) (node (lf 132505178595473) (lf 9150539929242110165056) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 1071953479075741744) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 483357) (lf 1117015860944044060) (lf 483357) (lf 483357)) (node (lf 5973286937) (lf 122608298491966) (lf 5973286937) (lf 5973286937)) (node (lf 13872496542763149099064) (lf 8560226092389193351210) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1946378251) (lf 1144026468625399884) (lf 1946378251) (lf 1946378251)) (node (lf 117111478853765) (lf 113262180548666) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305041) (lf 1098994320709419076) (lf 15101305041) (lf 15101305041)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 102266058326154) (lf 7379508360984463310872) (lf 102266058326154) (lf 102266058326154)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 738671706507608084) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 107212987154460) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638441930775) (lf 1080962874132037660) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728707) (lf 9150666034429723279432) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 1071984265401319528) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136283283) (lf 878307492533633076) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732417495893935570974) (lf 139648580960286) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1007699) (lf 950356289538883622) (lf 1007699) (lf 1007699)) (node (lf 16846315707) (lf 8707746005082144538672) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777367054) (lf 1008885487810871312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 116561655005256) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 882793497022201864) (lf 1892515) (lf 1892515)) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 16174817457) (lf 7600923333064909127704) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125265038) (lf 8855301948771138011194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 8560226080294565445652) (lf 15906676941) (lf 15906676941))) (node (node (lf 927828394321764486) (lf 123156241842204) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524279136309) (lf 927843783054671900) (lf 66524279136309) (lf 66524279136309)) (node (lf 729159) (lf 116007603994632) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 8707655926492527198244) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691175943) (lf 1008913531397734458) (lf 3691175943) (lf 3691175943)) (node (lf 1144019321196298398) (lf 8265006123018195828766) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1728667) (lf 1071979318270083114) (lf 1728667) (lf 1728667)) (node (lf 17114783983) (lf 8707908152260916215888) (lf 17114783983) (lf 17114783983))) (node (node (lf 123705863954577) (lf 6715425569931664982032) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 131955623329876) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 7231916385199915925512) (lf 15906709733) (lf 15906709733)) (lf 3309867))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 102816619585683) (lf 9372062965723380514840) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 8265042170506912530496) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374734) (lf 801734202898137130) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059465) (lf 1144021518340046878) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276699) (lf 954873077803057180) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 950352989795991572) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 7010555475006696325162) (lf 17114800375) (lf 17114800375))) (node (node (lf 84628054252196339615170568) (lf 1080969474624847936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 1098994319367241776) (lf 1810645) (lf 1810645)) (lf 16712081601)) (node (node (lf 1351717) (lf 8265042144118633463824) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 9150422829054728552500) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 6272559595874242691086) (lf 15638257863) (lf 15638257863)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 102264782405656) (lf 11879620745) (lf 11879620745)) (node (lf 13758980293) (lf 7084387493895012302902) (lf 13758980293) (lf 13758980293)) (node (lf 15638241481) (lf 738678309751390228) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758505099) (lf 900827137522073616) (lf 13758505099) (lf 13758505099)) (node (lf 7852171285) (lf 15033171996) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556881) (lf 9150666030031676768320) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107217) (lf 104464342564920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944596496403) (lf 13825761358) (lf 15944596496403) (lf 15944596496403)) (node (lf 434205) (lf 1144050653250650140) (lf 434205) (lf 434205)) (node (lf 16711885013) (lf 127557510103144) (lf 16711885013) (lf 16711885013)) (node (lf 16712016089) (lf 9003074050948594499626) (lf 16712016089) (lf 16712016089))) (node (node (lf 10671579283) (lf 1080987068958376032) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 136351925076026) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843877) (lf 1062977069569114216) (lf 843877) (lf 843877)) (lf 3211535))) (node (node (node (lf 1351813) (lf 3539297) (lf 1351813) (lf 1351813)) (node (lf 1053944578863022218) (lf 6863008534118911098904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 8855337975369133785142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 6494019607249497178132) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593097067773902854) (lf 100066497314844) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407855638) (lf 864791188308672540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 8855392031758801862734) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 6494019616045590200356) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 1116991671687872547) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372703) (lf 7379517371482252951582) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 950356289807319082) (lf 1007643) (lf 1007643)) (node (lf 16846332141) (lf 8781587024572645507120) (lf 16846332141) (lf 16846332141))) (node (node (lf 105014166282383) (lf 86871082516496) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 6272631650169745866760) (lf 1990851) (lf 1990851)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150449835259330035736) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 8265042167208377647162) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 792723705108496420) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 44531361898505) (lf 136350381572124) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542169) (lf 1116994970222805020) (lf 35737953542169) (lf 35737953542169)) (node (lf 974919) (lf 1044951121154342920) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 9002812838871671652388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282175639) (lf 900827140743299136) (lf 12282175639) (lf 12282175639)) (node (lf 35738356228145) (lf 9371900839435329765406) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 122607358115888) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089201)) (node (node (lf 1008894837821472912) (lf 7084369458605781860368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485861384) (lf 136354475212896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 8781442887394336833544) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 900806791724777500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7600977398250670227520) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 936842191719497770) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 13087703092) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 1144024264971190300) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1062965520469164052) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8707655929791062081578) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1144019866924613667) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530505183301) (lf 105565330604086) (lf 55530505183301) (lf 55530505183301)) (node (lf 1040479) (lf 1062965522482430002) (lf 1040479) (lf 1040479)) (lf 3162371)) (node (node (lf 1026919682161262724) (lf 810731499300290584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 7600923348458071916596) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 87970460139534) (lf 16040911015) (lf 16040911015)) (lf 3260741))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 954846689523630104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 9371810779537410097204) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 6272631653468280750094) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579237) (lf 1080950779503951900) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 9371864829330008408128) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 801737501433020464) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202705) (lf 12482723875) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 1008919572671741980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 122606956314666) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1062942977796014122) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134356) (lf 954873085252239432) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 129756532932664) (lf 1826975) (lf 1826975)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342116) (lf 116558433779736) (lf 127555161342116) (lf 127555161342116)) (node (lf 14832771277) (lf 9371783759039157452854) (lf 14832771277) (lf 14832771277)) (node (lf 1925227) (lf 1044923084413141012) (lf 1925227) (lf 1925227))) (node (node (lf 13691388042) (lf 13087473688) (lf 13691388042) (lf 13691388042)) (node (lf 134152566751396) (lf 837768490630152220) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906966672) (lf 8855355999663247949896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 1062953976402378814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356211743) (lf 109961766567966) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 950352990869733412) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 1062946276330897456) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402512576650) (lf 9663905808) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 892977) (lf 7084387477402337886232) (lf 892977) (lf 892977)) (node (lf 114912858300559) (lf 9150593966940080570422) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 7674638249566820237332) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124972175) (lf 107215269134364) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220161190) (lf 1008906378532012060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771141) (lf 9372026969911710318676) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306045013) (lf 8707628904894762926116) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200551866527) (lf 8264979101420431556638) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 9003074054247129382960) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 105562780467216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181)) (lf 3309861))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92487031319405306755432466) (lf 9371846792941266337816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523123217) (lf 8855446063959214129210) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192090831) (lf 1071946882005975076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331250696) (lf 878300893987373086) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 11511308769138242404404) (lf 954868679756480540) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827033) (lf 950352989393338382) (lf 1827033) (lf 1827033)) (node (lf 16443416757) (lf 8707745998485074772004) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282159239) (lf 927847081589628992) (lf 12282159239) (lf 12282159239)) (node (lf 12953575585) (lf 102266661453876) (lf 12953575585) (lf 12953575585)) (node (lf 6241820749) (lf 950373882396278832) (lf 6241820749) (lf 6241820749)) (lf 17114734785)) (node (node (lf 319523) (lf 7379562399781945344016) (lf 319523) (lf 319523)) (node (lf 8560262142083443769540) (lf 6863008549512073887796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845)) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124497688531386436) (lf 9371846808334429126708) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282160193960349040712) (lf 7231889366900686536718) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1400971) (lf 13087408144) (lf 1400971) (lf 1400971)) (node (lf 64324987412501) (lf 12214255644) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595529) (lf 9371873836529263165504) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 936845490254381104) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (node (lf 4362559517) (lf 1117009263874179100) (lf 4362559517) (lf 4362559517)) (node (lf 8120967257) (lf 14161281080) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 7674728333653995716650) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 927853686511222860) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 105565599039546) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 1071979319612260414) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 127555161325704) (lf 139648178307096) (lf 127555161325704) (lf 127555161325704)) (node (lf 15906480325) (lf 7822284278442500816950) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 6272631656766815633428) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 918841536568459288) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 927840484519739420) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 9150539933640156676168) (lf 942163) (lf 942163)) (node (lf 16175145169) (lf 1062963872007028816) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840616371656237060) (lf 17046683715) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216705591) (lf 123155906297886) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 1062965521542905892) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 9002866888664269963312) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 864770297587531792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912860231) (lf 139650862661696) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 765699906710355976) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 7583703057) (lf 9371783742546483036184) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 7600923351756606799930) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600770206283894702214) (lf 113260637044764) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653868811560468630) (lf 864793387331960860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 116009215262728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087123332661300) (lf 7231916400593078714404) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 3691192343) (lf 3691192343)) (node (lf 9371810785588751548574) (lf 7527136360068471586846) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 1044951123436044330) (lf 1826971) (lf 1826971)) (node (lf 14093884494345342271550) (lf 8707800059272789360708) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 106113677910169) (lf 131951059927056) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 136353267253326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8560054936911655288840) (lf 7315693605) (lf 7315693605)) (lf 3260711))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816485367955) (lf 9150593950447406153752) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 91270202982438) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940559) (lf 900827138461597726) (lf 14026940559) (lf 14026940559)) (node (lf 4228341803) (lf 1144019866924613660) (lf 4228341803) (lf 4228341803)) (node (lf 1728711) (lf 1062972117136277518) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 8781713118765142343716) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 954870336271843392) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 113261777895476) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1062965522348212272) (lf 15101305037) (lf 15101305037)) (lf 1974497)) (node (node (lf 1368227) (lf 8855301925681393827856) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769480) (lf 9150404814656219037748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 9371657641756916432920) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323595) (lf 9150593965840568942644) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016103) (lf 7231916388498450808846) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 13690830876) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9371900858127027437632) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 1098975076840013872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 13423108168) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 1144037459110920220) (lf 532533) (lf 532533)) (node (lf 8120901657) (lf 116011631378500) (lf 8120901657) (lf 8120901657)) (node (lf 16712130805) (lf 8707800044979138199594) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959660571) (lf 1008922877850550356) (lf 3959660571) (lf 3959660571)) (node (lf 125908377247941) (lf 116560715481146) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272225) (lf 1062965524495695952) (lf 15101272225) (lf 15101272225)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 128655344099490) (lf 8264952076524132401176) (lf 128655344099490) (lf 128655344099490)) (node (lf 61028331806735) (lf 9371810780636921724982) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 8707601874500905631764) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794827) (lf 1335324) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772698647) (lf 1116991671687872540) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 8265069198701746569292) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 1099005863165591656) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 900827139937992756) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691405495) (lf 6862999530218191224862) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 1044951123167608870) (lf 679963) (lf 679963)) (node (lf 16846250171) (lf 8781532981377116962864) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572064459407374) (lf 1080943082922541072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 123158724870216) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 936836692550746120) (lf 1990891) (lf 1990891)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 16174686353) (lf 7822284261949826400280) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 8781587009179482718228) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927828394254614662) (lf 123158389325852) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953558553) (lf 954865381221548060) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 936823494854443016) (lf 974937) (lf 974937)) (node (lf 16443662517) (lf 8781442902787499622436) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893331) (lf 1080971125435793466) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1098994318964588586) (lf 2056395) (lf 2056395)) (node (lf 17114718399) (lf 8781695128555888640080) (lf 17114718399) (lf 17114718399))) (node (node (lf 106113677861009) (lf 7084360451406527102992) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877828) (lf 136353669906516) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 7674638242969750470664) (lf 16443580645) (lf 16443580645)) (lf 3162419))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (node (lf 133603213631667) (lf 10603446300) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 8855337980866691924032) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788341966) (lf 93469226237994) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97317584773263) (lf 12080021539) (lf 97317584773263) (lf 97317584773263)) (node (lf 138001528610995) (lf 1008916274136809500) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 950356288330924052) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 7231916403891613597738) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988168) (lf 1080971125838446656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1663171) (lf 136351522422836) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 1099000916437008432) (lf 1810637) (lf 1810637)) (lf 16711950529)) (node (node (lf 10773348927598900822020) (lf 9150593946049359642640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181279307) (lf 9371783757939645825076) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 6493920524759159963662) (lf 15638257831) (lf 15638257831)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 15637815461) (lf 105563317338136) (lf 15637815461) (lf 15637815461)) (node (lf 15906480331) (lf 7379535399074901999670) (lf 15906480331) (lf 15906480331)) (node (lf 136905372803273) (lf 765699907515662356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758505093) (lf 1080971122617221136) (lf 13758505093) (lf 13758505093)) (node (lf 99517816152213) (lf 16107044892) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579089) (lf 9372026958916594040896) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 107762877497400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509587) (lf 13826023502) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 129756533358700) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933528) (lf 801737494453698608) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579275) (lf 1144037463741677664) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 139650460008506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1071984262045827155) (lf 942183) (lf 942183)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3162467) (lf 1613957) (lf 1613957)) (node (lf 401451) (lf 7084369463003828371480) (lf 401451) (lf 401451)) (node (lf 100948774286038799349235726) (lf 9371846809433940754486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 7674611227969055965204) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 107214597963804) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104703966975552176150) (lf 900819985864507420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 9150539936938691559502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 765702100364902436) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 1144021519816441908) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200686117047) (lf 7822239229252087496734) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608356753915930) (lf 1004399485335765034) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007277) (lf 9002947953457562779696) (lf 2007277) (lf 2007277))) (node (node (lf 87421577519247) (lf 6862900443329807499280) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503777927) (lf 113263388508236) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 6493992579054663139336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284441139) (lf 9371810764144247308312) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434573) (lf 8855337977568157040698) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 90170691354660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398543) (lf 139651063988252) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524816023605) (lf 1144016568389681180) (lf 66524816023605) (lf 66524816023605)) (node (lf 581655) (lf 1062965519663857672) (lf 581655) (lf 581655)) (node (lf 136905641205941) (lf 1062939679261130788) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 10671546515) (lf 10671546515)) (node (lf 4362543153) (lf 9150593953745941037086) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 950363986791481392) (lf 1810525) (lf 1810525)) (lf 2089185)) (node (node (lf 1008911880453079192) (lf 8264961079325340647440) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595147973) (lf 139653010145376) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 7674647250169005228040) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 10268844169) (lf 3383707) (lf 10268844169) (lf 10268844169)) (node (lf 8929061900174174208146) (lf 918821190502694940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843385361) (lf 7822338327135587500096) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1044928582776586282) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879456905) (lf 12214255651) (lf 11879456905) (lf 11879456905)) (node (lf 138001260109995) (lf 1008918473160097820) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 116009483894820) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 8781442906086034505770) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 1144019866924638272) (lf 119307817394325) (lf 119307817394325)) (node (lf 42336097181701) (lf 109963377180726) (lf 42336097181701) (lf 42336097181701)) (node (lf 778271) (lf 1098994319501459506) (lf 778271) (lf 778271)) (lf 3187075)) (node (node (lf 1368103) (lf 819738698689249304) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 882793497424855054) (lf 16577781927) (lf 16577781927)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p29186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c45f750018afa1bc4199874a9fff0d0c0b28f709ffb14442c74ffb876a0fba7fccf95098520862bf8323033606c2403c82110f6201a7fbc5691feb12b428284c31f2a2fba7f9c4c302e63fc6410887b0f553fbe0d884e10e953fb60ae81868f7f20ec3df47b390f61eca7f5c7111fd320e441d88709fcf1edc43f87f09fcb057438082c89fc70c9c16c8e9c9fc305647b84fb98b023ee27efc19f03893f762b9838d09993f6e171851702ed3f660478fbc9faf18042ff85009fab18ec3384fd3807602a23d7c87110761eba7e8c5d50cad3f3e07680a099af17dc66b40ab8bfa19c204cc0990ab9029e053800901550ba60a0816b05d1014e06680530a013eee2f886709ebf15b42674def8df237b629286230e3d37ae04a82389bd315747b0841d0151379633287c29bc702a46f0c41f086215726efc3b707dd371e08a8db7807604fa6d5c5ed0c2108f6047823c9b4f0ee40114cdb86de12f41c448638a3614023c7c78f10c533660d281a30045335e02a821090c321fc43348538b6e19c23bec77d000921460d183049097079c15882628f031e0400242b7856e375c0f6823f048e37346f5808f0789210e42f887710910e961b9842f07490e2e1b785d1097a0e2a215c51b099d106e215841b0ab91f5e43a87d68fcb0dcc1d247db80b214023ecc36f07161f2e36687918ffa2154430478b83da210a3c1c5a30f9a21dc420477f83da3eea332c8750f95192631886330ab917063178670841f16fc011820f0b7e008c38185a182ce0b321f8c1ed0bca1aec0fe800b04f90ade6f085c11b560a4c10982b6878b18d411c42b98f161f6a15bc2b91bd60adc1218dcc856f0adc6f785e51b8e17046f081ed007a07f410f82a11bd2377c158808f1b56377c08785ed03ce08d417582610fb21e0c3e6820285730adc39f8dee856f371c1f882b7043e37a215bcde10bda1c2c2e285c11b56168430883c30c921b3c42e877f0f96378438585c50b8236ac2f685a10c220f0c32486cf10c21e2c3fe860d05720adc15986c30fca0f441e28de487a30dcc02285e707410f162e08dab078619242e28cdb19ae0dbc01783d1078a0e2c27188290f22204c44186650c8e37aa332c853107e19ec2f685c503ce336c2f086570c4e18bc31a85a31bda373435a8fb70e9619941fa843e8fcb17046d584070fca37941b7802f07151f966f082b31bc6170466c8373008a179c1d18573099e147428c87e5085e37aa3f2c67b0cfa37b41b286778eae1dea324c4bb097a3794314c373008a179c1d145a19bc21c2c2e282b31bc61f946ef85c11b5607b4424878310a2217c36786cb097612f42d08de506e601142f383a5080e10bc6f58649048619f46e68ded011e0bcc33b43f19b8e079c2e08dab1bc2087c6f485c50e1617b47af84bb097a37941b980450bce0e941d1840707861844423884910961dfc3c1878b0f9621443f483f1009e369c6db867b0d5a1a946f58ded0c5219227afc21f1b8e37a42f68de10e16079c7e7877f0f96080a6dbcde105ce0d5c7af8db69f9f171442e86ce9f9b18d432b47e59bc20ac40f386b70b8236ac08782650fb21e0c3e687d70efe211c3f2821f1bd2171438585ed07e20b9c306804f1b6e0d5c33d8da71ebf03dc12d45c183da01042e08deb0bc207f410f8283053e0a8c6f48ddf1bde17147af4fcb8f9a3f2643b87d88b833f2c2e04f5f8d6e07ac7e48de08b8301046f081ed03fa17042ed85e5042637a46f78dc71ebe373414a8def0e163f3405081031b6d3f362f680190116369c7db87cb0efe21740a284bb0d9d3d7e0f68f5f011e08e27e5cde105060a7c1518ddf1bde07ac35b85cb1f93084c10f8dc71bd20ac438586cb10ba1dfc3e587d707e2000c1324fc789da0b327e2c52707dd3f0e2ba84ce8ff721943fd4fc18c7e026c11d48438bca1aec13f800b03f91e1e3c388430b453efe04a8fbd8c7608e27ddc27904f6002c2d481fc9f7315b428c859a9f6f07a402782049f6b21fc3db40d58be21892069c0d3002203527d9c6bb05421ba27d8c04b0bda08127d7c22d044a176c3124fad8136157211ec63504793eae2fe862f0cf1202e42c880a9f53160429084a10b353e2e2c18f8a82ff00ec0bf851b02813e9e04780a087c70f8c1ef85009f4b18ec3394fa38c7a08e27d0c3091f3f1cdc39a85be9f3b3df40e58f9b833e008a1f8c5ed040d0fae1f884e907d53e6629381889f2f149c0c54f959066208e43d88208f6b15a426081a9104621b43da4f938aca06a42c687b310f620ca7c8c3f508193e3e2018456902f07b40f7822a8f271e4c40b44db89c2136c3a54f8d8b060ed41fd848508a13e2e1da84549f131cc43a24f8787f610ca7c2c33b166919de31d823c8ceb19dc2d786749f071edc43f87a89f0314a40c54f7f8afe066c39381b310371d2c0c6c7bf1076221a0c1c18d09da060a181c7f910ee206a180c3030ab60c027bec15f033a072a7bdc5d70c493de632686550b7d3dde18d830d15b13dd6128847901c93dce2bf81911ed13dc60d081c49edf097c15e4f6d810a0fb27b5c51705b61c427b4c3271ecd2fbe2bc85050ac2163a51cca3917de30d41698c049473297452182d114712fbe16e82d717dd3d9e0a981b09ecb158c23b840c9ec715e424085110b253d8604680910ab93d7e2dd85a7008207f27aec03b0145) (ReplayFast.packedGroup 6 0x16423a5c57d0e9506de2bf81b6835f15fc0d741b58afe06d23a6c57d0e991d262be8748888b15f43a844438af61112220c57b088510f62bd843c83ef15ec22041e583ca07da400c83b10011e164328784900721dc401478190ee1e02416c87710bd1fe643b87f88f8b21dc3e2480f90b2203a3d0c8590f41138e43684e2905721b4435453f90f614fa406c87b10191fbe3f7884e8fff1fbc3ff479f905e1e7a3ccc82f0f311fa642a87e88f4f21543d345a390ea168a1d9c87507651df643a877c8e5321e439445a3907e168a414c8450b45200e42085a28a7f20b429f44e39052138a400c82b09c50ece40083b28f13200c1d940058f1200123c2c7850009437e376907f8e4e066c83f50dd8bda081e0f382068b1715e42c550db82a606c62bf81b0a1b314442c6c5790b19409e28d8573204d435e0ac81c48e9f15f43a74f6b8dde3daa7b4c57f1ed142262ba9088a073160481c4fdf8b0e3f7a810c1f320413f862c38fe0871700bc1c54cd783de335a6f5c1f11bd53f660f88fd89f6717947d9478b85421e2a1f8c2a107e143562fe8fa49f4707c47d14f8f8b063e3a0fec1ed03f90e761b9839c87470dcc1d146c1896e1b0208cc4b9023108460f78210846b07c411a459b8b02166a269c4b309a5133625984cc89a312cc268440586ee10121cfc373073d3d760468f5c87430dcc1d044518b0611421e0c375078108de0f88236847707c411d423983e208e2229c58308a5113e2c1844e88ab160c22a44578b06115a3acc5850eb109fe0f9827e850307cc140427d83e609f213cc1f304f109ee0f9827a8393161c0e441c38b0e070a7b8c5871ee107162c381c4838f161c0e350c18a42430283dc34320f508f60f8823c9f8307c47e04f7d8b0e3df2869c1570309072e2c381caa1a306bc29d843ea19f0ed424883eea19b403c01150cba0ca1c420bac05d02e9432624d83e8a11312cc37190889fe7049c7f950c78b060ed428050c5830e062c0999066a01f161c80750c3897a35d2860c5810ade125c2cd50bf82ba0622403c80707ad3ff62bc8ffca17b02fc0618022a1770564829458f8af2163a85cc4fd07dd42de1fd856f090e10ca85ac1d11ffd42ce13482a4a16315fc0a581b0a15f046c81447b789b21eda856c72f0e5a16fa855c5490ab61d12404c86d101105be81a816e90ff1c4c433887d90fe15f443e874aa1531c9c2be832f0de21d2a853c5650e4e065c1988fef9fde136426b881aa14b0414219502d8b0e0ed4248902ca1471bbc38950518a3e4142265c09f0045130625684c08727132c81383930cad428609185691fe71b247f94fe78ad204947f947f18afe3f9a3dbc57f06c21fc43f9887f10da1edc43581b109c21c4a84fc56b035142760ec8fa89f8714747e1509b83da0a9a84cc37b07ad425e02081408f1b0014417878c9fcb0d147f250958aca064481dc57f207541463739050a1270c04848c1a51f7b07c47de508f829605ca267c4b30aea133a7b3c57f06663d9a3fbc4ad0236130a3d1c7f70f45204643f8810a11b1cc480e43c5806602820bcc1f1078905be0bc84d902dd3f0e2598fc2a11712b4284812b0d9215a426150278966409a7eec4b31fb9215e42c88569fcb09a47f250898726132a215c4b30aea1b9c2154fbf8e023efc8174fc38db23f0a82cc50b20b14146259857520a1421e0ac8587039a070c0c58187017e04c483350858ca6420e2bb8744a10312cc8284fbf8e660d140d08fbf20f541fe198881b8afa206a163c517058d41f68348710826b04f409a8022a0f7161c0b281a1039541e6031860b07b541de27e84fb059141d62ba8744a0e70fec2ae4feb8a1e2fbc3648fea858f05cc3d78710858b0b1427f82c69037206c0d8507182ba41be28f8186a0db151c2a483049fff161c7ff4fe783623f9c1b050138a921504809506b81023e5a834c82310d1419e03b806b0045218643082bc8fbb21fc3ee4ff9895a15845f786c91ff1218643087dca0cb402c43350638752209e43f882709c51bee37d86ff0b7d418629e9000899f147c267505f8d861c4282ec885102b216440a505b82361b0c1545059824a05ca7b7c6ef05aa3dba82bc50f0aca163a82ac5790dde1c9c197874b201a163a7dfcfbf060d414e2c383471ee1414609d84cea09f144c826c60b0e25412e13482a88b17143423d858aa093031c7c65047896e1572822cf610045410e24a8454a08313741ed503d8b0e40f281fc50d08fa163281ec3391ee13ff62b28ffc9ebf12cc7af503b9ffa052c41e81b10f831fdc3e050398ade12742cd47df90da1f7a81bc5650a223ff40b99035906a1eb643687ac90731bdc37985be8feb1fc43fa887f10761edc41c81b10a62163a80bd0170f6d40ce01d813f20630064054502f8b0a1ccc1a38758a05b031c228502b896615cc26750298966133a813c38d09953a2e74e835f1d15409625984caa04720ec41c4fd18c5e1a647e85021822a09e27c1cf8302e51b7e32c86948da71b4c36f85bea03f09a4180501d84d20c1280dc529030d406616982bc9fdf15f47f7501790fe20c280ac587067a404e0b281c49fdf163c418887f0f6e21f47f750118a523fb2807c19f017e070a7f9c50b095a3fca3f1c7f70fc54036418900b90fe21f2804c6f902ca401e13482c8a00b15f437883290e953fde0958ff6a007)) (q (ReplayFast.packedGroup 6 0x48e62498e24a46f15ec83152358b6e195a7c1c1531f06436a919c62109460faa918c625245f16c4374522d808248ae2f281fca45348a4590833116f548a619783331645489e5c58b9d065a2cca90fc50f243d48960a58f832161290e3788a42a44714bc2c752218e9e40342c6521f8a12145c534521d8ace130a90dc5f50be6140290cc5610985330e53585111985485e406841090fb21f42c652158bc207f2909c56120f948460a78172a41f1b242b3907ca41b0dec260520b86662e12904c6ed0dde3112903c711240b3fa42c652038dda1bbc52252018dda1bbc62451ff8a2e20ac3d6871309c205ca8fec3051f460c028fdc5310a5e206a3f1c7e311113dbe1978f6ea3f33dac83290a8a1971bbc86590a8a3ef0ed424783eea3eb12042c851f3810a47c60ae8f96a3df048c42c51db8246476a8f6c6531f0d47ae19b826920d921f643e88309f2b3e5484541478aee194c2194143828e002c0a151e988ee213a8f3c12510b1187e292861f07cd47962fb8210a3c7048c1708858a3c300f405051df867a37aa848c2690e6646e4380830121221d628eec2e11fd5476e1698172a3b31b0c4158f6aa3af023c11c51d5a27620c28e9c2bd0fba1ea28e8c48908a5473e1bb855ca39b15842c651cba02e2fba0c6c18d0e9d4726376870ca38f13fc0e5513180c6182c89851c5865a066c4188fb521b5470e31f809b0471401e27684eb066e401a8e0c88320c1425e134908d05520a9c08990969fdf066c19887271fdd46fe01e81fca37b1bb4388461d8c3218742df51bb8c5e16fa8dcc269236f1ccc1825165816a45940fb51b5816a06ba8d9c8350f5a20c43ee814f02e605dc08d805d055208b412e81ff057d19ae336866b0b7d46c62ef83a0a35f067c06481c2a35b182c28986ed0afa0fd41d4865f087a204c40a83db110a14d43a44f6783223d9a1e0c3c10a0143f60a990fca35712fc8cdd0690e1944f6409888322790f6e40484e307b605248cd51a989c6220a8d3c5e3073921ce3e08872a34b21c4811858ea347194c32783a0a343022c050519f85aa1c428cec7330eb1466e02e818aa33305740c55197876a113a8cac5390821464e8118590a32300fc1cf518f89fe061a8c6c03f2317178c1d151898752431242dc5610a0a11bc1bd885aa30f0314011510fa21e130a8c2c70b1d45460e063810c87ef0fe41fb88289f0f12247c3518180fe060a8bfc07f031545f613b86c0a2f713a427e81888c37186c2df46df815a036c36f8456a2f30fec22b51778a5206228bac5e70fc945ce27f818aa2e3205441b516f82b2062a8b6c65922d711748625169865a066c86d51678cbe11040fb84df22cb14ec0d751638cb21d628b0c62f0cad457e1bc86c32049415681a9054a2bb053c16d9058a2b72054442874ea0fb41f426151598cb21d228abc6c30985455601f83a0a2a710f482e8748a253208c26143dd82ca1c041a482c887b3145436184d306f20f7489483d8a2a31c041a48758a0bf417c81450fd833643f28a4c6ed2291453e40a87bca29b42b42ae47f78d861fda8a5c2e102e6138438851498cbe1d228a3c56b0f6620340d4853b0819451601d80a0a287422c364907ca2833de41fe8432a27f1bf413686c0a27b10f41cac5390e9101f603e839507d144ee7da900b20c341847b351398b7e44de2008667089d37ae0d0826920f60c1418087371bd544d63768748a2670bfc2ae5131a23e1ebc851512f8342072a896c019027d44060b09100a25702547de512989be1c2c0bb5127806602940088086a24b1c9c891c6ed0e9542be36190aea1470b6c8515121876a114288fc14f05b605da88ec4ed0395446e04580a890d7059c4355119829606440d751179f2a12fa88ac5650b1e06444188fb5035d44460419110a22740342c751118a4a188c867510f904620cc2c7510d86f61304205880f1049442e2b086c921f1216e260882310661632403c56706f6201c2604793887a1a443c9885aa213057c01151078a4a188c81bd03707d944161e98e9ea207138c1e384c0a20309ac08c4e5386f6394a87fc3fb089d43f6393832d103543ee29d843ea1f316347ca84c2a1ef057c08c50f589a60f441564f9d8ad6049482c837b1f3920a63c68828a1e709ac01150f18bb20e82877c67d087943b6078807910a9168610485a0a1d7023c05450e98c160f72868c82b21a2438c1bc86c309a5439e02285e703f943967f48266a1c7182c38a50e19f6a20c413350d1901220ac30583d709ba1c4a862c3f50879415e14f8217059541562b290d8a08709a4162503f8c460fbc81bc4fb0e3d3fd68129029027a0e827f8c3fb08a13e767f884c0882f105c2ae4f938cbe10f27c2c62307d53dfe2ec839c90f71be438f48798f021e5a43bc3b507cd21d601a8039099921b61cb902490d7058401148658af6434242fc51f21890e4e259839290b315e481b47f58af21fd23ecc5d10fb121562c38f9c8f6b12b43da484f8af23e4a422c5611fe921062879054907f0cc47bf483b8b06410a417c579207d1d462bc90568b270ce47c241b38afe06ca100c1e70401099e2bc859284cb07ac132426383d6098a130c1eb04cd08c60f58260840b079c102420383ce080a0f4c1e904610e1e1b7838687130dbc1c444c5895a131221fc57b087d130e25684c2897f12b425f45918af2) (ReplayFast.packedGroup 6 0x153c2a68d5d04720c226aecfb11aba4d641ab85850b0e4d2a98ecfb11aba0d5c04792f6a5f34c747d88d5d26b24da41ab858109f2161c273935f01fa03ac9b5802300764be29b5c4f50b0a13e42c3805b04120d4a98ed35906ae153c2c084f90b0e09bc98e8118a6d3153c2a6936783e607c41845365811e05e27d8c10326bd079e0f38fb0a6c71fd41b0535986ae16142c3835126b14d8600680a8a6231cfc988535f86ae4c8a9aec4f70b0a160427386ad26994d669ac932c9b17091c11f8d8aa6b714148ea535986ae16042c38d5d26af040c0f0535584320b329a9c08f0469362e6c5823d1a8d4cfe2c2858704264cfc1a953518d6e09829a4c5810b0e4d240f0534f8b0213e42c384e725f14d363bd873f0e3d4d2e1348352a69301fc0ef53478f8e1e6403253458b5e195a2a0c54d0a821d129a1c9a5135626e44dd91fb13694c962c28587264a4d0c98d8b5798b22d5a9a1d3250b0a161c59d8c3726830cc460e533f89ee13e416682cb265e4bda99ec65f15314cd627b84f905994cc699893198b0a161c5d79319203a4cd299dc3691a294ce62c18587139e2cc405a8bcca66f2c945d280b5138d4cd69998b2506522c82999c32b06662df2998c5850b0e4cc45cf832b16454cc62c2858706460c9459a530d866229da981c5850b0e4c0c59a930d171940762a7854d20394c3e0248066a1fb1bc487e4de58e7e0ab26c0cde5261d35766c0835b06b23572997c5850b0e0bcc1a8532d9a2a0d64688532b8a1a31ca994c73f054d4c9e35b86caa64b161c9928b3986560ca41928b38a64b16142c38b35064e2e326c0cd6106be3602991c5810b0e0782990cd0b06be344298fc54f0a9a13dc2c284f90b0e0c141658352a63b04c40ef531b86660cbc5a253198b0a161c98bcb8f164a0cc45d7531580964c2262cc32d18b14c4e0258206a62315342c285810a821dec36d8744a61f013c98452f78b0a161c97b8352a61b0cb45cf530b8b0616143528674a61317bc10252f7a5ee0d425e8c5830b0a161c59a8bd1016a274a983c2ef26014c160eb917ea607161c91453018b06161c5918b95016a271297fc08b019d4bf602785ed04094bee0c8856503514be60c481dea5ef153c2a692f6a39b14148e652f784d20c223e9c7ef0fa5035e02a80d6a5eb3df41b381c2a5e70a9c26482a480b3016402a845087430f441d08039045d4bc601383cf0716019c3ff879a9c9b4bc472682991db54bc614582891c694bbe29181d92071438605a846b21c206ca976c3a908c610fa975c46903ed32d6287850d19694b9e35d827c99734b9c65384631971328e23a8ca2a5d3117c2328ca4994711a423d8ca2a5cf11742378caaa5cb14742ba86d9204919a633483bb089d0e5e2b983fb091219441cb8432a29b15dc8a643e587ca176401c83a2a06f149481b52e38a1a118c2c652e18226024c01152df8a1a099a96ec0550dfd4b6e5c190a917294b660b2833d03a6072296bc4690cbe4b543a484d709ba16348b8843ca5ab22144438815204610f426a858ca5a7147c03b813903094b46286847b10f94b3e31a92cd8bc2195a965ceb91d2a1a2c75a52c9807a02a2963c8db0c162322962c5750aee1f92961c00d00360282762d2c3047e091476252c39da6090477d52c1855a045414052bf85662dea95ec0ed020e114295dc0090032050295cc0070026050295bc1b90126033295ac1fb0dca0a9a766cef504823b32771d2b5048a091c77152b59d9a092479650f98a0a43e2959c7a310794ac60e781c4a55f3d848a25205a40a1c4a956c63b046d4aae03d807100454aa600c8144a54f3d8493380a0a54b4a9416d82d514314a9650d82e116c94a8e01d8144a54317cc3824a438e8e480c521529f8a1e163a94ec1f7253714b42c651f78c4247da94cc5630b194a5e1a090bca52b158c23a858ca527032c0648022a06b144423e806304ce40d488f529183de07b4114528f8082134a946c041008a1332945c5b30b7219ca37fc2110dfe17f43ac5289871a48ca8fdc1530dde143c19991fb23ab47542c750af90561eb485750e58a1e11ec872904ca42f485c4195287834a08e2942c51702e544c628b9130a15f145c8578f6aa50714e421e50afa15e05ca940c5190ada49ee812927b205149fe0d081dca4fb40a4812811524f7010c09f505f8a8e15241834f838dde145c8b4819b0f763e0c415811b20bd0636199818d1ecd49e625192778c420fba93acfd7042149ce2548fdd094d49c67be9271039621542ac83bd08a149c627e816308a249be20180229fbb146c7ee526d8c661012935c51b07dd49a62d78624a4cf00ec01f84cca17b493485e8f9ba49a07240e381631f35499603c806d0045498e01e9214a0b3022c0685055a0aa4162930c5110b1d497e041810ca4bb1c9c43e525b9d0e0bc473952598aae10ca92bc1a1038d472e27684fd07d9436e8e590daa4ab3dac7f48ffc818b0ef40628450a4a7020c1f452518b6e1ba2919c0832465493e37692129edf42a43f18f6ea49b06740af81c4a21f158488750f7833a43da925c15f207949263cc884ca48f06742ae5245829e2162921c3f503ed450e2849142a48322243a7523f8cbe1d3a886c6bf04f944260b191089f2711c41fa83a91f2543be23883f521de4432831c15320c548f60a7814b14f148ee37786ed1599))) (q (q (ReplayFast.packedGroup 6 0x13ac27682caa7ab08bc11285f71ef54f4e1b28e9ca1e30f8487853d189d613b416453bf89da13ac1659387277d0ee61dc807507d94f3e0a582c6a79b02d421f4e299d4638a40b68db8a797178c01f87e4a793139c2ae53c78bba177c26952d5a5aa1d3a94cc3b907dd461e22e9298814b023c05240c18182461a9e2cbdf06622e628e0c7bb23814f0e16d86ef10561f7c7b582bd0d86097415453c1877a115a9bfc6ed26fd218e2c183b510c54efe1048022a77b0d541b553bb983e018c4ed4fc789d63f1a9c8d3911e314ee62d28210a76f143c2c7883510561eb48a553b5876a100a8cfc6ef233d445e237837b222e16329d9c45308ae0ed42554fad8b0a1ccc7d683069fe70b847f953afa75e40a29d8c2db211d4ebe28d90f4a4a3169c92853ad83da0a929d5c6c909854ea628b81770e260174302822c87271d1428d8392a74f046c90653a58ac649829d1c20904594e86321939f8d861d129cec875030928d616f82e314694dfe0a5907ea41f182c1ed4b4b864e0c8c6134b3996724dfc5a54ff3a41e13847f9539b800e002406647b783360c8c3db87f0a733052c3769399272f3ed480593968fe3066c19187f0a32b14bc8ca4ff38ace3fca9ccc2e30a2e219c3d48711053a40ea9cbc32b272b448c29e90b0a7273ed480581b30a7a448a77eced504823bf2708c6ef0dda30da705ce0b048238429c8cf070e163c729c7c23b0b4e07f29c6c375096a1402349c6470d254e2e2d685b50c4a4a42869c51f0266434a9c4c26f0233055c08c4ecf9d9e092479a518f89d6463a605c15b00b53026605865f18114e1e0f981ef05954e161dc805aa6ff0c8c9bf48d191a2234c0114645917e22f4011437d88e219141be840a8e1f1c3c26b8714a2ff05748bf48eb855a0a9435d828091d323a44758022a2431244890520f8a2e049c907525f8946497a9c1c57d2016209c9c0c535224548362b3920ca6ff0c841928b42a63715948ea524f8a1e493a8edc14f23b54136286904ca217143c88548078a0e201a871c50d21c54bd6194931a9973328c65c52e988d24ba287cc56121f146e60af92f49987487c661407d8a3601f288fc3452371428e28b90a28767145c88f437186e20eca3c4c3710f113a2e2c28e8a9ae3178c6b852b182b24ac2964c08f25914df604a82349bd70d0c6f5537582b24dd26ccc5191b3148b6151922ca113146c844537b8e4e0c94891526f8cbe4a0c3a6445588aa114c1de926ea6f3162c23d9377906e215c34b4fb184d207ec0fc8fb0a6eb073c81e48638966218a21ec463075210f2351c4fd09da188435183eea6e706842c387310aee15729b8c1a103854dbe0e681590316403c833536d87ea4bb2745c4b506ea14a437a850086b73a2c1ac835b1d114dae22b84a4a4a70dcc1ba851b24a54da678b823f1e754d7e37892d08adb14642b69024a67f0ddc2dc83750b66124c99f44a186e60dd429084a124a54d7624d930aa6b3215c348534f810a4cb27aacf551e721a047ab53498dda497299fc671089d4cee3388456a673249c99ac65f12614cc62b0887ca65f128c985532d86e60dd429383eca64b0cc43a5932389c206c2990c00f003a0284054931f893e051a17cc2f90ab93db63108f6ca3bb1c048ee53198e6215724c7c489028d26164c7845d08de26124c7c98f08c6260a0a3c37306ee051a90bc56308ba0fd490b91cca6170dcc1ba8081260f149c1f4461f86e60dd430f53018a3a133297bc529096a0dd437c91dd82ba1402877c995131a0dec4cd503b85c64a127d8c2c50412082c66c8f9f06093e0e37691dc8807030420184508a2b0ea42b5851506f604942608807103e20448774877891e21da6ccc56d099935c626483a28c37185c30d4d61865a0b6c7c14d559ffa40348544d3f8a5e14f481d4d31874610ca696c2551a52023c0bc8d209a5334b411f82451a5134b669682411a7d34866908245049235c2690cd2d048e34c21d2c03f0bbe0e922a0c2550a8234846968241049234fc9b28d709a431504122823f048e34a49b28d308a8334842a09349269d150614f8d550546358411e85409ac313dc2a6829f05461b040fd81ed0a9e16142c383050a8218d40bc801d0b7e4c7c10583529a430954685823f048e341c9b28d209aab09542a7854d06124bdc27b84f905924c9468acd8b1ac133a61238d2097a3017407342558a9e15347d88d15063e0c1c9989303266a366412a825304262f44983824119c92f462c185850cea161c6748d5526724c045e8865f06622caa6ccc5830b0e4c2a68acd991f62345497b83630b06161c671930b84a6034a68ac5830b0e33b406980f71a2936667d8930b26324c8421b932d0cbe4c8c35686b11b32090c6a6532d9aba16145d7825317a14c8e6ae933904a62eaa990cd5d0b062e941b2933aa63b02d45e553199f62363c97b83631a453ec69b28fb106d23404988c03d04a63e9a7d8cfb12622357498c8d149f633ec41b1931182064c8a97cc6d70b7d3ec67d88365267d3ec61b2932f054e4c443568d009abb16142c3835726b235749908fb1265a4be4988825706a64bdc13482a500763e9a97ccfb126b20d5c2a082a704d2153c2a685850b0e0d4c9b283069f6335749908357043e3ec49ae85409f633574990821326b20d5c150931e9a0334841248d009abb4c7497c85b926b2) (ReplayFast.packedGroup 6 0x281455c8b11106615843649128a0eb0cac5514fe78102149c383906b09fa49e43bd4261863602e45a591f304c2143c3ae906b029250e43fa8361049a2a7a5a5cbb7017201fc5a54bbda016408c9114b4b8172060c08d8a950ea22c0e41987b325f52bf61938b7a95f302048f8465d86562d2a05cc0b90ae23ea451080b90ae23ea457c875f0cba4e645b54af985c6145c05c85711f521d7c57c8a950322489408d812505d62ed257cc32b17791976607831915f90bae3738520817302e451480b905d62a7418c8b7285d702e457c865d28020baa32ecaf901723f9c175c2e30a2e0bac54e8191160619749128b870236412a7f3c31f21224ffa581c14b0d861b9c7f38bd295f302e47bb4ad78daa45f2569c24d162502e605c831b13f51c3e16f850f064e50bc146942c8cb7095c92f44af84124e1205cc0b905c650ac257865b0e1e2a8c0a591ef16f1298e55c812716211c3e287875d0e1e49849d2875117de099c2988a9b08b2494c844873105d62a7c45b8a970cba11a48138a8f15321b5438083450cd61d62387c2e30296143c41a87ad211e1c3c51a91ef23ce2dc251aca8d024e2a6a387c50f05c6052c41a87ad02ee0174847811b105620c440887310aea146c8578fdd20521b0c388870f0dd6137430290cf146a47bc84a831f0eb22db48b68b6e946b20c44088a8f152e2a641a2916322d521860f981f10601196e05c84af28560b8c0a5850f0cb6218455191e717b128163a88bef162121860a586e70856409c08d908f10b21eb458188352749196e3ae8861274a1d445f78a9b0cb62a5a430c28305d60b8c0a5850f106220d47da87ad211e046c215942310c22e148f38a8e90c31cc40a582690e020d1484683010eb2063c2ac81af015a4484a1b44af861a12bc171814b152247bc5b3465d9ed21eec1718861284512be18684af274a1d445f78ad315ae196e3739026895f0b8c0a5850f106a1eb4847811b08562a448f38b9688171b9c83a437f8aea4eba05ccbb7144202e451a814b152a47bc5b540b9817212bc510814b05c60dfc8f38a9486ff196ca1582e30296102c84a8859064e046c5da86e70aea134c7c4842f07a20dfc5bf440b82962bd457c8afd0dce15d47c4840b0c9a093432e8abf064e4d8a32ec269223e0d149438300881715d43738f890c862bc49d2856308ea20c441988351f6a20343d6908f0236134c1bc83d108160dfc29d8f69157d196e1868b90817302e418d8af681730c6c05c44b1815a0432257c50f0a2e298a1bfc269055502e6502942b0eba2bf205bd189087e12bc258837d07ae197432d80b701720dfaa28c05d289f046c0c1544da5de2ea2a25c51f22fd51260628cd8a88f148c8bf50d3a1a6008a9cac5df0bba4092881d39521621ea440f87bb220605c2a22c03b0281206640c87c1035d424e41590a29fe30d1488f8269212646721bfc37f105131962458ff098bf0b6c5be4c5b98b611ec2318c6498b7316c2348c5ea8870144011544183560d4c74e47838f064c22911d22322454e260d19388a32301ec09b81829f97108c8c84843893a3ee2366c6cd1086183a130c2d9151d06660cc804f0bda09847e58204a87f11f407354238296508aa1ec11b23fd50ee32c941ea8730c9c5475437a1aa0b128c4c45b231150d6134911f060207c466c542b8a1e0cac376814b272e34fc418942b103550ce277855ca863148c2cd542d8dde054c15e87e120461efca16542fa80a219c4388fb5204650b67b4942b8a62163aa14c50f240d509e305851310561c5426e904ea84b2a340928a1894630b6416f82e31461508e37783271ed54d061999340a7db301c16a8c368acf0dec2b34f5f93ae0b544ee482587ea3d7a2b3c5090ace12fa407c81f104a402c40793ed0e9547de04291f6a84321d40c4541f8e020d148ce439d8bbe0e72a0ec15d283702147cc52f98dca4be2a0cc6c30c863e223dbc60b0f6d46ae28491aaa82f0a543864693849a1a4a84cc47121315046a088a56a82b0c1c7c8c63f080911862308f90a8273e7c2ae541186f63aa27afc461087d148628c8f5e891b14841da848d07d1369e1ba8da6a81f0f2c2714be985c20b6c5f4515f8ada46c43a247159056202438a915f07ad50361958b9e9eff11e432384109d533aa47bf8eaca8171884359540997e2437c603540784160b2aa02c6ef05b21c42a01c5d50c493dae171882b0f5a1f7c8518f6b20763f6c15e82c10d6e043c1308fcb03cd50061958bdea6971f347e48260a50b0c249a5830690c30c9c43051d38dc640a2430c6ef0296218414e828d23a64a12430c6ef02963dac43093cea7ff0c9c5c353959f6a402c9ca53fd89223e2a9fdd0df19354fe604183ee98d34fe4629832b18d14fe6191833119354fde14c8ee0a7eb08441dd85fd08ad4fce2fe822ca7e316cc2de8705271916b62d685b50c4916ae2d585b30c49335e1128cd7045d4cee2d983750b720ddc99d53ef8a1241f29f6c539081921861458860a7d70b3416286fd04fd4fa6805874ea2eb01148ba53e78c8e1a5a9f2c11b27854f8e041822c9b7705b46dd53e180824852960d2c1054d4f7e04580cca7bb045413f53db8b5a16ec32b52358b5248d220ac22f0c3a4f52207c40f0a5a1052624d00b2245308e6118331065a3122611cc690666308a9d7c6e7275d4f661458f1ea7af)) (q (ReplayFast.packedGroup 6 0x42548f18c39106620d418f88230f5a2e9c09284c322ba48343618c2b212e2fea32dc0b917521c541fc87b70296064405c87071ffa20c47da81af015a30e47f1865b0ef530e60a58ffd10661ecc05c92fb024a28223dbc0b90f6e2ea2564cf6101510fe628b8715032202e41fc8ac918723204648812506f61ed261cc0b918b12b2628b80b90f6e320483a80b90f6e25cc2ba83c30dce2b2461c82db21ea30c409e8c68987302e43db8ac90eba326464085171fe202e464084710c161b9c2ba8f890c86046c269904b06f230c48518869101a103a564c0b9187a1ede0a58ffd10661ecc8f180b925f62da42ba811b275d1eae7fe88350296216408d87b70efb1d745d543f98e2a02e45648c3907f2320464881251fe61eac600915d0fe230c21fcc51702961c540c880b901b23ff484a91e3106220cc18f8fb50f6606bc0568fe30cb60fe416d877d17fe42ce09292fa8efb4bec08d812512de25ac6178fb121650fe67fe88350f5a20cc406856523ce21640bb8c7f192625a44b68121023a012423a80670f2a1e5c3be87f907f2103420885cd07113f8e7fe88350f5a20cc4119095063e052c8f1851718de31cc5fc8125243a45743619097185130e65648517017230e46408c751fc641d66008ff985c2048c7f8c7ab211d3f8e4b985170856046c09e87ab211e0b6c6188c698e020d1463447ab8ad606443d58e9d8f6606a261cc0b9174230e46b8c14b23c62da261ccffd10661ecc61c4c698b4250d2564c0b9159230f462ccffd10661ecc97d8125174d2b2605c8ac9187b0c546294ac981722b247fe88330f662e845b48c398856303e08d92fa96374fec6294b098296064442c8c6924492b260a582e123de0c4c6294ac38aee126c0419027071a1b541f5861922821872560c4711f26197c1fa83a91026454c29a84e2946b327c86f8c549413325c86f8c509403158409386c9276d208623d847518dd205e2318c8c8b5b16b440b47f38bbe1f923f0d34118b230da3c1c6c3279d1c5605c8a92896302e43b78aea81730c6c05c437d85c6286a1adc3ad07560df43c140b9817212c41ad87150fc21fcc410857125de148c8bf859b08b2124c50082d9159a2b048d68ac294030d6c29187150fe645fc8679440904312c438a87f31d391f863f985130afe2c4c58d857125de148c376832b160245fc2cd8ac90926054c16c8b0907524e0c3f08867103e0af4a028821051a2ad2410d05123024e9c58647f38ebe2a7238ac35b09621c1c2c4871505b20b7c3bd830d14011c561ad84b10172144c3f9870f1042182c872847b1562137441a882b0e2a438c3648a9a90432b248bf91810a3e046c7fc8b0c8fe70d6c25880b90a261fcc8728ab109c21bbc4188fb510423f8c500ca91151e3f9454647158a2615d428f87148fe716241ad807f096202e42898707156a41448c08b0d1b66046c5f785610ef620c441988351f6a208c41584c107a61c4c27086ef10422b247f28ada8a6f010c6b843cb8412016a1adcc0f13f602e41ad8aa30296144c2bf86ed06564e5c60f88670f5214dc29e83cb0e250d6e25880b906b61fcc3af89fb153a2a7c305847b25be20d48ff811b146a1ede23d85130f6d1fce16f82e313f91ede2ba90d086c311ec8b5435b896202e41ad824b0f6e1fc4a1c836105b20b8c4ff436186c21fcc4158c3920ea30f4377904e8fe31c047f847b78496303c3f88a090f6e28023f8c14b0fe22a421adc4b10172303c1ad4ad3849a0d821adc35b15a541d63af8ac6987b1d7c5894ad39d121d7c569435b977a0d6c61cca9f21ca1bbc547435b868a0d6a5dec30d15212ac623d8266940b1ebc82744b1940a458c8c0811b00fe0b7c16c82570ede02e43ae8bbd154a2acc55c917f0656147c5588bef10b620c45569393093e12c25deca0505b2458c3ae876f035630e43988c3d11ae2ef45634c3d940a30e4398916320a202e416c875d2302046c0d59321177a2b1442d884515821b0c604c577181130e63ae825703560d441ad4c0f85c627ea400c6c3204a40a402191a30e891f8637687e10fbe20044419380977b2d2c8c8917f04d24efc0d2808f250928168b68c0f22c602e40d5875d140a30e2438c867177a21c261cc25706a60d6a502c75d00fe095c28983c322fe460428f8e891b66046c61e8a0520ea30e430283d3045e3a7c02085e7074530f61e1919104d24ad489483a3220a3a82607c75d035630f46074fdb845a415c11243cb9fb6448c1e591a8a2c71d748b1916d8ede2a728b5c83125bd458e551942b13f544a635482471d453f9e2c4877a90e721cc8274fe38b123a76383877a987b0c8ca064c398dda21fc389852f234921fe376887e983f0b8c0a585130afe1bb49cb832b1036219c3d490b10a6a1c4c7ed940f0f75303e1a88e9c9813194c7c4498ba27e09867bc8744817302e413085710a461d7c3b78fa90b36124c8bf8fe71316303c376832b183e3dcc18c87c11812490260fc31917d5262e05c82610a461d7c3b785711f52166c249807f22fe3f9c60f8731032216048c88b4b03160524279815b13161bb419581b10f8222243a7944105b230f432f8c38931726344c59044983f06ac1a7818b1fc6052460f90df187d3f9e13085711f522a52607c319181d2d2e098938884c30c6c54e8b4b017209847f350cf864e0cac5664a058a1e) (ReplayFast.packedGroup 6 0x15d428f87f10f5220ec05b8c8118561d7c3b78fb905aa321c641845909260ccca138c7d1026220c1d4926e816f20ec28987a9017201e43c187f10a3e06dc0c2875f1f72384422c8493096215ac290886710d221bc41587dd2016203440580b7100246b44b18c2d12ce054c16a833320024e0c160874f0a721c94391835a9003470461940b790223844289897f12fa327c64788010c160ea41fa80b68a433ee422c875f1c22147c8288a090a42413c8d682d51859148628983c31866054c8cf8f6f0d8631542b685210e62010c5024a099c224fb48278c9e900315fc61b9063191d06de3c1883b0a260f0c3d480b900f21fc428f85750ede2ba4618819102a61bbc3ae8c9b06663dbc6298731036e219c400919e836f144c0db4a058aea457a258c079017212c457791ad15c921ce1dd8500907702e42ba8185100b3ea45d047f18a3e15d48288c0117f61d7c3b78fa91f72301c6018bf908b2124c8d68bfc8fc33e545f747af8cbe456c86247aba6362b823d4d44b00f106160c287838f0602e45d147838ac6143c3c1811b0e2a1e4e581858e8f07460403c470996d2196e1898b8e836f3ed48059383036e1d3c1d383a9015a196441d8c8a8a3313ac8b945158e2a02e45d482eb80f2143c163c5650b1e20cc3d98c0f2301061605c8ba8828f055c0988184827b505c38940798cb604f438a80b900f212747dc8147174e1c245b4414780f204f424e8fb90ebe15dc7d4876f0e2a064405c8ba1174e15a409282c705d64ccc0a342eb993e30dc305915d0f5e428a163c7150172064403c813d0ebe12747dc85771f522e841638ba7024a15a4398903909da13ac28b8269270e0b24165831f041642c40a387b91302208c3c9898a858f02e403c875f02962ebc86f8b8e80f31c540a580b9058e01e428a87091ae2300203cc0b900f22ea20a3c6ed095a145c0a5857f220501e616382eb027a15dc38a80b90e0e051c38a8ffd1066208c2b282c705d6145c0a580b914121e4c03c4147828e1e0c36185188f073ff441988230aca145c92a877d185d051e1758707028e1dea3bec1250985051e38a9095063e09a418081f1211a06942ac819102963ff44188fb5035e02b4163813d0aee127c32981471f1210cc04f86e519b221ac1d1806f095d0b1e17587150a2e04f42bb80b90efa1e0c6b88c0119360b8409186ed279e2c2416386c30e62326432987448f07052c3d48c751802326c81382e102461bb43c147a9a3c62fe4499893515851df6175814b027a02e438386e70efa2c6c03cc2eb0e2a02e484a87e101721c54175819102963ff44188fb5035e02b441a87ad0a2e04f4383877b093e051c12b810d00ba01b403c809d02e2046c18a82a9129e43ca3bec6e70aee14667c486530ef50bae0a5813d0aee1c5405c82eb0a321df40a185150e1230048f387a90e022fa2384c14b0e111ea6092875d0ad20f0c395851702961c1c7fe909523c620cc18f8c0310461d6430584c31c4e1b0c2f894030e891df605c8ba901721c5417585190efa3ff441988350f6620ac3d6875d0f52182c85190b3185d1ea6619915d19251e4e09291568efb0bac38a80b90e021fc461e872b1ffa425441b831f10ae1d6432c875d0efa182c23d8691048e1a523bec31518a9146628c80b90e2a35c45d4451981721c5409e82eb0aee1b9c28c87f11f121d745d486550c9a190c3958ffd212a20d441b831f1056215c5d5860b08f6428c34889431282196437d87588a3302e417585190efa314c618875d05b61bbc8b4887319311df628c80b90e2a0bac62f87aa8a3302e409e871505d62ea438086e70e5615dc7fe9095106e0c7c42b87590cb21df4305847b0d22190c3a242eb8e2a0bac28c470985c2428228cc0b90a320fe47fe8ba88a3302e45d345159922478c5ff43f9824a15a40c883d79d3a20ca175c13d01722e8424d8fdd204e494c3738ac3001a007c09f413d81720fe42b8876f1f5204f45298a5b14a211c4305875f14be0bac52a84931f725042175c6ed0a26182c23883f50752197c7c9879322a6204c321872110564e7c386413d81722e8c05c871507f21dbc2b88fa90ebe04f45d0851702961c1c2bf82eb175611c430583d70dda2b0416385190a2a1c242498ea906f630bc84991c08e13145c6448c2d05b63e7228cc14317fe2ff409292388a2b11c42b88fa90ede09a495a8ba50926166c75684eb09da501c31243d788e2325c1bd85151d52124c64742eb81721dbc2b88fa90ebe2e840a58a09146a0dec238860b1d52145424982ea827b1c541fc875f029615c47d4876f0172146461c813d190e320c37690df189a0b1c1eb8bfa858f145c1708123140a423a09ecc3907f2146438a875f0ae23ea409e82c707af1b9c2b68f890bbe3fd2163c0b90a2e3ee42498715058e3fe45fe42c78afe02e43b7814b0a2e146438a857107520b1c1eb8c59180d0f5e28b8ff8858f145c0a5857f193e300c37682e10246423c16387a90d86209c93e828d1a1904f67dc84930ebe052c05c813d05d7323c86f8c4e827b02e43b7814b0ebe28d4305857f0a2e0ea409e8ff9281104f67dc845905d61b9c09e856d06f243c41eb8d1b1d6e3a844028709104d31663768ac098730fe42b88fa90f6f02e45d0465b8172287a1fcc0b9143e1c5405c83f90f6e196c5d4851702961c5405c85651ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x20642ad81caa0c70b5c908505d8a4e369c011807307d1411e07a9045833a070a80bc15b039a030c0e147af88be1eba800c113034d3fe60f681ef04493fd628792049fe7159497d87b3106616427f8c50f22293fa60ea8fa89fc711dc6298fb1a56603927cfc6650fae4c4c2cf82648b17143c305858b1fd21c32028c529006b062c0c38051006a4b827cec51f02724e727cac159201e070c086819d20cd3e4e2e381e71edf0e1c3fc87cc9ed70684399902f22560c1a37fc6ff25ba058c0e54f698a3e42027a6c51b24cd3b8619b8c7c9d6f18f411d4ea99d523b741488f4c9d530a141448ee098d311ac6344e9d8a1e099a728c81120161102388c51705c61c42318c6350c620c1a1dec44f08a60ef40664e359cd2387425e8e6087833f5c1e04a3186ae28c451c4e278de20b026b8c63d046d314e2b184770b2120663808758888311040fb84dd07291116418900b26f620d4376814f06523daa221c46b09aa20c46298818836b06d40d984df09c214ec29e844320ba111269fc3d3070d346e06c893318ea11fc64c4d0d9ca20a6c71a4caba10e06749b74c9f83ae45fa62cc14b23c52ce62b28840946b062c10c836a8f2715942c743d9823605b41ec44db8656402c7da84da89ab20447da879286b71ef41ad881509aa110240cc59104ce14b440c486d946a20c462c46dd8dba1474436465d8cba2ce264dc505243104660d181189927141c9064c8f833a46e21edc51307b5322616d90ae98ff117c8d646df81ba1b7a63ec1ed1f6131ee25992a698ef145c8a54c718a12484a634c48108fa32aa320c3fd0c81317e36c90268ccf0e9c26e915908ad066e0cd900b1f6a1c9c99245218656197c3a64515816a2f3a244c3fb0e624d9c32984890cce14543a285e30a41316605a846b10ca099c298852d09aa06cc8a793cc9033136440c4c538a62164240cc0b5103207da3c1c0b508d621942c8831f10621d647da88110cb21e0a607d13b181d30e608d8844986711ac51a44db836606d429e84da985f11f496f486588d6164451a8830887f11ac05a850d105e0ea4418843f102221923a6cfb520161d343a7853d2645303e418859097f7405c2c84be98c3608ba58dc5db161301040fe4b03a45a4f843a24afd897212dc13e4ae189de1142569c74f09ba49ba560c05d220d296e1dd845089630fec9e040b7896202dc63b44b188f612c240dc51102960ccc37891d51a7e14c440d4a338a3a40aa39bd193110d199e39b8667146528d64088fb5016a06d40d984df21f528ce2c183fb091250cc87f48698a1e21a2504cbe914660b5451f48718a1e21c2387c49127690f261bd90e8814b00f405241998e1e0f240cc4a0593161b5c2df86e5131527ae25a91ce92ff1204133497da7d220c24b3c9e708d631c2499c93313ce120463b496388fa118c4f5494180e242fa499c47d08f627ba462c653093210ca08cc275023121be0f993ac8feb01cc7cc46cd891617ae1fd84528a571b248cf43c985b2143c0a983270fea2b4a0ccc50f285e0b64193942d0d6e054c377857f0332163c5f782670a6214ac7b487bb1056138c38983c90b8a17ac366419985b20c9c3778153106220d47da87dd105645a47b481b50582066438948698ac24eaa3fec2e314791e9e3d387fc86470c8c57e483b897212dc140481787f650cc22b465187f647421cbc4b30b060fec2448669072d192e2c1907287330e6426645158b060fec24486691f0e19443258514901f4f9441a480b816a459a403c50f0c162ac423d8835287a4342402c369045d200616d8c268f5713ec02d47838f061eaa3f8c60f070e1ede3fc88488f5711ac8b24793816a1e4a3d4c24f27cd1e4e8b2878389be110234bc24f0d2d1c9630291b28e2b0fec2429196887f1ef47da881510624a6c21f45218b0619a428a4397872e504a1c7c48907f619a42c183b5226e1454328838f1f0d14562df8f9f208d130e0d791650a62204441890d886b71ef47da881510624a72175c11b058d02de23d881680f301e403f80b6828f182c9bc40b78e2a01e40c1811b028e144c05b92ef01722ea4163c5650f2506168cd84c2828f01e405b92ef017206143db8081028e0bac1638c01186232443648509233e21a4411908b06b50b1e1758147016e1edc03c8081030a4bbc05c850f058e0d6a175c07923e61eda0a3c147017201e4a2680b6828f0bac03c87b70102149c0a380b726ba02e44629181026e41ac0ad809d004512c62348c7086b72aa455e8ae715d21b2416a86ef0a121584a27907c830b01e405b92ef0172414428f81850f521edc040935d0936409c1c686c307d22b0c1da8971126625d44a08965118a143c37782d508d215949034185816e4a2405c8079016e1ea43ae92ef18ea31ec614850f0f5502de03c80b90afe1e0c05b81850a260d6c6408c7f0ae2148c3af876f0b3612b46438c8308b2124c3768c7d0752197c907913c86b701e428a8523030a1d7c2b8859b08b2124c258856b017214847088513016e1c94305835b235a3224616918106f60ccc08d880f24190d6e64b8c8f06b64602392c5150ae201e4291859b092602e4290875f1c221dbc0c28513016e324c64f8c33191a0ccc0a983a92706207c9d391808a4301e4a23851486b70ea408d8806830b02e40c28571100906de279815b208902de3c180790172) (ReplayFast.packedGroup 6 0x16dc13e51ad844a479411751a98eda094c0ac807f20d6460480781c3021a00ec05484290a92156c3a2922d27a9469603f906b230246449c58131004616cc7d7c2111f5d468e129836a9f0305647c051078aee192a879c1ff1b5539be234865f1cdd097e378825f215143c6305887ea1230fbc1f583911b4d40c61d484650cbe4a0c89a5019824615a4879443d8dae10f275ac60b1d691f8e2ac843284bf1f8c0a7825f2031400e37e8277059131c636486ef05aa31c27cfc7bd20053da651a90429ecf0cec8484ad39ed644ba0dac46d0369110680588110cbe11b456941b58656197c22080b503693a1601d903102811f6e946922a87831f6c1e04de98972491a3dcc09f20e90a2e3788f6702a60ccc3dc87bb0f661f7c97d828b05260af26dac57723d90ade11082b69a7f00ac69f4dab84a64f8a66dc07f03c105a600b802102d24e320d7c1af106213642c64a658a22476a1cbc573072d049e09388688fa7070404987a5877a034a0f4c42321e102ee01f8de88113022421b80bb03d1172e0b68db48a2b147c812412d8a2a2cca087c2431cee043c73d812d0786468c72d82471ce608741098daf1cd600ac02585cb230a48b415082832371172e8d18e5b048e39cc10f8e7f042639ac2f6810f1cf608746d7802b025a0fac2e683c31d0a441c14a91ad0e16184442486b10ff230643238d3e871700bc66d410fa346396c0878daf043a4692087ce772346396c02285e703fa0a0c09683c307163a1491682a11c3e39d4013816d048e043c73982131cd6012c8d9438ba346396c1c58e6b042646921c5c5cb2346396c09683c300960e2c70f802702da01a43cd87ef048e39cc10f8e7f0e1636aa2e1c10f1f3d0e2e2e591a31cb601142f381fd025a0f0c14f8e75048e0ac4739821f1cfe1c2c2f687d321b904b68d18e5b071636bc8d2821f042639fc7358e770b8617b48d48e7b0bce01141d181fd09760a0c0968e850e161e9414f8e7505621b3c9898a338cca21723d2c0450bce07f40968e850e160e8c1e885731ed2387c519816d14ca0f542118e7c825b0a0c02285e7074612ec29b82a11c3e39d4013816d021e04b47cf87a4a35346948d18e5b043e39fc1098e6b0bda0e2c6d7804b1cee00ac1e991a9050646b4742922d054246e670f8e7502da043c8d9c0691f3e1e528d6c28307a6170c38587b70c22387c424829f105a4c9c73a51a9a346396c1c591a5043e39fc2e182131cd617b46d783d30056012c73b91851d0a0a543858c0d0c22211c426876d0cca1e645fc90dd05ae01a28b3c57322cd0e2e1c591a5848e39ca1c5d1a3043a396a097c38b005e12f409751a38c8645b28cdc087232f00440505193820e096a8c4c10f26a13f3e0458fcea30b17948df517d8ffe1e6c03451739cb6090c732516d84920904740516b8c22492403447d38fa618423d3cebb230a3aca097c7a7025d3e0603f8f809113076403c47c1a322008a3dec32b0e9911063e088890f7a205405a865f0881459e022928ea2cb078c0f08159225d458e88485009cdf39bc8e6515f8a0a158489fc6f124b914b628784630a5a4bb44088815106222142c6852f224514b628786ed0a7214b443e4d359ab635641588d34887b1cb489f4395872a10f28adc125098144ce195909492fb25f47fe414d809205340b8510585fa44ca3bec5690ef91fb62b4812503511e163119104866b1e143f6833488c315ac2304135826a40a28acc5750ab9455e0d08159039a07128a7c159039a4dc28a5c5291955411e0ac81cd201e411c83351419f62164289ec07f031144de031943e9893312440f512989f60fa2882c52507dd408614f9020a20707cc0f782c49a7f171c69f50fb83421ccc1a383069e1f167c1034dcd9e1e0f4c6e650f58ae60e34219501b810a3e5a0abc1570262406a0b7c16f0b1d43ce36482e127dd43a6134833720860a9c109836a9f833f0431a80990475437e0f981f1061525ee49a897b05aa250a04bc09701a10c8e1918b2106422c8a86cc58523b943465c78b25065a2df20dbc157036d433e358825aa0130d0c80450bb820603b40e150b3818e4b62857c0a70aee3d82686cd0d053a4fda76dc29b1db542861468ea8a1272e64847c3151539421e0e690ba8f6f009c2e283d3097a0e243db8610a0fb1bb42c54fc9863e448a750c4eb0069014602881c89d33121c2f54175823605d2737ce51106101ce0ad80731f2d05ce0a782db02e536ce8e387589a2313cc27281888e7b21843998701060e168466c42bb85763a2411f82470e790aee15d8e5f0492090439ecea326ca39da15dc315063a344468782bb1c4600f4109821d043e094c7378db31d42029c7d380a103ce39dc04687cd04861fe4751907d1bc21cf475242bb808248b4752908703fa0a7c109821d043e3a647378db31d421adc0f387cd1f92098c15d93d2a10f169c2f08ea30486475c73b5081a78e134c814842f0a36455283ec407085e0e2c74f4e2da0fa388c14a8e2ca0fb0a4c14e8ea48f2317443c850758bb20e8a76ec409079e0e1a3c8c4bd19b61e443674e798cfe10dc2414e4f85da0bc473c4d819b0207923eac0a10f3f02340e142898f3e0a6414d82891c9d1e7e3cf828b053a3b723cfce33051a38ea35ec6b90d7a0aaa096c10f025902ee05d879f0fa941ce2e481e49f3f0ac47cf481982ca)) (q (ReplayFast.packedGroup 6 0x2f6c5c48b9b17c62ce454f40c981921dcc12f8575032e0ce419e8341063e09640ac9051058246e45cc42c185822dec5cf8b670de20b54872901b17210b0616088810aca143c240858d1062402c89287768583143c5518a8f151a1c9c16a887f0c16406c54a42598e0e0c7c3ef82590582287212cc707063e129412c880e894b27147b1883516f6053c89884a517210966383912510e209623efcb8717322f7c4e68a290e4e053c8989123176e220c252c51b1911097e064825f0ee6065c19c833d06821db45ce8bdd13a22e2c5f290a9110e408c7b18a2d20a2470212fc771094903263b9877106720cf41a080c917b62e245cd8bd504be12963b68be084bf15844208be2819303241a08339173e05d618a8aa2819303240ba819706720cf43ef825f09491f7e240876d13a1097e3ef90a904bd1f7e4439023239a11063b68bd684bf1db45ce417581921dcc3b68bdc81931dcc19c833d063e1bb45d980c908822e1c5cc83652152053c16d825f0e4e220c865887f16e61eb43ef86c30c0a389c15e81ff04ba08b40ba82a88883065c19c831f08822e5c4e5912510e340347b144418dda1c1c0cb833d063e1584220872710fa120412c444186720cf45bd814f05b6479c54840c98ee62ecc3768771032e0ce419e831f125a27145bd890d12122e645cb8a1d090205648e6883110e2402c220852b0e9e2e545b38659203646440648c8f038611540cf84ab0962008a064d191019202825d9c50f0a122f4a496c31f224a221c8118773032e24b45e9897f139524b618f87270dda1dcc0cb892d139a268c2b092d102b2406c4e4492d863e449444390230ee624b48e68bb30ad22a72496c48108fe28a44968bb697670c7c892888720461dcc2c6908e925b056480d492386262dd248ec31316ed1ed609287b4922f04ec83749018e4e24023bbc77715452406891900d253d220618989c08583286c1608a2e901f0c7c5c68aa317ca203c42c42c193f62ce451642599386269c59c89d0832f09641a081970ee62f7a0cbc259067241943b68727032e096419e831f0ee62e1c5ee814f0de242a416d8517110621fc41587df0c0a389c0ff877117b6413c6d58bb6832f09640cb87731451096616081970672096450e8a190626065c4fd82598582096419c834111022a341a0833904b20b044408aa306820ce412c82c111020c7c12f8a9091033ff442c88351aaa1eb45328b6690b32e7c3bbc31316f10b0619c876d04b2065c1a087710eee09640cb8341063e0b04517880f15450b0628782590dde074c129819706720c7c42c89fb15222a7c0a782db0e4e42a443f88830c0a182c3ef8a9521e60b0242cc50f0dde15944078a1d14561c9c968887d14421164234808323062892407c14f05b63ff440788588eef28b45ce8be51aaa2a8212cc33d04b212963b68b8a84b3065c19e8a1b06822e3419c8b7b0e4e0c7c891888720463ff4547419786720cf41a0831f18e2312412c87771202065c5bd8b8d1716241439386ed0a1232ac2919331170d065e4808777189209640ac81d318e2403c19c833d063e065c2b08505094a1bc489f890d0ee2411c12991a501863e52252c34102b2074c6248901201e24c48c091910262008c06187712351065e0ac81d320d60ce41a08bcd17be2e645db87270de215f46248c71123a065c2b48bcd06ca249448084ad03a6056480790a91102208c29f83f32302464408d8131094a324c0118bc309160312480c25902b2074c8358c7106720cf41a0831f125a24044848917116e1bc439385070ad221f45d989228eef09640ac81d320d631c419c833d06820c7c7c0892d1202242448b88b70de21c9c283856910fa3e043bb89229f03074c0ac8c4904b241ac6388339067a0d0418f914b120a2434498891911721bc439385070ad221f43b989249893074c7c08c7106720cf41a08c4916f62e7c5ce8b670d920b54548812b249e41963b98b98989331c419e8341063e41945c68b8b16ca1c9c5478c492115419683291c196ee0c4c5505065a0ca47045e68b72a38331c48328a8d0ad20d044208b78a0cb0d041898aa318e2142485490650a5531c663881d302b2403c19c833d06820c7c12c91c10a1a473c5c28bd9172e1bc4393887d0aca2a6a8e7c159238f147c98251c1a0d6245c48c885f176931c60e98159201e2f34491892510be2f4a5e6c1591767148c98244a5924a248c8a58bdd0a0e05640e9906b201e046c09b81310046405c06185490ab63e543b884a517b610a430587450d86061248ec773153909660ac81d320d6403c19c845923821dcc12c8923124a2e645db836517963e5422d80c301d22f0c0c1809f004604c48dc4259a38205640e9906b123a09645dd8bb308d22ee25ddc47b08c62f3248ec1d302b2403c83591c1179e247422c833d1f2a030c8358bcf123a217c07481830316046c01d852900462eec09891c708c62dfc5da8c7116d5471e5c18bc918e22dba48ec91708c624728e0c45902b2074c19c80c7038615640ce845109d20dd49b78909062a22da5e7c91908c6247a5ddcbbb08c62f3a823c1d323820564835900f08b20ce419e831f10fa16343938831121a24245c8900b208e217c3b8874f03062e5c5cd865f0236216c96d848b172547060ac906b0a0614340c589171232411a8dccb7306262a728d9d1fd0472) (ReplayFast.packedGroup 6 0x143c1bb84b526e615d43ae80f112c223344c889930ea220cc41a882310561eb484589391bd6251c37782d922ba413438988af224a260a078c75d0e660d1c0d085b90b6603c43398db2894b04948ae903b128503c648f81690a1e461c41e87a3106a1eb4418881108ba1d74399880f0aea0ddc25a93730b1202b49b692430cb240bc8a884eb09fe414c078895d130e23244c4894522ba3dd44569087113903c61b98375094a03e407883e8894b129c8e081e2887f16041bb84b50ae24c621adc10f1d2505a6494876b124a24a41ad8169098621c44984169898624a40b4843f06b6246c48f845d0ac60fd437a84a50de24b5437886f508ba158c2bd865f0eea14440a7858d10fa20c429a882707521c5a3bac775114b143422e85630b1a20c4408936d015a453c4534775914e249c9978918894b117425289048deb1174252831f0eea241419486f48eeb11742b192571fc2229c05685110b1a20c44088e5126da197c38bc8ed12311bd60e98914894b161c1b9800f00423ffc252900920f64bdc07c851d0a4a23f409f88a71172248448c81231ca5137622e856309ae13742c691712189187e056914e88c702b4728435b82d2246c494835b0eb6249c48f88e50eda11742b18591106224542908930887f05a4007801d01450d6e3b4892882d324a42318169111d06be0a088a482d3247c49484630b1205a421f861f0dea1c5c0f0835b11be06bc3ba917286b7118c30f8589087e1c5c0f08775123e0d6c2214717887e239237ac76503c1187e48f843f0c3e005c231801d019e16cc67192f7042237e4472890508d637f4159886c8c3f02d4472443f90fe130a0b4c8a706ee12d449484c326e605a21adc65f124d05a626184630b12247c0078021003a005c06788d7125a07740a0843f0a4a187c1ad88b511e204944798cf30dea1f7c0b4435b8a2211ac2c488d70b1a20c47da8373001e008400e8017016a0d6c0a58c33236a37fc6f98659063e064446888db097a197c70288df0e2e467221fc51108d616344188fb5001e00840a0858903ba005c04388e9029646d421f8191119123a647788b511e2135603184d491cf197c37887488c3f126430f44d5824a36a21cac65f0729118e23184c39db62432231c8e908c613542948c9f098513560ae8529202203f40c444c391d2118c97b8373001e00842a092e50289118e48f858910fe460c46b84631172135441988231062130c0ef800f004224b40a088e91262239c2348bcf11db2f3449348e7835a197c4cb41ad8e9a39440d68921114e14143be90550d860a5482588fc8987003c8c18021125a050448f85b90b66130c24f866f117224c449388a58cbe38ac6d588a68987003c8c18021125a05042c4846311ae247c2dc85b3263e19bc47384d510661ecc45284691c4a3ac432f84c31165229645888a51331239e74588df11b6197c75848a583221fb2231c87f230623a448f800f004222d447388ed114a24b44788141024a23cc5e6849f11de118c71248f391ea247c2dc85b30cde2ce447948ed8a5245fa473c87f11d21db445a858911da077c97b8d5d0632239a474d183001e008400e801711d2252446f86450b12235c9ad89ea929323a48c1891f17664c7c4a44bb3832225345d990db064e1db44c049498b12235c1b98c8917121db432f92e512863e7c4a44c8983220ccc98d913b1036436c286883119124d7464748e9a30621fc48f800f0042007400b88f511d246a43b688eca353162446b832923524d7447783a908c64b8c418881120164c7c93788f2a30721fc8c188e4a35322d4452892d029e0b5c8f388f0925b0dcc00780210a3a15cc812892d0ae64c028c1c7630b12235c3b2891f2516507c5fdc915117224144938f7308d22fea43fc377096a4dca26acffd1911130e091887f127d0d6e0a580b508d60d6c26141af8aca064423580b506b613540d74edb9db624a445c91a9130a159448f850f230611a42c68831201646e43b08930a383149c1b98375010a0fa28dcc7272291460e8c18926a35346a44924e578b32395a8d4c7731309469628d91178aea0dcc0078021222e13328c1c771130945ce99a89a09dff3bfc1228ec8a2db3be41228ec29d5b182c756513f88d611a444f506b839a056483551258c0a4d3a88bd0d92049386e05a8e1aa1e70dcc00780211b3215b486cc6e7027d42e6494807911c9423e1bd8460a0df12d41ba851f21b141960ea8842a08f16240ef481986922062806c6050c164d3c4ae4f95801e00740504f8181a2072a76dc76d130936ae0928920930b26146d54ea98a0a445a74dce4f1d3521fe1b9811b024a21fc4cd4e8b88c611a44648bcd11b536ae18a88c699573aa476d82951d511cde39b90a898e30214311932c932f1dd449348d798e2235c2b48996991f0dcc972898699134b8c2c888ad08b211a430f88b098e315942b089ea989305647454bcd8946187a5d9c37325ca266a4cbc373132d2ce632f8e2a932f4b944cb49eb86e6003c010801d002e4b944684985861e22e2496c6e1027d2206398880e90ff147437084d090e31bd481787632515210628f84cc901f161c0d089ea8fbf4a2ca0f4777a2da45ca252c6f90b0e05949c6434188b24c2c4c242c19f62163212fc5752049096608280a6832f3e5c29390b881930d9c3b9877106720cf41a0825f0192))) (q (q (ReplayFast.packedGroup 6 0x61229fc583102d14c623c87a88a4306947d644c38aee2312257c50d1561128637e8ad6888701d4257443f86564d0221dc033234110e60b68068875f0d340648354873300fc1d2842f24d646c21b6c57307310d0633f8b88838b161c2ae84f303890c9e0f88009003a02547cd41dba6fa076a133d2cb04ce1a043428eb284cf3a4c33e8e9083b7071c0cf8234836b05949f541af908615bc8608d30835b414c27f902e82d30514011815b10bd03d62b48129035103c60ae91c6819f075c8d140b9866e468a051c0b901461dc448a40a381721dbc2618731014605a448f8377096a033c492850f01e2357449886ed065650ac07a818f0a6214f40c8855d10ca21f4451888d0aee0d0207ac169123e028c067892512620cac28790e1111e130c48f8169014602e4067892501e224c48fd832b0a1e438407a81ad04d20d5c0d5807903be4144997834104ce20cc411891b035e06d418d88d2836b324c82d8566835f0c6c46441ad863622fa07ad31f111d03c618b831b1175033e3ae80b989861cc40518169123e03c406780f50ec206b44ce897711b602e42b2889f227e1e0c4368701064e2e220d6c4c301ea1d8406780f1014605a448f8079035a25cc463889b0a1e110c05a91150cb2054ca0f8942835b130c07a8761019e028c07881690b7201e448f85b3111e11b4339941f124a21b4193890481eb249c48f8169014603c406785b90b6619bc45c8931124a197c00780210a1e1e4c22188311022402c81880f5111e246457c91a5035d033e07885b90b661d7c33781ad036a028c0d58169123e007400b87731302197c03c80cf113602d470141b58ee625da0d6c0a306ae05a403c8f9481e306b4078875f124903c61d781ad01e2130c05181ab02d206d44ce89a1087e063c2cc81db1312307c45881d91f2906d62dc85b30cde0ebc0d680f10986028c0b4891f036a197c4cf8599123e05a405184c301e206b41d785b90b6619bc0da865f133e237c0d58707001e00840ed85ab131a1194305836d111243cc45981411336049472a436d814606ac48f801d002e033c70d88a0836b06ac0da899f0b320db40ed898c836b1bb419581b5247e221c3df86ed03561c1c3bd8599087e0db40c781b12162137c3d781db115a22749778982875f06b407880a3035605a448f85b90b6625dc4b9875f130219bc32f859906da25740edc4a12382076a1b6c7070786119430585ab1ead06b607884c3014606ac0b487071db6247c2bd836d0b12143c82381ad0ef614842348267106220cc41a8837104620ac42b86451116231c0c885650dea250c37781531fe240347fa870d12f641444b784ad0d8e1b1441383af087610e4348853f0c561e1c39446f59fca41bc49a908b12dd19160b480a3098603c42c487070ef6003c010801d002e066437a87df0c891bd60b480a301e2162448f87070ef615945fd87df098514864bb88db0332252c7f28319127506b607880a302d2143c48f81ad08d2099c4188521122906b63a3897711b61d4441893390f7903c63b989250b7216cc26187610cde028c0b4891f0a1e03c445381d7227e099c4188fb5102206b44509339088506b689f89271016223a078c50f0ec205ac0a580f1222e46940d6879323c620c441a8811201620ac37a89a1127e263430590072146253237ad1fb0dea40c44a5900712751bd64a29007126d06b638385ab0af64b1c46d88df1192197c37683a90abe367c27140f182d6003c0108141117205ac2878793106220cc41180f101eb24148fd893081e324c4493933908d206b2051c0f11db603d445488c3014625548798953024a003c0108141123e23943af89590b7216cc3b789570cde197c71581d51cae11b444b40f58dea23940d0843e81e323942c381690e0e056407880f50dea148c85a93f08deb028c49240f591ca1bd4078c8e501463b6c4aa875f0ede15c448f8edb12b2255c32f85b90b6619bc0b4870702b2161c291938d0b7a1c140e8859b01ea03c47f640f582b2148c0e8801d002e070c06880f522dd03c64ab870701e225442d58eb48abf204c441903081e33fa48608f5c8147239405180f08a57409415184cc8147130c05184a5867211760e991a28147130c0078377096a00749b980a2888b049488740f191ca130c07883f58aea2202078c881122a0ddc25a9373094a157c0788169123e0fd448d81690dda143c48f800f0042007400b918710622044222890520f602b49b6845d10e2234222ecdeb08ba229c490901911f911762938918888b22e448f81690a1e461c1bb84b526e6003c00e8319088a229c2938919114a028a1fac377096a4dcc287899b132a237c1fa845d230e20cc41a880d10461eb4845893f1bd625348ae88b30a4e43bc20644a581e205a428785870e0e247c43f84a5133626548c38833106a208c3d688df211624fc6f593f1129a05648ae88b2894b21fc0788169123e1bb428785870e0e003c010801d002e203c25288cd11a2461c41a882b10e24fc445f81590a56111445148719bd622ec16f8fea894b24843a888331046422c41a87ad094a37ac47e44a58b0e1c1c9f8814902b21294453480f8a1e161c3838961118e25bc8c38833106a208c3d6908b126a37ac9f8814902b212944554775a2ca495a38bc8310b191bd61a381a1003a005c0ac90871f0103c6399880f02d2) (ReplayFast.packedGroup 6 0x355c0de8213043e34cc6a18d4f0e3e171438581e522ea18a413183ee83cb353c2f68cd10096000c69384ef09ca35241f6802b07a61844423884d0cca1e64103806905a60ac4606829f1a8106f66a1810b19a233d401380031a4e12cc0b68213043e34cc6a7804b0bda171438587b71a9218a41e1916a8217000c10e8d26809f17c402740db8a86139408381030b3500b6259802c80cb0364033403187a61e0a001cd43000600c2027c4b7096a17548dd4003809e036c2a884ef00060d646828d45037a114408590ce8007000c69980651aa6086466885fd03de12dc25a84ef09e2139426a862f0b7e17542ee85df1a9e355c38f8d4907da1c2c1e98c7881b7000c69980651aa617f435286730c5e1352032c04f0cb2000c699855109de086410d8d4f0bd2019433d86830cfa352c6a881e508ae036a0f2c55309e2139468281bd0b321d649a640db9a0a13bc27285990216129c254842107d901961488cd1005241cc3e487ef0b9212cc306860f0e160f0c1ea83d31aae352c6a491a708421352027c3691a0900b61e183d307aa35247e58d4a80070a44259823103ca00b400181bd1a09000e00182b11a8207cc016859503fe07d4112402d809e00b407e8d04805b34140168031848a34f2016c04f005a07a46a4803119ce07941b184e0809f00b40f48d490062339c6c08d53009e07943e3879919a2080403280dd01b6352c6828d3d06c61a9c12d4065852e0a1c0324201896612e406c829700ca33d40b59444800700b43e187d70cca000c668804b0401000e10182010b3e000c027826519ce35040f9859484c710843a241e98f921fbc3e38799096600fc0f48d4b04c6353c1f2907519a20f0c014804b00d210e4143c16b095e33d20f4c03f096607a42118d4f27960e7c2f68d5707861c2c308426389660e946a8803f0bda1a24307860d07861c2c8c58d56805b00b4259823083cb12cc0f282318ba6173c6a483a51aa1079611887cd0f8a13c427981ff059a098c016c1e5004a00a40168cd119ea158c682423189e213cc0ff82cd04c6351415984b304621f5c3e1828721ba081c6a7859d03ca00c40148d4907ca3342143c4b30002012c0f2907319a2174c6a783e51a91098e141828715fa3502118cd45056613c427981ff059a15542a984b709720a4418382811a820bb4118826300063c3a2cac033096a12e4045944289c3096c11184e11a9d158e25984b902fa0502270c5c91b021a946a944db89aa34bc1218d2689ab09241208d50895f12cc25c9444890733dc0b68cd2881313949e4429780520a5c0b6934703c90c0e1c38303090506ce06e8409036511e62e18794837b06f407b836303c21dbc12d444b88fa1204653401d802e007406643738a4e02147fd436186c211e423a89f486c327cc2408ca486bb160c277844b0ab90c3e8508caa85f734341498291052a38ea17cc2fb05f106ce39483cf0ff6207473c40fb822a0502043c1a1236d003e99080870ebe003a043c00f010e1dcc48a4087801e19bc051837506ee16e42d98671089e005c00e8691019a22e42ca888101f5003e49380a306ee16e41ba85b3124a003c0438915036619c43488931089e02b4063849111ca246426d83608367249400780a3061e02b406388e506e6028c007830f018e23940568925010e2454493837706ea22e40c8875b125242e43a88ff101f220c441a883709c2113c8e08fb51056215c32c8919036611ec305904f06ba1a52187c927001e021c48a892506ee028c1ba845108b2122c48d84570cb2448448c84af106e215c34940fb861e2432043c00f124a028c1bb808711ca03ec2489121261602b41b9c8a70a22052c88a88b881f7021c472800f0b6616e449280a306ee0dd448c850d0ec219c43488931089e03ec07c848b1236158c8ea8fef120a243419b836a810f003c05180c7010d039612780e48043073c1b5400f924e223c1278925111e249c24080211252003c05688d72281003e00780878ec21a42010c00f124a249c44784811d3a20f43d187610d2202b4072400f922a021c494800f004222e426a891906e6229c0f182e3234a24840a081251c4513564938925111e120404389291d3a20dc42b8985121a1ea4051837706ea182c34a86590f5e113a1b9c087130a24343d791c0810f021c1b98920810f12ec36e8919111e003c010801711721ef445380870282078c26a47bd8b6616e44938925122a1b7448c84af10623ed44c2890d0146160c1bb84b506ea4bdc4828f7311ca3124338844f26e612aa36ecc71122a24941b9892117de22e441a87ad1066208c28288a7024a1b7483186c31bde24121b9c37325c91ebe494892708b2249444789151d3a20f43d18377096a007400b87af0d2202b40668f7526e6246a3d7c8b90ec20c6c48a47a9922a249c128888e87130f4c1c44791805e1e42191c32321a11e4e1a38f6a8f0f074c94b478380563e4a1e4c4710791145e28b93b0891315dc24444458a0a11120b9c51702e51df6285915a8e53173476e46f58ac63aa2147c28f23111b76285877c871717441c544a18e6a1282221c16708851a4699d80a28cdf4cfc051409b81363e42322c5730db918ae4c780a2882b2fa420a45ab8aee28122bdc577131515be0a793c2841f440c10743938aea0e4a1e4c509079112264c784888acf11b440541858a12)) (q (ReplayFast.packedGroup 6 0xce4182825d038e14d46228b1110a6053c7fe920905b620c441a87dd10561eb415f81ff07660aea0e3c731178215dc44085890eda0bb43b88a27038e2a6c5c28ffd106a1eb441588310fba0ce439881a1060a09743b6814f0de22f5c16d82bf03fe0ece1b493a8838f0ce40d0830721be40f40e381c5064e442405683f307f60ecc5868b0f160a197c23488651ca2205441888850b1a14bc8a443b3815a3ff4418881107662e244328c4087673ff44188811015a0ecc5e488658cbe4baa1d9cffd106a1eb441588311022331465e83b321464bb402e8605195a0e448e5485d8ec22f643b6885d10ca217e436885f167d21b640d8b2c90cb2c3c56291fb1505217642e8a6a90bf482c84a485d948247ec50a48538eda1d8466445358ec229b2299c5350a65213604d82f88a6714cc8a9409780ae13bc2ae835d012d212e0f681f10fd5210e24a825724ca0432417c0c507f6204a0b7c51102dd2076718829d1db11fee259926715911c168b682410ff51ae635c8704902f075c8c04813800e0044054480f8482372214cc241048a0a6471e480b89d213ac30148038e620c2224ac37709291fee8b6823f1da11fce3f987f58482091473947f39cba08fc72d47ef86ea0ddc22780a28fd71fac3f7823f048e3b1a3f7ced504863af23f5c24504923bf23efcc2316822d1c1978b608fb70c4418e8ad88faf1cc46b847c3811e1f0a35ec73104e21b5c35e86c08ba7174c6c0462d8c5a3bcc1228ebe8c5b090411f8eca811318b4044449586ea125405147d592022cca3e6c00d003e0504437401b80364d823e4d3c5165d058638182a903f2082c0a0816105951f1e3e487c71c891f269ec87c785260a1472147c58032002c05447c3806602a23dfc4b322b1125624a84508f7b043c75147b7a20642cc05190bc8f5f147c3c147a9a7d60b3408a918e8f3b11c41bd840e8f23043c740478fa84a2dc23c6c03308761f52028c0c900a11e0e2ba86dda1ce1b72394c57509a51b763ed90248da3045c0d346998c5e1a647dd46cf8016045c6f146a78032002c05046938aea3d32337c0092551189e3b08aa28c233acc75583cd1d5d1836377858a8bdf12047d88f628bbb401c2e7c15d1ed117260d083068b8b16c442945c38602443418342ef85de397c14c8e2285df0a441498e1c85370bbc14d82951cbd0bbe75282911cd10ae674d8e4f05de39d203bc1d700ee060a147c15b0fe9079e13886c080a3073c0ac805121ad0016377925505b6428c08e83b3009200143c682b90fa20a3c0f382be8b470c4c5b7459584a646b22b7c1d30192468a05ec0bd0f021e722b1d2ab030514860c4818302b207821e4d4510791142e3d6856f023605ca270c60b08fe1a5226ac67f0d0e3a4a262c14301f60a9a25ac239238608dc0d2855c894f41a426244799ec23f4a21cc2370a4208e21f8c57523a5021e1a3808687cb025406843e3843a1084314821f07dd0f662d2934487831b4436043a38bb20f8c2808625073f14741d1439d84e61b021afc51d0a010d661ac8bc508f62ec21acc46f08ee2722176ccc3243e14142858a6e85d311ec1ec8806854746840039058852f082c1664287801244b2132d0172199098e2ec85d7204908c60eb8af883eb159441741eb87820b320dec1bd0d021a346cd41bd9b461a1c6cb410b89e213cc16440df99fa369425e8d92809f0ac45c4403983e212dc25a86350bc216fa016c7e90f9d009e25984ef09ca1fcc1ce803907dd000e0018d27037a037c1518d57053e350435b8d43050607b42598231074a35242e880270b2a088410a8ce71a9e34cc97e870b0f9a20b4365402784c6042c0018d27037a037c14f8d4105da35140138d3d1a860d7c1518d5719a2013c6a781e90e1600b40fa8c78809f000c69381bd01be0a8c6ab84b304620e946a485d106de0a7c6a086b703d6350c0138d3d03da13c4279821720ae013c3548d331aa60ac42f7931517121f3434388031a96189c21492cc84c7000c69381bd01be0a8c6ab84b304620e946a485d106de0a7c6a086b703d60a0c0f684b7096a13c427287070e3e186c3658217009e189c42e8d331aa617bc2d142318006349c0de80df054608062a985430e89042e0018d27037a037c1518d57053e350435b8d430aa60a0c0f685430216088410b8cd11a66212c15c87450f9e013c98a8d528217009c69e80031a4e06f406f8d4306be0a8c6ab829f1a821adc01e8283096612e46a785c50e161b2c3c787eb05d1037e67a80031a4e06f425984f309ca350c10082a11aae037c0858d49097a17441188189144d08c60de82830006349c0f68595044208546738d4f1a661c2c97e8a330d9d042e0138d3d09660e9408540df9a86154c259854301be3524101c3a50e89037e6ab85530a861d140138d3d0006349c0f6816d19a216546738d0501fa12cc25e89cb01be352c0b581bd050610a411091271a9e0f0c3858790840306f415480271a7a1cfc08541f586ce34120f4c4b309de13941f683ef03cb108c8ba41bd804e34f40018d2724c6042e1238d50804f042c66880031a4e06f49168cf5004e084c10f8d331a86353c02585ed03ca35241e984390f2a199410382af05620fc46a041e58096000c693922d19ea009c259862921ce0f0c14182a1087211e46a041bd8216000c6938553096613bc278854309ca) (ReplayFast.packedGroup 6 0x28641898a1c91cb0b548a148df86362eba46dc31b143d0a5e381829691af13cc2788ad28453082411448d381ee08b2389c6ef05b21c4a468c3fb091603140bb48a18a3e228483848cda0021572464c5770ca636d438a918d0e89125605180c7092a1a42463c07f25a6434a462c0a70ae631ea461d02b07a122fe24f86530d6522ee510851b24f922c63858f028653197c19447fd8752138c2af473585b21ff2379c8b11ebd11563f78454836700ac0d9443b81d646821c4c5c707110c2e399830a83cf1cd40f343c18de60f02074c0e908751df62b4877c8e7b02e4573436d8a3e0db220acff9082913e61a2873c835f12740d741b789f206da3e9c5590fa50df616c837c9173056448b46fd8e061bf245acda707dd22ce10582c48dfb13ec37e913891630b6416f89d4893309bc87b426384c6189208cc13302310e363298499071a43d2439c5830e0621ca1c6c3ff1fba0e3424c813320b922be48e8b9c914f059c10482ca9117020c7c2436d82720db209ac51d0dc204d222bc3f50dc2068425985870e62222c2ba88a6880b05640e6900f0b0e0684398888f202e157422b840491171cc40d093670b0e15d40d084b31f864b9402186d90a3a222c7c491b10c924e5441c85bf0c2a1c7a456c04507d522ae7d290fa9153114405148a7a5ca106c7c448a589da070a3fbc7f7054d228e29391f69143336c85f489f801e008a44ec419014d223e063914e911b47545bd418d8de2063205ec53b0a7a06540c992d70179056e0ad806b0315222e39886f304e20f023fbc7f70549222624390fe910b20e438f439b8aee3de41cd843290ff13ac27f913c90e307348c0486d8bbe0faa432d0fb2256495a42fc70106922176395875886170d1c0d0830a8ad713cc7b044bb897615aa3e0c5b10f81214e08d8bd122ed205662d8c6718b6317462d846518c51f062db86728d9b031c366478f818e31922e7c5fd059915ae095878e89b346bc065802286e7030c02d429d868e1dd2145c31b0239071e05c80791659058604f8cd8823b2e9c05cca9b0ee2071c2e7816109b2071c2e7856b0f8202e43b08b7117b20a2c5c240b989b215ac05c81c70b9e1db45e089cb08ee1f043b08c531fe620d44158373053a2dc408e8bd686e7331c662811d18250a7608d8cc9182a0a4c14e90e3283a32c205cc56b0ec20dcc0e381d70172173a08ec50f02391f069ba8b2d17821f043b083738eda0dca3e6c47508de32b23e0c15d066e16ec803904304d2075c4e584771fe6046c0c4821505491ee60ad818a8f27022c0864711801e42f203bc13700ed173e18a8b968ad71dcc5e944a597b212945e441c78ee6071a252c65f17a9071e54d8a270b9e071c252856a838f1dc40e3856b89b2029a0e3cbd30ec21c445e985cf038e0cdc3b08bd509b22f042b5876d212e1b0c1298bd917ae3ff441a882b0a221bb483e870d0c0a0cdc0078bb5010631f4117471190be2f622eec5570ab20c122e7cb97062a2a6a2ddc3370bb914d619e836a8a2f03241b544d98ee6101c5e980051535135e8e2897e8997066c418897f09b2135c83f44858aca47d222bc5bb0045001618a8005153511060e68ffe800b00145cb443d82b23f7c3e04439849e45021d9c07b04490016002833486e72e145eb91fb17b10cd618d8ba68633194c2bb849f0f7210ca09ec33522450476149829d237900165e0800526ea2cb43b6811d066e057409e8fe504d2401c82190770216173c80e8fd703ae272c19b826906021dc48468fd50ab20c6422b8bd917ae2f543a888311f6a20442b38bc88633015495b413d8eda047418c85650ee22f541d989cb0902164441888351f6a2044415856717ae2dc45e4850f0dda04f4302860b176a12141b943b3866e033a08ec76d023a0c663b08bd8823b4dd408e8b2c85771264a054161a6ea2cb208ec771170a159437891d523f606342868cc50cb2197c6578715197d001654d8b970576001421c873102c20aec51380050b122f040ef8319023a3ff44188fb50ef6507c1a2911f10c2407c0c7863b165a052c5eb800f00f216ac4e5866d236a2f2208ec5770ca61d747c486c31ffa20d441583b3023a44cc5ec411d96b604745ae43b38766325a18cc2bb02c2289c18c8bff16a6316464a4161800a289c15d816086330c645b841619782058421ccdeb16e20c645d341618aee10e4134843d0db61f347c49097054e0c7c0b0909511e23de221cc75b0766325c18c8c1487672e9c8998b2c865311a472842bb944e001415d8b971bd60c745b842bb972e1d845ec8ffd10623ed419b88610ee215945ea81c704d21db484690970d860ca488c80ad001e2f5c83e8bb508863b8415d4329866e423413482c510c223c4770820905770a9401d8cd8838f2cb45b8814b23c611020bbc09d099500165e081c705762a6c15f8005170904763768710800b001418d8c50800b0c6c141811d0aee25ac4b78c97000a1d6c1a390fb192a49543618f890caa193437d8793024310e4279912e800b25b44b4814f1ffa20d43d6882b10621f74288858903be2d4c88a875b192a145c03c8121139602bc002411d829e3ff441a87ad1062402c3ee85110de22e9c16b9063065240144be81771c4e047415e872326964c5215fca070636295a15dca9b144e2e147fe88350f5a29945b841c7972e1cc43b0885d0342))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d43d6851105860c4c8ed8b7a882704f41d682bd04bb074c0d083392496170c193825c87ef11ec3058ff4875b074c09e8fff25b242cc05683ad07ee248c5cd43f790b23ff441883290b462e521d6ca2b25b202b43b690b30aca28bc1d5ca25145a11a4194850f0e2d0b0e5b28d5516cd0af609e88e884bb46cc2e141ad83a60cf48d1406990f201a209ec13d0eba06b2113c495113507fe2b2885b06f611bc37a83ab075a047c20686c50d8e0fda09ec995126206840d6831b027a161c2b28deb131a3ff441888330fba402c3d9880d0e62272414584b30dce15d420587bf18121ab4354864312760fcc401830704ba0c7c0ff8c371942053c4a28e11057907fe12e86e70826053c37882c303fe0dfc14f822688270c6c61a8c2b2246104c29e83790352046c394440f8db61cb439792c10c3607ec44241ad827a23bc49887311bd606844ca813d0b0e15942c489cf068e43ec0d691c303c61efc1458bef106620d43d9880d0f5a235c9b9840f13de11d432384110a761fb24f7c31b18564574642440f8636294c23a8647081e485c1bd8a55205a294246bc34711ad273e09e8fe693933ff441a87ad06362df48ae8bac932b24c43ad8457201204f446d831b175e3ff441a87ad1066208c41885110db615e418d8b7d174e053c37881250efa0f1c0b8837915822e824c6c13d11b5261611e840a92630c6c09e88a9862a2e3a09ec771027907d60fa92b3226d22760fc82ac827b1d8409e48659ffa144437792550d861c920d6c86503591c9641a882b05b61c9485140bd8aca02f2315c67b1309141e2839098871b18ac1c6437586ea49c2168c31b05a1022606e808888b728c44c643cb9152116a1b0c0d906c1059e0b383ca905f20bc4b042c183a60b023dbc0b913291ebe82887ae8def10bc49843c18e5a0f020b4c169027d10164408404873716941cd45cf8dee173a21ed24d08791b3e03690ec87c70064367438d86da0e3204bc4f5012d0b0619e87b6832b0f8c8ba419383ce186c38f4175814e22749b9413d827a05d42b7876d03262e247fe88350f5a2f844e7903502e645744f98bb8832737ac18a8b9a82eb28ac09ec2c101923ff441a87ad0eda161c2b7813d17ca05d45cf8deb03421cc45c6830722ba05368e187bf017104f60648ffd107a1e8c41a87ad10661ecc418900b0a22161c0d5831b13ea27bc18a89c903421cc418391c30f7e02e48ae81251386240c47f824f09021fb42f780e70a7a064c0ca814d00c204f24e4cffd106a1eb4288856513922dec898817322ba2e444f9c11b085602e24f7c0c90eda27444f9824f03421cc42f78307015a470c0e584f313dd27d600780c91ffa20f43d188330f6637ac0b29103062a271412784810bde039c056806303962e442a4818f08861fb442a8f4d017127ce18a8b9c85830b04127856f13450b063b68a2d0a1e03242b789a3062a0b0450e80ad03421cc4897830709e6470c4f7d373014d27264e289c913850b062b28481058127ae0878ea693c3278423d8c4a878f12b4092877d104e0f1c0b849e188d211d46279049189927564778baf174e39bc5d249c9a22642a201ac159006a435a4d0c42d017522e60e788b881a3028c0688055134126b65aa831b150926868818ea10599267e807849520cd253e282932a861707cc0f8830b129d2676007861a90f71b8428e887a933711f423b8c6e8b17031c3c784fd03910ba6174816d2082162a472c6ef11c90b5e2d2922e85a30b5c4fe82d113fd0b5e16b82dd1549266618d8ba28cbb0c6c4e3443f8cba10fa4cbc31b1521257e18d8a8c9197257c18d88ca932b2d4c18d8a829327278418d89ac93232d3418d8a7c931f3a5c3858e90931b282451c498b942601e452e498982da36c24c3c5a724d126161ed8bae887f10fc5ab8c36930727c44e586c913ad10fe21f92f516750c9618d832493030c6c54b497d86362a7a4bdc31b15410cae1958a7692e7043c6dc497180f22c924b7c31b15290226024808892db00b417248d5885224d2055c62f01550e26015838886ef0ddc46a4921993a0c6c58c445b997232cc65d845b198122a6651892086ef0c6c4b8415f82be41121bac37506ee22a249dc635127508de19b823692d34b0c7bc80a692c3001c8cb47ab89fe1eaa4acc08f23c1255e60b82db146d25564e3831b134d23be4778a9e92a726dc18d89ee8fc715243f149518a3a1494314494d97520c6c54e494783c21dda029c94700a50d8623f836084f74b0413d494b82061dda4a4c4eb22510d7e259835e84a3094454f49478b0e458a4a2ca5f05b630da4a1c86b059524fe17c9352927708f449cc731096924de0008386926b041c05343e187c20f4234ec69d22c1112e23b844a9263177c8aa492d85664372494cc8119220dec63a432195262a441908a8e924f2a4c192ca91064a2a8a128ca9304a2269a492d33d154524869748ca908e232da47ec8fd17bd247e03c8a0a923b02d454c491b950e2a243058a7c9233315c03c8b44922b3e243a28eb70fd5243639f829a920b1dbc3b9825a920300cc8cd48fd8cbe2f2a479c48b07f6512432548f1822a4a8a01ac03503910f261e48c928afb0c6c5d2455f82723362299c1b703150f6e5d5865f17490ea6376865f07b60ea429943db8dda15f4305855f07520f6a477c31b175523b618d8b6891d3) (ReplayFast.packedGroup 6 0xe5c4f4846f0b1a20cc3b489f10e62161c3df857520a2147c259815906ba111c28081810d861b8ca1486fd0de504ce010831b1222097405187470042017c18d83350069010e12e802100be0c6c161825d0e8e017c0108565063602dc021896512b622644ba92e3229e18ac231883080870c4c2ba825d00be12cc01087470b121dec9728fc306da010c099840502790db6189805f06da028c12e81a11f8604cc132813c862709743a3802100be0c6c01a896512d622644ba861f1cdd07de33181f68303147c267825f02360de48a3403580be0e4c1d5825d0302223c01a418180420c6c4e589d713063fda01ac03520d6017a01ac021063606044f889cb13ae06d401a41818042017c18d914f22ae1104056831f06262eb40c0852d17f2239461443ab8042017c18d825d05860eaa1ebc6f9108a1b0c6f643b18ed22eaa1d5c0210636271c12e805f0042453c05683aa875b02dc1ed922087570c6c3b489d48727008402f831b04ba0b0c12e80a300be2d2c0d0802106360e4c09b89c704cb05640e682648727008402f887112a90dbe28285891cde197c23480ad24420c7c3ba4335938e06840ac81cd201e405c463431380420cd2182c0210af90b0e44789c684f3008446f425d8636008445441ffa0a2017a0dac96312cd060618d8bfd11ca30b20b7c1ff0a0d053618d8021174104f6010865c81c719dc2c540cb83e6426a01ac12b221500863b087710192017c0ac81cf203600d40e480ad0042092c065805d01c61e8441b85650eda163c2428cb48197017c0e781590316060c08d85032562063c2b283d70b1d0086010805e806b032402f937502de06d409e814d039e05649268fdf019600d40c08562827b04f444940cb80be073c0da8159019605bc3b69375249a09e480d818b0306147c0a280070082097411589c1061e175c918425d842216942d886e9061e27020dac76d0196017c0e78159092a406c03f8253230216b406481b483eb001c0098168836b072485e804119ad05be0b7805f26ea0c544e2416f80be159403f816e82eb19f479e416f80ee12540ac81cf201e245c05c85050306046c09882531ff2008c80b80c3021a11642c688331046326c36190ab085202a20a6c8910626225209ec313112d032e3b080ca8247073c0ac833d26ea49340da851f1469032e02f81cf02b20cf40e49013249a440c80a9375019606d402a812320e23e74093c00f25c1048e2b2805f0196073c80a818f01722fbc41987b30246046c0d44123839e056419e9375249a3f7c881818727a209fc2de85628197017c06580bd839e056419e8535026e02f2065c07d039e40540ac833d1fbe0724926910301a2003c26c40bda31e4d540c1407d839e0cf4926910302b2267c16080618076060a02fc31b00be018403e8ffd017a14441d640bd8b12049c02f81e31ffe018418d865a80fb017c46d40618586017e3b0831d0ee2032c03e8ffd107a1e8c091833903421cc4183813d0b0e06ac0b7876d029a053c7fe883d0f4620d43d6883310461444092877d22ba05c41b78c19183624f4030805f0902039405e884e82df04f41d5812306720684398830515fa01f40938b890902093c07281f5015a2fac92b8f7d04fa4b9c2db839306d202e40a1812502ea391a091c3ab00fa144409385651ffa20cc41a882b0f5a0974091831323b6309c4ed876d184a3e0c1708c77017205bc36193bb204e146c610825f06f211dc8a343ab863a097419e81a10e620c1c83d80950eda049c09e8587238605e411c87bf24a21d1415ec577014d097609e8149862a2d9a065c127027a270203ec761057a0ce40d0813d0eda1cc4182807d019628ec5228a7511ca0b5428792030ea202e441a85751056467c361927d0ee2146c53990e514cd032e0a4807d0eda0af419c81a10e620c1409e80cb0ee228aa065ca43090a20cc41a8823105628b450c908b017215d42878a1b254a467c87286c3117501f65178771145605242408587057a068419c876d20f602b4516825d0ea220cc411908b017215d439883070f7e1dc41f98127012e0fd4259880d012a0c1413a816510c215941d580cb0c96111c226802314463f8c208824b0c861a2c14b807d0e8a3dec7aa41f78cc220a40aa83b109c505264d181278b46104c09e81f70e56159418d81270b86116c30d81231ffa0c4c8f7924502de20d40a48c1d186a017482981a1068e47fc37f912f0c0a234a093c1f70e56161c0b2834922a2049c0d0907b018e137c3ae87bf0c720a5c33944df8826168c18d84df11b63ff4419882302460a2c4348bac89bf049c83d80c703ee1cac8a8834902ca1d8c2e788aa824f07dc39591510cb21c040b285a308260c6c2e1861b02463ff41898831106620d462b8811104620ac3d682e123c6049c63b84df18a21b0c3ae84b30aea31544f088071896409c28d90c7189a4314627461b8826236a2e1c75b03ed168e09e88ed08271d840fb43ad906a1eb41d641f783ee04f418e88ec858704f447641f78ee207da12ec13d143107de0fb82c31ffa20d43d6851104ba04f418d8b69075b476c5be43298aee1e3c277864a83ef0974477825d05863ff4418881106360eb483d8fff015a03e406386750c5615f42349243065207dc6cd8c8707e64dca1d6c13d04ba0c6c38442c38636287c12ec413027a0eb412e88591ffa)) (q (ReplayFast.packedGroup 6 0x28e282847b10b64884594865f11a22caa00bc0170b66028c11384911f5d013605c85050aca04dc0f5858f106a1eb41418035141e05448ae804c83d702e42828565036b09a45f78833104606063fb8171801e3b820aac1d70b75053e5c491d517c501367fe883310461df441a87ad024a14140a78171005611142e88831201612b401a85790de20f1c413804d00ce1e543cb882d0d96167c35a837111ce2cc20a8c035164104de3b88761026d053601a8b1e826f02e43b68315026e2e743f08b66826f0c5409b8b9e827b0fe45f74137862a2e6c3b6831500be2e7409981370172141498d89c504622dea09bc0b917de20c441a88091066208c2b289c50dda402c40881d7172241f41ca83c90d86032c0078b951726122c1fd80c502ee04c440b413381720c5402f8bef10661ecc0c887ed1439017e18a805e813700d44de405f964600d601a875d000900d601a805f01360084002858904ba421c14e80ad06361594072831d180503962408438806b07fc01a802106360a2c0728c9d02661f84601413386360084072800504ba017c5a5897702b21624843829d062a0c2c0999293026e506c002805f06361624010825d210e0a7414585650a0a163c41e87a3013602b4499815482670c6c2c4805f0042001412e9087053a0a2c07285650a0a163c41e87a3013602b4646846b02a9039601080050b12017c12e9087053a02b404d8481051614142b2858d107a1e8c072409b80be001412e90870279010e09b889c800b001413c4035800a008418d875b175d00163a3805f02b200842c38565063609740d080430a4e001409980350e620fd42ba90890f7e0fcc0a8814d18a611dc418883303021ecc40686d90daa10341bc84cd0236427c29e93670136218c24788770dfa4a8204dd00b01362eb47e48306829b017c12e81a100860014099814d02a31cc49b3838c826700143a380350266008402f858918a611dc41981810db21dea099c043000a00842c4874706362e8c62f877a806b001402f825d00420c6c1fa891106690016010831b174e017c021813311461d1c01085890ef60974099802106362eac01a800508ee2fbc41b8857107a1e8c4198823101a20c4805850500860ed42b2815116d204ac90e91e907ae1b0c29d853d16fa104437886430e923e2433e86810a8a3f8c36f80e682a3097402f802106362eac01a800508ee2fbc41e87a310662034418900b0a0a05646f58b7d0de206d4897831f0e961d3c29e919523d21a044294005800a053601089988267008418d8ba70266053401a8bef1066208c4068831201620d428284ad000a010c12e805f02b200842bc831b174a2e8c4878913175a1184376908b07060e145b48deb16fa054405680b1225e0c7c891874f0a7a1c8c8f4811f03ed0546010831b174620cc4068ba508c20de4418881100be149c41283a71ed905363b48133800a00d406c825d0042159418d8ba517460f6c5d584dd06dd001601a804304ba101c00281331f1a15dc44085050342008418d8911071e2eac24081ea826709740218035080e001409980d900be0564010856506362e940a68bad0dda0dbc5d58c090d8643e408d941a829b008418d8ba5080e001401a80d904ba1d1c2b2814d16fa1bc41b783b0829b008418d907b0ed202b44ea413380420c6c2358ba4806b1d1c010831b122200d2021c25d008604cc0a68151063600844cd82b50a1a15942c88835105620cc02f851f096606840ac80210b0e0c6c488800f1746060439890510d861b8c36c86d50f7e2da45d68401233e16fc4398b7c856b159418d80211336164441a882b1066017c28f84b3034205642c3895d12b631bc0c0873120a21b0c37186d90daa1efc5fc8c790802143c2df919f10e630a20a8c4b307f64dca0a6c25d00be010c0ac80210636253c0a8899b056a41ec897831f029a15942c78833101a0c6c5d38ba316fa0dec3788f650a7221f215ac15104ba04cc0a6805f00420c6c488800f174e2e8c15a86f510b62d2c361811b113a4a4a15ac31b174e2e8c5b4812b10b5089e2d985b90ce21fba0a8c25d02660684244831b0042010c099825d00be15dc44087310342192c27784b902a215944a7815903d614fc83d912f0cb20c7c91086f116f907ae2b2858f107a1e8c0dac021015a055618d80e5175505461fd858908b211f468d845112b636d401f92928267008418d813300be414418e8b688267008418d894f0aca010c06c81b50b2220cc4068ba702660c1418d8ba1211e2e8a099c4ad0266010c01080d9063606d42b28591106a20ac4198823106209743b48bad0dda422c182890f12262e845b492371bd630245be86c302aa054487c91bd097e1c3409482b507021824296922110fa02c43308723105104ce021802101b20c6c0da813304ba068439885870f7e15942c888330e8e00842c4831b0ef64b947e183790236451c20e8ba28267162402180d90952008418d81b504ba1d1c02f81590b0e19d41ed8d9b0ef614a409986f9068607aa099c0210636253c12e805f02b2159409980ad16fa44bc378831f075904ce18d874713a9010e12e81a10e8e017c01085650636010c099888f044e22644f38035072e14343b4905113d227c44eb846f0dda1634419883510560b0c83d89dd233e1b0c0c042c38aca008418d805f111e279c28681a11132) (ReplayFast.packedGroup 6 0x8741098fc7233104660ae873105de0a6c08d86c30e82211405c84b30a3e04647ce82268167043c30840a38ee2012425085750e620cdc01a8589014607741b5801d016613b49e88fc7052e084c1c289690eed02ce01a85750e6216240ee878301661cfc68088c481470124259803502ba147c08c87310aea0dc4051801d06d2089e0ae83372206089c51a8232814705742ba83710f5e1cc43b683372006440c08c851f06d60a5c00e839302fa01c41f88cd90046028c2df4393866e0dac8818805044a098c30e820919b2028c01143718a3e0dc209cc15d052e1ebc28f82cd031204e400e896907050b362ba87af0a3e05f443a84cf0e7e0e0a119ccd9059a008c18384f7046612d21c7ca0d14c621121c6c09523863e8c2ae438585fa470c20443839f4e1faa057c2a1015d0e069a987ea81ab176c06a4371827250821b7c15d0f520b121b6c20d04490d860a78b8682a305449868a7a86bb28bc4328b8c86b31db455043438aea1cc41b380b281f303e4566832d15150cd64ab8bec866715cc28a4331954a4d7c55a431387ee2a5215acabb0c1a2b42073c2b501cd0c2e30b822c850b39341488293050a38ca182c9b9009227da175c5530a9a486c85642e9817201245f7883114ee402c7da8aa320c22a3a09ec13d13a50b960108626851b26ac01a89de817b059419e8fdf0392493405e901481a30a3478f40bd81a202f426c42c38ee62f6a15ac44b06c232cc2398cba84f30cbc8af426193fa2a9416d8ab684bb01d494c422780e21ee209ec13d137907fe4d289ab137647ec4dc41eb855a045415341978dde20d48ec872483031cdc53c416f853e40a20b5cbdf065e2e1a0a8c3311521053e5ef8333165d05363998cd9060d04f619989c2809b292c5268a110a1e013209bcc6d1692293440d8c24826748ec53c923d20fd04ae3b08b1c8253278c4f289db23f626fa08fcadf15ba2b6455d91fb14f503e6198832f14f103d65478a91065e2a8a073c359139903965dd8a94816b11a424089b2816749f4428927a803b007434840b180b6227a057c29f11861342051c233060d026e34880f9044d01a69b2843280bf11ec30588070a1e0ba2026c09b149d01263b880178ec202e428285650b1e20cc41180490eda005c5f0908b16e9005e05c85050aca163c41988230092017c8458b79002e02e428285650b1e20cc3d9804900be01a40c880f51046422c41880a307f21db40268731106a202440688111f6a1bb42b388f7143223ec5b780af16da47a40b7811b283a2daa057c5050aca163c4198823211615dc24085650b1e20dc42b88351056039409580ad0c163e345b540698a0a15942c788331046422c0a6405f8eda012418e8b76809b14142b2858f1066208c01a88af211604f458f404980be1d8405c85050aca163c4198823030201240a78017017214142b2858f106601243b6805f0ec2208c0c08505058e047c2b280e5015e02cc05a80ad0b1e20f43d18481049e039c0c888330f6603d41fc883710ae203441a84ad0af20134058806923aa054c377892b125e2f1c27187810a62191c3ce813680d32e0448188ff0c8e1e7403440b1849e12042c7883710ae20d441587310af215dc05891d502a61bbc495892f09c604ac3c086070c161e22058c577171a2e0c0948f8d16fd012601a8b31002e02e42b285050b1e20cc41180b1006a1db402f81810e622ccc42286c30aca14142c788331046130440687b3006a06a429d8f7f1652159407285050b1e20f43d18481049e039c024802b106e215c41a87ad105615dc0a8874522ba1bbc321812b028e45f469f40b1802e036405880a682571c349d086968253051ca0c907c816302e400b876d0ec2049408f81290236141401a8b31006a2ccc24080350aca163c4188a0f106e215c41e87a3049e0394073805d22f62cd405688e111c602c459583fb1f1a1b7c3058b2680bf02e4282805f058e0c545cd80b9002e017c18a876102661db45cf811f023614142b2858f10661ecc0c880f5107a1e8c41a882b10620a0c3a3913b02562e740ae86ed120e242c240816b0aca0c6c12780e501ce02cc057805d0f023e643f38b9105ca41320b7c60b02dd02c6024900b102240c40588068827b2d9c8538b78826f181c3c4412b911a2e7a04dc565214e475451e40178172026c3b680170fc22742067c57704c1005e04d80171381026e18e80cf0172026c00b85050ec2028a067c137066e033c05c80170976026c05c8505058d028e5bc931b16c9026e00b876d029a02e40958035108a1b2459940178ee2005a026cbe526362e2a00bc017009a1d844e94085810a065a026c017026e02e4282856501362fbc98d8833104606044e14017802e1db409b80b90a0a013405181370eda005c12981eb009a07fc09e88650ec228ba09ec0b90ec204f452241ff8eda005c3b08be4830309a40c0404d809a075c2c991a2809b013412981ff006a09744328761142d097601a876116c507fe01a87611685013605c80350aca09a4282858f1066208c3fb8ee11ece23d200bc1370172141400b804d01470bac40b404d83d602e4282931b027a286a00bc1370eda07ac05c80350aca01345a58b2116621bc400b807f04a63fe200bc1d700ee1d1c03f881704a6468c08d831f002e14140518b2700e6008c3878793165611640fbc65f2441))) (q (q (ReplayFast.packedGroup 6 0x2442095c1a11005033606688f906ca07c40f687eb03da07cc06440cd819a07c40f983011211033618888f881931cfc18740858a8e4962035c8ed1519005600a81d700fe04ac00e806b03de0332035c0850305005600781490e6204e409581d706ca218418381a50346419c54680150306157c0244015802a01ac064818282930524546418580fe3fe40664139825600740f880cd83ae094c40b807f0192021406691ac82572dcc2b887730ed6148c0ec875f25de1dbc2cd909d08b2124c09c831b15722adc5558aaf155a31fc55a40cda7722c22064c00f002207d2042c22d16360892038c3150ee62fca028d375152201c40e781590ec20c4455c901b00a101c60e7815920360a0c3b68071025601460078071003a021445e805115950216007807126ea021456e88c100a1021604280712152221c811876d15f62adc23d88b9239a02e2042c0711632003c46c805080e32a7c3139375003a01c454786ed0a1e007416a831305aa1d1c297831115a203d4878407180e202e445c8a8c80e3189c9ba801d0ac22a7c0428071154a2a9c5558727065e0cc2042c50f0ac21b2483e82b5157e0b548654071801e073c0ac901b0dda1dc40668085030621bc03880c90879033600e874715762e2455f872701ea4b42042c01d0e8e03d4548800f0356046c0e780850d86032c09887712322056480d819b08b20614129807f019a04320c2c185235e45120c2c0b518d226da042d051055e02e42b086ef0e0e326c0c2881f1046181480588332152473422c823326ea1dc4042891a8467414405c856114f6056480d82b50ee22b6a118c70b1e8d08be3f5821986d21dda0dac3390b9106b60d684bd0b963a7a0d6cdbb1d4906a6075808b228a4784155419b8a1e4d220c8d051009103360e68265038242f204bc6ef209901f6125807d0145015e04b809300ae03320bacc8106362bfa0b7c46908ea2efa0a8c9750636236209ccbf91806301c5fe83a91809048e4a6810b806a2a32078c31d06220c5c56740bd815a3ce47a0867f1e8502b605686890d063d12056c1751e75028e7aa86870d1a3d6a03ec6850d1e3d6202fc20b27ad00861218e06803b01f40518021003a012407887710eda0c5450e8ffd106620d43d988090f5a0c5418e8565164606445ce8b9b16ce06a42ba811b00be10ac5c840a380fa1db4010801d014602b405e831f0aca042c85387d48217287484a8b22817b007403e80490b12008405681dd0aea12cc1b580bd0dce0954085812304260b147e3816e82470ab43bb81198e764aba085cd71130902f618e8148815b01f4024851f20a215d40ae8371003a02b48cc80bd06d608641b740bd80921ebc8288365029224341c140ad86ce01f402487af0aea05741b880210eda1d843b8829706d20b341c1822f02721cfca0190272469028e3b0807d003a0c545cf407d8ec22a8c00e8a9106b21c9c010801d0dda01f43b880ad0042028c53b40ad81e208c405c856102a22a7c9688a9480fb01f44d38021015a20c40cd8a76815b143c4bf8a9e80fb1bb40108a77134e066c41f80a31062247461788a3152900863b88021153e1db403e81cf03a60b9419e877102ca008400e8589015a072c2ac8a9113f62a844d387270a223d8c2408831106a402c40491b9226a2a6432c866727661c5483c8a94815b01f40e98021134e02b403e81cf0042093c2f789fa80fb0cf43b8816500420724056807d153e06b44fd8119134d01f63b88021153e47cc3b0807d004202f4240847b136102f63b680211542003c08580b90ec201f419e924d02ca3f7c88180210ac602f408d910b1519042e0e78165122e048a051d37f13f5026e2ba84b30fd634a404e873f0e76107c466908080f70d6c11f8790803b1d8400e83370ee21cc4129836b00f609a480f901d23d6042c49d809b08163e2477080b90d86028a03dc07b036a007419b825306d6075c3b6804901722a844fd8a01151906d687387310aea2c0c8c284d280f700740da807b00922a3203dc253066e0dac07e8225045e082c03d41b5803a0cdc129836b03ae1db42c480fd044a08bc105860500f6012405c814305da2fbc17d88350d862a8441591c9071d01ee19b836b03ae1db439887710aea01ec8e181b504c60e149e84227844e09141248e92844f39741238e64836b0da42ba87310a360d0c39f8d21020a43d43fd407b8aea0c043f582750e7e36dc840401d8ec20cdc2c4801d23be09a4821807b03ba43a41b586c30dce084c05c80a398720a9203dd051017214142b081b4803b1dc419b8589003a01ec051822704260b147e3878302861db41198fb303ba38b2051c0a31519089e03d801d044e08ce1b48ffe844f16240ee82ef050e451203dc01d066e1cc4051858906d649fc18389590b120cdc1b581dd20f602b493f807b156a26a44fe8119849e17ba03dc731066e0c1c83d80950b0e1db48e182390f7e49440a182fa803b04641b4833701464dd403d87af01722a343b68bef1066208c3d7815d20060a5c43087310b12089c00e8aa1153e21a436484810236507412787c71f66033c2558f3e844f15844dd89b7137221a4364811b20fa50744d8407b81462a3408c836902320cdc0ae900326ea028c3b6813901722fbc4198823154221a408d941d05f61cfc9ea807b070504669ba80a3066e0dac00e8a8d0232) (ReplayFast.packedGroup 6 0xc8407d8f031e9603c41788aa6818b058c0bb4087a2564ab40628086817b003c3ab8135225615dc05e4135801e1d5c00581ed013a04d40fc8711038218bc02f86730be217ec2fe812111a63df20e0c1ed001e1d5c0fc8711013a0e5487d8755017e00d405180770b420c84081819383263cb411f8f0a8327091c1fa413583da00dc1ca83ab0e2104861ca8373113d03ee1688a0315520b4c55e40c5a0f644bc7be84fd04fa1e3c3e040bf801e1d7c4a640bd8c76048495640af9eee30f457440a381d607b41ed405f87f6122c062800f0aee1cac222400f8ade00f40074047808e2c1c2328af6808f11ec2348af2801f002c2bb800f09363fa43bd8525008e1b6c041903e808f439c445400f8016003c02f877b03da011c057922b0aee028a057c5770db6028e3a290ab010a03bc082809d072a070a023c00b001e017c3bd80a303da1784326873f0e7648541d4806d083e15dc2c380470aba067c0ce889e80db139425b8412808f0e4c477864d0aee161c06192b900da0aa405780470aba10240c9883a808f01b40618047002603640d08281017a06ec2e284b1017e040c3218407085204d407d86830c560c9479440bf849a02fc05b8b8f129a2ebc13c8b7c826b03ec252862b11fa158418d9379152903ee79e8f491c9637749788f36817f09345d340bd869a1c42057c359077e059a02fc00b014615dc0f681d5093a166c977871109ca13a4057873f0e76017c204844526e6070403681670699017e90a84ed201e13ac0f687110ab2070c061889f23860e7401180bd01f6200c02f834c817b1264880834c815f075424e85770b3613b40f68433010a0fdc2ac9185245a0a840e190f7018605da051d06525ca1dea007c09d001618a4832877b12a2179c0f68587072a028c8738457001e02bc1e483c10816008c32683bf017d028e0f68629001641943bd8573026a439a03ec0bd00fa1a2c05141e98b5e0ff411240bf87520d7a005c25703da02fc07e84470bce002c1c681848017111c873875d093e194c005803d0ed210741bc81ed013a02fc07e81cd0ede15dc3b8844508161d1400982ed0c521b0c2218621116a07a42049373031e113418d803505161ed452c444d977a2af45778a0315da47e45674447893e194c05f80fd0aee10cc04283fd0e8a095c0f69185072e0e36309844d117d02fe00581ed093e02740af8842801715dc06181ed02ee194c12b849f088e1acc2ed80bf001607f205fc0c3017e194c0fc81ed113e06742c384b9071a095c075807a888f095c063844701d211343ae8678889b184c9f9444ba1ce10ca223c0c30c7218dc222c5871bd211060f681768587171c1e685e90fe105ce9288238800b2a7c47782c3000a2cc4477831d16ea0b0c024905111de0b0c00e8b8902e6206c8fd876d14e105ce47782c3063a2dd418a8565009200745c48a7318d649842ba876d0dce3e2441a8ccd0f5a05cc08d9080801f1914370851d0966059443d800f24360d62060c0c108a910f616188ee887315542a7855b011a4abc1e2818288572584050820f011e0c1a028c05108422cc401a8bda884325f43b98baa80a325f45758a8700a21dcc58944158f3e227a209c99d08230ea438f440f85162c34587860b15e91036001823f048234aa202c915011e1faa1fcc0ff07890fde2b88744860b14ac36e4129860a4d0c18a812887eb090c77a43f187ea0fc47a043f5847e091c78c42318462090c7808ef30e163bea0dac7310369047e3ef819101f2047a1f9c31513690fc61218efa87b7027c388416b82d62e62175c63b002d003e00782ea819f003c06743d7801e4a4a1e4c00f081d064e0078192878f003c4b44053801e014a1d8c00f11e50ebe0078942875b003c468439b801e0e6a09ac00f0269058600781608757003c36743a9801e20e20b4c00f02d10e9e00792648183003c0604397801e4be21cac00f22110e4e007914a836f003c0db438f801e13e21c2c00f0f0d0dc6007905c86df003c2d54359801e15ea1a4c00f15850d0e0078414866f003c4354331801e31f2112c00f2299083e0078cd883ef003c30e41d7801e19aa0c2c00f2159055600786d282a7003c37d40e5801e083a03bc00f10a901ce0078fa08047003c7bc4017801e16fa00ac771030a005482880230ee601cc00b8315173101ce12981d700461d843b9836b044a0eba011c00f26ea06140eb807f0316094c7fc8773002a1d84398807720a21db48d1815501720c7c011807302b6140c409857711e6054c5508a9d15462a7c54c923b0ac203940fb4153895a005c5ee8b2f17be2f6c5c38bb7179648042bf81530ff9008e0078817030a0054098815500ee01fc1298ff90b2a3364011829f011e200a0c2c283030a075c129836b0ee60cdc00e87da830b094c0c2432f847e4e42118cf4104623c9a0c5c4e509e6062a189d3651b9d0536007814c85cb003c07f809f0a650b560838432859b0b3412282491e810b3677582471da50ad611f8dbc82ef003c0bb42af84863bda13ad3690486091c77c426589fa13b48644263969e0c6c53f40b7816e31d46458465193108ce294871e844b007454e41f59ac6430c67b41bfa4ae07140df8f70835713ac27d83ed08420fba0cdc10f1d5d04ae0f881f30255052618d88dc82731c040f781f30692059416740cd819a0c6c45b40cd819a)) (q (ReplayFast.packedGroup 6 0x6d400e828105523a1414d87be836b23f40da8d8f1b1a097a04dd365014e00543e280251a5210343a1873b0e7e025407284792102074c01f809a856b0f6c12282b486e70a2403542b5856a36fa0d6c1ad1c3e08fc71043699c8e08fc71f4365864e19246b4823f1a990c9e001823f1acd0bbe90a844a85bb1f7c914847b04690a9e22c8901074e100c04e83ca85374c0c68a4095845e1cfc04a421984de0d520dac31f0c621f2208cc68f0d0606d204ac025081a34a411780950ee2046410c8443004a029c214842f006600ec8bd88050eda4c1ca0185f70765086608c822f004a02542068d2900c2110a08cc025045e1d0c04a840d1a520a6c08c8218853702543b981dc84bf1d0c324865704571cec6f04219855a10420edc2ad00d506d677f82411dad026e05c9445013502d615681da81371fd471a4095812a0ab404a80b5054e009401d840d1a5208bc072809b05ee0bd46f0409b802a009401d84c5045e34a4206809a816b468c00a8025007613142068d29045e02d404dc09b01cb1d0c39d8ac8816b08bc0128743002a00ec262809503d60a9c06580eb01fa103469482710e7611e42178177019e40941068476812b01ac00a802985060c3c6e382fa804b094c0128583005a0d941b480a712c20fec014808f1fb24d4c8eb8fa3078a1c542d385af012a4f7c1b991790ca2109c27e84fb09de157417e82c927ea08ac3b68624812b4d4c0729257084e0252014c9610d4e00b41b48761016a022c9ef91450432001401488d5036a0bbc244825f003a00d424088eb1351097e1b4802d005202d4045914505de06d43b98326836b258405a81b527bd08661b4802d0d5a1dda05ac369005a009405387610eee0fec35688d508a217ac2fd85c0805300b410c40258ec20da43b886750eda1dcc01680a712c20a8c2038577016a470c047935323ae4d947d383c5228a3e242d78025007e01a423184a924e60f0c92882a504d2084401440b585ba1dc400280a70ee600b41b48777085210bc39f8489053602d412f803b0e52379402489d908da304212fc73f0e76029c20f842f0aee1a9c9618773005a0d9405082b9011a102412f944500920c9e6f281be85bb029c2bb8771000a4b0c1b283690ee600b403082b90eee10a439d8489036e02d480d831510290ae6398842a8567347c1248cfe84db4c7459742559c1a090470941db85f601aa0e2c2a700d506fe0388ab281cb470c0ed83271f4606fa04ad1c303e24df404a87a509223dc400384fd089e0f92016d311043a0da4072897306d20d94988849301ca0954109821d043e09b412187bd1ce2090c20381c513d600b40188283052a46147a941c5a1ce0a0c4f5802d80960d5c01681c484db0da498880e50f21095610f879104863aca0e2c2b312da24b20cfc68305b903962f0849304260874129931103da0d941b4876d0ec215dc39d873f0c9a00f490a8255083e067c072842b057103962bb82c504d609b41ac80e50ad60a5a0cfc1c5033e478215cc4a105520ae468792ae894320ec22142b985520ae4957818b1a26122e91492271002293a05ac48b016a11b4583449d9e1a22c4784402d893248b41ab810f1d4627ac4b98e711d663aec3d382950566012c2f682e7005a081a24cc10f1c51125614f93dc8927094c05344919ee20c9c1ca448f9a2e33c425e8d24891702d44da44899cfa09047314029891200a47324489849236b47338e591cc24c542e68f6e890b398c1248eae816313cc27784b9016111de27484ed00b500a614882491c023ae46dc8eab005239c2231ce5f04923a8a230d0c1014d008670582490041115e22b824304923b0a22bcf1704823ba2226cdbd04863712010c0211c15111e1208cfe8887029c0508431084b1cec7b044179e360904777432da38624fa11acc61187e0cb45ac4099a38635c404c82348827257c554441180f61044122823f24c6396a208ce730482498c72e410b848a3b02030c03300c101ae035810b0ee62dca085c41102162c7a208c4110ed2105a208c41316ee1d945bc842508222702212cb7508262ddc3b28b79090200745468b650aca303a209c76108262de220bc4170ece2de220bcb77082747ec00e8b648823005450c801d10362d92161c683058507a62d381e880db032c03643f7819610421fac32b15250e6e2d4839a827304e47df42df83de0b7a13cc1f104f1032e06580cc82d303340b443e389720f8a1eec92500090e6e006839a87b7203c6df43c9800608fc1218d6e8783050415543bfa3c21faa1dec29f27c10eae7b091e0822b0bec1878143022a4a021cec39d1d7e0924783439d8482090c76f4393872634ac1238d2e872709141248d6e871b00fc0504373a3863ef41de432b86360cac551435f923e27e2190c3211e750d361a68247049236fa1a6cddb048a3712190c2491da10bae08b82a885bf022c02a889e85bb00ac16142d3841e0c22168d1c30ab909fe6b58d6d0ab909e62f882ea8393143c38593772529028e07880a3062a0c3455441c18df208ca0b1cc31006a2af209ac9ed006a26ba07dc31b05be0b7450540c59cea0ac473b40bf82fa078a05ec425082d011e05b831b008d00a601485d281472a9c18d8bf0810f176c8df405f801e1d5c051800b00be1f040078757017a021c87d80bf006a07b47be827f018a07240e690fb07ba) (ReplayFast.packedGroup 6 0x2a4a131c9ad08ea098a07dc0fb15da0b84501429f961e0c6c64a429b85162b1214ac10305c909765fe846d13ad092e3468687048a3bba00fc337059d00360f9800d003e0f02108c24f049a271a068c29501a10726a0a855c837b28ac52a845f14a501465ed8b8900a2066449041958642091c1228ee8806f00dc456412f882e090c1248ec8821f0a14152806a81bf113412482411ba102961cb81e680e7451405a404f8336043c4b980dd1c0100e67b083be806300941b5402d896600b405c821d0062154c2a18039032a344201cc4b30072040c018802f0c5215442a1804f0486000c05290cf0865013e257821f006200b4259802f0c52364c6c38d9d19be33f41e9816d14c100e6018804f00e6095c01c4073806212cc01786290aa213bc2a184e500e610cc2cd80df00724af41e58d1881bf00c40274073831612cc25c8107288a00e601e8031005a062c25982111f4e1262018c6ad0062036c12d40318bc200e401891be807300e410f8d848073087466a84b3005e18a46c1802d07a631cc18d8af480630a0c01884b3005e181401684f109ca1cfc38f840e80630874018821f19b900c610e80311a22190c016824b096600bc314821f1b221cfc25984f109ca1c7c67d8da1051605b40978a6b14d2037c5154031843a190c016824b096600bc31484f109e64f84916821f04260a0c14f82cb006200e40398d911a6e33746d08d7b00560ac435b87d918862e2406fc7cd039101ce27884f3059600b4259802f0c5201cc3858d7f1b2a34ec1e982b1187500e66c18cd51af236246c286b70ba21f2c1c44031805a12cc27884e5245a087c38f828b161d00b601681bd0072084c2aa84f109e6037c3c582cb0d5a080401890bb06960c8c68940df8072037c259802f0c52123c35682018206096a0dec1bd0072087406f84b3005e18a40f685550aa600f493182131f9e02c404783090542123a0dec03903da154c0de869f007a040c215836304b506f601c84b709de13c410f82130c06040c1e340df8072087425984b9008206f42788213043e12dc277810301be180c1e340df8d3e037a0dec18b0281037e016825a807300e406f82a10401037e06f91bf0b4e090c8eb800281bf00e4259802f0c5206f406f81e5854246120dec4b30972010414f8144832b48b43a24039807200f40f685550aa612e427784f30612084c047889f043a3f3c02d407399aa1c2c67040398072013e9168200807300e4001821f096600bc314821d1a22090c6c98d8719fa35f46ce8cdf07a605b41788a48807300f40f68213011e4df410e80b0805f01cc0de802f21ce0654150821f009e00e46b741bd83ca13bc27283ef005e12cc8ba821d01b225640de41e5805e12cc0f24203804a096a0cac4ef096613940178195057e06f625983a50791036627784e509364fe2039c02f0966154c2a18202809f091c017824b008a12cc8ba85e703da12dc25c84f109ca361c6be83c90846023c44f88a704ba188410b82791a7206f40274039805e190c02284b322ea179c0f684b7097213c427283c90846023c6b3889f114e0974310821704f234d41a08d72805f00bc02082a703da13bc272803901b20f24052808f053603bc08080b1042e0fb201cc4ef09ca0dfc15384ef09ca00e417583ec807300bc1b2829f054e15542a984f109e6415c3108217259e000c184823f1ab234d41ee402f86ca0a9c2aa855309de13c427984e5005e0a841dc803907da3e641d9821f00060c241e48d5b1ab2085c311809b09060bc41658a4d0e6a291a01cc365005e0a841dc838b043a35642f282a703da155427784f109e61394110821507ce0b2c69a869d0c0600e4039800307bb0bc45bd438b843a0ecc1e4402f81b200bc1d98003047e35d206cc2a709de139410f83ed01fe029a017c2a707860ee467b8d63071600bc3ff879b014e036414d808301de334c9878cea87730ecc11f800287670a9c964437f843e08741f64365a4c613bc272836507da176c31184b3096e1ba41004365854e13bc272822105d70f9c08080a6857f186401c42a78536126c21482a7043e25641e442a7853610a401e81ed097213bc27283ed043a0f2404783b9113d0a6e27784e507d208841f3421181720afa018c4b3014e101c10889590536000c1d28d17047e342410f821d0426347466780311a050846153844704210a9e159829b92b2043c68f4211a6ca000a093c9a7139a007401a813c81cb045c08982a88127083c049812705d6069a04dc0a7013604043b883d9246a00cc054808d0f8603fc00d821101060392108c7050bc2005c3a1836481cb026c01980a7002a1dc43b9801b0f8a0f2c153858309de039204dc771013506d624e823f1e563cbc3858f208137029c04d803d0152446c2f09161036a0a6c108808d0b063e3c1aac4ef04bd0a6e0468587201e13cc12f4211813600f488d80a704a606d408685e124c60f648b08761000a1cfc00d81850ee602a404680912592005440986430422007447e8a2905363a1469187be853706d404d92630e7e029c12992c906fe02e41d281ac842311641b5835504220b4c116829f0c0a0f841bf80b9035a28a405c8005239a012441b83dd26b106d604d85e124c60f648b08761000a1cfc00d81850cae48d405382530ee600f4054808d0122446c00a87c504b2074c1b384530c62)))) (q (q (q (ReplayFast.packedGroup 6 0xc9498b4267929a255401a846b1531082e352867682f73ee4a189444828343640a04111822205040db817b0b5905260a4897883df07bc105839684c30c6c5784237893e07b412b809f013a08dc8288628846f0aec31086a31f8a506c0988da684632f2c22f8bc280af222402b8e98845734a420692ae8433023c0468d29081a3782103c4b7081a07c431a8016840b15d43df84090a821b7469441e78ca600f4054808d0596498c2a080a703da193c01786212466020c25192c5073202ec1db818482173b3411f810a83c3096c206413581da03fc23b40e79c42262474440c18796030407340bf83c21fca039c0730fd61ac43bb80b5040a00fc050808d014e1dbc0f38073128e078c0ac91a103960084216858709b63d8422b80bf038a037c17b80dd13260c3409a4205814e021484241f583c2089a0f9c1df044d071618781c483cf01cc11741db9fb21aca039c08f00e507261fe82d4828b0e549b8413f827e0ccc0a241b583be003c0f141b19c92092471840198032470c04c8fa3034615720cfce39048239020ccc28b053e0a6c3db8b0b03321cf20c7cf25047e3c120a7c1e7002d052e36a86e3002d03860a78ac68113090c77c40678112019a062c7eb007a48ac0438094818708fc6e840ab81164684061889e812b08c4123832e80cf019c7a34089848e08fc78e406784863c02032c587086210bc2599081204a4abc274878e8097026c0f6803d0312028495d82a8805700f42214001804a00ac000804b26ca3a4c04792c923c21db43b08771000a08e431d8e9504ce19fc4c3849b1d1d012e0128095000100ae0009365004a089c000808f06d608e431f8ce903e24b2401581e90a9224fa015c2471a3d0006012807b0136101c214842f01ae1fcc1b58001047e39f473d80651b5e038401583cf009639ac10b8e7f0b8e1a3c0cf83031d0610d43ab8faa809700ac02580c500ce1e543cb86650ff2081c2ce838680cb088410a8e7f1cd6171c1e6868f0bda03143078847109219943fc8937040d0006012807b0136101c214842f1d1a3a3c032867b0d521a6c7488e950b8e0f342f482c3033e183c0008db1108e085433282051cd901960128e8900ca088410a8e6d011203a46fd4089804a01ec06b8e8705623a442f68e7308220a0c1ab8fb70f9e1fa439f898f05cd01960128d0b00f61784684825f013610a47478e8901ae496c2178e8d1d0e0dac2038db100560f3c05582171cda0ac4032833f06762dea032ce6d00963a3c73986991d2a02249848dfb0fa21f4c3cc8064815736c4748822d033e3a543ab80aa825b077403d4117a2ea430431440d781ae045c014803d03e6023444f818f01361cfc1de84312102498c05c89610ee6005409681890ec20ba45148a9d0fda1ec47da8b2f02960d840d84189870a003a096c11704d20b040d340d78052026c39f83bd0862420421792630bc207cc01280d704d209ac11e812d017204a43b8825e825b08f404d8431210210bc01284e70b0213dc09680110b4225041b380b9003a25841d381ad145104b62c185810b0e05dc97f80b9003a04b45cc826d07e5035e014809b0e7e0ef42189081085e178401280b926ca04a40c4825f0ece1de406b41898b02161406b4129800608fc0fa40d782521db406b4129813610a420f802924c617840128583025217ac228869b06a904a6417803d03e6022c8d0889f001e03ac13793bc81af00a404d873f26ca0ef42189081017200f42f080250252022c07491a1001e03ac06b822d0d5206d2094d3650052026c39f83bd0862420405c842924c607cc0128129001e02743b8873b03120d9c0868219074d062604d842f00520ef439f85e1004a0c1c41d825f03924c0c6c54129825200a404d873f077a10c484080b90bc21dc40c48367036b026c2178025091e097c683823f1a1506263b88029007a17840f9802506d60ae40ee883b0b0e097a096c12d047e061e70c8e17097a37da096ce0f1c2a12f46fa4129805200544ac803d2342026c39f83bd0862420420f92630bc207cc01287710e7610240db818703120d9c0e78221085620ec08f812904be192c67681b50259072667c8d77097a3592014c0290e7e0094113877103b6009404d87eb011e029c07e80eb072634841b380290d7608dc2eb871904f20d0c9ea863d27fa0e0417e87410391076e0f9802503b61fac6908393011e08ac17e81e9047108de07e8804845700941c081db8e7e00a204ad365044d00a6168809b005212cc2b981db06ce02542c381d3085e420401d92af204a46842ad911c812b0b4404a842f0135025604a82e500520b4404d8573204a139c04a8635096612d20edc2d1013600a42b984b3004a145c04a8635085e4094273836b046e0bcc35f8fc0805308ac3b982d1004a1db40ed836b00524d9404a862d067a09ec130827305d7511415641db85a24d940ed4261866a012413041db845602540e980290d4e51140ed427b86720cf413d423786d60bcc11b827a85cb0bfc6b8422b85a24d9404d82e5004a34a4206822a85cb00542a482e5012a073c21c42e58ab6153c2aa854905fa3f02168c0250fd60b9417e82ff011e0e4c69080b5007645147e98015098a15cc16842e5804a0e02114c3a704510b8601a873c859f1da412d4287850e1ebc33742cb8ca6026a15fca03006a2962153cba9006a) (ReplayFast.packedGroup 6 0xc7c040824f024e005422e87c9244e48a41ae4047804a00343b68577008d01de012800d0eda07ec0f68577030a02f4023c6e71f660c7c018876100ee007402382c8817b15dc3a280cf01ae1b0203bc76101ea4c0c39f86e700923d843e481d3077d0046012800d00de0c7c3b6876103f607b42bb80bf030a004403b82c50f160d6203bc00509d60c7c07a8081049e049c00a845d0f92489c9148049145e2e7c59a8d6117190046037831f0ec200340f681f90006009427584f703f602fc0c2800509fe1db40188577042e085403b86b924ea1d1400880130356037491481a705ba08d420d80bd1b9a3c5206ec1d312c101de18f8761003a0dbc10487c903d206e403b40bf8ec217fc38185f3045a0c7c018800501ea020412780fd024d02067798ef1062a4afa037c02500a2014e1b3800080a3000c00681fb0aee064c3b08d4701ae1cfc39d825f05523d84957800f2001003600680bf00a2035c9944051845e0032023c1650f91003605f80070db607ac05f80070db6032c00380af085e4b9405f86db0caa19341d4800d04660baa021c1030911003605f80af000e003421792e5085200843ad80050ed61cec36d8d2d0aee1c7415694450076010c8a2889f052a20bc023870480871954326809d00da42ba006c64d0caa0ea421792e508521cec36d8d2d0aee003430a82ad0046511401d84b71ec20dc2006c5250e3d001e0578655004202fc021873f0e76001c214842f013e02740298051204e0fac040806f001a227a028c0bf004202bc32a873f0e76014c06e8043085215dc02880df091202de0718177105e011c05b8921063601e454340539a5a12e4029825e81c705440a4837700f211ec4c840df8ef610a487d848901be038c36640658972067412f40518ef6027404f84291a5a040c075840d0e0a097c0298051039a43ec0dd806501bf205418680b680cb10a4032800d06e901463bd81df034e3f9402883b10bd619dc4304051808e014405b40dd808602bc217841f0852001c39d873f0caa008405f8d2d0aee1624977875f0ada10f400680dd020610343828ec50232097c02983ad0ce903762cd840900a605ec6f240cd808e23ba02bc3b52579001e06680af0e7e010c01080bf000e500c065849b04361954696809f013a03fc07680570162097a003c5f50b6a16c405780cd04361cec39f80430c9a008405f857703ee088c0f582ad085e05dc00380ed026a016c8128110819b02bc39d873f0086008405f8d2d081a09b410c8de10196014c0bb805728060e9c1b640578e7e027c065873b00a610bc8138057288a3792029cd2d0226014a02bcd2d06e204c4029c3e30555010e0298021015e1cfc05f825b1a5a103422187f30086078a029c0af08521d7c0108577015e1cec02988ef04221cfc05f8d2d083e10bc353822900ae07846f08f6126e60f1412d870507b61fcc0dc80cd06360a2c0b489c6819b06ec4938ecc80af4abc0bd81d1095d014e3af80af0e761cfc01080bf1a5a15dc029805704b61034136822b04321a9c6f082ab04b61c1406981a711de0f1413482f504223b341ed813d06560374315825480af014c3af80210ce9014e3af80af0e76193401080bf1a5a121c02b825b0ce2103410c85b50bf20eec066939b00a6165c3f94057815e1cec2bb8056815f00843f582010eed008605786530fd602fc352812f0482115c26d87691a5a15dc398840b1ec223241fc80df01f60c6c5d681150546271c06e8020822b027c076810300f22c94095814481f71fac1fc80df154203ec04f80ed020601e40108437119e051454040fb8546008406e8437136502be057831b177902be3b780af0ca61da407d8315152503ee3f58acf006a251c9ab891881e3149430a8dde819b0fec52d40bf829602fc06680050ca6252c3f540cd829601ac0a980cd0ed64bbc18e80fb073a1cfc08a40cd82a6033439880a2819b03c40a587eb0cf6054c05f877b00d603342bb87450e361b6414a839d02860532078c14b013e19ec03586550e7e1cec21780f11a52103412f818b027e0bea078c153083e10a439d814b00d603342bb8103062e0c740788ae904ce2b94234848884cf027c95e84ef0761052e0358153017e15dc0a586530e7e1cec133822b04e60844002427385322072133c14b0ca609ca114d2e50ada1dea0a5c15304ee1dbc4a380cd045209dc3f586a500e61ce4320814b0ede054c133845682970fec334814b119109de3f5827382a6096a114c24104521664214877684db10a43f542418ca61ac43f5422982a602fc3bd8429059e1faa0c3c773062a2fdc5f98bf5003a00d42878be726362cda0a9c15300d505a606e818682a708bc39f80d7061d053614982911c6e090c71740bf8ec21cac3ae80cd0aee05a43f58219081a193432a81530536053405f873f00d6027c21785851bc203340c581a7027e0ec414482f504fa1f043ac418b87c6044c14440bf853605a405f414d853605a40a680bf8ebe02fa0a6c0cd02d21fac3958219013e0a6c20685851bc2062c1a2941f060205340d18277004617c4114418b8fd64004368873f06e505a613d826d048201fc3bb826d048209ec3958585013e02740c1818b02d2044c6f0424184f609cc3ad845b1cee090472f429ba1f6028a141c31712bd09ee081826c84e709b404f838f014509b63ae825a84d7)) (q (ReplayFast.packedGroup 6 0x10bc04e804b00163e8c3f5400b800210bc0278257013a012c211800b00e61acc3a987311f460d44135819280e7212c057404f809601cc0f685e7030a10bc025807312b2184c02786a50ed2026c03ac7390129013e00080730c261dbc211842f12b201d4873803f0d6608746ef86292342013c09d8520809f00040f1804f12a901d6039895900e6179c0f6804b00ea02be309818480eb01d4039804b085e1ce405740c380022e92057c951012a026a03ac0730bce07b4025821f04261a94405818480e70004217803f1f4e02ba025c42f083a108c01f842d0812012c27784b90966031426d80c303e2023c039889f231a01d493b40c38096030c062c4b3005e18a2061c42f0726040c159404b800210bc20e842d0c9615742a090e71a42012c000854121ce01ac2c380d3062e4cdc677824919c9025e0008035012e01da026c04d07d601da05fc001087e0d3c0c940bd80022b5418d8c4e813725ec05e4079800201e2040c00106fa058c16d82be80a71d7c029830d0101025e494837b05c102063af8001129a1d74040858901860d1c43080bf063601dc020846f08f6026c58040818186031484380bf010201dc96f8835105604e418d837d0022025c54740c5800202fc0408589018601dc289831b0eba03144db860b08f64b7c1288835106e20ac42b87130d2a50ec14640c580ee02fc040800106360944617883710ae20d4415851312fa182c27087130cb2217c54740c3932e02fe3af8052817b00045d640b984b2089a05ac00112a9026e000834703421ccc194910707f60a7427884b9096e21741eb81d708920e6a040c31b0eb62a8203bc96f00022e82038c00103c501be39882d280a70004153405180022b942368aea809b1c1476283d5056900d60008ae3006a05d2024c239009201ac05a88f1061d012e0818d0080931da492840478002208423a847b04c1010600080cc807300044a6402980021dea012c0011525001e00081ed03e2001a00ac001069500464778001804a00a404782390b4e46fc9b2803d1fb24b2401c8001020a03ac3b691c308a600e412980250ee600440b882390b6e16bc0f681891f4600543b087710aee033c205800500d21b0c05c82ed00fa0de430282e911fa01046658b1516be06346234041a40246ac386856910ce038458b874d150900a601480250ee60044029830120be07947c440298ee6004406b8040804b1dcc0128053000200e4024810507261fac023808f002234b401c8015005241b42ee82a51fa610cc979801928890126014873f0389011e029801100d6000401c8015005241b42ee80c9061e0a140a184c9214a40ca01cc0390052009408781c50e7e00ec1c1404180a60c0201cc05300721dcc0084039807a07b415c40318062030c6ed40318486091c6e4401d8062090c11f8f2680234d4c00e80410ec2014c012801103260c5407a401d8022012c01c878b21561d840298001004a007402381f926a601243e48192808f011c0df404180822e62024c1d302ca46840e540419522004402580390f161db43b08025003a00d4024877f204215d43d79029081604dc02685030e421d4441881972016309c914912280731d843b8800500961db40008011004a212c02980390236010491690ab00a201c4037843b00ee026c00e8035009215d43d78745026e0134397872d018a1d44287809503ee02040cb82c7100e2cf204dc7c9039605940b54077862a0142037c0710ec2012c000807700de1f2203bc04b007201dc0288011009235c42054077808201da040c07100a21db43b0801d006a06442454071804a00440298193009600e4916884b00e208ec75b85af0b6e033c9644071804a0044029808f0325014601c8a9d009601040298025002201440c9807100ef0a1c9c74071804a0044029805103262a4402587610ee200143b6800100e201bc00e8077002a41440ff80b90902132c2b0818080ef01dc565813313fd01de85490fd110627e42858a8880e300745668b1d0a1e01bc545916909ae1eec0ff850b002a2832037c1d312b1014600e876101e900e63b0876d008e00e400e805100de03d2028c01100a101be02481870dce0aa2028c02500a64d4c0c94039953a011c03882a926a61ce43a0876100a6000401280110792064c3e481d30b0e00e2025c02500220e02023c311063a2a42008c09b002208f400640118e7e026c32a80110002073c0e9858701ae46fc02584b30055004611e873b0e7e035c02980250ec2011c008801d0f91011e04d85770caa0b2c8df8051055201bc68a8047255d01be11f8d5e808f026c00a806e80231cfc3b0809b0fbe01dc024801122ce4852008c7610fbe01dc2b28049047a1cfc0658001059600143b6809b0c86011c1a480112452489c11a823f028d01de07c8a9080df107c257809d1199011e08f81dc80633bcc1238f0680231dc40018025001a07b4037831f0ec21db400880770b62011c2ab855b0e761ce405e849500620a5c2d0910102ca05740bb812c80630c7c39d85b10eda00c43b08281000a1a9c0408105042e17f403e40bd863e00c415488b3000a06a40408217042a083430085fd27ea01f4211810509521a9c0bf83ec808f000c037801100ee0094006831f0eda1d840fd8577008e1d1406b82a911660204981820d1ec200ac12f841f088a4002040c0f5000a) (ReplayFast.packedGroup 6 0x29c01a800102063ea2000c2570022116401a816f0e1e0ed401c80f7021244847c585570ab210047de8785000200a4183866d0146424c23a8133072e1d148b08fd110d900e612b8039002205bc89085590aae15441da858308b2020c888809b0176046c45283e88073095c008816f018e046c888809a806b15142bb8571006a116415e803904ae00440b78047224240b41da80f701e6046c3c2809a80731d0c2bb803500ae15d48ba8039027a0af496480fd00f504f622c83eb00ee4b240d283f0807315dc01a8571027a00e403b413d80ae088415e85750aee45d401a84590ae215149198f850022026c0b79121205a03ac08d409788fa11cc09e406188b200448b0845302dd015e3a18577014e018401a85710aea15dc2a280571096007c3f587c5102603ac07e808f113e0d3401f81b3079e01dc890816f00920042030c0610e86089a030c0350ae215dc2a280a700af095c008816f00ae011e03b804708e204f201ac5710aea15dc2a48147014e018401a81570e8605ac12b80ff2176057400884ed09fa191c1f480971e9d055e2bb80a7020a24d43a18577034101863a18577014e01840b5810302ad01ae081819a80c31d0c2bb80a70ae2041449a807b126a029c08292c9011e01ac03080a8834301ec0c0d2c9044d05ae0ca92c904e90576053810722ea00fc8758456828f15dc0538577028e040c083874302af1214964819a828f1d0c18d814702ba004412685772592055c044c08926d1057612b831b0aee1d0c0ae92c9028f007c18b814682bb095c13a825702af041403d415588ee1eac38f4151a6a646143f5414f82c60374085414d82aa0ea40a740238fd61c14011816e81a729e418d80d28283055c294815b113d046e008807902a1007e3f5801f069a023c0dc83c48173182c04d407d8fd63f6403e40ad8fd6023c05391450ae6060202ec1a102b9007e1c987eb011e049c7d1840b037a007c03b805d03660f4c1e782cd032a02b437286d70db63dec13c85f3039e00a42cc8226815b1fac0478fa32106071202ec16b231a420a00fc1bd07021fac0478fa308160e4c425812700ba0de401f83830152004424d8577210610744d0819505f21b0c36d9373220a068c04d80b90ebe007c7ec806b029a092c42e8509015a1bac43f870d0236129a05cc7eb011e3e8c05490830db60e0c2bb8029213a0504152405d837a0e043f5808f1f46102c02e8393024e06fc0538fd300221af405c819507d6072c37286db04f2092c0d88949039e00a42b8909d091a21347f48ee302760cac14581250291073e42e87410659072e1c081bf0fd6023c0e2cfd3055906fe1c981bf0832125c24d937302b906fe3f58577021d06f63f581bd001606cc0df80772386130a0dfc3d3079e0b343578194837b02e43f5808f015200fc0d980a7032a0f3c9198076837701f400841b981fa089a0d9cecf048e06ca0dac4ef005e4daa0d9cecf048a3b9a0d5c3d3025a08fc1238f12835306a41ea83cd1b8209246f341a9835209247728eed1b8606cc70441a99be20f3c7a841a587aa0f346f382431b950316062809a833b3cc41e98f3881872a6418d80c2800f1184003819d0c3206120cec5971bbe0612025c41d035d011602285e7043e4b143a2872b0e5e00a402583f68333369c0904197913e11dc848419187b206140a9418b815e061a032c74300ca02ac0868429102602a439d856b025d05be0b7823081f703ec18d8b0683134d9400641878e7e008c15482710da106066cc884100e2089a0bfc54b024e0bba0b5c03f07a205aa0bdc9870471024e04981fc82eb15dc7d1874482e31aa42ea8fcc8073035c237803882d743ac3f54169a1d602a40b2c7431a521034212416181ce3a5474784d51455057e1238e28825b0abc79a4015802a04b40c940178c26005a097c15f0829045e7dc8116821f470c2194059821e0c6c540401f8e02507c1a2911f04d2407c2ac81a502c2027c00f805921a90466097847316020c6c08c40d79302035a000c001041502de00080b682c700041354021800200820aec00103e9048e000812282a7000410241518002098a0a6c0010331052e000825c829300040de41478002104a0a2c00106bd028e00080a2828700044d6405f8002017a09fc001232504f60008174827700041fa41398002262a09bc0010c5504ce00088ca825f00044a9412d80020c8a095c0011c21049e0008540823f00040ef41198002320a08ac00115c9044e0008bfc821f00045a840fb8002322a07cc001147d03d60008a5e81c7000457440e18002280a06fc00118010376000835081af00045d140d380022cea067c001164903360008a12819700041a940c989720062062c00112e102be08994448017194c005406b800207ca005c00100161564062804f00e61fac211875d0a9e15542a4876f0192032c0e68fd90d660aec035840506320be41a78537114101ae000804f00e63b8c06280c90ede002c3ae8559019607342ad8423015e01ac18e83f4819700043f5854f0aaa15240ef81a101310326039804f044d0316005808d071901ce00090e70016108c01f804f0eba156c2ac876f00e602bc7ec807b01fa08dc0da40af8d660aec205831880e70234050404f8016023401f82570141012e292839e8017013c217842304ae002c2f385d903b61faa005c04f04ae))) (q (q (ReplayFast.packedGroup 6 0x3e407080f5031a0332005c02d013a00240828001109600d40ba8059230a1b5c03280190016005c31f8432803300b40048105006a0044087802d00120414075809d02ea01648c286d70bca019413c80fd0002212c04f82170c0a1b6c7d1840b245a00d40bf86c306f2015c04f809d0162026c00c9353065a05dc0cc83310f560a3c8ce8025049a0df41958f20804b026c095811d235615a40124065805a002408280011fb222fc0dd4059805a0024082800100b201f47ec88bf002101660048001005a02740ba81050e32016420e800b02f6007c87a817280b300d40168009020a043a016c00901fa0414000803502d600b40478fa3259202a43a2801f069a00fc0d983cf00ee1a4c1f5871902e500b60008009102600d43f583c9007a0134051812715921cac01681d5008f03740b18192805b00d400087eb007a0f240048813009a028c0938ac90e5a1cbc054810502d6212c023873900221da404d8095002f176c00b400980020024016807a809b00043f5884b006a1cc47c4804505a5011e023870f02dd00b6004802d00020602016c00900020274026801f00b200b424d805300ca05d436d922d030601a40af80e6805b019402c8001021a0024425809f00d602ac026801f013a00d40ba912b238600b436d922d086601cc034815f02c101ae0268127006a0324032c009000201ea02cc0090002013404e884b074e01ec093803501910136000809f0012027402c804d02e901660048001006a1fac8c28f890145013691582268013013404e8179009a194c32a809d001200cc0808043006a0034931817f074e015625c873f01ca097a026c009006602a4875804d0bc2020c00082210742498c093807f011a024440987c501d2010c01a873b0e7e3d840a9840909e613c4a22812f0e3e04a40e3809a809b00040b2400980864d940044043818e006a004c0430dee000400480550ca602a401e86a90d56013202ac04300ee002402c800d00aa026c03c809f006a10a40bf8001021a498c32a86f70e761cfc032806b00da50c40db81310a3202dc16f8fdb031e034c16c80ce80db026c0088069018a09341718f251e460f3c6e9406b813601e48c090810f6e06b4034c145063604e202ac09f006a10a40bf8001021a498c326841f0caa010c37b86db25ca0504029873b00da15740578093030e0154185405980120004054803d0fe500260008009013a05a404e805907b200043c9808d011602440218077006a498c2f08127259a1a740c28649000606d411f876b0096261c13f405980021aac3c940438002010c21783a5007e177c00d80a921d60244046879309460642021d3650085013e9318619014a07da021c73b00b217540008035008607b401e926303ce00bc0278619024e02746f0834904ca3e5c032818a80b300d4000929107d6472c077842909460f649b28059009e1fca02cc0010ab61cac3988185038617840a7404f805e01ba021c0010fe500b601a87d70e8a48b48c0402188461f92000c0350002095c01080a723c2194c0278091005900860008257004200048e18257006a4d947d380a7007e00b63588432804300840534001840600b40348001020e01aa016c0690086003410f802d0086080c24d8069001a087421783ea805b080c0348043001a025c1098099018e00d439d873f00b2049c016842f1bc203940bb813502b60c1495c40598e7e1cec0348043001a025c0fc821300b2004404c8077024e08740638001055204fc04e83e301da227c0aa8ead0135014e029800e80b301a402c80428133040c101409780d2010c931800c8087010c2f0802d006a4f6c1ec818500df00f493181271591010e0348001014e235402140698002080c081810726ca12148eb85a7006a1f5c9b2874526a6080c08380ed01fe040c8e18fd903e200b410992c9007a46140d7817f03d2083c36d87ab039e00a2025c75f0ed602e40024045854248aa009c0350e8a3e240c281fb014500060098905008a000403b8013016a119c23f847d006a2f6c329804f1f0e03ea022c00100ee004c05a8097000201dc00980b508fe1dbc08c40138026000412b8077002211c406b40138002004c04e8069008a05d47de806f04ae01dc22c810301fe03b404f85eb035201042f1804a80df004c04e804502ea000401a80570392475a022c06908b2004c12b800100ee003408180b30002116402b8117008901a6009809d0002016412b81750e3205ea02cc21f0019004e39d873f0025015e31486e721cd00de88383fb15c1004e00982570002116401b8041220e0fec27780ed08a100de0098257002202f406d8de08027004c01b8179001900de12b800108b2040c931821301ca1104417813520720102009c54f0aaa00d47b040018002015c04e800100b2003402b82570106116410f83eb21ce00dc10980c7002200d408180ed1f523e340cb80bb002609bc03740598002015c04180c708b200d48e180690722016406c80ed0436027405840598002116401a91c300d20e4402b82570022020c05e80c7003202641d6809d26e6369c08187851f52026c03c805908d2050a05ec5810b06049c05e40c783da07c400640bd850602f418e811308d2037a05ec11508d2038a05dd09308d202f418a830d0229015e00084590406013c31084c307d60ffc1e2403983ee186425b82248003) (ReplayFast.packedGroup 5 0xa42cc835a802707b493191bf230a16940094015a30a1d12007c00f0012000401a8015080a007c3f58d210e72023c02480ad098e231200ac00f000200d40088015002e153409381510e89005e0078011000200c400083c9001200d405383bf1ec20004425872d0e5e005c1f8855700e6130c0d58076802b00f40048961009900460048958801f194c005c0a7001300d4005800f003607b493186a9024e085c01e8015001203f407581050baa000439d805500221dac30b80191fa22b2406092cf064d00669318127007a07b404e841f0c9a014c0588225029a069a008c00b001e175400d9263024e00d40f686a90022015439d8217007a005437b8077001203f4075810500020354312809b08aa17d41ec809d02ee048423b805b02ce302c9b283050222047c3af80c308ca0adc0c7836906fa05b409b80188037002c007801b003a1aa41ec401d8016003c004810501d6006c00e8fd10baa114c31986a90cad007600e86a900210076021800b001e006c00a8009020a1754000867b0cae48d4a0186350ed6008a00ac00f0c32002407e81050016003c2ea8035002a031c04e842f0ca6107c326809f129200749318217009e05fc01c80550332069a00ec0150037062400540158002002c00785d5003a006c00a812724c605c4694401d805e081a00ac00901d6002c0078fd127fa04142ea8001006a3d8400a926d007a00ec349855d0e7e05c43548705002201840ea81d90ebe053c00e810b01960bd48258372803b04ec195828b029204dc092819e80371cec0054015806a2b22007c00b0012041407e800f0dee10bc01f85df0732009c27a83b7003600d40c28ac8801f002407e8001020a003c11f83eb00ee002c00a801d004a0f3c9b28f14804b4d94788401d81fa08fc189401581fa08fc08283eb00ee00541e683d526ca372a00ac0fd020a4d946e6400f87d601dc0078015033a375a00ac3cd07aa3752007c3eb00ee3ce46ec83cf1e65002e004800101fa03ac016809d013e002c3f5802500ae461436d801d013600540ea81cd001e017c40c8080802b00043f591850e7208b4022884b002a0b4c18093a3041a032c02c8396802b1ce400087eb230a01144258047002a1c0419b81ef059201663ab864080af00b4000800b0fd600d402b40258002002c3f5802d006a009402bc7451f121cac0078046804b0094000800b0fd6021c10b8009020a00b404f809d1096011436b839703ee17cc02b83af0fc6200c0298014804b002c00480010fd60414016809f006a05fc1e480eb109616bc397864107fa004c02f86a108661c644c38f8d07be19d43af8755023e06dc1d1401986fa)) (q (ReplayFast.packedGroup 4 0x1ea006c00700661b6c915400b8016023c00380090789002e0038001000600cc00480350fd60f24110800b0142026c03a8f608017000c01a854d024e0052001d365000e00cc0048001006a002c0068429085e107c0bf802b044200bc0018077047e15542a98d631ace0f3413f40078012029c00780070311003e008875f000e003c00480b50002007c3f5808f001602840028283007e42dc0098497032a052c18e8050802700d40038001080a00443b5801f00121fac04780a1007e1ce42c08393255e366416b800f00ee3dec02582cc8023001c00480110312029a008c0110e62001c0048001006a0e4c3f58d21002618fc02e855c8027001c00087eb1a420e4c00880351271004600380010702001c004823d001a029a003c009014e00f40078009016a00040088013024e001c39d842901424684015808d006e00bc1938077008211fc21040078026049c0088009000200d41e480070e720eaa003c00f001202d401a87450e56001c1278004800f00d43a2872d0e561cbc0f6800f002e01dc0fb9027000e021424b90370051001e395803d03da003c00485e70042061407880070051005e00880010062003c00480b50786018c00b862908461ebc044847f1455005e01a87450e5a1cac3978011000200c40f6800f010a04b41e983f1133a) (q (ReplayFast.packedGroup 1 0x2d4110800d0e8a3e2439687d700ce003c00281c1049e02fc0ac878d0d4e05f414080d10552048a007c00b0ed600d4001800d0e8a1f5c004800100e2) (ReplayFast.packedGroup 0 0x38001000600cc004838300161dac01a80030eb61da400080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29186 : (runProg 6 (evenMask 217) (s29186,get4 s29186 0) p29186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h64 h70 h78 h84 h87 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4910 u78 78),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1930 109),Z5612,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z7064 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z3882,Z185,Z185⟩,⟨Z1306,(R Z5066 u78 78),Z1306,Z1306⟩,⟨Z2069,Z5763,Z2069,Z2069⟩,⟨Z2844,(R Z7328 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4374 u23 23) u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1513 u94 94),(R Z5168 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6236 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),Z7576,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z606,Z4588,Z606,Z606⟩,⟨Z1745,(R (R Z5524 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6540 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),(R (R Z4970 u23 23) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,Z5655,Z1981,Z1981⟩,⟨(R u84 Z2673 84),(R Z7176 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z4048,(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1342,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨Z2093,Z5787,Z2093,Z2093⟩,⟨(R u128 Z2871 128),(R (R Z7357 u16 16) u92 92),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z470,(R (R Z4400 u23 23) u87 87),Z470,Z470⟩,⟨Z1573,(R (R Z5223 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u107 Z2273 107),(R Z6280 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,(R Z7644 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z660 109),Z4720,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,(R (R Z5542 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6682,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),Z4996,(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2020,Z5687,Z2020,Z2020⟩,⟨Z2731,Z7224,Z2731,Z2731⟩⟩,⟨⟨Z330,(R Z4146 u78 78),Z330,Z330⟩,⟨Z1385,(R Z5130 u78 78),Z1385,Z1385⟩,⟨Z2177,Z5843,Z2177,Z2177⟩,⟨Z2942,Z7415,Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),Z4474,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1608,Z5253,Z1608,Z1608⟩,⟨(R u109 Z2313 109),Z6406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7678,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨Z764,(R (R Z4813 u23 23) u87 87),Z764,Z764⟩,⟨Z1833,(R (R Z5560 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2522,Z6786,Z2522,Z2522⟩,Z3467⟩⟩,⟨⟨⟨Z152,Z3847,Z152,Z152⟩,⟨Z1275,Z5023,Z1275,Z1275⟩,⟨Z2053,Z5724,Z2053,Z2053⟩,⟨Z2801,(R Z7300 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z372,(R (R Z4197 u23 23) u87 87),Z372,Z372⟩,⟨Z1429,(R Z5148 u78 78),Z1429,Z1429⟩,⟨(R u43 Z2224 43),Z6022,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,(R Z7451 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z554 107),Z4560,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5306,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6464,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z827 u78 78),Z4849,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1875,(R (R Z5581 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R Z6842 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R Z4917 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1955,Z5618,Z1955,Z1955⟩,⟨Z2636,Z7077,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1312 30),(R Z5070 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2078,Z5768,Z2078,Z2078⟩,⟨Z2852,(R (R Z7333 u16 16) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z396,(R (R Z4378 u23 23) u87 87),Z396,Z396⟩,⟨(R Z1517 u94 94),(R Z5174 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2245 43),(R Z6246 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3056,Z7607,Z3056,Z3056⟩⟩,⟨⟨(R Z615 u92 92),Z4608,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1755,(R (R Z5528 u23 23) u87 87),Z1755,Z1755⟩,⟨Z2435,(R Z6562 u92 92),Z2435,Z2435⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1038 84),(R (R Z4974 u23 23) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u70 Z1985 70),Z5663,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2682 49),(R Z7184 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z4080,(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5117 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2100,Z5797,Z2100,Z2100⟩,⟨(R u128 Z2877 128),(R Z7377 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z477,(R (R Z4412 u23 23) u87 87),Z477,Z477⟩,⟨Z1579,(R (R Z5227 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u107 Z2278 107),Z6300,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3127 u62 62),Z7661,(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4755 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5546 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R Z6748 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5003,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2032,Z5701,Z2032,Z2032⟩,⟨(R Z2755 u62 62),Z7234,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z341,(R Z4156 u78 78),Z341,Z341⟩,⟨(R Z1409 u92 92),(R Z5134 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,Z5861,Z2201,Z2201⟩,⟨Z2962,Z7420,Z2962,Z2962⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1617,Z5265,Z1617,Z1617⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z7685,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z775,(R (R Z4817 u23 23) u87 87),Z775,Z775⟩,⟨Z1843,(R (R Z5566 u23 23) u87 87),Z1843,Z1843⟩,⟨(R u49 Z2526 49),Z6806,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1281,Z5042,Z1281,Z1281⟩,⟨Z2057,Z5746,Z2057,Z2057⟩,⟨Z2819,(R Z7305 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u70 Z380 70),Z4206,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1439 u20 20),(R Z5152 u78 78),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u107 Z2228 107),Z6120,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2996,Z7475,Z2996,Z2996⟩⟩,⟨⟨Z559,Z4565,Z559,Z559⟩,⟨(R u128 Z1671 128),(R (R Z5511 u23 23) u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2336 45),Z6472,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4860,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1885,Z5588,Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),Z4926,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1967 u6 6),Z5633,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2652 u20 20),Z7103,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3998,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u30 Z1318 30),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2082,Z5774,Z2082,Z2082⟩,⟨(R Z2861 u64 64),(R Z7338 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4382 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5182 u78 78),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2249 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3075 u64 64),Z7613,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4628,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,(R (R Z5533 u23 23) u87 87),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z6634,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1068 u23 23),Z4979,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u70 Z1989 70),Z5667,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2712 113),Z7190,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z304,Z4108,Z304,Z304⟩,⟨Z1362,(R Z5121 u78 78),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5806,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 Z2886 128),(R Z7385 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z488,(R (R Z4420 u23 23) u87 87),Z488,Z488⟩,⟨Z1588,(R (R Z5231 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2301 45),Z6336,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7667,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4759 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1802 43),(R (R Z5551 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),(R Z6767 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1221,Z5012,Z1221,Z1221⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨Z2772,(R Z7255 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R Z349 u87 87),(R Z4166 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1414,(R Z5139 u78 78),Z1414,Z1414⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨(R u126 Z2973 126),Z7428,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z528 43),Z4520,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1622 u87 87),Z5270,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7823,Z3237,Z3237⟩⟩,⟨⟨Z810,(R (R Z4823 u23 23) u87 87),Z810,Z810⟩,⟨Z1851,(R (R Z5571 u23 23) u87 87),Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z6814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3863,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1287,Z5051,Z1287,Z1287⟩,⟨Z2061,Z5754,Z2061,Z2061⟩,⟨(R Z2835 u87 87),(R Z7316 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨(R u30 Z1471 30),(R Z5157 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2233 107),(R Z6170 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z7489,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4570,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5515 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6480,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4865,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1889,Z5598,Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6874,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1021 84),(R (R Z4966 u23 23) u87 87),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u70 Z1973 70),Z5647,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u84 Z2664 84),Z7116,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1324 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2087,Z5779,Z2087,Z2087⟩,⟨Z2867,(R (R Z7343 u16 16) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z455,(R (R Z4388 u23 23) u87 87),Z455,Z455⟩,⟨(R u30 Z1531 30),(R Z5187 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2269 107),(R Z6270 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3089 128),Z7623,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4680,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1775,(R (R Z5537 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u128 Z2481 128),Z6660,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4988,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2009,Z5673,Z2009,Z2009⟩,⟨(R u113 Z2719 113),Z7199,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z318,(R (R (R Z4136 u23 23) u78 78) u87 87),Z318,Z318⟩,⟨Z1369,(R Z5126 u78 78),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5819,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7392 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,Z4440,Z500,Z500⟩,⟨Z1601,Z5247,Z1601,Z1601⟩,⟨(R u45 Z2309 45),Z6386,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7673,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨Z752,(R Z4765 u78 78),Z752,Z752⟩,⟨(R u107 Z1819 107),(R (R Z5555 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6775 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,Z5016,Z1247,Z1247⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4174 u78 78),Z353,Z353⟩,⟨Z1420,(R Z5143 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2214 43),Z6006,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2984 126),Z7432,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4552,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1626 30),Z5284,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2326 109),Z6450,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7837,Z3263,Z3263⟩⟩,⟨⟨Z821,Z4833,Z821,Z821⟩,⟨Z1859,(R (R Z5576 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z6824,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3869,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1301,(R Z5061 u78 78),Z1301,Z1301⟩,⟨Z2065,Z5758,Z2065,Z2065⟩,⟨(R Z2839 u87 87),(R Z7324 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z388,(R (R Z4370 u23 23) u87 87),Z388,Z388⟩,⟨Z1506,(R Z5161 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6188,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),Z7572,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4578,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1731,(R (R Z5520 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6494 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u84 Z923 84),(R Z4904 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1899 45),Z5608,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2612 113),(R Z7054 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4911 u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 Z1931 109),Z5613,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R Z7065 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u84 Z186 84),Z3883,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1307,(R Z5067 u78 78),Z1307,Z1307⟩,⟨Z2072,Z5764,Z2072,Z2072⟩,⟨Z2846,(R Z7329 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u70 Z393 70),(R (R Z4375 u23 23) u87 87),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1514 u94 94),(R Z5171 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R Z6238 u16 16),Z2242,Z2242⟩,⟨(R u107 Z3045 107),(R Z7589 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4592,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1748,(R (R Z5525 u23 23) u87 87),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6542 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1034 84),(R (R Z4971 u23 23) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u70 Z1982 70),Z5658,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u84 Z2674 84),(R (R Z7178 u16 16) u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4052 u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1353,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨Z2094,Z5789,Z2094,Z2094⟩,⟨(R u128 Z2874 128),(R (R Z7358 u16 16) u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z471,(R (R Z4402 u23 23) u87 87),Z471,Z471⟩,⟨Z1575,(R (R Z5224 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u107 Z2275 107),(R Z6284 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3117 45),(R Z7645 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4737 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,(R (R Z5543 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6690,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z4999,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2021,Z5693,Z2021,Z2021⟩,⟨Z2734,Z7227,Z2734,Z2734⟩⟩,⟨⟨Z331,(R Z4148 u78 78),Z331,Z331⟩,⟨Z1386,(R Z5131 u78 78),Z1386,Z1386⟩,⟨Z2178,Z5854,Z2178,Z2178⟩,⟨Z2946,Z7417,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),Z4476,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1610,Z5257,Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z6410 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7679,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z772,(R (R Z4814 u23 23) u87 87),Z772,Z772⟩,⟨Z1837,(R (R Z5561 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3849,Z159,Z159⟩,⟨Z1276,Z5024,Z1276,Z1276⟩,⟨Z2054,Z5733,Z2054,Z2054⟩,⟨Z2804,(R Z7301 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z4199 u23 23) u87 87),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1432,(R Z5149 u78 78),Z1432,Z1432⟩,⟨(R u43 Z2225 43),(R Z6108 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),Z7464,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4561,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1659,Z5311,Z1659,Z1659⟩,⟨(R u45 Z2331 45),Z6466,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3295 128)⟩,⟨⟨(R Z829 u78 78),Z4854,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1877,(R (R Z5583 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R Z4918 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1964,Z5621,Z1964,Z1964⟩,⟨Z2645,Z7078,Z2645,Z2645⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3934,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u30 Z1313 30),(R Z5072 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2079,Z5769,Z2079,Z2079⟩,⟨Z2853,(R Z7335 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z399,(R (R Z4379 u23 23) u87 87),Z399,Z399⟩,⟨Z1518,(R Z5178 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2246 43),(R Z6248 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,Z7608,Z3067,Z3067⟩⟩,⟨⟨(R Z616 u92 92),Z4618,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1756,(R (R Z5529 u23 23) u87 87),Z1756,Z1756⟩,⟨(R Z2456 u64 64),Z6616,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4975 u23 23) u87 87),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1986,Z5664,Z1986,Z1986⟩,⟨(R u49 Z2686 49),(R Z7185 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z4084,(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R Z1358 u94 94),(R Z5118 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2101,Z5798,Z2101,Z2101⟩,⟨(R u128 Z2880 128),(R Z7379 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z478,(R (R Z4417 u23 23) u87 87),Z478,Z478⟩,⟨Z1582,(R (R Z5228 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2298 45),Z6302,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7662,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z724,(R Z4756 u78 78),Z724,Z724⟩,⟨(R u43 Z1792 43),(R (R Z5547 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2509 113),Z6758,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5007,Z1201,Z1201⟩,⟨Z2035,Z5708,Z2035,Z2035⟩,⟨Z2763,Z7235,Z2763,Z2763⟩⟩,⟨⟨Z344,(R Z4158 u78 78),Z344,Z344⟩,⟨(R Z1410 u92 92),(R Z5135 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,Z5867,Z2202,Z2202⟩,⟨(R Z2968 u62 62),(R Z7424 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),Z4500,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1619 u87 87),Z5267,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),(R Z7689 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4820 u23 23) u87 87),Z776,Z776⟩,⟨Z1847,(R (R Z5567 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6811,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,⟨Z1283,Z5044,Z1283,Z1283⟩,⟨Z2058,Z5749,Z2058,Z2058⟩,⟨Z2827,(R Z7307 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u70 Z381 70),Z4208,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1466,(R Z5153 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6122,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z7479,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5512 u23 23) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 Z2338 45),Z6474,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4861,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1886,Z5589,Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6870,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z4927,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1968 u6 6),Z5639,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u84 Z2661 84),Z7104,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z231 65),Z4000,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1319 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2084,Z5775,Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R Z7339 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4383 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1525 30),(R Z5183 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2250 43),(R Z6262 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3077 u64 64),Z7614,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4636,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,(R (R Z5534 u23 23) u87 87),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),Z6638,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3759,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1088,Z4981,Z1088,Z1088⟩,⟨Z1990,Z5668,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7191,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z4120,Z305,Z305⟩,⟨Z1365,(R Z5122 u78 78),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5807,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z7388 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z489,Z4430,Z489,Z489⟩,⟨Z1591,(R (R Z5232 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3147 109),Z7668,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4761 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,(R (R Z5552 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2513 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1244 84),Z5013,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,⟨(R u126 Z2774 126),Z7272,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4168 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1416,(R Z5140 u78 78),Z1416,Z1416⟩,⟨Z2206,Z5982,Z2206,Z2206⟩,⟨Z2976,Z7429,Z2976,Z2976⟩⟩,⟨⟨(R u43 Z531 43),Z4532,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1623 u87 87),Z5271,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3239 128),Z7828,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z811,(R (R Z4825 u23 23) u87 87),Z811,Z811⟩,⟨Z1853,(R (R Z5572 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6819 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,⟨Z1290,Z5053,Z1290,Z1290⟩,⟨Z2062,Z5755,Z2062,Z2062⟩,⟨(R Z2836 u87 87),(R Z7320 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z385,Z4240,Z385,Z385⟩,⟨Z1503,(R Z5158 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2234 107),(R Z6172 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R Z7568 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4572,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5516 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6482,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4868,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,Z5603,Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R Z7037 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1022 84),(R (R Z4967 u23 23) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1975,Z5651,Z1975,Z1975⟩,⟨(R u84 Z2669 84),Z7158,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1325 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2088,Z5782,Z2088,Z2088⟩,⟨(R u128 Z2868 128),(R Z7345 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z459,(R (R Z4392 u23 23) u87 87),Z459,Z459⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5189 u78 78),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2270 107),(R Z6273 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3090 128),Z7627,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4692,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1776,(R (R Z5538 u23 23) u87 87),Z1776,Z1776⟩,⟨Z2483,Z6662,Z2483,Z2483⟩,Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3763,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1093 u86 86),Z4990,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2015,Z5674,Z2015,Z2015⟩,⟨(R u113 Z2720 113),Z7200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4140 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1371,(R Z5127 u78 78),Z1371,Z1371⟩,⟨Z2155,Z5828,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z7393 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,Z4456,Z501,Z501⟩,⟨Z1602,Z5248,Z1602,Z1602⟩,⟨(R u45 Z2310 45),Z6394,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7674,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨Z753,(R Z4767 u78 78),Z753,Z753⟩,⟨(R u107 Z1827 107),(R (R Z5556 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z6777 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R (R Z1251 u86 86) u87 87),Z5017,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨Z2050,Z5718,Z2050,Z2050⟩,⟨Z2790,(R Z7294 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z359,(R Z4176 u78 78),Z359,Z359⟩,⟨Z1423,(R Z5144 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2221 43),Z6007,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2985 126),(R Z7434 u92 92),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4554,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1627 30),Z5300,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2327 109),(R Z6454 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7843,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R Z824 u78 78),Z4838,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1862,(R (R Z5577 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6825,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1302,(R Z5062 u78 78),Z1302,Z1302⟩,⟨Z2066,Z5760,Z2066,Z2066⟩,⟨Z2840,(R Z7325 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z389,(R (R Z4371 u23 23) u87 87),Z389,Z389⟩,⟨Z1507,(R Z5162 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6214,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7573,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z593,Z4580,Z593,Z593⟩,⟨Z1742,(R (R Z5521 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6514,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 Z3315 128)⟩,⟨⟨(R u84 Z924 84),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1918 109),Z5609,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R Z7056 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4912 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1939,Z5614,Z1939,Z1939⟩,⟨Z2628,(R Z7066 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z187 84),Z3884,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1308 30),(R Z5068 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2076,Z5765,Z2076,Z2076⟩,⟨Z2847,(R Z7330 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4376 u23 23) u87 87),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1515 u94 94),(R Z5172 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6242 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3047,(R Z7591 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z613,Z4596,Z613,Z613⟩,⟨Z1749,(R (R Z5526 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6550 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3321⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z4972 u23 23) u87 87),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1983,Z5660,Z1983,Z1983⟩,⟨Z2675,(R Z7182 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4056,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5115 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨(R u128 Z2875 128),(R (R Z7360 u16 16) u92 92),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z472,(R (R Z4404 u23 23) u87 87),Z472,Z472⟩,⟨Z1576,(R (R Z5225 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u107 Z2276 107),(R Z6286 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3119 45),(R Z7646 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4751 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R (R Z5544 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),Z5001,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨Z2746,(R Z7228 u92 92),Z2746,Z2746⟩⟩,⟨⟨Z333,(R Z4150 u78 78),Z333,Z333⟩,⟨(R Z1407 u92 92),(R Z5132 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2179,Z5857,Z2179,Z2179⟩,⟨Z2949,Z7418,Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),Z4480,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1611,Z5258,Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z6418,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7682,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z773,(R (R Z4815 u23 23) u87 87),Z773,Z773⟩,⟨Z1840,(R (R Z5562 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1278,Z5026,Z1278,Z1278⟩,⟨Z2055,Z5734,Z2055,Z2055⟩,⟨(R Z2813 u23 23),(R Z7303 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4200 u23 23) u87 87),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1434 u20 20),(R Z5150 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2226 107),Z6112,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2990 126),Z7469,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4562,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u128 Z1660 128),(R (R Z5509 u23 23) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2333 45),Z6468,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4858,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R (R Z5585 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z4920 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1965 u6 6),Z5622,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2650 u20 20),Z7079,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3980 u78 78),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u30 Z1314 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2080,Z5770,Z2080,Z2080⟩,⟨Z2856,(R Z7336 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z404,(R (R Z4380 u23 23) u87 87),Z404,Z404⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5179 u78 78),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2247 43),(R Z6249 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3073 u64 64),Z7610,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4620,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1768,(R (R Z5531 u23 23) u87 87),Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z6618,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z4976 u23 23) u87 87),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u70 Z1987 70),Z5665,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u49 Z2694 49),(R Z7186 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5119 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5803,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2881 128),(R Z7383 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z483,(R (R Z4418 u23 23) u87 87),Z483,Z483⟩,⟨Z1584,(R (R Z5229 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2299 45),Z6304,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7663,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z741,(R Z4757 u78 78),Z741,Z741⟩,⟨(R u43 Z1793 43),(R (R Z5548 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2510 113),(R Z6764 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1216 22),Z5009,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2038,Z5709,Z2038,Z2038⟩,⟨(R u126 Z2768 126),(R Z7238 u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4160 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1411 u92 92),(R Z5137 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨(R Z2971 u62 62),Z7426,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u43 Z521 43),Z4512,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1620 u87 87),Z5268,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2320 109),Z6428,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R Z7695 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z808,(R (R Z4821 u23 23) u87 87),Z808,Z808⟩,⟨Z1849,(R (R Z5568 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3861,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1284,Z5046,Z1284,Z1284⟩,⟨Z2059,Z5751,Z2059,Z2059⟩,⟨Z2830,(R Z7308 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u70 Z382 70),Z4216,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u30 Z1467 30),(R Z5154 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2230 107),Z6140,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),Z7480,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z579,Z4567,Z579,Z579⟩,⟨Z1678,(R (R Z5513 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u109 Z2356 109),Z6476,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1887,Z5593,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6871,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),Z4931,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1969 u6 6),Z5642,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2662,Z7105,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1320 30),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2085,Z5776,Z2085,Z2085⟩,⟨(R Z2865 u64 64),(R Z7340 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4384 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5184 u78 78),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u43 Z2251 43),(R Z6264 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3078 u64 64),Z7618,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4648,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1772,(R (R Z5535 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u128 Z2475 128),Z6646,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4982,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1996,Z5669,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z7192 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,(R Z4124 u78 78),Z309,Z309⟩,⟨Z1366,(R Z5123 u78 78),Z1366,Z1366⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5811,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7389 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z495,Z4432,Z495,Z495⟩,⟨(R Z1593 u23 23),(R (R Z5234 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2307 45),Z6354,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3150 109),Z7669,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4763 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5553 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z6772 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1245 84),Z5014,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨(R u126 Z2777 126),Z7278,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4170 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1417,(R Z5141 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2212 43),(R Z5990 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2978 126),Z7430,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z532 43),Z4536,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1624 u87 87),Z5272,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3242 128),Z7833,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z812,Z4826,Z812,Z812⟩,⟨Z1856,(R (R Z5573 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6822,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3866,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1292,Z5055,Z1292,Z1292⟩,⟨Z2063,Z5756,Z2063,Z2063⟩,⟨(R Z2837 u87 87),(R Z7321 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z386,Z4252,Z386,Z386⟩,⟨Z1504,(R Z5159 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2235 107),Z6182,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7570,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z589,Z4574,Z589,Z589⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5517 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6486,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u128 Z3308 128)⟩,⟨⟨Z883,Z4871,Z883,Z883⟩,⟨(R u45 Z1892 45),Z5605,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z7040,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1027 84),(R (R Z4968 u23 23) u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u70 Z1976 70),Z5653,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u84 Z2670 84),(R Z7173 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u70 Z277 70),Z4016,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u30 Z1326 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2090,Z5783,Z2090,Z2090⟩,⟨Z2869,(R (R Z7354 u16 16) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z460,(R (R Z4394 u23 23) u87 87),Z460,Z460⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z5191 u78 78),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u107 Z2271 107),(R Z6274 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3095 128),Z7628,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4696,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R (R Z5539 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3764,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1094 u87 87),Z4991,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,Z5676,Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z7215,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4142 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1383,(R Z5128 u78 78),Z1383,Z1383⟩,⟨Z2175,Z5839,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7411,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4457,Z505,Z505⟩,⟨Z1604,Z5249,Z1604,Z1604⟩,⟨(R u45 Z2311 45),Z6402,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3189 126),Z7675,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z758,(R (R Z4770 u23 23) u87 87),Z758,Z758⟩,⟨(R u107 Z1828 107),(R (R Z5558 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z6780,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1254,Z5018,Z1254,Z1254⟩,⟨Z2051,Z5720,Z2051,Z2051⟩,⟨Z2793,(R Z7295 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z360,(R Z4178 u78 78),Z360,Z360⟩,⟨Z1425,(R Z5145 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2222 43),Z6010,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,Z7442,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z548 107),Z4556,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1630,Z5302,Z1630,Z1630⟩,⟨(R u109 Z2328 109),(R Z6456 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z825 u78 78),Z4839,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1863,(R (R Z5578 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6826,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1304,(R Z5064 u78 78),Z1304,Z1304⟩,⟨Z2067,Z5761,Z2067,Z2067⟩,⟨Z2841,(R Z7326 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4372 u23 23) u87 87),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1509,(R Z5164 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6218,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7574,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,Z4585,Z602,Z602⟩,⟨Z1743,(R (R Z5522 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6518,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3317⟩,⟨⟨(R Z934 u86 86),(R Z4908 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1924 109),Z5610,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z4915 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1943,Z5616,Z1943,Z1943⟩,⟨Z2633,Z7069,Z2633,Z2633⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨Z1309,(R Z5069 u78 78),Z1309,Z1309⟩,⟨Z2077,Z5767,Z2077,Z2077⟩,⟨Z2850,(R Z7332 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4377 u23 23) u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1516 u94 94),(R Z5173 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6244 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7593 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z614 u92 92),Z4600,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1754,(R (R Z5527 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6554 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z4973 u23 23) u87 87),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u70 Z1984 70),Z5662,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2681,(R Z7183 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(R (R Z4068 u23 23) u87 87),(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5116 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2099,Z5792,Z2099,Z2099⟩,⟨Z2876,(R Z7373 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z475,(R (R Z4408 u23 23) u87 87),Z475,Z475⟩,⟨Z1578,(R (R Z5226 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u107 Z2277 107),Z6298,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),(R Z7648 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,(R (R Z5545 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u30 (R u22 Z1110 22) 30),Z5002,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2026,Z5699,Z2026,Z2026⟩,⟨(R u22 Z2750 22),Z7232,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z335,(R Z4152 u78 78),Z335,Z335⟩,⟨(R Z1408 u92 92),(R Z5133 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2195,Z5859,Z2195,Z2195⟩,⟨Z2960,Z7419,Z2960,Z2960⟩⟩,⟨⟨(R Z511 u78 78),Z4484,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1614,Z5263,Z1614,Z1614⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7683,Z3211,Z3211⟩⟩,⟨⟨Z774,(R (R Z4816 u23 23) u87 87),Z774,Z774⟩,⟨Z1841,(R (R Z5565 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1279,Z5028,Z1279,Z1279⟩,⟨Z2056,Z5743,Z2056,Z2056⟩,⟨Z2816,(R Z7304 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4204,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R Z1435 u20 20),(R Z5151 u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2227 107),Z6118,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2991 126),Z7470,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4563,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u128 Z1661 128),(R (R Z5510 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2334 45),Z6470,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4859,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1884,Z5587,Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z6865,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z4923 u23 23) u87 87),Z982,Z982⟩,⟨(R Z1966 u6 6),Z5624,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2651 u20 20),Z7100,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z3996 u23 23) u87 87),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1317,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1317,Z1317⟩,⟨Z2081,Z5773,Z2081,Z2081⟩,⟨Z2859,(R Z7337 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4381 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1522 30),(R Z5180 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2248 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3074 u64 64),Z7612,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨Z1769,(R (R Z5532 u23 23) u87 87),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),Z6620,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z4978 u23 23) u87 87),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u70 Z1988 70),Z5666,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2708 113),Z7189,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z4092,Z302,Z302⟩,⟨Z1360,(R Z5120 u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5804,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2883 128),(R Z7384 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z485,(R (R Z4419 u23 23) u87 87),Z485,Z485⟩,⟨Z1585,(R (R Z5230 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2300 45),Z6334,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7665,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4758 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z5550 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),(R Z6766 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1217 22),Z5011,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2043,Z5710,Z2043,Z2043⟩,⟨(R u126 Z2771 126),Z7246,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z348,(R Z4162 u78 78),Z348,Z348⟩,⟨Z1412,(R Z5138 u78 78),Z1412,Z1412⟩,⟨Z2204,(R Z5966 u16 16),Z2204,Z2204⟩,⟨(R Z2972 u62 62),Z7427,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),Z4514,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1621,Z5269,Z1621,Z1621⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3236 u64 64),Z7819,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z809,(R (R Z4822 u23 23) u87 87),Z809,Z809⟩,⟨Z1850,(R (R Z5569 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩⟩,⟨⟨⟨Z174,Z3862,Z174,Z174⟩,⟨Z1286,Z5048,Z1286,Z1286⟩,⟨Z2060,Z5753,Z2060,Z2060⟩,⟨Z2834,(R (R Z7310 u16 16) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u70 Z383 70),Z4220,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u30 Z1468 30),(R Z5156 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2232 107),Z6156,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z7483,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4568,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5514 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z6478,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4864,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1888,Z5595,Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z4936,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,Z5644,Z1972,Z1972⟩,⟨(R u84 Z2663 84),Z7111,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1321,Z1321⟩,⟨Z2086,Z5778,Z2086,Z2086⟩,⟨(R Z2866 u64 64),(R Z7341 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4386 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z5186 u78 78),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u43 Z2252 43),(R Z6266 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 Z3079 128),Z7619,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4676,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1774,(R (R Z5536 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u128 Z2480 128),Z6658,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4986,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2006,Z5671,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z7198,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z315,(R (R (R Z4134 u23 23) u78 78) u87 87),Z315,Z315⟩,⟨Z1368,(R Z5124 u78 78),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5818,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7390 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,Z4436,Z499,Z499⟩,⟨Z1599,Z5236,Z1599,Z1599⟩,⟨(R u45 Z2308 45),Z6382,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3151 109),Z7670,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z750,(R Z4764 u78 78),Z750,Z750⟩,⟨(R u107 Z1818 107),(R (R Z5554 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z6773 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1246 84),Z5015,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨(R Z2783 u86 86),Z7280,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4172 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1419,(R Z5142 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z6005,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2979 126),Z7431,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4540,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3246 128),Z7834,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z820,Z4828,Z820,Z820⟩,⟨Z1858,(R (R Z5574 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,⟨Z1293,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1293,Z1293⟩,⟨Z2064,Z5757,Z2064,Z2064⟩,⟨(R Z2838 u87 87),(R (R Z7322 u16 16) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z387,(R (R Z4369 u23 23) u87 87),Z387,Z387⟩,⟨Z1505,(R Z5160 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2236 107),Z6186,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),Z7571,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4576,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5518 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6488,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u128 Z3309 128)⟩,⟨⟨(R Z907 u20 20),Z4895,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1898 45),Z5607,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),Z7041,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1028 84),(R (R Z4969 u23 23) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u70 Z1979 70),Z5654,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2671,(R Z7175 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u70 Z286 70),Z4036,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1341,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨Z2091,Z5785,Z2091,Z2091⟩,⟨Z2870,(R (R Z7355 u16 16) u92 92),Z2870,Z2870⟩⟩,⟨⟨Z466,(R (R Z4396 u23 23) u87 87),Z466,Z466⟩,⟨Z1572,(R (R Z5222 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u107 Z2272 107),(R Z6278 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3102 u92 92),(R Z7633 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z659 109),Z4708,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R (R Z5541 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2496 49),Z6677,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3765,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u30 (R u22 Z1097 22) 30),Z4992,(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2018,Z5679,Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z7221,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,(R Z4144 u78 78),Z328,Z328⟩,⟨Z1384,(R Z5129 u78 78),Z1384,Z1384⟩,⟨Z2176,Z5840,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R Z7413 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4468,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1605,Z5252,Z1605,Z1605⟩,⟨(R u45 Z2312 45),Z6404,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7676,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z761,Z4773,Z761,Z761⟩,⟨(R u107 Z1830 107),(R (R Z5559 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6781,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩⟩,⟨⟨⟨Z146,Z3843,Z146,Z146⟩,⟨Z1255,Z5020,Z1255,Z1255⟩,⟨Z2052,Z5721,Z2052,Z2052⟩,⟨Z2795,(R (R Z7297 u16 16) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z363,(R Z4188 u78 78),Z363,Z363⟩,⟨Z1426,(R Z5147 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2223 43),Z6014,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2987,(R Z7449 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z551 107),Z4558,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1636 30),Z5304,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2329,Z6462,Z2329,Z2329⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z826 u78 78),Z4844,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1866,(R (R Z5580 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6833,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3881,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1305,(R Z5065 u78 78),Z1305,Z1305⟩,⟨Z2068,Z5762,Z2068,Z2068⟩,⟨Z2843,(R Z7327 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4373 u23 23) u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1510,(R Z5167 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2240 107),(R Z6234 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z7575,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z604,Z4587,Z604,Z604⟩,⟨Z1744,(R (R Z5523 u23 23) u87 87),Z1744,Z1744⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6526,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3318⟩,⟨⟨Z936,(R Z4909 u78 78),Z936,Z936⟩,⟨(R u109 Z1925 109),Z5611,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R Z7061 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29186 ok29186)
