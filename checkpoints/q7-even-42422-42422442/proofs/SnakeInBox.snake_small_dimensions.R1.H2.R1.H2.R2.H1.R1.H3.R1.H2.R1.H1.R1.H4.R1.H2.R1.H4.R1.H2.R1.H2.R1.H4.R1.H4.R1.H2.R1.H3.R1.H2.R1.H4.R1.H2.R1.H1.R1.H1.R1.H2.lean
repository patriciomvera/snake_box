import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 15033172014) (lf 15369347237) (lf 15369347237)) (node (lf 5302198343) (lf 882796797167697958) (lf 5302198343) (lf 5302198343)) (lf 7986815079)) (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 136354475212896) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 8560226089090658467876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1648378493627318318)) (node (node (lf 97316511015049) (lf 113259361976336) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751733905) (lf 7674611221371986198536) (lf 106114751733905) (lf 106114751733905)) (node (lf 729159) (lf 1062947375842558002) (lf 729159) (lf 729159)) (lf 139105000128748)) (node (node (lf 1269899) (lf 7084387480700872769566) (lf 1269899) (lf 1269899)) (node (lf 105015911276699) (lf 801737494051029004) (lf 105015911276699) (lf 105015911276699)) (lf 1843421) (lf 3211559))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9150539923744552026166) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 107762877497404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282196222757368004648)) (node (node (lf 10403045515) (lf 1008922877850550356) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 14161281084) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 855775192826740774) (lf 1712209) (lf 1712209)) (lf 139104933028053)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 1466517) (lf 8560226073697495678984) (lf 1466517) (lf 1466517)) (node (lf 1630359) (lf 8560172060188781084734) (lf 1630359) (lf 1630359)) (lf 8120967233)) (node (node (lf 10551960982613777399822) (lf 11274666024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 1062953972912341004) (lf 35738356244535) (lf 35738356244535)) (lf 123709823844512) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3342721) (lf 4630814725) (lf 4630814725)) (node (lf 15637749927) (lf 8265042170506912530496) (lf 15637749927) (lf 15637749927)) (node (lf 8560226109437932765320) (lf 747687702123823140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763)) (node (node (lf 43433863553039) (lf 1135043458626453624) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060943) (lf 1098994318964588586) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858316945) (lf 792726996932493354) (lf 114912858316945) (lf 114912858316945)) (lf 2023667)) (node (node (lf 1677910023) (lf 105563317338136) (lf 1677910023) (lf 1677910023)) (node (lf 12819292311) (lf 91270202834956) (lf 12819292311) (lf 12819292311)) (lf 15101272265) (lf 3195149)) (node (node (lf 15100813471) (lf 136350717116456) (lf 15100813471) (lf 15100813471)) (node (lf 12819325111) (lf 765690006005432334) (lf 12819325111) (lf 12819325111)) (lf 1892515) (lf 3375425))) (node (node (node (lf 11208351879) (lf 878304193193394216) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 8707655926492527198244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824868412175078228012)) (node (node (lf 927828394254614662) (lf 8264916043329066860560) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622125) (lf 1062937482117349384) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 8707800044979138199594) (lf 1728707) (lf 1728707)) (lf 16980599019)) (node (node (lf 1261056275853262856) (lf 8264898036627138740254) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1384601) (lf 1071946878649925644) (lf 1384601) (lf 1384601)) (lf 1810587) (lf 3473689)) (node (node (lf 1351843) (lf 9298167914032467279916) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 765693304540315668) (lf 1630403) (lf 1630403)) (lf 7852564549) (lf 3457359)))) (node (node (node (node (lf 548871) (lf 3539297) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 16912449582) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503843527) (lf 1071947981517602854) (lf 15503843527) (lf 15503843527)) (lf 16040927463)) (node (node (lf 110511187435657) (lf 12483584058) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 116009886015530) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858300559) (lf 7010528451209908797478) (lf 114912858300559) (lf 114912858300559)) (lf 131407344877774)) (node (node (lf 97317584773257) (lf 136349106503696) (lf 97317584773257) (lf 97317584773257)) (node (lf 105564995911824) (lf 801715504489578504) (lf 105564995911824) (lf 105564995911824)) (node (lf 679959) (lf 1044939574134423612) (lf 679959) (lf 679959)) (lf 139104597410012)) (node (node (lf 12550627475) (lf 9298023791147809767454) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 936845484885409804) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16980353229) (lf 3424553))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 9298276005921082507318) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 130852622024764) (lf 128107132035271) (lf 128107132035271)) (lf 136904835915977)) (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 116009483075620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 1062940778772791334) (lf 53331750412361) (lf 53331750412361)) (lf 16712114389)) (node (node (lf 1243006692703223812) (lf 1008889885857529880) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1351829) (lf 9003056017858387312648) (lf 1351829) (lf 1351829)) (node (lf 5973385289) (lf 8781587035567761784900) (lf 5973385289) (lf 5973385289)) (lf 3219847)) (node (node (lf 105014166282391) (lf 100066832859176) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211743) (lf 747685508603494414) (lf 35738356211743) (lf 35738356211743)) (lf 876645) (lf 3277107))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 113262583201856) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 8560036937906308562980) (lf 5302231115) (lf 5302231115)) (lf 15906726091)) (node (node (lf 81605370723237347941498886) (lf 9150269686876188377104) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 765686706262343688) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 8560081977201117233194) (lf 123709085556937) (lf 123709085556937)) (lf 16577781943)) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 104464342564876) (lf 105015642742935) (lf 105015642742935)) (lf 14564270233) (lf 3211535)) (node (node (lf 10805780625) (lf 11543101484) (lf 10805780625) (lf 10805780625)) (node (lf 1581121) (lf 7010555459613533536270) (lf 1581121) (lf 1581121)) (lf 1990851) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 837764099630121004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 123158993305676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960662733) (lf 855774093315112996) (lf 130306960662733) (lf 130306960662733)) (lf 130307900154029)) (node (node (lf 44531361898509) (lf 927820693310390288) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 738665109706276872) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 936845484885508144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056379)) (node (node (lf 10268893321) (lf 8264916051025648255006) (lf 10268893321) (lf 10268893321)) (node (lf 16711688345) (lf 936839987327189004) (lf 16711688345) (lf 16711688345)) (lf 1663131) (lf 3408159)) (node (node (lf 1351717) (lf 864791188308672558) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1062930883168141332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443580645) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999074) (lf 9150422830154240180278) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 855777398426681386) (lf 57729259987013) (lf 57729259987013)) (lf 16577847527)) (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 116009482878988) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532717255) (lf 7010555472807673069606) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867093)) (node (node (lf 792721505079378056) (lf 86871619387416) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11289920815357227327522) (lf 882780298319200264) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777875) (lf 1044942872669356092) (lf 1777875) (lf 1777875)) (lf 16779231470)) (node (node (lf 10738679956) (lf 113260301500446) (lf 10738679956) (lf 10738679956)) (node (lf 35738222026797) (lf 97860561813516) (lf 35738222026797) (lf 35738222026797)) (lf 778319) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 109963645616186) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1098982773421408318) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185)) (node (node (lf 9887797105876965343236) (lf 1117015865977405536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 950356289807319082) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388905489) (lf 9002866883166711824422) (lf 44535388905489) (lf 44535388905489)) (lf 2023543)) (node (node (lf 1253525) (lf 8264961083723387158552) (lf 1253525) (lf 1253525)) (node (lf 134152365310100) (lf 78069352218636) (lf 134152365310100) (lf 134152365310100)) (lf 8120967257) (lf 3293443)) (node (node (lf 720663361889681550) (lf 109962437656616) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576082975) (lf 1071944681774759950) (lf 34638576082975) (lf 34638576082975)) (lf 1892581) (lf 3506487))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 15637815465) (lf 123158187999296) (lf 15637815465) (lf 15637815465)) (node (lf 15772278987) (lf 7010528450110397169700) (lf 15772278987) (lf 15772278987)) (lf 16040943787)) (node (node (lf 113809185431687) (lf 9297870661063897497616) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585063) (lf 936823494652559368) (lf 61027123585063) (lf 61027123585063)) (node (lf 1008921229322191048) (lf 855777391849996330) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712130793)) (node (node (lf 10671546515) (lf 116558433779736) (lf 10671546515) (lf 10671546515)) (node (lf 2039991) (lf 792723697592205324) (lf 2039991) (lf 2039991)) (lf 761931) (lf 3522833)) (node (node (lf 15100813457) (lf 105564659515436) (lf 15100813457) (lf 15100813457)) (node (lf 1441187619047702576) (lf 936826793187835918) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1876069) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 13087637548) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 123159127523406) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062963875027697860) (lf 1062939679261163556) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104127393965)) (node (node (lf 26939175837705) (lf 100065222246416) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 6494001586253917896712) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 1098975073886765104) (lf 119311307415701) (lf 119311307415701)) (lf 8389615677)) (node (node (lf 119307817394313) (lf 837756396002197534) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638710399027) (lf 93462515236876) (lf 34638710399027) (lf 34638710399027)) (lf 6510321741) (lf 3522847)) (node (node (lf 10773348921001831055364) (lf 12482723886) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342661) (lf 855774099891798052) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 112162400469046) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 96767761154096) (lf 44535120437257) (lf 44535120437257)) (lf 15503777959)) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 950352989393338382) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 8707655927592038826022) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712114419)) (node (node (lf 936845490254913672) (lf 92369177608216) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12550824083) (lf 1071931485487333384) (lf 12550824083) (lf 12550824083)) (node (lf 1728711) (lf 1062977062656868412) (lf 1728711) (lf 1728711)) (lf 137455464202430)) (node (node (lf 14765260948) (lf 138549069316126) (lf 14765260948) (lf 14765260948)) (node (lf 11658900736126696767532) (lf 127550328635404) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 123709890896033) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 11879653543) (lf 123157785346106) (lf 11879653543) (lf 11879653543)) (node (lf 119311039013001) (lf 1099005863165591656) (lf 119311039013001) (lf 119311039013001)) (lf 1117020816129196200)) (node (node (lf 9887797121270329483268) (lf 16912449571) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 950373881993625642) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632502259728) (lf 8707800042780114944038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712130803)) (node (node (lf 1745045) (lf 102264782405656) (lf 1745045) (lf 1745045)) (node (lf 11437512784544503578646) (lf 792714901499052044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101272277) (lf 3178761)) (node (node (lf 855771350710796430) (lf 116559507521576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 8707601871202370748430) (lf 12953575611) (lf 12953575611)) (lf 1876131) (lf 3244349))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 112163608428616) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 792723698397610020) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005)) (node (node (lf 7600770206283894702214) (lf 92368640737296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 7674512142180183867400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229187940496) (lf 1062942977796046890) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1121531563521933528)) (node (node (lf 1253401) (lf 9298167903037351002136) (lf 1253401) (lf 1253401)) (node (lf 16711606425) (lf 882795691481792524) (lf 16711606425) (lf 16711606425)) (lf 104576584825608356753915930) (lf 3293461)) (node (node (lf 303139) (lf 8265096202707324796972) (lf 303139) (lf 303139)) (node (lf 12953460897) (lf 8707800029585975410702) (lf 12953460897) (lf 12953460897)) (lf 7047258149) (lf 3391821))) (node (node (node (lf 79791760605869320014209030) (lf 1597486) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 9150593983432754987092) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7674701308757696561188) (lf 1695823) (lf 1695823)) (lf 1135037413930401964)) (node (node (lf 10035389090457605750796) (lf 7527172381168909221904) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 8560036922513145774088) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834406036) (lf 8707746005082144538672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389369917)) (node (node (lf 2080595979) (lf 7084369466302363254814) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 1044928579017981964) (lf 34638576115755) (lf 34638576115755)) (lf 8389369933) (lf 3260709)) (node (node (lf 125905692598437) (lf 1135012667535654958) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 765703206855852070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369543845) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 1117015860944044078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 936839992696242214) (lf 13893181639) (lf 13893181639)) (lf 7047274567)) (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898317) (lf 138553498501216) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929432590) (lf 8707800041680603316260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13503516619794991923246)) (node (node (lf 97317584773263) (lf 116557896908816) (lf 97317584773263) (lf 97317584773263)) (node (lf 105564995944616) (lf 792708305234821128) (lf 105564995944616) (lf 105564995944616)) (node (lf 974937) (lf 9003074055346641010738) (lf 974937) (lf 974937)) (lf 139105000128732)) (node (node (lf 1532059) (lf 102265185058846) (lf 1532059) (lf 1532059)) (node (lf 105015911211163) (lf 96761050169356) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 3227943))) (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 114359947362364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282128667113555558440)) (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 134154579869812) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 882796790993616934) (lf 44535523156041) (lf 44535523156041)) (lf 16980582645)) (node (node (lf 1220629) (lf 9150359763266782461976) (lf 1220629) (lf 1220629)) (node (lf 2007219) (lf 8707800026287440527368) (lf 2007219) (lf 2007219)) (node (lf 2023575) (lf 9003074061943710777406) (lf 2023575) (lf 2023575)) (lf 211114555015232)) (node (node (lf 10551960982613777367054) (lf 1116985074618056744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 1062957271447273484) (lf 35738356244527) (lf 35738356244527)) (lf 123709823778976) (lf 3162419))) (node (node (node (lf 10000343173) (lf 89619861717008) (lf 10000343173) (lf 10000343173)) (node (lf 11879653541) (lf 109964048269376) (lf 11879653541) (lf 11879653541)) (node (lf 8560262138234951729288) (lf 7010510435711887654948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960491)) (node (node (lf 25840603750411) (lf 7526956208386795044880) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770743847) (lf 116010288382000) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573321) (lf 7010555475006696325162) (lf 123709085573321) (lf 123709085573321)) (lf 16577880247)) (node (node (lf 3691192343) (lf 9298023787849274884120) (lf 3691192343) (lf 3691192343)) (node (lf 16577454263) (lf 93469226123276) (lf 16577454263) (lf 16577454263)) (lf 16711950553) (lf 3244301)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 7010528438015769264142) (lf 12819325087) (lf 12819325087)) (lf 1990891) (lf 3440961))) (node (node (node (lf 13355835527) (lf 1008913530189774888) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 138551887888456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323595) (lf 9002803831672416895012) (lf 130306155323595) (lf 130306155323595)) (lf 13429788191944442740780)) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 1098966279136378888) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990867) (lf 9003074050948594499626) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 84122774184073) (lf 92369580261406) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039977) (lf 1098968476816801804) (lf 2039977) (lf 2039977)) (lf 2056403) (lf 3490073)) (node (node (lf 1368227) (lf 136350985551916) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 792714902304587796) (lf 1663171) (lf 1663171)) (lf 7852564517) (lf 3539279)))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1135043453861691438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165191) (lf 1098969579281874982) (lf 13893165191) (lf 13893165191)) (lf 16577798375)) (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 950352988990685192) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 7231889380094826070054) (lf 131405666967751) (lf 131405666967751)) (lf 7852679219)) (node (node (lf 114909770817673) (lf 138548129792016) (lf 114909770817673) (lf 114909770817673)) (node (lf 864788446778294416) (lf 7674647250169005228040) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 581655) (lf 1062953972912341052) (lf 581655) (lf 581655)) (lf 16846348479)) (node (node (lf 12550627467) (lf 109961766567966) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 1044931877552914444) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1810637) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7822284280641524072506) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 936853186835775550) (lf 114912455614601) (lf 114912455614601)) (lf 136904835915945)) (node (node (lf 909820593553129611) (lf 15033720928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 129754184655018) (lf 1062965521542905892) (lf 129754184655018) (lf 129754184655018)) (node (lf 44535523123217) (lf 1071947978161750054) (lf 44535523123217) (lf 44535523123217)) (lf 16980549861)) (node (node (lf 1243039678052057092) (lf 10200924184) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2007205) (lf 738668406630367244) (lf 2007205) (lf 2007205)) (node (lf 8120901717) (lf 9003056057440805912656) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 105014166282383) (lf 9150404808059149271080) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356146207) (lf 765699907113009166) (lf 35738356146207) (lf 35738356146207)) (lf 876647) (lf 3309875))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 8265096213702441074752) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 6494019616045590200356) (lf 13893214411) (lf 13893214411)) (lf 15906726059)) (node (node (lf 87420906365067) (lf 9297843639466133225488) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585067) (lf 792708304429219848) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724066449) (lf 8707655929791062081578) (lf 114912724066449) (lf 114912724066449)) (lf 2039929)) (node (node (lf 10671562903) (lf 9150503878454858579992) (lf 10671562903) (lf 10671562903)) (node (lf 1581239) (lf 127554087092236) (lf 1581239) (lf 1581239)) (lf 16711884953) (lf 3293455)) (node (node (lf 12953329817) (lf 8264961094718503436332) (lf 12953329817) (lf 12953329817)) (node (lf 4362592317) (lf 7010564466812788293646) (lf 4362592317) (lf 4362592317)) (lf 1990819) (lf 3227973))) (node (node (node (lf 1122313) (lf 878304193461829676) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 136353133035596) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 882795691481989156) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590605)) (node (node (lf 26939175854089) (lf 1008885487811018768) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 7231862342004387381256) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 1044931877553012784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 10805780629) (lf 94568603549726) (lf 10805780629) (lf 10805780629)) (node (lf 16711491737) (lf 1098969576328445964) (lf 16711491737) (lf 16711491737)) (lf 2056347) (lf 3440927)) (node (node (lf 10773096719422698307588) (lf 12214255662) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681115943859833552900) (lf 765702107344224292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241477) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 105565330604086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 1044928582776586282) (lf 40136939708425) (lf 40136939708425)) (lf 16040911047)) (node (node (lf 7379454317793297612932) (lf 1116999922857476160) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 116009885581324) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 7231916401692590342182) (lf 131405532717199) (lf 131405532717199)) (lf 13724936101522781798484)) (node (node (lf 936836693155233928) (lf 9150296712871999160344) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11289920815357025861650) (lf 936823494652952584) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777863) (lf 1062957271447273532) (lf 1777863) (lf 1777863)) (lf 16779231422)) (node (node (lf 120957017735316) (lf 116558836432926) (lf 120957017735316) (lf 120957017735316)) (node (lf 68723839311931) (lf 104457765879820) (lf 68723839311931) (lf 68723839311931)) (lf 778271) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 112162668904506) (lf 11342766245) (lf 11342766245)) (node (lf 119310502109321) (lf 1044942876427747396) (lf 119310502109321) (lf 119310502109321)) (lf 1117020816129425608)) (node (node (lf 81000834017446539126980612) (lf 1135030264486920288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994347) (lf 116009885728810) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750395921) (lf 7674728331454972461094) (lf 53331750395921) (lf 53331750395921)) (lf 8121147447)) (node (node (lf 14295441557) (lf 100065759117336) (lf 14295441557) (lf 14295441557)) (node (lf 34638307680295) (lf 936826793187459084) (lf 34638307680295) (lf 34638307680295)) (lf 6510288921) (lf 3318163)) (node (node (lf 855771900802187414) (lf 112161460944936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638307647519) (lf 6125057700878335901710) (lf 34638307647519) (lf 34638307647519)) (lf 1925349) (lf 3391803))) (node (node (node (lf 2617319431) (lf 1135014318682636312) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289417) (lf 9298167925027583557696) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 7674611236765148987428) (lf 13893197963) (lf 13893197963)) (lf 16846250155)) (node (node (lf 113810124972175) (lf 756683905322778640) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 639585917903945736) (lf 61026049777679) (lf 61026049777679)) (node (lf 941365585509941392) (lf 882798990016872490) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114409)) (node (node (lf 10671546503) (lf 9150539907251877609496) (lf 10671546503) (lf 10671546503)) (node (lf 16711688375) (lf 801730896981164044) (lf 16711688375) (lf 16711688375)) (lf 761883) (lf 3178773)) (node (node (lf 15101075617) (lf 109962706092076) (lf 15101075617) (lf 15101075617)) (node (lf 12953575601) (lf 1044913185855340558) (lf 12953575601) (lf 12953575601)) (lf 7315726437) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 102265520603182) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 136353267253326) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 1071946878650122276) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1135037413930598604)) (node (node (lf 44531361882121) (lf 9150404794865009737744) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681343016) (lf 6567788562548890320904) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704470204565) (lf 7674701315354766327856) (lf 134704470204565) (lf 134704470204565)) (lf 8389566573)) (node (node (lf 14563942553) (lf 864777994169073694) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399019) (lf 855777391849848844) (lf 34638710399019) (lf 34638710399019)) (lf 8389402717) (lf 3178789)) (node (node (lf 10773348923200854310916) (lf 1008911876090232878) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 936838893184614436) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 9150503894947532996662) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1062946279820984368) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266164902)) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 950356287928270862) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416656526) (lf 9002803832771928522790) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 139104664576213)) (node (node (lf 3422724115) (lf 9297915701458217795608) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 1098953083654209544) (lf 16308986035) (lf 16308986035)) (node (lf 2023635) (lf 1071984262045827132) (lf 2023635) (lf 2023635)) (lf 8389599329)) (node (node (lf 1302559) (lf 9298275992726942973982) (lf 1302559) (lf 1302559)) (node (lf 1423205656064114732) (lf 129749620326412) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 123709622460577) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 9150593969139103825978) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 6272640672762163413028) (lf 128107132035209) (lf 128107132035209)) (lf 1117020815994978472)) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 1044951123436044330) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632368042000) (lf 9002947947960004640806) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2040055)) (node (node (lf 14295408773) (lf 9150422813661565763608) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 81367887151116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14564368585) (lf 3293449)) (node (node (lf 10805829785) (lf 123156577386536) (lf 10805829785) (lf 10805829785)) (node (lf 106115691372703) (lf 747675607495917582) (lf 106115691372703) (lf 106115691372703)) (lf 1925351) (lf 3277117))) (node (node (node (lf 11208302727) (lf 1135014319085289502) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 113263120072776) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 7010555471708161441828) (lf 44535388872717) (lf 44535388872717)) (lf 13429788191944845590604)) (node (node (lf 927820697673220230) (lf 9150341744470226436112) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 738678308946083848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 1071950177185005610) (lf 1728595) (lf 1728595)) (lf 8389615675)) (node (node (lf 10330573011789929414664) (lf 136349643374616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581225) (lf 936838887815544844) (lf 1581225) (lf 1581225)) (lf 1810643) (lf 3375385)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 106115624206496) (lf 7674584206371291693076) (lf 106115624206496) (lf 106115624206496)) (lf 7852630117) (lf 3359055))) (node (node (node (lf 79791760605869320014209028) (lf 837769597188259894) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 8560145024297365651492) (lf 61028331806735) (lf 61028331806735)) (lf 9298226494919463764140)) (node (node (lf 10035389090457605750792) (lf 109960827043856) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766697) (lf 9002758780282980319240) (lf 106114751766697) (lf 106114751766697)) (node (lf 9002984002601856041108) (lf 8560226095687728234544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329366077)) (node (node (lf 3959676955) (lf 100066161770526) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665754) (lf 1062942977795899404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101305045) (lf 3309861)) (node (node (lf 11342749829) (lf 13422362670) (lf 11342749829) (lf 11342749829)) (node (lf 8412670170696942895236) (lf 792724804620124198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074085041038983332) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1135030259721961518) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 1044926383753330726) (lf 15503794375) (lf 15503794375)) (lf 7047274535)) (node (node (lf 110510650499205) (lf 878307492936286266) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723179) (lf 9298276029010826690656) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644899552838074382) (lf 9002947946860493013028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040943823)) (node (node (lf 114909770817679) (lf 123154966773776) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318323159184) (lf 7674638242969750470664) (lf 97318323159184) (lf 97318323159184)) (node (lf 729111) (lf 882809985133166652) (lf 729111) (lf 729111)) (lf 139105000063196)) (node (node (lf 10671579275) (lf 8265006123018195828766) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 855780690384781324) (lf 138001528610987) (lf 138001528610987)) (lf 16980353237) (lf 3309863))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 136351656640566) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 127554087092284) (lf 114912455614661) (lf 114912455614661)) (lf 13282196222757367775272)) (node (node (lf 13624270987) (lf 14228676692) (lf 13624270987) (lf 13624270987)) (node (lf 96768634470564) (lf 950352990869733412) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750412365) (lf 936839987327369254) (lf 53331750412365) (lf 53331750412365)) (lf 136905641205973)) (node (node (lf 46730922074131) (lf 9297933715856727310360) (lf 46730922074131) (lf 46730922074131)) (node (lf 12013838485) (lf 8781587002582412951560) (lf 12013838485) (lf 12013838485)) (node (lf 1108004269683425430) (lf 8560226106682844512324) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3162371)) (node (node (lf 86441664369572064459407374) (lf 1134999473395974184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 1062963868517138444) (lf 35738356244511) (lf 35738356244511)) (lf 123709555343520) (lf 3195187))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 9298059838636526469184) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 7231871364596804927524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040960235)) (node (node (lf 25840603750407) (lf 8264825971336519286800) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841409253391) (lf 116012436029500) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858284177) (lf 7231916403891613597738) (lf 114912858284177) (lf 114912858284177)) (lf 2023655)) (node (node (lf 3691241495) (lf 8265042148516679974936) (lf 3691241495) (lf 3691241495)) (node (lf 12282290327) (lf 96767761055756) (lf 12282290327) (lf 12282290327)) (lf 15101272217) (lf 3293453)) (node (node (lf 106113677910161) (lf 9298275998224501112872) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819292319) (lf 7674611224670521081870) (lf 12819292319) (lf 12819292319)) (lf 1925315) (lf 3506497))) (node (node (node (lf 11208417415) (lf 11275624488) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 113263388508236) (lf 102815948431499) (lf 102815948431499)) (node (lf 130305886871749) (lf 801730897652367396) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757)) (node (node (lf 9346855575561) (lf 900799095143514128) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622121) (lf 6125057697579801018376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 855780690384879664) (lf 1744981) (lf 1744981)) (lf 2056435)) (node (node (lf 88520954929289) (lf 9150341752166807830558) (lf 88520954929289) (lf 88520954929289)) (node (lf 2039961) (lf 792724797103849484) (lf 2039961) (lf 2039961)) (lf 1728667) (lf 3522841)) (node (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 8707655917696434176020) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 7084387493895012302902) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777927) (lf 792727003643379754) (lf 15503777927) (lf 15503777927)) (lf 15638257863)) (node (node (lf 6198790635083801870468) (lf 1008913531800387648) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 116007604027400) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858267791) (lf 8560054953404329705510) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056519836713138)) (node (node (lf 114910844559497) (lf 9298275985030361579536) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 8560090965708674318344) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 1071961172301299772) (lf 974871) (lf 974871)) (lf 16846282943)) (node (node (lf 10805797013) (lf 112160789856286) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998013082) (lf 1062946276330831884) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2072797) (lf 3195179))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 105565599039546) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 1044939577892864062) (lf 128107132035269) (lf 128107132035269)) (lf 136904835899593)) (node (node (lf 42334217707533) (lf 15033172035) (lf 42334217707533) (lf 42334217707533)) (node (lf 129753983303844) (lf 950352991003951142) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412305) (lf 1098969576328626214) (lf 53331750412305) (lf 53331750412305)) (lf 16980549845)) (node (node (lf 1220755) (lf 1116976278525034520) (lf 1220755) (lf 1220755)) (node (lf 2007189) (lf 765690004797243404) (lf 2007189) (lf 2007189)) (node (lf 5973385241) (lf 9003074071839315427408) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 105014032031887) (lf 102265856147496) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 792721504877281294) (lf 34638576148527) (lf 34638576148527)) (lf 942187) (lf 3359031))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 116561118134336) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 6567806592340562624548) (lf 15772262603) (lf 15772262603)) (lf 16846282987)) (node (node (lf 113809185431691) (lf 86871082516496) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049810447) (lf 74770817318920) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556881) (lf 9002803834970951778346) (lf 123709085556881) (lf 123709085556881)) (lf 8121131113)) (node (node (lf 10268893319) (lf 113259898847256) (lf 10268893319) (lf 10268893319)) (node (lf 1499305) (lf 129753110380556) (lf 1499305) (lf 1499305)) (lf 9150593986187708924056) (lf 3375377)) (node (node (lf 15100813465) (lf 100067101294636) (lf 15100813465) (lf 15100813465)) (node (lf 4362592305) (lf 855761998687207438) (lf 4362592305) (lf 4362592305)) (lf 1597603) (lf 3260741))) (node (node (node (lf 22541666164741) (lf 11544059948) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053936882281627786) (lf 138552156323916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132676) (lf 936838887815741476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573)) (node (node (lf 44531361898505) (lf 9664053264) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 7674584199774221926408) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 1062946276330930224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250171)) (node (node (lf 10268876937) (lf 9297933719155262193694) (lf 10268876937) (lf 10268876937)) (node (lf 1116998272919339160) (lf 792726996127137804) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 1126020867216195738) (lf 3473695)) (node (node (lf 10773348923201055662114) (lf 1116992771199516718) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 792723705108496420) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 9298023804341949300790) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 1062942981286101034) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015)) (node (node (lf 7379454317793767399558) (lf 1135014321366990912) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 116010288283660) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 7674638259462424887334) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028083)) (node (node (lf 936845489248256136) (lf 9297870665461944008728) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12550856883) (lf 1044909887320457224) (lf 12550856883) (lf 12550856883)) (node (lf 2023641) (lf 1044949469739221052) (lf 2023641) (lf 2023641)) (lf 16779165886)) (node (node (lf 14765260954) (lf 123155906297886) (lf 14765260954) (lf 14765260954)) (node (lf 68723570860077) (lf 107756703416332) (lf 68723570860077) (lf 68723570860077)) (lf 1843297) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 113262180548666) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1044949473497514064) (lf 128106595131529) (lf 128106595131529)) (lf 1117020816129425576)) (node (node (lf 9887797121270329483274) (lf 16644333688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941189349391) (lf 950363986388828202) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750363153) (lf 8560172046994641551398) (lf 53331750363153) (lf 53331750363153)) (lf 7986896951)) (node (node (lf 14295441557) (lf 9150404799263056248856) (lf 14295441557) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 1062927584632881164) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5973286937) (lf 3350935)) (node (node (lf 855771900802187406) (lf 9150503887250951602216) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115691405495) (lf 738668408241160206) (lf 106115691405495) (lf 106115691405495)) (lf 1990885) (lf 3506491))) (node (node (node (lf 2617368583) (lf 878304192522305566) (lf 2617368583) (lf 2617368583)) (node (lf 15637749897) (lf 136352327729216) (lf 15637749897) (lf 15637749897)) (node (lf 8634004080183119200394) (lf 8707628904894762926116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15772246187)) (node (node (lf 113810124955787) (lf 7600815242275805528080) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585039) (lf 7674485120582419595272) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322190992) (lf 936842186350624810) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712114393)) (node (node (lf 12282224791) (lf 123155503644696) (lf 12282224791) (lf 12282224791)) (node (lf 12282306713) (lf 90163980304396) (lf 12282306713) (lf 12282306713)) (lf 680011) (lf 3195157)) (node (node (lf 123705863905425) (lf 112161729380396) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575585) (lf 1062927584633257998) (lf 12953575585) (lf 12953575585)) (lf 7852597349) (lf 3457353))) (node (node (node (lf 79790579942186610048679940) (lf 107214866432046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 138552290541646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 1098968476816998436) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1135037413930598572)) (node (node (lf 44533509398541) (lf 102264245534736) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215841098488869093392) (lf 747672308961034248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406084) (lf 8560145030894435418160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389566525)) (node (node (lf 1269787) (lf 10603577374) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 882798990016725004) (lf 33539064487979) (lf 33539064487979)) (lf 6241820749) (lf 3195173)) (node (node (lf 11611218085) (lf 12885426222) (lf 11611218085) (lf 11611218085)) (node (lf 8412670172896167502018) (lf 1044925284241702948) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547845) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 113261912113206) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1071953479075741744) (lf 57729796874249) (lf 57729796874249)) (lf 1908841)) (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 116008006680590) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416623758) (lf 801731997163995174) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16980549875)) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7674728314962298044424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728663) (lf 1071986461069115452) (lf 1728663) (lf 1728663)) (lf 8389599297)) (node (node (lf 10551960965571011592206) (lf 94569274638376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423205656265465900) (lf 130849266171916) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 123709823844560) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 136351925076026) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 6494001601647080685604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925227)) (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 1062965521945559082) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858317001) (lf 9003074048749571244070) (lf 114912858317001) (lf 114912858317001)) (lf 16712130791)) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 1062930883167813644) (lf 12819292339) (lf 12819292339)) (lf 16711885013) (lf 3326217)) (node (node (lf 10805829777) (lf 9150593959243499175976) (lf 10805829777) (lf 10805829777)) (node (lf 12953575607) (lf 7010510423617259749390) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 3326269))) (node (node (node (lf 13355786375) (lf 819747502097350696) (lf 13355786375) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 116561655005256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 7674638258362913259556) (lf 59928820162573) (lf 59928820162573)) (lf 13429788191944845590572)) (node (node (lf 927828394321764490) (lf 9297915697060171284496) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 87970057519112) (lf 1450033) (lf 1450033)) (node (lf 696403) (lf 1098971775351881770) (lf 696403) (lf 696403)) (lf 2072827)) (node (node (lf 1261056275853262868) (lf 138548666662936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581209) (lf 1044925280483049484) (lf 1581209) (lf 1581209)) (lf 1810635) (lf 3408153)) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 565315) (lf 747678906030800916) (lf 565315) (lf 565315)) (lf 7315693637) (lf 3408207))) (node (node (node (lf 92918464454791) (lf 878304194132918326) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898341) (lf 138552693194836) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465414) (lf 8707718976887310499876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135037413527748780)) (node (node (lf 10035389090457605734408) (lf 7600977371862391160848) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318390276241) (lf 6494019600652427411464) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002017000365523092) (lf 8707908134668730171440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527069)) (node (node (lf 1302683) (lf 9150404802561591132190) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550600218) (lf 1071950177184858124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101305037) (lf 3326245)) (node (node (lf 15369314469) (lf 1117004865827602478) (lf 15369314469) (lf 15369314469)) (node (lf 8412670172895966150788) (lf 91270203015206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 16643981358) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 1062940782262845478) (lf 13490512007) (lf 13490512007)) (lf 7449927719)) (node (node (lf 110512261111941) (lf 1008913531397734458) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964941) (lf 138555109113976) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 765703200144965670) (lf 131405666967755) (lf 131405666967755)) (lf 16040911055)) (node (node (lf 114910844559503) (lf 9150593946049359642640) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995944592) (lf 8560081958509419560968) (lf 105564995944592) (lf 105564995944592)) (node (lf 680007) (lf 936853181466918972) (lf 680007) (lf 680007)) (lf 1139548161054703836)) (node (node (lf 12550660251) (lf 105563719991326) (lf 12550660251) (lf 12550660251)) (node (lf 855786745484361882) (lf 882802288551657484) (lf 855786745484361882) (lf 855786745484361882)) (lf 1810645) (lf 3326247))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 138550679928886) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 129753110380604) (lf 128106595147973) (lf 128106595147973)) (lf 13282196222757233557544)) (node (node (lf 11476885643) (lf 1135023667417153620) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 950356289404665892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523155985) (lf 1044926379994873894) (lf 44535523155985) (lf 44535523155985)) (lf 16712114405)) (node (node (lf 46730922074117) (lf 927825091356901400) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443138213) (lf 9002947931467330224136) (lf 16443138213) (lf 16443138213)) (node (lf 6510288981) (lf 8707800059272789360708) (lf 6510288981) (lf 6510288981)) (lf 3187075)) (node (node (lf 88521357615247) (lf 8264961092519480180776) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211759) (lf 1099008059235991564) (lf 35738356211759) (lf 35738356211759)) (lf 843877) (lf 3227955))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 112163071557696) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 7674593222366639472676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846266603)) (node (node (lf 43433863667727) (lf 83572547584016) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 129756532932668) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573265) (lf 7674638261661448142890) (lf 123709085573265) (lf 123709085573265)) (lf 2023607)) (node (node (lf 3691175943) (lf 109961363914776) (lf 3691175943) (lf 3691175943)) (node (lf 16577388711) (lf 10737909772) (lf 16577388711) (lf 16577388711)) (lf 16711885001) (lf 3326221)) (node (node (lf 123708011454623) (lf 837764092583591980) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144299327646) (lf 792711603769704462) (lf 864796144299327646) (lf 864796144299327646)) (lf 1925283) (lf 3547567))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 116561923440716) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 7010564478907416199204) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639725)) (node (node (lf 26939175854093) (lf 918813493921431568) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189333009) (lf 6493992579054663139336) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 882802288551755824) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 10805780631) (lf 9297915704756752678942) (lf 10805780631) (lf 10805780631)) (node (lf 16711688361) (lf 91263491948556) (lf 16711688361) (lf 16711688361)) (lf 2056395) (lf 3359007)) (node (node (lf 1466531) (lf 9298276000423524368428) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 936830091722719252) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 819747502366670982) (lf 102266795671606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 93469226270762) (lf 1646665) (lf 1646665)) (lf 15638257831)) (node (node (lf 7379382255801213173892) (lf 12886237248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 950373879711924232) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 792724797909237798) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 114910844690577) (lf 8264852997332330070040) (lf 114910844690577) (lf 114910844690577)) (node (lf 11289668611578869858322) (lf 855758700152324104) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038938879508502) (lf 936856480001851452) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577847487)) (node (node (lf 14832378005) (lf 9298077834343338311710) (lf 14832378005) (lf 14832378005)) (node (lf 1126002723126591642) (lf 1098975073886666764) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 794719) (lf 3244331))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 9298023806540972556346) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912455598217) (lf 1062953976402378814) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899561)) (node (node (lf 9887652990688889487364) (lf 15033983072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129754184655012) (lf 116009617293350) (lf 129754184655012) (lf 129754184655012)) (node (lf 53331750395977) (lf 8560145025396877279270) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040563618513108)) (node (node (lf 14295408787) (lf 1134990677302951960) (lf 14295408787) (lf 14295408787)) (node (lf 16443023509) (lf 792711602964119564) (lf 16443023509) (lf 16443023509)) (lf 6510288969) (lf 3285391)) (node (node (lf 105014031999119) (lf 105564391079976) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148511) (lf 87970460172302) (lf 34638576148511) (lf 34638576148511)) (lf 106994141370981130044981282) (lf 3424567))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 11879653513) (lf 9298113881832055013440) (lf 11879653513) (lf 11879653513)) (node (lf 13758980235) (lf 765702100633337892) (lf 13758980235) (lf 13758980235)) (lf 16040943819)) (node (node (lf 87420906365063) (lf 9150296708473952649232) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770711055) (lf 882780298318807048) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085524113) (lf 801734196187250730) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543863466164312)) (node (node (lf 12282175639) (lf 8265096191712208519192) (lf 12282175639) (lf 12282175639)) (node (lf 1499289) (lf 765702099425329164) (lf 1499289) (lf 1499289)) (lf 778333) (lf 3457297)) (node (node (lf 12953329809) (lf 102266124582956) (lf 12953329809) (lf 12953329809)) (node (lf 4362575921) (lf 882783596854083598) (lf 4362575921) (lf 4362575921)) (lf 8929278100447367282850) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 9298276018015710412876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990906280989769924) (lf 1044925280483246116) (lf 990906280989769924) (lf 990906280989769924)) (lf 130307497500845)) (node (node (lf 44533509398543) (lf 1116971880478523408) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 8560027915313891016712) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 1071953475719888944) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2072701)) (node (node (lf 10805780617) (lf 819741997224280094) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 801734195516096524) (lf 1531963) (lf 1531963)) (lf 6510321749) (lf 3490079)) (node (node (lf 88255274378863047984037892) (lf 864793387331960878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 90170691387428) (lf 125907840344261) (lf 125907840344261)) (lf 16443613413) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1071950180540858410) (lf 57729796874309) (lf 57729796874309)) (lf 16577781927)) (node (node (lf 7379454317793767399556) (lf 13423108168) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 14160461836) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071971074416656582) (lf 8560081975002093977638) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 136905641320661)) (node (node (lf 936845490254913678) (lf 8264898033328603856920) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16308953267) (lf 1062924286098374664) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 1062963868517138492) (lf 1777815) (lf 1777815)) (lf 16510730430)) (node (node (lf 14765211796) (lf 136350046027806) (lf 14765211796) (lf 14765211796)) (node (lf 68723839311917) (lf 114354578489356) (lf 68723839311917) (lf 68723839311917)) (lf 12986944728738600517712) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 116560715481146) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 1062963872007028816) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368)) (node (node (lf 9887797121270128132100) (lf 16644595832) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060971) (lf 950367284923760682) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396576851988690042896) (lf 8560226090190170095654) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986798647)) (node (node (lf 1220741) (lf 9297978751853001097240) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503578662) (lf 765693303332175884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 8120901657) (lf 3547567)) (node (node (lf 855771900802154638) (lf 9298077839840896450600) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691405471) (lf 7010501416418004992014) (lf 106115691405471) (lf 106115691405471)) (lf 1876163) (lf 3178813))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 8781415881189735350308) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 711647915559436422) (lf 8264898028930557345808) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122169894) (lf 666607515668217864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229322158224) (lf 1044928579018129450) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712016089)) (node (node (lf 6715326495144419672198) (lf 9150593950447406153752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711606441) (lf 855774093314916364) (lf 16711606441) (lf 16711606441)) (lf 614427) (lf 3227925)) (node (node (lf 8265006124671624741008) (lf 113261241024556) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 1071934784022216718) (lf 106115691323553) (lf 106115691323553)) (lf 7047258181) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 1335342) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 123159530176596) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062970472298815684) (lf 7231979450987862016036) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1067481769849749676)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 7674593206973476683784) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8117540287063797563540) (lf 8707718983484380266544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389500989)) (node (node (lf 2080595987) (lf 6863008537417445982238) (lf 2080595987) (lf 2080595987)) (node (lf 67624059232299) (lf 936842186350477324) (lf 67624059232299) (lf 67624059232299)) (lf 8389369941) (lf 3227941)) (node (node (lf 95119098552453) (lf 1116998268757737518) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 1062939682751217700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547813) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 116560447045686) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 104464342564924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66527500509225)) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 116009886548010) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071970524325265550) (lf 8560090982201348735014) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104933028069)) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 1466533) (lf 8560172030501967134728) (lf 1466533) (lf 1466533)) (node (lf 2023623) (lf 1099008059235991612) (lf 2023623) (lf 2023623)) (lf 8389402689)) (node (node (lf 10551960982613777399830) (lf 1008898681950552104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 134148203708428) (lf 1564735) (lf 1564735)) (lf 1013430876934635680) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 11342766217) (lf 138550948364346) (lf 11342766217) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 6567788577942053109796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123601455) (lf 1071972721200316458) (lf 61027123601455) (lf 61027123601455)) (node (lf 123709085573325) (lf 6567833617236861780010) (lf 123709085573325) (lf 123709085573325)) (lf 16712130743)) (node (node (lf 2080579607) (lf 8265006119719660945432) (lf 2080579607) (lf 2080579607)) (node (lf 12819292327) (lf 90170691190796) (lf 12819292327) (lf 12819292327)) (lf 14564368537) (lf 3178765)) (node (node (lf 12953329823) (lf 9298167911833444024360) (lf 12953329823) (lf 12953329823)) (node (lf 12953575583) (lf 6494019603950962294798) (lf 12953575583) (lf 12953575583)) (lf 1892547) (lf 3350935))) (node (node (node (lf 10134610055) (lf 878301994170105896) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532267570048622626) (lf 123158724870216) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 8560081973902582349860) (lf 59928551661581) (lf 59928551661581)) (lf 13429720636300764741676)) (node (node (lf 927828394321764486) (lf 7379472327789397770256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941189365801) (lf 1044923083607834632) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745107) (lf 8560145027595900534826) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 10330573011789929414664) (lf 9298275989428408090648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2040001) (lf 1062939679260966924) (lf 2040001) (lf 2040001)) (lf 2056413) (lf 3424537)) (node (node (lf 417827) (lf 9150593961442522431532) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 6494019607249497178132) (lf 1614019) (lf 1614019)) (lf 7315693605) (lf 3440975))) (node (node (node (lf 110510650499207) (lf 1008913531129298998) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 9298276022413756923988) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 7674728330355460833316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999)) (node (node (lf 88520417992841) (lf 112159850332176) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751766673) (lf 765686707470549000) (lf 106114751766673) (lf 106114751766673)) (node (lf 778329) (lf 9003074054247129382960) (lf 778329) (lf 778329)) (lf 1139548161054703836)) (node (node (lf 1269907) (lf 9297978755151535980574) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 1098971775351734284) (lf 105015911276715) (lf 105015911276715)) (lf 16980386013) (lf 3162407)) (node (node (lf 11611185285) (lf 13825065006) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 855775199403425830) (lf 1630279) (lf 1630279)) (lf 7449944167) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p24758 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c11e86348f4b190c166809f04c11e36307823d1b41169e02a82c503b21e3410585a70b5607b43d288268f1b07643bf8781107220ec3b9878d03da16a441347779b461dda410c77907321eee41087ba87030e040d683c6904f027c1628260903b028c13648198b1a1c0a406c5850e051ea6306843e8f4b19843b9472f9b361dca0f9c1d903e51cb620284448df7087c57b469387a60c2231ec09b01ce02ba23bc06704290ff60258d5880130ff411980088313191433a40b7831606240154009863e2c2c37d84770f1e1cb43d38009016e359431e872e88ef2bdc1fe824b1642181400480b71aca2c043498219104e077412f825d0b5a001c005820b08ee0c4a3a0c83b0e811e8e2c487028c7b0dbc31e47258e4a0032397c009160202dc582831f1626271c585472980c209b42dd82168e130afc17946fb83ea0ff233ec1890715002633e8651001119f61fe823315ee076c1258b210d262c940fa832b063e2c4c5938b0b0baa1a2c004864b16461bec4378708801300241fe81f506de07841354009801219f2393c5f30ce90026004863d87fa08cc57b81db06560ca45938ad90d16046c189400987fa08cc57b80b7160a078400482b905762b5459280a30ca207d41364009801236222d7c1af01ad00261fe823315ee1e94394878103b608641258b210c0a082c02a8ad5014600243d4872f101a1e8c39387b70d2607842ea868b0b5e18f413682a116262c8c37d839a8d2702dc3498b04902b20b440c480b9b260bda095c4e502551d9629d84f88e6f11ac232856c87fb02dc58283fd0d272b441478b1287fb2c4c1958b2707fa00b40268b1d00922b6437a86928e6b20e43d1469389ce17843498663023619f2349c68b0cfb0c7c58545db8e6e1d921fecb1306562c9c05b8b0506522b644058b230bb61bec38083cf063e2c2c345811b0cfa2b4401b839d0cc61ef439a83fc8cfb08044f246638d2604ac33e882a87fb202c1948ad906562c9c27284e7163a0f7c1fe84570cc5202e1948ad916260cac59381e10be6080c150831f1602207458581dd06ea1a2c08d83131b221e9c416878e8e1318fc2ff865d0b5e205441c880a8e031c042af87089b57018c2924da987be0ff2331c32b164e2c4c59186fb0bb6198a6d3c6e50d19369630486369053182431a47cd87ba0fac34987cd104220a26d1c72d0f720e726d0c0610425367e3a0883b0f3536761078211003216ec138481d960202dc5828d65056a20740308ad4903b2c0405b8b0503c2359415b82130c2a2c9239ac7351039366e41c877e8f071cb43c14d998c8e365e324856c9b2302dc6c88b049b2b0bcc6c9c77f10721e626c8cad1013a09e412e4d8f8f022a3e41d878c904f0dd4589481b8c9609b2407c18307151e2e1ef804d0bf20fe23acc3df009a17e41fd44fb8a7a13ea399c77f0e4e203c310467d8e661d62330c8390f1511de3c0883b0f4902de05b882688e30064136432588ee157423841ff9aae065a05bc325163a17e41518b2316262b4414e8b0103fe1904139832915b219f45858327164e176c59386fb15b200dc04e864104e62a3c6c78661016e206c3a2c7fb0e89363e1ef845707f20ff43a9c53b0e7f161c27c467d806e0f7c04e81dd06ea046c131878b0e4e1cfc3a980b70256115c27283fc864b2b4414e8b01013a0a8c591864103ba2c4c13985dd08be00ec1928b0b06ea098c33e878a864b00ec1ee8325064e2b6459384e7016e0fac6c6c743105a1f2a33ec7270cf9209e12181e11b162c744138011005a012456c831f06562c2c5938b1303be046c34584e702561d4c39387a306260dbc1ba82691601209e1218d8b163a07841018329063e0cac2d985d10be62b645858b2716262c8c08d84e703be1a2c37d8693104e1c9c3d1831306de0dd41358b009b17078402685f9040536261958b269b0f20646c2c82d0eed360e32a80a904dd19f639f80b68cf319e42d9867c9b03077402a82c5041535ae28a85131ad535fe3a680df907e1d9a06ec0dd0032037a6bec997121235ee05f8a729af335ec6bc88ff094624026bdc8fb14b2129c52d4d79896212ac5324d738d9a35ca6bbc0530c0a082a6bac9c313821a444dc4d738de62a1a6b8c0a90ad935be0e884c70b4535b6051864b04e135ae2cd87110ace125a6b4c5110ad9271e13b8375138d18ee31d898a9acf142c0af47d5904a1f526b2caf7160a0ac4580459f8a82133c2cf4d63819e06c231dc9630c3e265a31cc63b0b6218e26b0c2e91255357e17189d095df088c10d8aee8863150c2d041b182fa06c2213c431084e14926aec6510d11356e1c784478dda1bac2e74185830a00aa220c4470a2611026acc3df09e617d41fe464f8c9e19342b64d5782fe06040154d558ffe189e41e87ea8c4b189c2d386248e171494385856c9aa715742ce4d518806112c25e84989a9f100c24e4d4d8806130c24c4d4b8dd21c526a4c4c91a8f15f42ce4d458ca209c26a1c58d033135062c98537027e068c69fc1611a7b1d9c41f875a8fcb09a413681830ca619542b643898f9220ec3f24387871215ac1c34d3b8602080c008826c9a7317a43194d378cca34d633585ce9a67199c33685ce9a63061c0d9454f87522d6227fc4dd09fe153c2764d2f82fa06ca5acc145033d2bae0ec81ee959f2bac01c8033159d2bae5ac802f15d5) (q (ReplayFast.packedGroup 6 0x39ae2bf85a29cb3150c2d24e338b02168a6fcc44908fd368e2ab847e9b3b193c3444d778dba1c526afc57b0a72167269dc58702721ab46f8819695df1b74388447d889211f2420c04b07f120fe3188440907b15ec2d0483b80ba149241cc5ef0be21b6428f843c906b118423e87db0fad1a5e34b8da29067164472c482d8c8a19da3e6c5e10f9920ae17f8d3a8fcb07943f243bb8a660eea175c2eb1c6520962c78df883df17940f7482383ca3672394c1e50e51205e0f2882a88e30794238481384422bba1f4c2e91abd0c4e1128d768343164c0d0431183be0c42187c1df062509860ef830e8417076c10541dd83ba098212ec1dd04b9098e0ee826284bf077412f43dd87ba0fa21f5c3dd07d513be26e84ee83db07640f6447f8b2211fa276c4dd09d913a626e84e8834b164c0d2419d8b2606720d1c593034512162c8848489071644241447d8b2211f2240c591090107c60ec81f083d707640f5400d905a00323abc82d0ead1f2641d87c88eab20ec3aa477590761dd23fdc83b102d1d3e412874e8e5720d43954789906a1e223fcc83510651fce41e87f28fb320f43ec4559907e15623cac83f0f291efe3df88408fef1efc41147f58f7e204a3e7c7bf0f9d1f9e3fd87e68e971fec3a5473b8ff61cea392c8390e4915663fb85588fe71fe42ac450f8fea143a395c7f30a1d0036395800c9cd305140cfc593033d399e29985978b1e165a732c17d0376052c0d9454f8b26153a3d2c1dd0f4920760f2881c9b43078c6d04d6d83ca35b2731c6151ab935160f28d4487eb0f7c1fa43fb87be0fea346c4e30d19080e0f08202842b078c10a421783c6085a134c1e504d1084e0f182128423078c108420f83c6083a27ec4df09f913de26f84f688ab0f8c22a43f787be0fda1fcc3df07f109c60f2827084d70794135426f83ca09ba136c1e504d92bb60048aec863b079c18e4155837e0552730c6dd1c5d369e3608da68f1b078c3c64d8383ca360a6a4c5411a91397e023846e89f314f42c384df027213e272ec4050a49396e2af856b032d39660ce855708fd395e20184c5088913e635484f89bdb050c6acc5330b1e05846f68d589cab112c2394de1827e37826e8c58d0d463742729c10b012939462f486af0b7a18d2727c143067536b63628dac9c9b1b7471f4e1b8b0e137c09c8e1a9c97100c2924e498f661da240ac65f0f9720543e54e179c2e1b3a067c0cb019e00aa723c57d097e11b2722c593027e067a721c6e10dbe173a3e9c8350fa51f162e7869f0d721b623b7c76f0f8a0f4246fc07311bd1e9e41687a69c831b1c1e341358a7e04d271fc3c5160113ae26e84ea9c7b19147054e3b8c3e274a6f9c53d1be51eae3b587af06751cc63d5800d0ff61cc209ac6ad026938e62f385ce96b301bc0b047c78b260ecc5ac40fd81fa1d463e387508fb720fc3ed4e378dc638d635187029c670bc4471481b83ca206a6f9c4df1be5353626f8d4c9c630b941d383d09c5f1aec389476589be161435687649be71a846f94e2d995211745b3413589be161409a4e2b8b121c123cbc207067504ee4128796825f04ec0974e29830e06e2713c44b0ad938962b484749c4704fc4034e218d8e380a70fc55f0ac20e2a70ec4dd0d2213b270dc6ad09f1386624780dc9c2f189c4184e158dba1b1c1de87128ea7137c3a947b3907a1eca709c4dd07ce13a23d6c83f0f5938462a285a09c1f16340c18de91c1b0cb40c94e078262060c70347f1907e1fc42874e0b8d821b142e74db3837e36cc1df85230e251cfe26f873e9c1304c4703c58d03251f8641287e09c0b1a444034e038dba1c4a700c07102c12036356880c9bff112c24b4df7877e1ba46fb87129a630f0c6984135826a13e20aac17d02a937f6271856c9bf7183c31b415b80e2056a6fcc52f096a165a6fbc5231beb0edc6984df38b0a13e23b8c7c70ee137c62b587029bdf1dac19c87af906a1eba6f6c8010ebf20d43af46bd8d7a1ae42e7412f825e00aa6f5c58d1bd31b8c3814de7877e06cc2b587129bcb050c1d78de09bc706fc6d943bb8b1e05ec2cb87fd107e04fc1d883ba9b670efc69747679b661d9a6f0c5330b1e05ec6e7819e9bbf1b9c37285ce9b4f138c6d344fb89be13ea6eec2cd19dd376e37483c30e3137662c58dd78982112c2374dd58bce19d227ac4df09e9374e0e885a095ab191456a4dd18dba1c0a6e7cd3d02b9373609f8db6812f101c2924095812a003c04b4dcb8dba37262bf87029b8f18246e2c5e70c6d370e03884209b831a6435385ce9b7f16343824db3907e1ff21ddc767033d05561dd81550365358e0a98d62900f14b426e8db2900b20143e2c8070f8936f62a18db583a636d2582c3c1160936ee2c084309b73100c2224db78b260e940bd819e9b6b16042d047eb88461f463f5883d0fa136ce276815d0fd620f43ae4db18dd21aec6d7c3b90e2536b630487109b47137c352864f0b9d1a7e34a869f0b9d3646403876e9b1315fc2d04d658ece20fc3e04d598a66165a0f7c04103dd35362c183ed09ed2c9629b81609647114c6a6477f80ee1dfc41c87389617186430b8524960b1ba4580c6c70e252bde2ea86cd0c4111de0f1861908ed1d8e403876295b3179c31a4ad58bce19da568c0a70ad9271e2f7870290df151c29244718c2a194423882169057192c13548278bce) (ReplayFast.packedGroup 6 0x143dc87b71b0a19840f9800304c50986410864504e61bbc5f38375073216ac3dc87b70f4e1984131825f0016027c1308689091e16a45db4be798d231045edc37917670ccc43dc87b10fa34ca410c1e3042a007c69945ab8b5a16ac1ba83990f721edc3d387830cc20c3c188800b04ba1a24108848f0b52310c5db82071b0116a619982c917650ace186838706b60cac13983c910420acc2d685a918da0dd41cc87b90f4e0c3c08d832d17b516a62d685a904e60f240028d0f1a0e01041bc81f30ee61cd4108831106663292002c5ad0b520dd41cc87b91b0a1e9c0f98005061d20866928d15190201042f281f31ea220823c8c37107321764020878f8f7236140f942b3865609cc15982fb04220f2419683d918560de47aa878f0f2236143dd839917ce343c636803f0bae07ca159c3c906b60acc63c8cf31a0e08a41ba89ac85670de47ab83990f6e198412f82b30586084464a4f5799d231b411489ac9eab098c12f809d05862da27a9c0251c153a862938ea09ea33d441bc837119ad3d46684837519bd1d9e29387669e2f0bfc78b4f4f897e16727a6c6451e9709cc33b4f499dc618d27a3cb4304fa2cfa7a2c299189d3d0e328826a987b089461e4027804e00a47054f41802a005c7054eab8c2a3aaa79fc1bf03093cf624085510b2d148638a87170d8a377a0a8c52102a2054c79e84988aab15543954f3d81aa00aa79dc5bf0b8a1a2279cc5b30d113cde10b86c50c2a1c6279ac58709e93cce1cf867f1a953cc60c1819687170e1c1c5818b04d93cbe29b815c9e5b060c0ca4f2b9a661c12794c55f0ac20e32793c4530055353629d8d4c8e631cc41874f19857230220dbc5bb0c6506160be8194819f3c640678f19036e06d40a981849e4b382c38b4199830205fc041807d005506460c885610331104e25a84129b5f1ba46d74f2381a6045a790c6231e3f1fd43be4f1d830e06d278dc40b01a2126278cc1511a5d3c5e0e783da9a6b191469a4f158b1219c43824f138c4601dc408c73b10213c4624784d49e1f11242404ef182863bc2736c1531cd93c362be8f0c9bcf3a542d085150a2e379a74ac5610abe0efc74a83bf0e25107e3e986cd083d385e2958e1709d93c3626685a29e17170c33b4f099b221ec2783c0c713af275c0d24f058306064a781c17b1cd30ebc0a28dcf1cd13bfe6c287429dfb3bf47808eff19820a545b64f0184ea0a2c1448b709dff09f413f8b829dfb20dc62c8b510506312a41bc837169e0a3c6274ccd84ea0a341448cd8929f09f41408cec906f09e413b8b54906304740ab482f99e22e3c1418ccc8fe315bc71144158a62253a208c4dd08221fa43f786270fe2176c418815f082a1b3a27fc13f1b9e3912277c04b1b51104e0388d588823137427f84ef0826057c3ad85db0fe220dc20844138826106c3f8882f0d9d3bee0a281431225253e2958537129d10a621b84290a493be6306860b0a4929e62b784ec928b149c29685291289254e4a9853314f13b8e2f48ee29def12f42374ef58bca1dde3bb81ec9de7050c0ae44eb87ce13aa778c13f12f93bbe17d82ae951f2a3c3cd4eed89960452775c1831d851d9e3b38ed49dd311240638e8291bf01bc46f4ee79a7a3a7a772c0a300551ca605187289dc7179c3804ee1891e135a76bc65104d938de1b883988e4f192c393458f93a2074c2c749d79d02120a2c7c9d11dae38542c7491d8b1a38da2c7c92113ba276c6e8891d1dbe3b242c686dd0e0a17bc0e781bf0d3a25ac09f856f09ba163c471886d10e227344f189cf13921acc74f83bb0ed6128425984ad0e5627544eb83ff08963afc24b4edf9d92163436e87050bde060c1dc8d4b071a380c32281e50a36382c76ec3e30ad93b6e03584409daf3b5c76c441188221b3a76cc9dd13ca1c6c4f14ed786be274276ac56f0b2d3b4e3048dde9da30ecc767c0bd03453b366ef87109d970ec40d04e3d9d921b742c687050bde380c71e87149d931b7440c4ec78bde3b1632285ce9d3b004474e4315862a3b0e374838a9d3b162c0ff49d9817e3a74240491d9d86247429989d89d8714b4293891e9d8301bc6f64ebf8d0e1a142e74ebd8be20fe23b8c7110e2619fc1cf87710905156636d85588ee31f8c3b881a09d77037c0d04eb98bea0fd275bc51f08893ad620184968d731ae43464eb38ad211ca23ec40108f93ac6068802a9d5f162c6ec844b1d5b0fec2f884729d57018410b4ea98ece165a753c6dd1d4b1aec388462f8c5e173a61ac3e71a4d17e62fc8da8980712cc2cb4bf3986a300c10f8bf290071f844014ea19d4213b2751c4eb1d43189c3ff85969d3f0ebc0bd8e689d3b155c0ce4e9b8806135241ec53910791fae1f385750fd613aa74cc58d032920ce3af88329d2f16040ca4e958a4606ca749c5410b413a462b384749d1f0834364861a9d1b1b743824e8b87ca01ac22146c383061b8c3614e8980ae023a743c3c31d0b1ba43894e7183061ba47384e838e261c441cf867f03461204740c7e10ed9025e02f80968d871c14381856d0bde192433b43178d860c5c34647d188461f4427448338ed61f7c4194e7f8b0239ca73ec53b1c35193e327849308a939ee20184989cf3050c0b04e778bde19d273ac44d0ad939ce2a1859c9caf022c2a386311cad39c638884870ad939be2a18dd38b02374a736c1510055))) (q (ReplayFast.packedGroup 6 0x30f6197819698771ff4615c5271da914360988190866f18546d04335866e143419a4c058a8e152c049416382c620c25fac03b07ba36340584be78c960a7c40e4bdb8bfe2f6a547c09d151d2f6e2ec8f21176d097e322861504bd2ede01c8aea976710bc3c54a8f8c860adc17a8a8f03b92d7602a8b5c97230bd46cf80b296bb181415c82f51b26082a5a9c7cf0e792c360e5819095e71004254847e8693148c38887130c2a0d2410b4a5b94b629642548a6494b712942578a5a95cf191433946a18a7a161435084f495cb10d42f5804707f521ee2f385ef0db1047e08f80a1005521ce2c5819690cb2e0c62c829919d916a6157826a8733011c2f5843507f10e2e32585f3054219da002c6dd1b7e16341ae8004862304cc27b4005800a1b7438183111c7a380c362851f0a2a398476f83990e2a36cc1ef801707c6171401285b7003e19dc195835b15b20e2c17f808d0d12035c22184d909310e2e2e2802504e20a92002c6dd062238f470185b70e2a19c40028edf0715001636e8703065619c41888e3d1c0600a400286c11c2a21942d48edf0639219618888711c790c4600281e703c20794188886490d716142c48da8862321a478b8e030d8a398417d8f49062121a60f281e1054921962d4886c8f1f0a944ce4311800a07940f3838703c2078c432878f189a31946338c3f05860c44439478f802a078c0f3801d0f1e0d74046485f8be217d4380485d90ba08a4111822d15c9217642e822b043e2bc242ecc3d15cd20866318295171d1eee3dd8c6f17320a2c67547bb8f762e2c1448b5c8f770a541478c5e8f73162433587048f4f2b7c602821d17e91e464ce8e3b13c51e3e3c7822b043e2bca3c7cc9f043a2c323bcc04301251dde24c86888b5316a43bb8ccf052a2dba3bbc27d04fe2e422d4cc4d18ca0a0c5a945a78a3e1454262843c8b1f163c636827f172d163e141827d16b50de666a8b77052a314a090c12106390dce1b9837916e20a045aa4379850e3d121b9cb9b18e209fc66c433386660a0c14a8c5486672dec13e8b5e8623319c1b98c4c80830a1c68b4005800a1b7438a81ed0c8a01040f28edf04de009471e4041861a0e1c020888b1d920c341c386dd0e2a380c0f6864500821aac4448e0a80831b7438a81ed0c8a01040028e031c2a0dbc19982b307163cdc18843338b6e16e471e43118b5232241b88c8680831b746df8e030d8a398439a835b1c06001436e87150c8a09840208333061a3854188838706f23d4450743798666283c1bc8371189e087c4d4430f843e088c62c4041808207b418786dd0e2a1914002830d1c061b1473083110b1e3d041ad85a68b57069c2d6458f9dc617cc2c7430f8dba1c543228005061a1bbc1e483110b563b8c2f985f1061e337a2d5ce030dba1c54322830d070e001436286c11cc219dc2d58f510e6b0d6c56c45ad8142035a2d5c86910d634d22d3cf490406163e66f8c7b04fa34221c5c1e50ca23d4c13741ed8dba36fa020c6dd1b7e01040028e030dba1c5432281ed07160c04130899d043e0f645f8439983a636220f6c6dd0e2a0c3400280410c8a0c440f68e0307160c041308c6918a20a0c5ab438b808200141ad830486230e2c7a142b3803a007c70541ed83da0976668827f172507b614a827d16e50106002830d0dba1c5470183c907b60d6c1ae81ed0c8a098412e899d07163d0c0208cc318b609f467240418082314413b8c6884c317cc7a0820283db1c1438085850656163c0f6826118fa0a44634426185120a3468541ed98b633dc14b8ce480830a241458b92800b380c36286c10dba1c547308e150dde0f24139858d0e0a1c0c322866d0ce21ab47a08da906560d6c56c800503ca0a7c699804111060ccc0f6886704bb087c1118c5a83db33d463d8d091a42086c77a40419c2a380c36086c50dba1634382835b1042398456c8703065619b433886ad0e2a19147a08da904e61bbc1e481ed195e32d46538c49008217943c78e3683db1b742c687030e0a001414f832d1c061b1436081e51a6638541ad8821065609cc37783c903da310c62083711dbe222a0f6c1ed0ef21eec1ce8c8f0452219a0f6c5d903e607b401e803904522ce2002ce151c061b0436286dd0b1a1c141ad88211cc22b64381832b0cda19c435687150c8a3d046d482730dde0f24002825d191a32246438c3b0f22322a12ec30d070e1c1413986ef04ba09846288cd10bb2087c3bb4261866621ec1b88c4f043e217442f8d3284bb0c341c38cdf1ea22eca002c30d070e385470186c10d8a1b742c6870506b620847308ad90e060cac33686710d5a1c543228f411b5209cc28f85150dde0f2412e843d056609845ed8005061f0c4463d400597b609cc377839906ea00141878c76873318145ed827317ce0e642ec821f0efa1fd468284170c45098613085a70b530dd41bc8ca08b4f169c002830f188900162ec80048b4f328c187c4171461098665a8ca7061e312212ec30d070e208432282730dde098412e8f5110f60c441998cb5061e329a188cd091a420c3e2f2800484bb176400283990ee6198439a825d06f2328410f85a7179a097e247868884bb097c2d68311061e002c12e8689091e16a4199821f0b4e2f322d4cca105922eea1ccc5d903e607b4020821f1945097e131825f013e1a242478bcd05862eea002c3750732) (q (ReplayFast.packedGroup 6 0x163474c86711d6540e66c485151c0540de1108c649f033ddc7c0503583ce07941c3485f90be36a2819c4cb023140c609c8d429e373c6c05b4797828a0ecc3cb47c78be217bc27a47ab828a0ecc3e382070f5540be2f88674a05b16ec33a502b946212a451a502983063d9272fc58b0ad2397c6ab50278ad20652812c5c70ce9408e09f8d3f0339408609f8145126d3ab6756846e86f70c341bd501f9afe03ea80ec2e901f53df622584c108e50bae1758f7d11b1406e18381f50611406603080d69fa70f9c7e9847d894611f270ec5771c39405e52c861f13653aee75d87c0a02b251c4a684ab118d404e24585249bf312946fc50118752283a7e9cfd31cb9403e1f38e5ca00711248014e5d8a5615d427446c98d923972806c2f11375402e2f883f4a013163479850078dba0f1c3894927817a249a7fbc6ab0d3a173a493c0bf124d3fa66d686328fe715047f443f98f163fdc1fc44558caa1152284c0bf089215e42c9817b074a1b6c0d085070ed214243f950059a1e117c5cb5003894e11fa800c51b0e213ffe2c081d11e593ff62d886889ff7150420184c3087d3fe60fa836c9fef17c41534ff58e9a03e27f9c1d103213fc61a683c68a0f164c2834fef8d8e1c42283c449017e129c740819d0a0e3fb63f987689fd7131c78d4fe9898616727f3c5e70c653f96224807a9fc7076c029877e9fc3280417289ba9fbf1b1438c4fdd8ad2065a7edc4c51a9d3f666a28fbb1faf06042b64fd5811611127e9c7e10fd93f4608c848f02213f3e03981609f9b16dc2df86349f6b16c47da4fcb8b6e16fc3194fc99df218ca7e3c5b90b8218d27e2c05701ad17e602685f89f87217c1fa4f499b5a3d227e0c5ef1da13efe21d86389f7b083c108806516153eee05482709e1716d47854fb98c9609ba7c7c3b91f1e168270ec52b1c393ede0c186e907193ed62dd8672880f101c04084429f67015c0464fb18b66170c3574faf87a61c4a7d4c52b0a6e25427d0cfa91f411d4e2c3832b0ea53eb636387169f571b9c1374fa98b6a170c33945598b2615627d3c68f1d413ac60668eb09f4b09941c64f87894e3a0a3a9c7531f0d3e8e06f83c09f4317bc3574ee79dce3c027cfc5870ad93e761dc83da89fb161c27e4f9b8772352a7ccc1cf03213e5e0358d589d9f04fc7674f95894a29227c9c3e50c3a3b6a7c8c881110600aa74dc4431d3611027c7c5151d093e3620184529013016c04840fd901212cc07e449b8936127c20184d89bdf0f041d98dee9ae31ba46b8838c9f170e5449c4f8982622c327c3c78b09f93e1625788fa9f0702f40d04f819aae3a621bec25b06f91c1e32b868f0e0d3dfe007801101ad36e62a084c31b713df617582ef13393a0622480bf033a3a0423f4b25874a04fc69a8d3d16493dee29c8e1a9ef331844a78cca9eef04dc0c84f75830206527b9c3e109c214925c7cad90bce33ca59ccb8f09ce2ce27aacce719e2139c5f1407b89ba15d43f9407980f2000403d455982f6156273dc4c51cf513ae2ba84ea823b054c08e802a98ef078c63b4b5d84462d72780c53716b11fae29487ea9073179c41c482b83ca20aa460c53711813b463258f549d4315bc750494f84ea253a4a9c41512a520de780883687830514768431587820c5273cc5371cf135be2c08d6e89e717d42794f718c122b627a7c57d1e9d0d26032834882c701640b141ef814609a20ecc1d903dd3c9e14f88169d47149c2b78ea28387052c0e14e118b023db2317c5390c5d379e0e68e10838f071c6f34e738afe39ca6b1c1bd1ac5127618d8da68817127424d840b1e4d070e0e18df49edf137c2c3864f8ada02943274f6d83a2167a41ac4491069230635986ce912b0f7c2c3813909ed224e44a871f0e36224a44ac8950e4223027b5c4e107c2152c35d85249ed3022c2684f678d461c027b2c58b03293d8e17f82ae9ec316346f8cdf103293b0e44d865910e1391e0c183b91d850c462c3831098930f7c1f18e468af714e42bd84f4960f0f7c1f1847495f30914101485d8ad61c12409c54d0a49163e42e8b07102631241138af886f3163c1bc4f5f80de3562597c0bd165d3d760f48373052e0cca7acc3830ad93d4e3638f588a7f16341f184e11ea50c4629f83109eb71b741f184e1192f163462fc17d0ad902261ef83e10112152421f4b0790ba2c1c62f821d192d3d660a785248ecf1d9c0cf4f578b1a3d4a7aac29f0ced3d4e37181830ad93d46351881888a7033422984989e8b2b9c33986470e2118be2bd84f689e713cc1fd462b8c5618ba79bc6090c9a173a708c5811c213c5e233878a9deb003c00880e09dab194440e4d9f84d209ac0088d9e9c7b079c0f2838e86271a342e741db83b60c4a397c72f03e138ee02d808c9c6f16ec1364dbf9e3e18826d9c1e504de17140154d9f8b66080a6c9c10301b9363619f8d818c1e084269ac17b1c8934862f6824d008a080a684c07719ef1cec3bd4cf38b7619da672c32b0e052a3e13c8a8e99bf183c10a4ccf8c2a0842661c061041d32d602d8212995f016c1074c9f80b63236307821299170394057407581ca014403a4c899b36313263ec72f189931ee633877a98f30ca40cb4c778426007c2e74c678e8a02ba632c0531889314e2ff8622989b01541698c448cbb18fc37b865c988b181c1054c438cd2173a61fc0a31a89) (ReplayFast.packedGroup 6 0x37bc4f1847307ca19bc34786f51d7e0dec6d34d4d9876275c2a88d7b1a9a12b45394d4d81be1ff47338d4d14fd35ee09f8d7a9877275c2a88c3b1c7a037c3fe8e670ae62a1a71ecb33140d35ee0bd8d7b033930ee25a8a6093af0fbc2a88a3c88db396c40c43ef8aa20fbc0e4846d06ca2422236c18308da1b8c71e83ef0b16154429f87b90e0a199470587110cfe275c79e836514e52096256905b187511b61f781c920c2242c830855107de072c82f86bb0a96162c0c186e91dba41942258e2709be138c8318a7d160a289c45d8a090ade3afc1e0887b01be1ff44128c2b14c612842365065a0c215441f781cb20be1aec37490630cfe275c53a50638dd23a92830c71f20c20fbc0e481cb11ed418638f85730aa20fbc0e5905f0d76152c2c581830dd23b745828ea5142627d4447867f0782275c06f8a490ffa112c3428687104a37f4521887b097a11b282fca870e3e29524ebc713073e02fc25684810a0a1404741855713ad417611e8308a0b712b46d1493d830621ca401c0c709011fc61498b5487df066c2ca88030792075c2c585511e6224f409183ef0e3e416c82e87f112ba24744ad47f1875204fc299815d0fe21d6c34780df1bd6068c53a80c7141141765828a25123a289a82dca7d123a29ea1f7c58b1e6204dc49e83ef0d9e3aba824ca1d018e27aa6e7c0c72091200e2a8905b039e162c79881230dd2295435d8ea51d0a0e7c1f78941100627d21f7c58b1e6204dc0c186e91c7a24f476e8dd908961a14757868707de37f2401c533027e29240638dcf034511fe401847ea0b7060c2c585950336075c37483b91b5e3e6c1c6851b0d8a19442b6844b0d113bae7758c2aa08b411452150598982045253fc5730ade29fa82bc0731bd9415600f802507c2035c24c4da38fb6037c05f81a30342142c6d15053827e068a12cc2590cfe0b5a828c1232011412e09b81968e0f397438384609f1b13147c650498756068a506c3b11419411e33882aca08319ac75f4edd89c23b7207cc2ef01f13e467c88a429f4711d4192844b09ad3e4625a88f69e5f04fc7974f838ade13a27a0c2ef13993cce2568a1c9d97159c2af847287db112c25e83ec9cbf048c7504e258b1638924eccd510c65120e05f89d90a16120a601ce5f032d2cce0bd8eca8d9f112c25e8eb48aa314c439086cf0aa2163459988f70dba300c0c18deb160a1c142f78a131e66291c2b884b30b2e1ff406f83c113e93cce5828a13028a1b7444788910cca382c388867f1e66292479ec44b0d0e37f2601c5510e422ccc36e86cf11ee14c4516817b1806291c2b884b30b2e1ff406f90470d8e1c4c1cf8f8313e9300e3678721166623dc2a88f3d149212b46014f3d945a23dc0bd86dd111e22442c687050f722f1433289d11c161c44389867f073e27d405e83e904b62bca601c6dd111e22442c68531017e120436086c51a6e1c125e2c44b0b1a19c4382870108e612f46014b338aa2228e1ea8004804f3b7c36e858d0e0a19c440b86650336037476485ef017e120428d80270ada0f8c2318e0b178a2f44599828310d9009e36e858d0e0a199476485ef004e0acc7a08005073e38540ba81811f2205143b38d3b114a228c7054eeb9f461ff26f7c3b12095300e2b585672082065a579c1a105b204ec3b644818e221c4c33f839f1e7a06842a985570b2e200c24045518d9e1c8438d8a571216072c4ae813f0aa228fc6d783b9160a1ac47758a27061a37bc50445518e361c8452b81cb12ba1b3c485853120a2037c3fe855114da15c460145518e361c8452b81cb12ba1b3c485817b0aa229d4828876b0ebe04fc2988af32092380453150519a6a0ec45045049889605ec25e83ed14fa41245044af38e361b3c485872114ae072c4ae817b0aa229d409f84b514c6354405d819d0ed61d7c780835b1385154609f871b0a6212b405f819d0eda037c3f087fd1856165c53e85510ae22bcc5368d4d14c537f62e784471bf93cce25680bf1e663cf43fe819d209f154c2cb4f33817e037c3ed81a31e662762826c6c7077a1c5a1f6c58b07da11ba825c2e304b60b626a6c1391a993cf63b680df0fc21ff479e504987621d9a236c3ef08d93b2e05e8eca8d9f1c8438d81cf0d9e295a515c587127b04e479846cf9456073c0e487210d9e250452386dd127a2034526493d827e15bc49e8deb20121a3c7c9c123100d24f62b787210dba284c2989047145a1da40bd83af0c4e1d9c25090488d9f34ec36e85711456073c0e48721149a250409f88190d1e201c09190090e42284c3598941027e29342989047145a1da43b5817b075e189c3fc875f127a1d9c72e86cf02c2290c2508f929457073c390871b1456295a1f2c58b07c928ae36e880d0392073c51586c70dba1c4c1cf8b050e4214c45268941145a27d4523856f1a6a0eec3b484a10c4e41262c688190d1e0f9627484ed07ca048c7eecfdd08dd28ae0e787210e36295c58286c7039e072439086dd0e22206434e86ab2092250249ec5710a6212bc2cb87fd0ffe037c313900f127a34d451550498ae222444478a2d13ea3afc7ca83ba96432c84640821d196d411e5098e9f145941162548a48a08717c46d44d399b5a3f9c69c86fea08311d4279c04b09e5207e28984988fef1fdc3c347fb8ff6207a757c4c11d5d40fe0398b24a07b05141d481a2a077)))) (q (q (ReplayFast.packedGroup 6 0x163406a897b1f1224cc2cf8a23085223c40e788811106287c2b78c33142e01fc50c8f811eee3b2476f86dd0e0a006c2f7869d141e27ac1dd84a1094a28740688ebf081501fe2c6842911e2073c44088830fa23d942658a0f0ad2060403f903b08de0c044e68d8b13d609a412d8beb181e0a545a14c33943e16342cf8a23085223c40e7840f186628647b281910ad23ddc0918ead1d9212847d34c338b3e288c21488f1039e0f9c25790811d45167e21488f1039e36f42c0859f144a285c8078a271e1a40bc50c8fc3143e0d6c1f389a90c72187c619500f885223c40e785810b3e285c6de8a2501aa25ec7c781b5141e287c7868d6f09ba15dc3488a19143a403c22485590fd110a62148f3386be2892214c0d512f63e244998429073e0ee45078d350ed61d7c09f8f0106b626a2736c123032134be0e983da885310a40028a2688533e2449980e306be289482d858103a6168c2d08e930a22145428b8a1706b601c44d48429012a071e30f8ade836b074c41e40d5837e0efc69781b5038e288c7c489331f22287c1ad856f13523ddc09e88811106033c73688f101aa3ccc7af50918a8e392a6b3c721142513ae2b4856109960fc4237442187ce12bc27587ed0fde1f542ed8d670841423e2a384449bdf162c8138474871b16346f74187830e1ba41e1838ca0f3181c32182c720f142361288636a117335c65382c517a542268448c47044a2c82844c1e904562c82399c73304152b3e01a8ace9fbf08446678fdea10f179c339502d895e30aa2aac76d0fc21dac2c98401018e155424242db85ce0b6a4bbca550e36295a4b8cd830c962b44137496f940e0ba448443a3917e0bb638e88b685d70bac4e889af05da23da1d0cfb1074225dc1d1896e87430e841d38970a023106c5fa414d829a20ea7d8c3a5202127be2d8902c93d33ec473b497393de25cc1d789e8a10b1a8c6e5508380e22c92840c1231a8541fe58286531e861c42437c60b1df2109c1fd853d0c711afe31b86350d7e21ba4a7d07f199a253c660507f98b231c413d8c4e9a7f01bc2968d3f1a690c76009831c9e931b747a4507d8ad6065283dcae915fe09fc5664fa5805602dc7d244bd87ce12f26c9c5cf0c6a111c34c831b0d7105ce0d58d9282cf05cc0b38524808705b4021824f02023eca794c5df05322eda341c2bb0d05143e20085370a1e176c04241b18dba16340be81c11b12144428a85170e22193c0d841b3837a358c7c0411d830e06cc0da8137023a06540518f289e7f1acc3d54f0788023c1a74ac1bf1d2a3cfa1bec6db072a0df273ace750b9d361e2c08d869e3316042a18d878382168263ec1c11b11317e271852490bb163442e4c1d8ce23d9a5fdc6dd0b1a2bbc38a851b0d8e317c1e34bb18a861aec36c4a058d761c5a4fcc60f1b4127de2f583fa9127116420c83dc8cc715142d241f3807a07ca214c4290c711976345811b0cc50d1628b8345042919062dd863688ef1c7c4ee414f829e152436441f38bbe07ca131c09d0c82098a10ac477042a019429241f3852e19746c381f2911b224c44688b30e3a22c24f9c9f913ee280c38e89f293ef1c7c38d89f693f3282c502872113f12eb663e81f097532ea460e8f1917612ea65d482c105a62fea5d4cbad05762ea267bc019002202425a7cc1904362ff21b9c01900220232199c37306660a6c1428b4e886f1b5c21b86388f4b00d467b8076813f027c3d280c90e961e4a83cc20b000e077283bc0c71c0305140d140858a6a380203fc119022e06540c8808500fe047a83ac5710966399a839c3bf00093fd60de81b0837305f40dc419d817e06747fa507183921432094c11b025141be8368e9b09b110162028442a0db151c2a184d888a3114424f506b91da0bc44fa5069a0ca26ea833cfb515b141964e0871b1385418638d899899ef33dc0ec505f814609c282dc71b1445413e1e181871d0a352c2918ed503712d4e5a983dc834b05ec0a283af034940be0e8883c9f77014401780e500ed1f262eb81db07ba1f243c047f182de0232146c28d0fe13e460df817d0b0e04e40c942db840e0b6a7c1c61505fe0c0476b8b5f8032084a5a8c09b0165219602a82b9041506d60be81b4851b0a34432828905162e6a432c28d171a0a54432428d852e0a641468b828fe32d7c3f88b51053621923f8c2910fe12d7e6308b5f051e31c2329c65304d53cf62c686e30e0938f60be81bd1d3137be72d87049af712cc75483c09a9b1acc3cb47198d8e1c6261dcb050d8e09c4329871094ff1ba4388465586fe35122d6cf9114a1141632a826c890718b43148dde87db068c0d08505209d06763ed80df0905009e0718595033605640eb8027033a0f54730401d803a008c06b419d82b20fb2013c159004e067436e85950336038c0eb858b000a1ee43828665089616b438886870e06154434e88b5116e173a2d6c5150a46146c28f82b30e1e1c2c2d6849e804f154453984ad02b206742ca819b01c6075c29980269073151c41c4a798a4e29e24ebc5271f051f460e7902889d714a427547b38caa3eea208c53508211b0e2c686c2897b14a43e843ed833a066c2ca80e306be075a1bdd02f08dd0676299813f0336038c2c5855113ae05ec61d8d4d08960fb46a886cf097a29fc05d867f033a41543b4876d0f66189c09d8a87116a29ec50386db0762) (q (ReplayFast.packedGroup 6 0x37c442dc8a50d2222fa429c71b117d1f5e42c83a31bc6148c1df8f3b0e2d1a862c08e928c5f15247a9457b916e1c8445743a3912201ec1b783e30b8a16fc3448bfb074513f609c84fc8ab318bc197857a8a0f14e444a433382f604fc740407b86be01ec44843118ffa165a0abc0d51eba0cca09ec4a30279022609f850680f701ec044885082971aec0ab40899bce022209ec57909ba0f9c29485590fae1fa423086f309d10226457814b0d421c7c1b7808910b6152c1e484e107c21aec7a990068113052c350871f074a05ec04483110ece04f47b54089913e128425484ad11320224425431187c213842a58f530d760f241b783df200e0c4445346a180f621420a5c71f00f63d6c429814b1ed501ee350871f00f63d6c45f46a180f63c64457450987be229435088be80f7216469c871f113e22bc6e6876b0ebe1da40bd86db0b22150c6e98d53089201ec2844d53909634bc44d8d491131142628484f91205165e25285969a73374445f4d2f827e021263ec58103063b725accb051d0e055a5a5c1d313a52b7e2b18524903b192c40e4a258afe167250bc1ab1f8927fe33c86450cea16c42f88dd90d11279e5128b4a93c70cac36c49e1895227fa4efcae9044231024edc6dd1a710c5e34e831693ab06f47b249d38b023e3a4e8c3e71b8520ce0698ff482b714d40ad44ab817e12ac200813f106602124e7c5411b69272e28a871083ab131c0ea49c98c8a3ff4416496b838227aa490c1ab01b91e8e36f87a31e15238e0de83c691bf15c46bd441f883e1f7a0abc01f0052055c7b9486d876641da23bc4cb08e5073635d8a051da61c4a06ac1cd06be27441b288df08ee27242a1886d133a39fc6e98d870942248406a896b11c601bc05e8a17078126a66478bc7058a3302492cccf13523ef223bc925039a0d7c23b89d092db184c24a868892d305ec27f49259ba20732491c33f199d247e02583f691bf0d440e647eb82862d623c8c7971e120f020e6c79118fa1e440e68ed8869f084466786c515dd0736764858d20e627240e68e0d02ea278c1a7886d133a01fc79f896a8f230d3c43687910792379c1b64791839a21b44ce89d11bce16046da8e930b4610dc3c887eb1e1a025449088df15bd1fae41e89db0b023a4c4e987910b46379c4ce892113aa01cc3f54871865a06423f5c4a11cda1faa0e6c871039a074c4e841cd90e20d3c43683c9039a0db2438c871123e24944518c7c923f354c4e881cb12461c6c48f4925924a279c0e589d091c312cc760487193c621c4436834f02b20db41ea80050e3615440df896c90e30564436834f06da0f641ea899d1a5e073c0df89df139623844b4853702861acc5ac89c90eb61eb43cb434f8696278c4e8872110e221b44ce834f13ca27744f08921139e0cfc1e28dcb1e920c0c4b5832b0b1e01ac5924d659d760f424f2c58d1b2e37aa438c871069627424f0ce2110e3279438e89e290db0d8c43689e306b6274438e89e490db27842bf8d671c061b7436287150e0a191443688711fee20624f0c9dd1ace2784730835b1aca27424f0c3631bf6277c4f0871d1afd37ee1b18dfb13ce35fa6fdc71f1aff0d6c4e8447788ee27926b3c35b06c6359c1a689d113c61c746bf83c713ca16046e58d97865a3cc2287c5910a1d35fe38e81c113d627926b3c36318fb31f44e84d658e42278a402c3d1100a30aa6a9c71f0e3a277a4f3c9e10e42279a2cbc5710b2d31f64f1872113b930ce4fa8a010e421c7c5038ea71411286632b8a188e5f1cbc105416980b205a404647cb847a37ea32dc7cb0cb5286650c8b4716860a145a64c158c0a1cca57cc04515f1304e0238ebc97d7147c36c48f988b603cc47c4b3396662fac14a8c0e96670a0c13f8bee944f0ca40c84a2598260a0c6124a19943230541418c2694330a6c1438c0e941f09cc33c403f89ce00fc32e49d78a82130c6a98eb4939b0e943b78e9e9353158c752497b8c4e275a18bc6df062d24ce35d8e8491e31aec74346638b0a15b20eac1d50cc5220e77c863691032ccc2598ea888530a4c58b407f88521aec512807f142603546f38c3281ab10a428a80d5144e22044bd8c7d1431220603f8a13126626a447884290d821b1406a8a270dba146c2c68881110620643828ff71a66288c4e68f41141e3ec41c88d3f87a235946e64a238b1a060c6cb8f3c935310a428a80d5144e26a451181d11b1130ce3908a22943f06f47914a1d82463782214c4291433288c4d4c9a9144a03546e88a26935301fc6b344298852379c499442981aa289c21489a912f627ae2c68184935310a406a8a2700fe066c81c8e0f078d10a606a8a2708521a8c512869d0d5601fc4408883038225ec09f86dd1c060e7c3888ebf078e41240d1876b0ebe4144797442981aa372c51340d580fe284c06a871d14490eee09c873e81ab26a406a842911e103561dd8a0f00fe284c38f871d01aa288c51281c1039a39fc35d897b1266128474289eb027e01bc1cf80bd0346285e6bf901c877701fc50980d5142e0e941dd897a942f035403f8a13142e0eee0e083ba942f10a4478807f142625ec38f871d144628946f384f91266287c2cf89a986c626a22cfc13f1a7d10a606a807f142607441ddc71f1445035603f8a130e3e1c745118dbb144901fe03f8a270b3e288c38d8f3280ff10a447881cf2062) (ReplayFast.packedGroup 6 0xcc11581eb0efa1fd43bd873b0e8a176403c8ab102822acc139825f15720aa455f80b300ee01440298a99155a08e419b40b3881e2a4c1e684570166026c54c81071dc10f362078b6d09b10aa6545803300f22ac42ec822b03d61dec39d877d0fea097c55c85ff15ed097e20e807700a2014c54c8aad047236842fe862280f32a2c0198ab304e6089c0f587730efa1dd46cd87f50f36097c55c80f700f22afc24282f5155a0afc55a887d1576176420e8c5280f32a2c12f8ab901ee00cc11381eb0eea1e6c3be87f50ef61f9c39d8ab304e62a2426d82a91576107403c86250e420be2154ca8b04be2ae407b8033044e07ac3bd873b09be18241548d6703c60054556805300ee103c20c89f7156d0aa616e84ba84bf2a2c019822703d61dd43cd82dd156607a412f87df15760f3430484b9153203ac3018aad03c6359c1544603956609cc15c82f48973097c1e6840f0282123c39584d6879b2a2c16e825f0fbe0f3212fca8b0066089c0f5877b0e760b7455981e915562a6454982a901e201dc0298aad17b6097c1e6cabb15160f3455f4141951635c40a084b915761f7c3014bdb956609cc0f48a930552097c5ed8abe8fbf2acc0f48d9705511cae0828a9e8c0735c454580331562089c0f5877b0e761d145598273152603c403b8601800e02ba25ccab10066089c0f5877b0e761dcc6cd84b915562a643008abf090a2ab412089f88c03089c01981eb0ef61cec5558a990c022ab40298d5300ed180612083368973103c5588d5309710f36019822703d61dd43cd87731b362acc1398485079a2ab443e8ab489732ac425c8abf0c1212ec6e283631fcd12ee55981e9055112e6019822703d61dd43cd87731b362acc1398485155a090430782f50582368454c4485857640da0a0c55b0a22167203cc0f7044e00cc2ec841d1556188c31284b900ee01e425d85ff0c06180429b844902821cac3ef84849ae32a2c6c78d710432094411c8abb155a181401981eb0efa1fd42ec855b0a222bdc2ce4d9789be103c20d8ab708ce402a57bc56309c6137c2ad86230c422bdc207841b0d962b0455b85f51d721abc23387049b1f156c28883d90b4135c66b8830883d72acc13981ea9b1b18246b34d718ab614446b84d7b82062a7a559cd7b15651f2620d87c89aff158c28d8fae9af7035414a8a929ae31684087859c9ad70f6454f4d6789c613842f38ec49aa703c45494d3195622acc14481e919970a9406a4c658c8a1a225b6c10f153d2af62b19000955701440758076896f12dc5558285154912de14b827d15790e261ee8389096d296623d85ab989a1e143a580c8891b09dc5cd436186c212345b682851705123614d828719810d865c68ccb050633b21a1c4b514b105ce0d5810302e60f5c6328e1909120d0c1e386e914fe146c24685ab0ada16641b04c4784020ab2246c1ab07ae1234081836183ae0d84184448d83560f5c1a1810318ca38641e38a7f0a3605cc2cc8183188d0d5626f8f9e8687040c0d58c651c323fbc1eb810306860c2206bc01f004a035a1a1c17318ca12341a181ab020631941eb859b06aa075a56fc5291c250d0e1a0834315bd33ee0519018996f162c7564c818a3e1c3c24b4c7d8e3a2982632c10303560f5c63281d706c21a4a632c17307ae040c0d58581061216742888d6b09261c342b681831fe123e620c88f8948b29141f38a4e988f017c0318d6b188d31761288308989316047984c478e1612242ce4c179fde0f1a604c57d0afe2b9a0eec643058e31946c781dc870b0e147ac4b3996722e1a5fdcebf1d4d225625f83df07c622525fcc89110f20ba442543458a460d1204fc2cd013d25ce1d089728f9300d43e44075805e01d250bc5371de517860518a16807f178401f48e18ae223825dec6c720fd224e2ee889280470094011472785421c9a5d4c6451ba92b3e0e78f76916701ac567487d8482363222ac3e310f902a605484548a0b02a428248a7989201ea383c5750e0d22863288fd8913f14dc27f4887837a045a442c18b1ae1008e0118e9c90fb415403d475382721d4a384c1bd03210a3614682af01a90f361e68708807b176401e8f2103d521d643a887d18ba088c640487d843e086c67d4875996e32541148c468cb7129448043eb8bba196c1f5486790ce302415b8bf890cf0aec1588c1690c301fc10389c290a734c42918dda87470edc0698f1c8343031c1d581a08297219c459407b829601ec453885280f722bc1d1807a90ab1454577407b80f6222a297c1bf1bed13de27a832f09ed052e297807b0296228442a414b910e0e8c0a588b7110e01ec6de8884829701ec4458b05110e01ec0a583a310f9052e0a5807b114221d20a5c01f0b7e085c012852f01c20ea41e488b7110e150c03d889f018e22841e38bbd040e21841b5814a91430e8c443c8a1115d14be45088b700f614bc78c88868a5f23c445b43118a5e11f43ed8310914322dc45088a780f614fc44548a19142224438f88be914301ec6d8888a912b15f423743a38dd231f203dc07b074622da433c69111411f5e83e87108747219c1d18853115d0e8e43387d703360e8c2e280250b7e007c45785511c2a001434480e110f2085c1e98ba890cf0e8c0e985811d2622541ad88990c3e219a44ac3a300f6141c0e985811d263f2c44a8871187122562c081d30d1e))) (q (q (ReplayFast.packedGroup 6 0x3fc2f04893806a224a011c019004537f60838e1890df16c4437411da06a0472210c52708410cce25383328f471e8c3804a2380d64222376c6ed1445062e0c5844f1bf937ee38e890a98130bf406a43a387c20f8c1d148838682220a132c6bb0a8621ec6044201855e0aac100826504ce0c4a6fbceb11fb537c629e86d89bc71c7c48540db80c6125406d4ddd888e39d26edc4af20ad375e534871f14d9370e1e48d9795ee29da6c7c07f1402081c4dd4d89893201ea6bfcd990ce9201625788049af70a645a34d719a2a31b410f8ca49ad711442694d678b12375a6a9c4b514c5310e3378c429a631a7424e4cf3897e395266ec26d0022080a666c71519631b9c82f4c6795de199c70547a7978e377466047938f262f1a33ec7a717f90a9e153867c8b8716f42e14c639bbe3a92630cebf01b93176582807e98ab36b42b18ef8989740ac51c4c318a8e1b622e1c5c30d1130466088994985f13346a347718892031c3b8850b1d0512360d0848d0ed130b638f895c98231c7c4cc4bff8e3e28fa37fc57f1d4e1b743518bb10dfe0d8c6e34bf199ca095a5f5c207196117062e085c70d112f6e35d8b8790f63d125bfc49b09a92dee2ae8b6d8ace1c0a5b1c6531d492d262af856708dd0b663ca82d88747127c03d41c5838a0e8a585d04f030d2bde53e871f14992bae2c081c10b4520c6032883095bf02a41c244f78f1613da3c7cefd0f1d208656f882105120a2c5cf4821904233c256fcc7518c60a3c5b14adb998632bc08841418572202c0a04ac180a6181478947338baa1b343994abf99b60b045e040ab8aba15840554abb959e080a55ccce7170e0a0c6624ab795fe336c55ac485190d1e7e5668b9d090a2d9a3a5c74b0f3d09d65f78c0f04ea30624a7c3e107c6125c03d467d81aa253c33e8ab504ee0a4462a4ab598c20a14625467d929e333414b8f7884f709ec06a4319863219f2559cfab0e0926762898bea905f09b40538e988dbf15d456f469b902e194c38245918b0a1b7c34d8702891b16447f24361905e0d845cf827919b90d86147827716fd09ee1b0827b133a09e4246499d84f633641478b7a84f70a44149827b16e1218615c8c868cc7137c331482b87ce12bc75145f7941a26721c3c5f707720f6c17d83868bef035476f83b90bee30bc4158727077230445a48283183d20ae1dc8bf116920a5460f45f787722aca1c3cdaf0d8a2c147cd83b90dd23f7c5ff85f718220e1c06a8a19185e1914415826117e120ae13f8b48870f2c141dc8861183e0e1c37a8323186117de6d7851f160a3e6c1dc8bff1dbe36c43288d5d0bee20ac430829f183e1bdc617482b860a3b5c7c684530c72131c08687a7155517de14e89570e4e0c146168c2f105635cc2fb8c3095672d2414d8c1e90c30bec002886114111e9e3d3821f044a2b6a42ac8551b11272e4e58fbc936b237c4da4ab1961632d2556c139032128361af83d305f62834555c9bb000a4192506c2fb07a60d7448c834b00fe050c1af883d137200144e18d750aee39b440345838ace1c3424f431b86361a3227ac5830a7a13d24c0c71b135525e6178890892e709b4282826b031615b21d6cedf04d50e861d0897312f20eb41d9898092f328344bc4aa59fee2a7e721881887bb177401d83dc81b7028c06d4a998bb208ac5754a938b6233ca545ca5f07ce29da544c02f1fc519563f38a008627079432a831292a7254c500486b8a7a14922d7c6090e1e1c342f58a89035e16bc7bf80a10ada1cdc4358ae6951317ac21385250c6614f41fd900b1efe06b439b45af80be16ba4abc5ed048e18d24a9c9f50e42281a3f8c58908dd10fe2a3843e8fcf27d438f8a08882b254c20a85270a5a255a3a3cb1b0de62c5a352c74715e917a629e85e90d4a1b62254c4a920ad17a62f585e909e9004e00980908e67015430282b90e651d1e3a38ca68fbf157c2d047cb858a0b346554793991e0b4c677477d854a1dee77e80d486f70dec33c4775960608946754747845631023a2c16f0129197e07382c105e9189631f845f0cbd13860f284e309c21892395c1e509c6138432585f30b9d18963258e388c07088c0a045fd8466248a2f1c4df0a321444821900b008e111226dc4e309c23b1a25dc20101a912e66338792879b011412487f085531f3c3a380b880eb01d403c8aa484bf07d406a41eb81fe3eca0f4c5650ab630f203cc32900f101d654f80751a62093c08480b28283181443240b387b20c2203cc5650ab6065a03ac0b315722a2c0a08a9901da01440198079081e01d468481ea80eb01d454585630a3607a203ccab301662ae45458141153203b4028807504e6158c28d8079156e10643d281e9843a2ab443e871280f301d403c8ab104a218e43698ac10bc6050454c8a8b006617ac3e5908d155a182410e8bad157d050603c8ab11af601d403c8ab118ba01e46bf8ab0816701e45588d6b00ea01e45588251061201e45b68ab080eb01e45588a8b00662aec2ec822b03d61dec3be873b0fea02cc0a0841d00e22ae4549807515322bdc2fe860503d22ab20a0cabb151600cc11581eb0efa1fd42ec825f157205046298abe84bf02cc54580f3152507a611c8da082832aec5458033045607ac3bd873b02822a647dd8a9282832aec05980e302822acc0f485190a22123c78884d70886119c15640b39516) (ReplayFast.packedGroup 6 0x379c2c087f70c7238444e785410b3a3efc5818b831e7e02e464e860b00de25220fcc00919da0a345c180b914d629a438d81ed14d902e622f845d19ce3c4c67440b58da60ca46788be317061bcc1f5403f8c0e082a004c28d007e0022001c0b5000602e201fc425007d036606c865d1b5500fe7bc803f03f20ba60e88f0c83f31fec01f88a71a92162c124827b19e60e3430580eb014607e449080dd03fb05f47b241f983c2352c38a852103f23eaa01fc1ed007e07f40f682e9007e08cc124827b111a11e42c581e10c3607ec0fa832906563cc41dd81ef1b0611d477683fa88f3092c31c8d4906561c0401f438d8b161c041c6870509e63a42203c7211c1d0aae2f6858b160e078475284830b16159c72d8475009204e41fd4009851a00241558581080e374c0e885150fad101e1558de7049201147ac8fb3011a016c3408f528557092420386830555101e1248407084b0ca40c88e5b07aa1c52203cf3f1ef232b2004c28d080e002434182ab1bce39bc40a42ab9e7e3de401fcc9d12ee0b944a94009880e00fc13d828d00120aac1eec1d3144d0aae0048f3f06be26fc82680eb19862c2483440099e7e002447b88d9065625e2004c7fb084a150c6c380eb014633ec00489d701b2018c1ee844280131e2c00484790555109631a842500111fee3fd8de7102b0db41948e5b1fdd1fee0f68cac8ea700bc03b470b973a0aec5b3440786b6101c3858ea5140a157c2b586e9032a06f41ab83c68e1707b4203827b0e16374c0e885810a2a04447968cb10e211c2e146897703ea035417089528c37144c28a861b1d99198627c85f88c6b151c7b98e9b0d7618961fe86d8880f0d8c20344259d4a159c37486e720be126a203c28d03fa09ec312828d03c200fc17489d7015201ec2c085410b3a361c3508de7080e17e421284df0c6a396c0cb87110e2a060c7204635831a15b43738ddf1e4a382c747870b1062186a203c5810a82078420381fb065207fa312c03f051a002423c878b1e7e1892004c78b1af2134c68a8d0f172e345c004841b1ed5189611982ab0c1723dc6fd890885d307b44df897705d2254a01fc28d007e3de412685ed0c6a36b4154c3291cb500fe14682a90d061fdc154828d1ef217b431c86351c22183c30586251e9236b43308e5b007e04e42fc4683839e289a27bc53d0b0e13da340cf3319560ae45eb462595de25da154c28d05520f763a985f885530a343fb83290c4a103c40a83dd0d020d7c14685ed0c6a236430782a88d0303ac07889f9173a2e6c3408b668c4b20541af87f70c7110a60e98190855308845b38ca919460aa422f8073161a230a1f5c45f0076139c1f542ab85562b3458b8b1908522c4457a863f0bba1a0c3fd8624902b20541468f7986523dce72d8ea4902b1fdc14685ed0c7218d430788151ee60cac380803f19393dce2fc842d1abd20567a48cac87bb2b3458b8b1908522c441ee863f08be177440a47f784960a32155c0f1173a2e6c3fb8b6681d703ac56680e715a509ee155827a9ed703c4154442988522b32075c0eb01e22cc27aec0f117353d666f389cf01293d4e83589a09e83281c500871b1411053604880950a960532656d069137e0bc44bb4c9d938626bc38e89c0938b2714504497792ee29425eec78318892c263a38b1504462bd23a3c22d0442329a32ec05f01b100fe32e8b1106560ca418f874716362b5c01f8b088cbb08846548ca3006a17741958329063e32b45ee8c9d09ce1bcc32e4f3f86561c024e2cc3314020d9c38d8a06937f242c482871b12111e660d581d68cc326fc4de871f13890bce57f8b1915ea0ac4179879d0f321e0c330907892f30bc44858de30e3a24145d889789e7723dc173906a9c27384c4d742158c1e1b5c10a49bf8e3a1c844df4abf957e0adc15a8bd693bf277c113821b15e9311615d8c449e670aec1608bba9e4717fc3038ca69e432eb4654444783ca111c7d547f78c7e1fda340c63f0c0e121415d86809e3703ac17a4ed98c8a0a7c40b86e912e537f66fe8ed90c223a1a2fbc25106120f642fb4c9f80a203b4064477984a6327a0b6c16d0ef13aae61f8b051d5531ee40685f8806700cc63d86ea9e2710b43c54f0b9e160d0e25983428cb7196c47f47f7890a1fdc34148119f7620443114af98be60a8c57c4bf5813603a45fa42a980760a4c22f82a907b93c2e7c288fe97eb105c22d85d717e9174e2e9845f20211b461978f60842b1b4410a4c8b8136322a784c3c905ca41aa420c5eb1082065a0f5c04503d53b8631386de9db3123c6ae4ed39fc22942763c905201a2942545ca8b14d10c2e139830a9d8b15fc7464ebd8c961ecc75dcad104e13ad67ba82709d63152c5ed4b878d7641b45c349dd82f63fb232cca830cb2277250cca19184d3aa61458bee9af7309c6bd8bee8cb319645344ea38982112c78d8e269d3b290c1f38a469d0331cc5ce827f19b5395617389ba8cfb19f45064c2998520b1c6074dff8b12130472a90411bfd39d658180e5178d190e32180530c0e0b1c105c20b0d031fdc3404e6d8ad61c42707c71d1505107e0088e0e84133f4c20f847c828f08240a3833a9c7318e46754e1385d22682707c44f1d5922062b88880953325bc52a46838c0e1a0a205c94f081514760838f10868b14741a246eb80662a621eec45f07b90c6e375831a8bc3)) (q (ReplayFast.packedGroup 6 0x10e004820b03da0f4c7a083d903220fac0218bfd183e0b3c5d743eb841600241f58eef03da33c483443eb8416055c16a80d51ae63d0c76a87cb1e820ee45838b0885ab002416a83eb1d4a28142af856b07ae06521f5c15705aa3d9c0f2800918660fac35d8ea5143e29fc2af85670ad61b9c3728cb104e606542ef830909e6042408786a518da11cc66687e7108211622efc2ad0d9608643158815195231046558ca71e52177c7918dbe85ab055c004820b15323bbc0f690691e82413403f82071b0632ac5ae8ca105aa2eea6c1c3d717f92a66105815701aa1f2c6b98f411f3607bc54c4d739e7a163434d4d4b92b634364ae871b12a934161a58cce939741344e547778c2a0cdc6678213077a1b1c03387130ace19343bb4cf387a62232678c3d919a131b66368b1299a32ff456e821d17dd28361eb8a0c999b253c105862d0c52318c656c8bb11561c7c4474c9d8b16065c01185650fc92c3e57f82c3161d230e64e88c298db31b410e8ca495a72c4c56680e915a52f3664e8d1111871074588445988b2344c22c88c285930b245e64c9d882e106458a4b07859e2c1a63acccf042600645828d4488bb32747168c75043e11746384c9d9a3211745cc4c7596aa087c5cc4c2996622eec5e9862117692abe5f78bfd043e309254ec075153a0b145574979984a2b745fe860512f10b261648bbb05862f02164c2cf0592321a5e6cbcd19420b146684c11989e31041628bb497c7346c66b82cd17a50ab61568b6697af0ca41ec8190976f2e745b382c716e12d8e05a88a7910e05cc453483188b2345c4188b9a9187116c5cd481597ae2052133c823041e08441338a7f0b620aca40ac2ad102a2d8c310c6050bb2188478f8bb68d4b230c3524bd7902a087c5b1cd1b05a62f4a5aecd4b19992c265ea8b3105322ed2583cc691a160a645c94adf841e084400c8e3695330ab440a82991a3a0b4c5ea4a1f8e2229fc3294a139a96194c38a49d7a0c62d8a3e5c7cb1951230e461821f044a2ba24bcc5d9045636fc375497795fe2c641668ad2918731bc58a821d194d21ae26f886a914f30a45fe4887914e221c65582c319b5229e6688d0d058e3282446cabd1f5a1c5c28a8fbc910f0b441658c869063116c689481598e60b4c5da47cb96ce0a6462042ad973a0b4c5984157855a055a3d9cd1718da0a645cb4459a00a117422c8b94816b02d46558c87059a2eea05ac0b50f9606661638bd6816b336c1698bc0801300241af80b4801300240cc80b5051a33b40f68b8304f6194440a87b30fcd1fde1f58ebe8fcf375c52347b388be1984673442589e61954103807e816b066400481ed051a33b405a8831084902d6676828d041609ec1258ceb1ae633c41938e47016913de10e8b0282e339d45c1416582e2059429242e58ca235747c68270857b00640088092845302a456f8eba833307b40cc421b8452086c1118c6e845331041148ca6833300240cc827b0ca2205414642019822261a0ccc19904020d8c6de8e6f057a3c2479d42bd9c262362100c199001222341af827b051a0d8c76987e70d760fac27982e505be291c06a82bd09ee0cac10088871492261c25280c717a1080608b81c91282045403585710d761a1c50f8987027e35642578a431cf6159c3d982010e2513de61f86e9187e0cdc582818314263dbc10385f91952329422c8ca2857b0b9432882bd0d121344304854713c50af652384c5091e13dc3c58a43149a0f9c5e782bd05721fdc4918ca2911b06641b1835f1d8e1f9c27982e703e90bc6531871f14bd0ad666a82b1194907d64828de311ed0666004828d04f606640fa8581056a0bc40e88dd31ade06542888515015215ac155c7fb0e2507d683481f9111a1a0c4df419980120a340f0827b055616041ad81f503a2374c6b78191032a3cb4289851700f6398c02481991aae30fc03442ab801209ec14682ab03f2073c124811107b622861dc8c3e85570a344df82ab1e81182e2d88f3885e3327430582f105ce27d2446c2e71e8107d63058a9910c207d41f4486193ea1c7450448318bda20a240ac329100b008c49e82708ff70e1445047f79a0a342c22f8b928faf34445e78b5d194518fe2578d0e8c6b00641364479977a11c223ac0dd1d0e30fa1c6cc2504462ff215ac5811b6a074c2888f2d032a15ac45040f781ee2f041588bba85570b8c12f40f7856a218205cc0f701e22e5a05ac1f51e8500fe6208bb518de1ccc63a400981720a3400480b5007e150c35d82ab13c500fe0f68d4919da00fc1c68e38807f33b46a4803f084b0e34675403f843233b4677863f0bda093411b86331606323c3628dad00a629fc01f827b05a611e205cc0b5051a109405c442d885a0fea212c58b1d4a1aec2b382ab06561b642a3853d0eb211d205cc28d084a082a05ac28d001202e431a8e7f19da33bc31f80b506562ec205ac0b51e26339a31acced1ece18d232ec0451c7518d61af8ea5140a0e7c1f5863506561aec67886d90de6151c29e8a6d1506295c531880514f918d62b585670abe07842f684831bbe1e2c3068ce70c6a125c24f84d9020a065231ac4d119d2296c22c8a6889e726bc4dd871f138511e66588bc687d7224445f871f115d02e6004828d017233ac67681ed071b35cc1958cf0841707b40fcc977080e2a0438f8a8681730024676828d03f2) (ReplayFast.packedGroup 6 0x159c6ef860d093e053430d860d022e11bc0b2804710de0164049414d829a011c26b846e90cf17447538f49043620ea01fc7bb0bde00fc36688209017192c0f28e0b14fe35b2399cbc701d233a22e8c009016a192c14f85d11f3609aa2e8c009016a192c14f8abd1e4e1ba44eb89730b1a07e22bdc64b0af6205a01fc7bb0ba217bc4108733007e323c6778bc700aa26a201fc28b007d03be5c180ef172d1e7e2f78dea8eeb086c6478c590c4233aa399cb8316ce1ccc598448982822cc2054cf57091202a23a3cc5904c22f1c673803903b23bfc5a8464381ea039c5e8461b82162c1a2ddc58b1805169e5548ac305162a5a2bdc6e312e502e62bd85a719d202e458945a781e603d4581457b970602e456642f3808a202a05ac0b51ef2277a111c22305e6323a228c58d061f2afc0c842b38d3e2a7a130cce708b633a2126c58916da1fc205ac9df04c2092400489df016a0984228857b049a3e241598f4101ee16ec18742b3808a17cc10181e115de199c56982b307be01ec2d3809288a309844ef8249016a15ec4ef8261008a00242f981e1040611447a089bf061e3954173906488a341cc22887748af7277c1308045001217cc2bd8249040515ee0fc81e105ef2b4c158c57b1121093613089df0012093456c86391f7e10d47a48dad1692419a130c0b50c360ac4179874701c6190c1e482f704c11d1e321835b0e8d1dd643c8ad28e8f02d4321861b05620bcc4ef81e100122aac4d09069077e1142321c61b016a0ac417981f910761b742c68bf08563323c6608cef1606088c321426185e60ac413042f384460bca30dc0b513be186c3a3824b0ee91d1e00485f303c2086456c86391f9a3d247da852103f20f5481947059e923d02228c0f708a2035c56980d48c37277c125800913be3d240fc90670e0a3d02179c74715e90ac617c82f30f3a1e0c30d8cab19b6346c15881da8e172cec5ca84e7173d186e5478ab485ef114417b879d0f061e7c13c8ab68b7703fc4334451861e2edc13c8b9284c32e0c3858b6681c316346ab81ff1d3205ac3cc40b58012277c2f981e10546229c05a8107129e09841808203001e004429083bf01c21024324844b0ced098656f80b58012277c4538af9054617cc0f083a3016a30cc1808d8b1e8216ec6bb8aef0c360f5c28f82610886044c332845109a1229e4ef80090be6078460f89c7182a0f5c45388790a41102624b8c8108123b3260ac9df138e06441978f611829271e4ef800915f20a8c2f981e1074602d44768f4100ce2bbc4e386651c15307e00482a3060d30160df819093bf277c3be4b93990e0aec66d49e38f3238324efc9df13c630145c98367182b229c7a04b9393be278c17d8b92980b277c4f182fb016a2e4c1b38f40972703546bb8b7f87ae2d3a5b1ca051aee07e24e3cb7f16c616342b389c68f471a543d14b638cee19245bf4b5d91ee2424390890493bf1df44ef8b631341097612e8c6893bf277c3be4b4f96662d1a2ddc5e715b216ec7a4867493bf2d3c1af89de969f277c16a89df0012179c7e38fcd07a61482583cb4f17dd277e4f1877c861f323c66082c719dd086e10d8c8f061e33aa27bc4f713be323a4f1c9e315bf229c6194ad38cda319a55fc19702fa075a4f1c0b5186520ee4d789bb0e422702032c0651b01208e3308f9b209a208a3d3cabf0f4d20c6673841b19d508de11b843b008a202231ac83b15b9019e4188ad280cb183c646806700c9084e2d885b30c6a084a0a7c04500b619740a78090901730144f141718d8e0d3a075c0eb02e11c2e385880b159a12145ce404199aa01045cb4aaf9bfa30fa54cc6dd1e290b0e54c82c316e203cc66a4a999a0e03cc5c94a0d858a2dc24d4c2d31829221e6858173184d20ee5a380e5175d20c60768b9701ca2f42076c0f301da2cc2414cbd1058a335240ac0591075180e15c8d950c0503de07b89a88f271a043c947759e9241a2111c7750446088458a44f793be13dc62c475380a61d4a3e5c3731a89010e02183048e0b17b44148639110e02d436783bf01b91a9635287048d7f2b745a380f318451a962af8e908bfb1a940848aae88e71584759445d96ce2bd40798ca485ab0f64557406580ca1afa167cf2d059d082e1908e468087283455540098086002411c800908e62f5c004804308ba11cc1058f3f0d760b5475285fd0e250b562af85670ad60b540ca420b97ae082a239c45d008600240ab84730f960bfc1a98ade8f970c0c3308a0504cf0cfc13346618c2a31d2239c20b1f0633ca22ec00900860c246828cf288b3413465743eb8bda36921cccaff162e0a1c56640438732010c5eb80088733002402183eb0732162c513810f08e615a4194887287330e641f5820b008600243f386611062043c51343eb8086406c00443999e7e010a16ac10f08e61f9c330883080870e640ab82d50012010c6d88d450d760f647ba855f1f5d0e660ab82d50012010c7b386510f960e642c58f7d0d1218241f582fd0a0a3d0c239810f1e590fae27983eb02121a921ccc04306c600240218f670fce1f2c2798459021a20c41cc845d1ae111660ab82d50012010c7b384f30fce1f2c3528609102a043c6368e2d08b210942f58b0505ca369240ac0431ece334427943eb8b160faa3e5c043001218961b183088bbf41b4312906e87d740a4167cf751a89))))) (q (q (q (ReplayFast.packedGroup 6 0x1914343848f09b625cc07b895310f21e8c5fd408383c201f40218009007e191433882a109aa3c4426c868701ee254c43c86310d3e059203ec6dd001200fc322810500fa1df40a381e5019a19b4041807b0d12382c304871304ae022c17b8ac50b1a08a2066c009007e191436e807d028e1df406a8f430b4e1b0a041c03f0d0e01f43be81e50012191436e814706c6041402182730cda0bec27185c90d8216443898083019a124c18986fd0ff5020e0718219022a022c609825503d605043eb82d50e422a2a03ec10500860d8c4a986dd001200fc32281e1010601ec34486090c260ad44e485890e060cbc5f8807d0b750ad633882a1056a0bdc0458441088a14ec2fc42f794b6297c53484a314e10ad615a8ce8810700240f086dd007e191434380830b12359c381817f87be3fda041c03f00121b74021836312a6041434380830926033406885f303c220b40fb82fb09c61724015858d02fe15b2041c1e1016a045407b808307160a8439585891d463d0a082c6dd001200fc32282f70d12182408281471ed2095a082c03f0012191417b868900860d8c4a986dd0c221c4c0f480f7020a180a0f4c6dd07161624231870303d21a3217bc04306c6254c36e8009007e191434384c1090e123c26280f71fce07941c5825702160bdc38986c1105e0bee1588d3285ef0024021895301ee00fc322882f00860ac4004803f0086254c07b81e50da10b565358a7b091229820a3c77d0b1219c406a85a712e5025644d8509113222bc1f3863e8127162471a4043828e024c01f800906b60c14151809500863dc416a40958012024c0a3835b060a0bdc01f864506020bec15186731d62421c41c83d9012a19f2180c0090126051c17b8b8705f70f4c35d87130ad60f647b242f781260f4c00242b985f6035400480051dbe3c9c5bf427590f2210c5fd426b905232920a3c009007e024c17f89ff012600141eb8009007e051c17f80d50c8a0eb45a7414785fe0c042f98aba8127002401f809306b6051c13a836904d61df417b82b886d33dc410d906885ef36c41b487ca857313dc05c88d884eb09ac0a3835b01260024393835f02da26fc05c804506ba3eca135c093007e1a0c13a4147828e024c004803f0c8a1b742c486430e060ae43be86450c8641cc13542b9828e002401f86450c8641cc1ad80930efa19ac3388d8b0406359c0228ef5022909d63be81cf07b6228408b426b83c21154322816d01ba1a1c7fb41eb8e8e2e0a0a3c009007e19141af835b1ee2051c33990690be6086a0a3c00906be00fc1ad8f71028e41cc70a807f03d6086c4d088d9138226ec4d989630a62237a0f5c03f0126051c8398455001219140f085f3071605b406e8687154905b607b805911d9051e1af8093007e0024071835b1ee21a0c10d8aab1342270483489bb13660e7c1df870d07720ef4298857112c626b403f86b3114630943668117017630fc0d287690ed60d7440686270ebe1ebc48c89b909d21b7c73c814717de09d43d24093801200fc322835f0c5605b41ad809305720f6c555821b044609ac0b781ea857318ac32283bf1c3209ac10d878f0c8641a2135c2b90be619c4321820301ee011411189a081270d6c0b68009007e0d7c31583c90c8a135478886870d7e086c04989a107720f5407b826b04e60bda35fc009007e19142f986bf0ce61c3c00246d19a66138c2c6868c8d7f00fc0b684d509161a1c78884d906b6002432281e10be60e2c339882d01ee23b443c80eb1a6601140b4843918bd1a3638687fa8c8719c41d642b98e4e03dc7a0416d801200fc1af862b0c8a05b426084690d1218446d7835b0d06086c3c78aab1a8a0f547ba416d801200fc1af862b0c8a05b434486111b5e0d6c341821b05720d7c004803f0c5605b432286890c223ed41ad8683043626840028daf01ee351405383d51d3105b6004803f06be18ac343848f098a0d6c321821b012626841dc80f71a8a00641ea8111057a05b458646819a66198c27188128c87002401f848f0d0e19140f085f3071619cc41680f7000a21e43878ff7063e0be2315c6090e690ae661f878e82cb1aec61840ef81de059461482b9194e2d9c5fa8ca48c37090c5a742ad82e61afa0a0c1410559180e368819085870b0c58745d196ce2a5c5988ed9141912261f38164871b3454589841b1a1d0be6721868d1a65076657f827f15d105063a382f90fae1e746c281d9188231bc0a08bb480b30164321873285ef30945d78c190c062ff207fc0ff071a3062156cb8316ce12245cc426184f22e5a0b2cb95194631ac3108d10829b162c7ee40ef84c22e0a05ac3e107c6362202cc0ef166100fe00480b5007e3e6c6b6805881272aac56c821a80b302d4004864b0ba200fc7cd826b03ca0e8c5698793138a17443c980b50012192c01f8f9b04d60a8402c821b134101662e88793074602d4004864b007e3e6c13582a103ca1c14752848304e2268400c801109ee0da4049403f957a02d4004803f05420e2c39385890af500fe00480b503ca00fc051881b1ada1ba475282f703f100fe2e88009016a192c0f283a300b200fc0fc86cb0d763a9453f86e50c5630cc40b8681055a09cc3ba403f84320e8c32581e515de2b4c70580d51dc600fa02cc3a30ba22af400480b50c96079443384f303f2086c84384f70d763a942f384830abe) (q (ReplayFast.packedGroup 6 0x3a9c32286150d12024405b8094802b03bc01f8239010e00fc0f1800901d63a9c32286150d1200543d184790efa17cc4258bfa81df090401f40e1810e03ac0fa40db8cb6241205bc69f16f502560218498810f0254043803f001202dc0708b63060630cc066829f0546036c279833f10fa32bc5f1822b12ed038655e82ff209a272c06682110abe15ac2d88d7e81b731cc5da82cd189d02de04a8087007e02dc61987a7111a03340fc826713ad03360b88aee816f0254043803f111a41341ea8ada812b00fc0048087012a02dc66786c712461c4c36e835103f102de30a8ccf18ca0bfc70a8777098219e204ac03f010e002432280950c2a1a2465a9058812b19843be85f30c8a2b9c30a8ccf062e31da043c087047200fa045cbc104fe2ed2043c03f010e022c11f8111039e2d8c0fc833f0d7629fc471408b810e0e8c01f81e300123a9c36e8aef15a63fbc30b835b12a6085c3d380191035021e0438083007e002411f86150c8a1a240e78fd0810f00fc30a80090c8a078c36e834906b61a2411f808b08f2044408a866d098a121c245836305620bec70584e3010e059c2b08680811700fc119877c80fb3a7452640438a26147c43d403f808601f404a803f061202da01fc095008601f4184803f001201f46e386450116421c30485e7008602540fa81f9195a036c344848f0fee112c2e480cd0399036e02c843b01d5025604a80b700fa010c04584f300120c0c15185fc816f010c04581f90d7601f427980090436088c39382f300ae03dc32a40958086022c0fc86bb00fa32b4004803f0c8a179c30490871b8e36342658547012a31943fb84031aa2392c2e486e50202073421f86d306821cdc1c08da6812b00fc004807d1b8e19140459087008632b430485e703f213cc34487f71aa217240e680950efa13dc2f08b06812b35440688403012a10d46ec4095899610fc194846b07e207fa045c07d0086022c1848009008601f404580951ba23d242fe883a812b0a8c1814091816a1a243e2869f0129022e36e807d0086002401f8645016e37447a4883b0436088c2f980450406203433882a10bf2022c78880571f6602442a4896d0879033635d86450c12371c6c686890a8e125472585af087e06bc7bf8168816f01f40218dd11e9220ec11180ff00fa010c6e88f491076086c00485f30446011410182a1011703dc4a9408789c61b94155407d808601f4041c36303f101f603e8043007e0024041808b17ce02dc18382a30ce21474127830704e6021c73081730d9625e45f740b780fa0bf406a808b020600245f3861a811701f412780b7001201f4021808b060e19b4338829f0dba00fc0338b5d1cc20dac1ab858d08a21c0c1fe86950daa20fc0668f2d13d60f1a066c58d1cc21aec36e867f03ae06340d480cd153a09ac292856d092235e2066c8e711d609d4472831111d102de03e824f007e002403e804301160c1c33884d50916121c343829f01061b7400a895316ba0b2454e86350e1e059c049cc9703ad005633884d90cda1aec2ef906f02ca37cc1ef8da90d2a0054699408b80fa002401f864505fa03540458af9021220bc5a7408b811602d403e82fd01061b74004803f0c8a024c0f28ed71e86141400880a70cc602dc2c4866b03163ab46b48613088902de03e82fd012600fc7a180090f3e20b2049c0430126254c045807d05fa03540718083043200fc004908b04d602dc2f8882d0b1217441218c1103b2176401c827f083a2b0464340b78882230c5218a610e42297a049c6dd001200fc03e82fd01161aec049882d139217bc43d809596f6207a045c03f0012022c03e82fd13921624087809515423b6204ac08300fa0434087803f00120bf404589c908ae119c5d78c25181e2ff456e8c21058a1f22045c07d021e0bf42608009007e20b42f78f60810f254c5ae845d055a0b0a041c25100fb1b7410c8043001200fc322807d0106021c3be8147011618243438611152611d4389827300b22d7447f88ed0d96163407785e30451022e043877d03ca002401f86450dba051c041807d016e30fc76a80a3012a23c40458fc504ad0256021800916ba0bec05c86c11d0e3f12045c00909c200fc76a866d187e1914344849301b6079437786bb1cc2022c1bf85af0d1a025437e82f8816f020c03e804300b20d8c5ae4087810601f436e8009007e19140f085f3010e01ec7058713016e16243388703065e03344908602819b32740b640b7871605b449089eb01b9021e00481e101061b7401f86450d0e021c2c4844b0e0605fc3f84087807e1a1c00485f303c2020c03e86dd00860e2c41681f7010e2d740b682fb01721724360805701c21c4a043c009071600fc343808300fa05b424a8493016e021c124908e810f020c004803f0c8a07842f9838b105a07dc37783f9010d02de004803f0c8a01f404181e10be60e2c0b68e610dde18c46c685af010f0254159408380fa1b740218009007e1914041877d028e079426a8f1109b21a1c243808b16ba03ac04380810b1a1c0c2f784db105a3af42b682fb0b9202da045c1e51cc218c40b286fd09b61a32041c07d0dba010c004803f0c8a07842f98083105a16242318467011601ec34484d71c16182438981e9019a254c5ae80f707d2037456181ad0ad903362a382490809022e36e803f001220b42c487030086) (ReplayFast.packedGroup 6 0x26544b1891100de1a440e985810b42168c3508f59086e18ec4388b2880e700841ad835d02221acc08b816302be048c1ae81110d66045c29b835b0042054c03981d31472052c48241539e0626b2039c15f02460d7408886b3022e14dc01080731eca05d40a98e69146d054e0a2815282c7242c53e8a3f02e2270a0afc35d02221acc08b835b004206440e98a39120a26ec0a5c17114ed01ce1ae81110d66045c1ad807314ee240c2c085a10b461a847ac806f086e071c52e407386ba0444359811706b60084348815f0b02168c3508f59094201cc0378ae315ba3e840a5407391fe23ec30f8073047d057e51c81711209045e1ad81170246257400dc9510d2215dc4aa89191c2e074c350801a822f10a44aa411186ba0d6c0108595082a070c13a82ff039e3e6409183291ec60a94325906500fe0f6c77d839f1e8235b413882070222045c7ba82bd00d6058c2ad842b08721494358833b0f621d8c0af895a84eb165420a906504aa01fc4df81c51d3e265a0e2c5950ed61d7c3f58d4a838716541ae835b0042070c7cc81230e36095403f8d4b1bca26620e1c59520ca1c6c12a807f1a9626fc4cc8a7d02e30ebc2cf41558f5a3532010cedf169600820a9c5771c09052e37b8ae080430d7c0108155076e0d6c0a981bf1bea070c0b88f9105563ddc2db85c900f6218c43f884d116221e40a586af038a081c422816900de2bea105c52d09d9008615983b906be0d2c1ad8aab0042387c1ad820b02b20c7c2c384150abe3f7c15a8daf0e2a1ac41578f7104ea163a105c35b02e20ae416a402187720d2c105817106b60d7c0108961133e26f44d388d7027e1acc1d983c10ed61ebc19c830d1c8d0086105818320960d7c0ac903506b61ba47238daf0e2a008476e8fdf06320c8419185150a46146c28f86b1005621cc1dd864f082a01a413ac06b04ea04fc0b0875b0f5a01fc3cb8f4084172c140b8835b0572082c78242b983960f6448b88c51252243c15c893082e314bc0b842ab837e0edc08e8c0482e32c140b882c3059a25fc1568533077236c4155855105ab0ad41ed42cd858605c40c1835b1c8e0ad419088731f320b34468896711c2263a166cdb1077214cc155855107b50b0e0b882c306ba24da161c1711c8e0b0c1908f988587391c1dc835b1d0a1ac41908b0d125e246c465879112290ae610383b305ce02f46488cc3179105c61af8171056b0f64107417182e20ad4159835b130215cc0c18e47064221cc38d8ef111e6286c2598f5e856b0acc1ad81710a663e7438d82b511b6268c4b2802713690ad60b8835b03063e7438d83d50dd2391c7ef8323064221cc00486f50572081c15a8c9b05ce233a15cc9fd11c223ba15ac3b317d505c60b882b3839e083e1078e4682e30d740c18e47064221cc0b8871b126905c6723832307720d740b88e850a2a0eec20a871b122624b446f894a85430f0469e87ea8043009400c801100420a8213acdb104ea2652156c3ef20510aae5148a0b14de0ecc46f8387039e2432150d0351f49006e30f89468027006c009427593321c6c4cb426ba05a355436f42678a3e2bba12bc4ad1491095651e871b147d09067fc8330819b214c0668186847f15d425e413d894604f207cc4a701f1088e10f8620842b090410a421b9c9a101a082c4a30209085e0178c8a842308d432e420f86420642104c651062507de1128ac083d7089454441539986083c0a98e2883d32f9467c84e719fd076657b8a4a836f1aa46f8417f82f605fa0d7c58b1c4e36720d6c2ef1399062e1038c9482db0ebc0bd80bd02da0df20bfc3b106f905c638d88c882db39240d2414788923e1a0a0c3a51a7d04f61f3852908020822082c3e70aea0412086cf43142503ee06084a71cf21d6c3b087ad0fb61d3c04a8f0f057603ea07cc0bf1b461d3405680f8820b100441a4101889204f207fc50b010903de38e8a3c8127024c4ae40ef899a0c92044c57902f60222070c5b3036d033676a8f1c812b1acc72740938e3a256a048c3ab1a81021e08784d6807f179c416860913b2319200ac0dd2032029424b4009807e0054043803f047200fc00a8009010f0cdc661833f111901862b88dda8013021c1b18015007e00243be8d6d00c207e47558f9a80c3005400480870efa35b401f881d00c219b45828eab101616fc10b4087846600fa033cbcd0719005601f8087002a019c11d80930611019e0488015010e00fc0338cb5195e185430c8093012a27cc3d38abd18760dcc3178cf6812b00fc00a8067196a185c30a805b191a32bc043835905e60dcc61d877c812700fc00a8067196a185422c4091807e005403380911969019e01f823f002b00540498067010e00fc349888c802b024c0338015010e00fc07088230f4e03ac476409380ce00540438093012a26fa049c067007e333c043809306a60c22049c067007e333c00a835301c1019e01f823901d6005404381f501d600540438367137d005600a8087007e019c049809581d602cc31a409396ba38541a74067802a021c01f81e300120254066830716ba1b741a480670c6a024c1d18ad2812719c426a84d908061b740f18615090e0bec27186c10a4a152404940cd807e025411882b8816f0f5c0024095802a021c075835b16b9024630a80cc802b00fc00a8e611246033200ac03f03c600240778015016a))) (q (ReplayFast.packedGroup 6 0x38c437a8ea5100e1a146678687024e04941888743015e2daa036c1430ebe1ebc0b08335067601b435a873084b31ba43b5876d0f5e04ec19a830d071e0964752440587c628e21d3ca51074e2802200ca8314a22c1451c83fd872600221fcca5107f22a0c1cb800887f30fe41398a5102622c2c4ca43f994a228e41c8800887d30e943b78db6826300241e58deb0b1a34ec3518a7715022c14295807f140205141f4890507821dac3af8f31024604c4779895487d334ec53b8deb0d462a04295868f0b1a0fa44aa8f31024613fc2a9880687e337ac79e85ef105a2af436143e98392381a1f1c8f103f10f8682380d487bf24ec1ca895e85232d141488b4c87b70f6c5c0827716dd0f6e1478283197d0ec61d8828f04ee2b221e4cfb915650ec61d88aca877f18e46a48b8e87630a0c57e41e9876207a4147829117462e9c2738b3c877b0ca4195846c84eb0d8413a8f550e1609e45f084e719a507a60f4829b16710a966a4867684eb09d41528b3887633d54385829317d2344c2738d1e83e334240f842b58ca20bba00bc017056905c600b81708747005c204438d802e14821c0c017088d0df600b8c6286d3005c6ff4367802e37721aec01718850d6600b8ad286af005c5524353802e1af2104c01704110d3e00b8bfa839b005c0e64349802e3fda0d9c01703650d0e00b8d92823b005c08e433f802e120a19bc0171f010c6600b8f36823f005c08f4151802e0542067c017019d0c5e00b8ebe8627005c7214311802e3702097c017025d0c0600b8e0a85ff005c6ef41ff802e07fa17ec0171aad0bee00b8d5a85f3005c69b42ef802e173a015c01700550bb61ca8008852f16e4812423d8f6608f414b829b16b50b9e67e8ceb05362e2a16aced702ad0b368228a50858703d454742b9802e27bc33a85c70c8a318a158cc57052a2df2155c1d51e4e0952053c0a71ec908f66418295174907561558d7a836b106c0f54065847a019206dc1b501b6129c2568a68836b29c432d84b314c9057e0c18a3c822f33245bc828f19ad035e0f281e110d21dea05ac01703ca3b9203dc6e30ca5009677e83d704a9005e01280171a7622fa012c0250e3622bc2838016804b02d445b4017816a00941768016804b009400bc017117d009608b80251136035c44a807a804b22442db801708ae171433985c9016a1abc012801b01aa3b0c68f826d19c60a0c5d34117802e02d442d88b681ff12bc61a40d7802e22bc45f80b50e3622da047c17d03823a5a014c39f16020e8200fc57f0fe5005e05a807b07be005c2e280290b9a00942df85b7003e023c45b889b1bb214fc5e2884b111636cc06a80ff115e3d6c43c81b501ae02f412d8551175503fe29f888b07be01ec6ec884b016a22dc25f8d491bce03fc575889910a22244841885881ff01ec2e285b70036074c71984bf0cee217474b408f88ae045c03d88af114a15fc3f9889907ce16dc2df80b50c6622dc295807b07be005c00f8d6f1bce212c0478851096201c458f86cd1cba1fb43f787d50bb603fc4e84117816a17142db85950562006c33b81ec816b02d408b88af0e3e34e208bc35f112102d603d85431e9e045c03d85c50b6e131c2a18e73016a253c33986bb03aa39645ac8103187e09ea08bc11706ca214208bc84b07be01ec16181171ff62264038835f1122160443c82b90862070473f8859094202f41d5815e822f150c1b2807b002e007c046808f098618c408b42c3909622bc16684b3096a226c1618898859b22bc1af8891059a1c7c28442cd915e0d7c4488c2b0ffa037c16688bf0a7e222c6e68f5b10b10b36457835f0e3e2242161c07b07be0f8c2c58ef6857b0f3c00442b990f22fe400d80d505c6212a15ac5870d2e1cfa0ddc17d03763822159ca2316421bec57642af855e2cac14d8bb8855f0a5c14a8b3485570aac14b829516990aae59f829b17ed0a9613b8b3709ce2dd213ac28f05062f7c2738cc484e32d145a38289167d09565998f47169d08fe29a8fce838f157481341c59bee01ec262894e83873ed4344415382a63c2c48241b590b22a920b8ce431e55054e1a1815282c7007406b8c6082bf407c8294155804e29ba0a9ca5f096229a20a5c6f5001104960938125001904e62c989dd1a69045e1f083df087904462b8856f14cd006e00d807391463b241968d42804304fc7808d3d033d006e1af8e950696006c088807f003606d4039899700420d74039895b022e05ec74f835b0ed61d7c09c8907137a1fac28187ab140504e674f853320ca0714484411784aa28ea039c01b00e6044609c8f9880e701fc00d81b5022226541ad811100e6050c010890513763b9c51c4111803641842a88aac80e70d74686401b8042044400d807305fe073c7cc83291ec60a94540864b029501ce00d835d00e60d6c01088f3126a288450889ab12fa167c1d889ec80e7006c1ae899706b6008448489c112b628f40b88a7a803701cc7cc83291ec60bfc152864b039e00840a5801b02222a0a00dc07f00e63e641948f6305fe0a9432581cf0222006c010814b1329006e1ae835b022201cc7cc81230036050c3598593022e26ec4dc8d751c2210444d8411780e63e641948f6305fe0a943258123039e044401081170297160475a411794ee38747a081550fd1006e359801a80e701fc088835d00e626641ad88cd1326) (q (ReplayFast.packedGroup 6 0x1dfc242434b8792293215ac6090569085e3a08216867b037c3fe876d0fc2165c2808df8844733d45c28c5b0446324219dc4170076175c22d8388866f0cf41a08da718aa0d720b7c16f0216075a18ac54709a10b6617c82d90b590be603684b311ed0b6603682570d9e291a12bc25711ed059e0b381d6854b29d4256890a83ef01b47ca8a468363265c3908994835b1adc302833a834b11f408287dd0de63b820cec5f30249061e266857d02ff0c9423785f3089a04920bac35310d505b62eb841b03ed058e3e3820a8127024c488808f00120336049891102c605b44ae8395072e24e44a083b7037e03320b6c163012624448398941072224e4200818682c7006c4a080931222058c4ae83930e3a24e4478895a82c7006c4a0809312221b742c684590e0606c4036872107e1024e0b181751282024c616806c812705d44a0816d118e058c0e885810862024a0bac1751272058c4ae801b072a05b4463834b00fe24ac0bf87b51b220694063894d1ade00220bac16d118e073c0b18db113a6352a0b6c19d02da0d2c03f416d82ea01b40ce801b02c625742c081d31f1e24e40b6892a833b058c4ae894112560eac05e819d072624e4582807f07821db409d871d12b61aec53f867f05b60d8c48c419d925602f44a083ab1ac20f446b287c102f6037c49c903d18b905d62ca816312ba05d400d8d4b001236c47c5417582c630b44a041638dba16340b186ab0e05058e16c8dd112b625040d6867f02c6231c2438dd112b616346e58f7b1eda35bc174868f12a2251c4a68fd31291058e42781ad03da1914180867f05b216344a086dd0336038c17c806d1b960d5c34e868702c624ac6b0894d124e067422289490892129c7418771028a05d40bd807f062a24e20cec92701c6086c1528a9b178e405423a819d05062efa17cc2d91ba2256c3908940835b0b646e8895b12821b744278fef03da2bbc55e807f06b2145418086ed12720e44390806d1ba606b446342d99c2a01fc0a28edf127205ec002839f1256213c76481ed0bde1a7416c806d139e074c4a38e6b10aa128433f83171e0e253216ccd3b1ba2256c7d48ec90d3a07b42f78edf0036163421c89391256096c70a807f028a05ec4a88005073e066c427855105b2231c41288df017a1d9c5d5894d129212840b1844b07450b660f68ec90bde37444ad892b1c2a01fc76f893900360b647a68f4b15de192428f82f9034a1dac3d78d4d06b6246217cc0bb018e127c4a642d99ba2256c2a8884f066e3b2434e81ed0bde1a3c76f801b0b1a10e449c892b04b634ec4a88005073e1b7433282f9060210340c8871106d2048c197867f129a29e441b80c705b21fa2243c72100d90fc6351895a8793291c1358a4284e709cc1f842a584e60a921dfc27307910b5613983be857309cc16a407b84e601ea0c4c27303110a5e13982b881ab09cc14b401b80360352120c24101a9033613980cc821b09cc086448384e627ba01fc273007d084e139821288f309cc509447584e615ea238c273143d1176139882e88b32a6406a445584e611e2223c27315a90e061398380888b3c5406a435d86ba035221fc2731afd10f660e80d486b30d6406a443b84e6337221cc2730d3510de1398a92875b09cc1d6443584e625c2215c2731ba910a662380d486f709cc1bd42eb84e60baa20ac2731f711046139881c881309cc5d4440784e627a2202c27317791006139904e87fb09cc32941ef84e607ba1fcc2730a090e9e1398e76871f09cc40b438784e62e3a1bbc2731a410cd61398d9e864709cc7a1430784e63b5a182c2730e510c0e139847085db09cc6c542a38cd20352150c66701a90a7e15180d4853b0a7406a426f853e0352101c273040509b6139830284d309cc182425984e609a210dc273060d082e139867a82e309cc137416184e609b2098c66f01a9049e33680d4824b09cc33a40fb84e61f92039c17101a901b607d807f00e62a0c036801b01aa2c141768a3881f701b40928995037e05f407d890500e62a0c00d80d503223d9453486790cb202b45cd839514720edc08e412580e62a0c500806d0036035407d890502da28e45158a770aee049c1d980bd024a25540a181a30ed2189c0c182e300121bdc37a820b0246065c2c58a690cf202b459a8b8d02e62e82093ca01076603ec4828073150601b400d80d502da0e1c51c41259f1201b207dc06d003601cc54180d500120e5451c80fb132a28041d981250646391a092c06d0012006c06a807315060e5451c87d10cf2196437a83b91a4503ee004806d039e01cc541801b01aa22ac1ca8a39159e0edc067407380e601b2062c3bd0ef901b60928a8107f2035403680c5132a38f4482817d00121b742c68a51115606ec82589550796086c0f688191e2a20341ac807f0cda199c821869d14d229dc18b86b302860d2450084dd14e21354287860901f63b6c52f41259ba201b2062c125018a002403686dd07f2035452888ab057a04c40f68f15147219b41ac8a6902f619fc406869d14ee0c5c5008a71018e12341bb8af2824b3b2403640c594a20eac500406d80da2554061c36503f101b65418a5107fa100403f83a702862a0c1fc8a51115622a44568a3903061ba45008405132a07e427c8a770a5a15dc1b189bb1b1e3b4c150825910da40f42a78a71018a030c0bb806d0f86) (ReplayFast.packedGroup 6 0x157c32686bb039206540cb84f9209609442a38625021e040c0218cb7038507265028e2f0dca02cc7308303003632b418c856b0ace157c49981970efa30fc0e484a100860d3c16641c99c5e15ac2af8303032e048c0ca80b31cc2006c0048933066e06140e484f906d21bd437c836d1d422bda1b6c93f130a388c525436994a628bc4c48943149e05ec09f8767075e0d4450a4337940a0c0c3be8e2f0ad6157c0cb86e50166398400d8cad06320cdc5c38131062e135c1a7c32d02c90cde5028933187e38bc37280b31cc20c0c00d8cad0632159c0218e63066d0c662f38318808712640218316866f02cc7308303003621d4191c36309e50c0e7178a050c9a3984059819d06050c1650289330646055a181c35f0d760a5c43d854b140a1024717864d074e05942af8a0f0ad6159c7b2837b06c60d4472984f30606043c18543038efa0c0c2c742fd89be16141c241ef803607bc1da83048507331c1418b88822f045c1d642918522309c60d828f16990a4617e829b05210bf660c8293168d095e12b806c859f16f41a1415b8286056a12ec1d104ba16040ca8f2d0aca15ac16783291fe50b8e1cf871907410b3e6658ebd051909762c081d1032a15ac7f982e9059e09742dc81e103ca171c0ab8673065a3722167c1d11eed0976604858103a206547f981c71eea379c17e8feb06520cb4059836d04ba055c1678c3a84bb30246f380b306da07442c08dcb05d206542b58fb518ca3fba105c20b04b90a56322830085131b2c5ae427d889a112a06cc51f01b109c61e5800884cb396c4074251865a1b62114cf3d077d03161ee80c5051a031400d83d307b20fc41ad81570452145436285a51aba131c13440c583a6047400d80c51b9615f42d08f8f0a22145412885f304ca1c5c191825484cb006c1e980d5870a1df2062c11d003602cc2f780d5107a101c2be85a10a2a0d6c7c78f0d0036380c21c86930189035600d88a307aa03540c4838c84a304940c486e70e2108a66d7801b064611c2059cdbd016639bc312416d8d0e0c42059c0b305120a32059c16d0a861aec43d80b304e23d3c5ed8695069d05b62a180b304ca09f40b68289199608a432582508453192c5ed86dd04523982132c55f04ca3a92144c32b016509f6059832b157a150c059864502da09f43518bda84fb332c128c32d100905b62a186bb10f602cc35182968297052c2d3828f052a2a9a059ce6f06c602cc13e8bb102da3a946e383eb051905b6059827d17621ba437382510a86157c21886e70dd215ac2b180b304fa2ec46e582710e1a0f54171828902d90b8e1ea8bdb0bce10fc6e283371df206a41e3416d82da0f1c2f68882851306a40b68ef90bda0df2128ca051b8e0fac0b640b397620944144855f016610c2144c6931c5d09f65d882710c5a18c40e686930d762ec4316862904e20cfc0e6837d04fa150c6e58d4917b609ea13ecd5d0412028c59142718a8607840f282711a92421413e42719e321bfc0f281e10a8609c47a7827d97b6055a138c5431ba6379c049884710ae227425588968427146428884cb1fa901d60878194804b01d40128a9704ee2a52012c28304f22b0a002c11d0cca006c1c480250009082e23c8c51052a09f208ec01b08de04745078fc11bd60e3a0a5c2890b4d04761ad82e3023a16340a5832d1bd1052e237838f00350476237801b071e006c23e811d07aa09c208ec369003611f4237864b041617bc41085e705c604741b981d30396073c0a5821286e7006c23e8270823b06fc08e436986d211ba171c01b08de10d4507421381460dcc109858f11ba26dc4d28967015a0b8a21ace5b0b1a40240cb8565086911f6237864b003617cc1de820a88df11bc3be832b08f911fe0e9800888fb11bc3be85f3003611f45078f4b0b1a11fc241828304f22b0c6cc818d1831120e00d8a0f08de11f43be85f31e9616342418a951b3206345a24483803611bc3be847d0be611fc5078f4b0b1a09dc54b8d99031a2d1a23fc01b141e11bc23e877d0be63d2c2c680751b3206345a1846f0efa11f400d8a0f0b1a17cc7a580751b320634606828f181d045e08b828304f233aa23ec01b1cb62064507446f803611bc0c8847d065e3d84507447d88de096223cc25d050609f2237c3d7000a283c00d444d957209e41478cd288972ae413b8b74875b2de41d68b9884fb09745b9827d16ad11161ec877c87930f641e442e385c62cba144ca9505122a421e4c3c90035098666a826119d1103600d835b04050ac674082b1050609f45b0440b85c223da12cc255003506062c08e971e5a060412c4401840601240c843d1974a0a0c670408b81160f421fec5f30092080a1f8c7170e2a14543ef43ed8bde3d321e8cb2d165609f459843a38bde372a086c479021a1c4c183851b11090e161fc838507450f2641086cd0f750ede32585f304150eb613b8b8a87470fe41fe8ad104b10e5e2418fe686d3192c1b442af855e2c220c2c1bd03090cf60be89d4854f112425283ab018e0cf40d183ed0a1611fa09bc5cb026d05b62d482a6806b00d40b6423f828608fa15ac1e505690e261d6801a86d3058400d420d85d229b20a7c20d029d0c6e1d1838c850312dc03a8ac705022aa2009cd4f0026102a09bc311063500ae09b812d005509c61b48271051e3aa21b4c27118320a545f6435380a6)))) (q (q (ReplayFast.packedGroup 6 0xc003cd1701ea2e6a000c0031a2e00cc18c8b9b00160004079808d162d0006005803306322b1c0038b17008a00046548235042220246d08549029e3ef2000c033000e2c5c006831900020a741228cd9058e234a000cb9b001a33b415d82f50f3a1e6c3c18741188a000430040079736000c68b800d006600bc0098ca9001e33b41a98007081e106422b878b1a25003e019829d001e3362009c00b00060034019867f0632004c676829d0462368466c88d3198618641658015078a342a009c00b06320b7413d8cfb11da0afc68581ab184d002e5cd80031a2e0034019867f06322f5404d847b01d20d3c654800b162e014404f8cd9053a33b41608f1b0e96327a005c1e1008a08d4009400380062c5c01b8ced1eba000c58b803719da0034019804f049608cc68c8ca9006a0aec2428d130f021e143a087550e760bcc5cd8457065200bc3a980b117d2103c005812b0eb1013e006831911b1000e01c803704f600dc676800d0066013c5cd805b1952181c04e8bd510ca039c04d87810e82000a04ec319011b015c0f4405b80662e6c022803719da003418c8ac7046a016c1088809046e1524207842f1a32344c2eb8c530fea1e8432f8bd5016a0524558404f8066092401b831905d633b201dc319043500de0198243006d000e0018032806f309c23f81d2801f00340ee809d1735000e05780030076115c5d98d12801b076c019800f162e01140648bd519da2e6c0738219063206e4194831f17d2340408d81df006e039c424809b0c7a1d0c3ab800d0252013c0ac808c83d30f3461341b98656086418c832905da07a427e8902801f33b413d8219006619fc11682211a3232a42f6860f10fa2d7c19481b904060e04007871919bd06e66858219068a0324019867f00360c7c1328e5b03720b8a064c21901922c5c0ed82e719d9076e019821906322f5c184416985be0c2a064c21900660c640228fb3008f379c004403398e200cc0b48219008e2c5c14680c903a5011e1158227043a011a0b4c28d184e05a418c847f043505a618c81690bee34620b4c01b02d22c5c63886eb0ee6366c01983190612076c11c8ca883b7076c168888683a70c64184416985be015618c824f0611011e6768d190f1a32a201cc00903a6309a019cbd518e22e6c1468157008e00cc01c8b1705be0c6410d830920ba08646548c4d042e1e0201cc28d00660c64129816880670a3463883191a3200cc10c822b02d22c5a019c0331a26346463885d9173600e402a8b1701ca014420d81f080ab0a3418c8055047605a618480c986323d64004405598e234642ec8b9b00723c82019cd19051a0c640198b17085e093c3a28c2680670c645cd80e518e208ac2ec809b051a309c1ec8055195208e4185803280ab00e45d6404783ca2f545cd867f1a2e03a423d8347162e015468c833b008e344a009c01311a9011e0238319158e093c0b4801311aa087c6548ab10866202202ac347162e2f545cd8d1701d211ec01c809b0ef232a402a82d301921d243a083051a26116c0584305860a2b921a3cbd51a2e11ec5cd80e9013619fc1b68d19068e2f545cd8d1701d20c64689832511f2116c6a788fc868f345c56385eb06e2086410e8ca90c1e36046468345068e003c182842713ed0dc65ea8ac7066e0194654436d8bb217fc115841d10210da620c845b16a63eea172c1e50ca218246d282b5059e0b921a7c05505a616aa19bc05505a6296218ccc27060f0744004400785762e4417a800717ba1e72182cd5f00110bce68c82190c0a00d40ed8d130f0e1e2c3fa840f0656188c2ea8d1e85cf08841168ca913f2346216fc0c500110ace786857f1b920fb4746410d8dd20432155c32f0efa192c1d382a5865e1df437e829f829611d214dc9bd20ca006c13481cf077a3b7c155401985360a7c00c821a853f1c040fc828d054a0bb419481e909f6365a04cc0090722070a00cc70103f20a7c1468f790e0207e414f828d01c61aec32884550caa0c1c2028019013201fc152843b09e60bb42f682df040e0bcc1738af116ca32642e98c92854b1c04041429f86c609b214dc27b02ae090c1364285809627da0d7c1af1d4909c6259806c84c7027401784b904c508a602181f8839b087465941c9853e091c13641258a2a3ada090c57f045104263258124808301041e8829b050a2dda067c2b302122fca021c0cf0036010c0e48304819f033c71780b31cc20c6452b8933145a010c372856b0abe002437b86f51a460dc40cb8d0306a204820a8c33f02c9033e73080b300da32b418c81cd15ee38bc2b5855f1266070c38f80cf133209c41b184f302a207d42cf8365185905468388c2d143a065a067ce61016632b4717856b0abe412c0a881bd019d05460598e611c5e32b418c836309e615ac2af806d20963994616871f039a2bdc2b785670ac61aec0fa806f06a201fc0a18ded0826128415282f102a2424218cce2f06070cb472d42239d42048c72d41cd9c5e157c35d85e9039a37c20e4c2a91c5d010e71780b31cc20c0c00d856b0abe07240ca819702d6048c00480431266070c138806d019a378410081850c49072605983030012010c73083cf04e2281471786e5003632b418c86cb06c6396c194877d0cc2088a0e1cbff1471010e717856b0abe31e45028e2f0dca02cc7308303003632b418c856b0ace) (q (ReplayFast.packedGroup 6 0xee00981f90a8e010c17b803b02a5010e00981f90a8e14f403780430d761f9c004806100fa3d142f985e70d4e0d8c1a884f3011a01d437a8c851a56087c1158cbb195e2c9a046cc7f1a4a087c1158cb3195e2c72030c01303f2151c2a587e700121bdc00b805b06c60d44279807f00da0184178407d802607e42a3853d00de010c3f380091a4e01d437a86d51a5901d600981f90a7a151c5228dc307ce0bc2037c5f91d720fd448f83f7066216d41a8831c80b730b44ac4055802607e42a384d10d761444738801303f2151c26886bb14fe1a1c342822907862c148368cad026e0c4418b836309e6333c02790870be600b40b7810f0b1d013e0098229003210a425d837f0662063c0164043802607e42a384d120da00ee28b8229106600ea01bc01303f21aec1148ea514fe00dc28983150026160c069803b86a20f1a01bc01303f23a945ed856b0abe01d401b4039802607e41148cad09aa136401c803b1d4900e600981f906ca00e201dc0130806157c2b581510b060d944f14039802607e435d8229195a1a1434383110db218b401682ef03ae06a42719012806f396c194828c802f00ec8388013007600e400b87e7006e28b4009867f14921124036857114ae07e402184f90a8e07640d28a42806f004c049822900721c3400b81f90d761f9c58283c30caa01fc4c38143006d010e00981f909f2076426e80930012295c3788229073e32b40218139130d010e35d8d630e1206142e1860b0056094406582b5015500ee0098039002e07dc524800914ae1bdc0fc86bb045207d426a89f50c1603047a28bd9124230da01cc013002e07dc0048a570dea07e475284f903b200be111806c802f004c03681f90fce32b400b8ea50abe15ac27c904b03b200bc72d8123025a20ac0e28a42805f004c00481f9002e13e40ec8ea50ad6159c2af8a570dea08a416c849b06ca004c03687991cbe064a00bc0130fce01b42b881f904521c344fa802f03ea0be400b8a2d09f207642938881130e0d941e2809300fe3b04191402f802607e41a880130d0e1a14114870d0012295c37b86f500da1f9c0fc8cad005e005c2578a431cae151c667842517b60c4465e402f80261a1c342822914ae07e465683c7062206f40174017802607e475289f50cfe002452b86f70fce01b42b88229073e2c141e1801700fe261c01c81f50076024c73387fd0ffe060c06f87d91c8a38042ab80bb08c2071c73d835500f900ee00981f91d4a2c1411483c3002e152c5ed836b0026002452b86f7199e10946034039802601b4114839f03f2002405e83c111be1db4299813b019a0b6c1b584f2802f004c582807f13ea1a1c4c3806d03f232b401c81f503ae3bac0c1854b149a04cc00b403980262c1434386850012295c37b86f503f232b4188849d062e0d8c66789af084a32ec65e810f0216421c2f9858e806f004c52481f71dd100b600981f9005a1b5c6568363006e2f6c2f38297054600e43748dad068500e600981f9005a1b5c5ed8351045207f41e34037802607e401686d700720eec7bb80368073004c3f381f9005a1b5c1dd8f77007636a400981f906a201fc1b184f3007208a201dc0130fce07e41a8807f06c613cc11485eb0073195443e82071802301c22f8b40806f3d946f784730bd610b2017c01303f200b400486f515460d8c1a884f300fe085460582070ca900b600981f90d7605946f886d90a960d8c1a8807f002613cc004806d01262bdc2b78143005a0bc438f80610952104c48587e714ea3ddc757402d802615bc52b8a430dea08fc82b8c390eba105c4bd401b940e265c0638a72802700dc01c83d9005a0a34325811d018a006c0048013037e060c2c58197055637ac410842b0dea0f241af802e807303141078012804f3cb40134037805a006c12a802d088900d62d9864080670a94804402f950a0fbc4cd402d805a0f740098fb700360f74009802d144e0434009818f063e0f54132402d818a0ee40094027814e105200ac58b121606144cc401380262f5c00a80130be6047422b801b00120d6c18f832b065210341768023005a105413e83db06c209d434586f50f99004e01380130ef9009e00d838f0029004e00a801b071e0d6c12c806d037e073c0e58009002a047400d8013072a009a009c015023a004c1eb8043001206fc0e781cb05ba006c4cc855105360f7c486899b00de00bc0aa40278126260c01388f4802b006c1ad801500360f645eb81d4805f41d405680fc802b09ec19a828c802702dc3018005801a00140ab400f889e3f5a006c00f07c2162419e877d0dba1c0c136832d069a3cc4006400f87c2086c3be400d878e0e8410540078dba001a005c2e9032e07fc0a684eb07e61532003c2b310a9000e03c85f308ea0422000c0030012000418c80c511ed000e003871d0006000418c8908800f00242c0800106323a34485400381660022000c009000633b40008bd501ce2e6a000c0010382309a000c0070002347418c8e18800f000c0038cec800700e400180011a3a002c5ea803b17360c640798d1706122abc12f815680172e6c072800380aa2c5a000c31900660004006800b000608c401c830a8017003400080330632002c118816880170034000831919da002c16082b7057e102c5ea8cd903de342a006cca9006e33b400182bb00170c64476400399da) (ReplayFast.packedGroup 6 0x9b406a4015802e00bc00786a7052e004c2c586bb06ca06dc1968023032e396c18785691c4a3a9423b87590571003e009800f005e08a400b887302fa24f4034400f802a00bc0168013024600540178cad002e05ac027803b001e13d40ec8945006d003e0098017005e32b400a804f001e016a027c16502a218c47528329009e0594314815106ba0c8435c403b8076003e009802f031a005c2c58015045232b428c899d0c1a01bc00781310bda3e8c0308324801f267430685190b161aec19482ff06fa423400782090ef901be2f5832905fe423439b828c807705ac09180150076016e27c8013009600bc0c68017002a1aec1148759050a0fec36c85b1026214441468173035e3b2c2c18086807700bc00b84f51b86251401d80438e3e01b201dc013002e08a402d803b067a0f140fa807f1de61d7c400806d1aa630aa01dc05b00da004c114839f007608044b48a3e806f004c0ec8a570026005c00486f90dea13b43f785db006e075c6ec82cd1d4201b201bc0130452005c19e83c503ea16b403f8ea11482056c49f4031802600bc52b4015802a0c0c7524015802600bc114870d002e010c098868f0d7632b4036806f14ae00dc51f84f90d322bdc18b856f0a4e29d432a8015018e05ec24081a109421da431383e4802b004c03680170b16080400a833d006212b472f830e806f004c036801707c600da037c013005e005c02182a3195a05b4009806d0e3e005c017822900ea08041a8806e80eb004c03680170d1e00bc19e817d04ae21cc27c81231d420762037c01303360ab41e34043802600bc114801700860cb42c5819110e6396c2b2856908e63a94346810f04f5010e00980170b16010c1b2830e8087004c1978625051900ee0098017006f0ab4100402f802e10f400b8f670d4624741b1846d07fa0e3c002401780da004c01d8037002e0024390807500de00bc53588b51c7e163402181ed02fa15c403f87031c7a0d64322812716ba12cc69d869d20960d240dd831710be182404984d50882050c7cb40758dba005a037c06f1ea2005a037c03b002e06c42c68703002600ec39088b5002e07b4004804306b217bc535869d062e254c1538a72808709cc1c88a3c8077004c00b858d00da1b740f687030bde1a3c0178d3b022200ec01c8a4d130e010c2a88f4d1fde01fc2868191028a3e4c04940438026005c2c686dd0e0607b42f7806d005e223c15083010dde00241ce87bd0f7e0d644a9869d062e00ec39181f71492261c29888028077004c00b858d0dba1c0c34e8d3b00da223c34781ed0bde05f40d981bb00760c5c06d845102463a84526403b957a1c446cc8300806f004c00b86dd0b1a1c0c347806d007600dc1a5403b9a76005a01cc01314a900de00b8dd100da1c8400b86dd14d629842c687030d1e09ac4068a7a805f374400b402b802609b200bc01710e200b200bc0130fce00bc13881f5005607e435d8229195a06f400b806d094a12bc38f8a7505e200dc72b86d902a218b41a88ea5062e0f1c34282ce805f004c0fc8365005d00c600980c2805f004c00b82bd00561f9c0fc8229001200c41e183c5038601fc32a839309f2016c6e181430aea00bc3478037100e048c38484d5007613cc4928309031500be009802b03f21aec36c802d005e06f401c4037802607e43538699005632b40218317006e00e2034c35100a900c600987e7005607e45ed8017006201b2030c10f051900c600981f90d7608a41cf8cad001215c438f80cd117a22e410085331cce04fc3fe88011ab2037c3af81a3033e34d40ae805102ee05e40e180310caa29fc39282a70f6e29d4342868707360c4400c405580260f1a017c01303f201b401784f915ed00be009801700da0af43f3857103f21b4c016802b17b6006430e8229007600bc491867f09e60e7c2938c2b0ffa200406f87950f12018402a818f00d20dbc58283c30caa01fc100842511be32e416b822f04c62da2034c01300da08a41cf81f903860d941a8809300fe3b0469a81f50e120802030c01300da1c7c0fc818302fa070c1008db706ca0d448104055802607e4272801700562f6c017803b0fce31e402a85eb09de065a02ac01303f201b461588010fa6149c30e8229124613cc02782f107ce108c0e68c7e809f004c3168157051a0b94184402f802607e40158cad1d4a157c2b5802f067e1b4c4208f350552004c0fc802b17b61f9c004806d002e0bc457b80ff07ce20ac63f81f31a5100be00981f90d763a9401586d90d1e005c27c802f1b8500ee00980828057004c0fc86bb0fce151c29e803b160a195453f807f0056134417b860b1e8a0fd400981f904520d8c49184f3040e2da465c845f196500ae009802b045200ec58281f90d7629fc3428cad0d0e0c4409b8363199e13cc17783c30a26144436b802d02ce013c02a85f3019e21d2015c01303f21aec01d8a7f0d0a32b43438311026e0d8c17782290a8e144c250815308a600b402785f300560cc4798837f0aba1df40b984988057004c01d81f903062c1435d8a7f199e1ba428b85130a2232b4091818f0056193c034806b00da004c0fc853d0a8e152c3f3800915ee033421082f1002d013e00981f9007632b435d8a7f0d0a1a1c1888061026e0bbc29e85470032013c25d8f31123e17ea030c0130dae07e2021c6a70d320c5c75285670635))) (q (q (ReplayFast.packedGroup 6 0x91c03dc00905aa150c0234003802e1c9c0518002802f005c0044041821e030a00bc041002e012c03380798016021c08781808083002c1238269009600247378019848e18e44ab84cf0a821ea200bc00b002e091c13485ed0032043c20040198016005c12382690096004400080790082106400c800e802f012c0058067002e021a03ccb95050e334a00bc10f1431004e005823100550046036801120f60e64025800b002e004c03340118022192c03c807b085501e6008800b0096019c036810f00f101ee54680a308e901e600580091e1a283c7e0807b1b9101b6043800a802f043c56e401180162b34000829915d2012c00b8b110012156403682470bda09a410180ef00220124533812115ae139c58d8e6f1ca101b6004804b0002005c0058067162a01b413480ef099e043c80b8dbb14d501b6000800b159a0a641218ae88097002c043806d00960c1c0c8406d80da006405083f680db0c1c5564063860e044a02fc443001d011e6178a25141d0066708800880170024005804704f607440c0400b80f21df4005805f1e2e017c00780790032045c05b80cd0836025a02fc00b007a011a00cc00b008e006401ec4cf00110066023807900161df42f9801901c202a200cc0790efa00642f9803d1b4a3a9a01ec07904961df200cc00b008e029c507400b80f21df40238115011e00f400c80a50eb2002c27c839680171194130866500be1df43ac813508d6035c70d853d09e2002a02fc77d0eb2003c02685f3004a035c068805f00c602c47e48539013e3d5c62580af13c201b2052c019007a11ac05c8046803301e401e80470efa00640c380088033011c01e80790032031c007403d807a283a00cc2610032033420c8097959a09e457f403d811e111c03c8261012e029400780190196086401e8419019b2e5413c8cd28197029404780790efa17cc064c4370c6d029602380b9014715fc004409780f21df43c58e7d0bf1023e023811500f21df42f9802501ae019c026808f0f1617e4092853b0e5a025c05180c90eca047c09780a50cc503260478a0e8147157c323831302c5023e03380790efa011c23580090172357c3ac4079808e192c04780c900ce04542f880a31e96042420a84651eae01e42d340c98c96011c00484cd1e960e8c50740c78b1202e67b6800881533d2c053c4cd0011023e023808f060e0462050c2e90011023e02385e70c963d2c266800c808f00c405380090172023c264800f008e02a2047c031014e028407580b9011e09ec05182910012166407d408f811e00c407584110ef9023e01880a70142023c50740a1958603c454b408f8be600c47a58647086e03ac0048c7b0afe37246cc82ab0d46028404786331ff63a4c0d380dc811f002401880a701d602e40478de70322166c054800f1b72036422140a980e2024a053c0eb01722c0c5468acd014e0a2c13c800115d22bfc32580a302e2031c05483b6818f118c7ab8726818b1fcc00740c395ba309420d8c20816f20c458140a796060a4c566409597a6106c5e740678882019c0074085853e1df2018c0a7012a00c44238084814f02540538908812b37440184085812a02b2018c031121237ec04240b58a82003a04acdcb1d8a17bc4b58095016a021204ac6dd0e222af404a86ed060102d66f3809312d6233409f88ed0dba160438780b50a821fcc6a48a25120223fc2508ee8816b23b44b588cd1bce024c484800f016a23d402a903f069a236205ac00f0cfe379c049896b119a04fc6e58ec50bde14dc582807f0d6602dc05a8900816f15546e740b59a620c5a058c17507f502be1c8825b05c23302056cec51b9617bc70182951aed004e00981c88157004c4a040a780260a22014c0130051027e00982cc813b004c12040998026218204ac013182d0236009888e810f004c10d4085802623da041c013149101f60098a5680eb004c4fa406f8026261a034c013149901861d8841b04f900f61d88acd16062bfc1618b18805f004c52340218dba3b8c7f4400f80622984017800f131600344b58060801f00340078a63005e02cc63e400f8026003c518817b005e0e940cd86dd0b1a00340598de71b963b1453080930d1e276c592889f027e3734035876b0ff21ebc010807f0d6602544608339040a06b411289b117e20b741f4839106ea00f412f826f078e3142010c00f146200bc0068de701260e940bd80b314c2227c0918ff311f600841a689b080c31c74531400f801a003c01d802f1ffe262c47d80b313f6298402dc0370ed61d7c797804f82463122007c00f001900ee047800c806f0eac767403181660032017c013148500b60a18084803333a4581841919cd005e588845f15990056009825c801f379c049400d8026005c00781f9002a00b400640158026006400781f9002e1b743dc8e2b0cca00541808aef1c06162422c83f9071e1a341c182fd02c200bc0a5826d0436084c20f810f1d3100be009800f03f2005c016c6dd0b12339200cc013001e07e436e8dad002e38ac33285890e060d2400ac01303c20794006400f8026003c00a802d0d4e179c00c402d80260054007802f0d7632b400b8009052e006434c802d013200c41ca8022805b162c0c186e914fe36b415a836705f60c9c1404023802628b200ac013005e1aec0078229002e162c00a80190db20a5c1b185110be6) (ReplayFast.packedGroup 6 0x379c05540118b02003c2d085a3107a02d4008801300d2020c080802e802f00545828023000201f40018017010612ac05a8019005e00146a340198db6022200bc0030166005401c8537160a008c0bd8001013202f4811858100e2031200ac6c701660004001800700162a1c6f38581012614dc09f8b05147e05ec59283a509fe01c409180b50b3a1284004800514ea29b405f84491cb63a0a009c4cd006100462638030801f0744018400b80162c1438e807f0166000c003800f0782281a007c00b1bce024c2c080b3000e038c3b5876d0ebe1f84016800f1a921fcc5358d7d14e6400c280804f1de5002e6f380930166000c00380e301ee0e4c38e896f0281001e0188003000200346e98d6f205e16040598e1103a214540078007150e083453a8a7d027a065433f8e6c800f00340188e11001e07442c082e9205e35bc38e8a7314f629ac0ca810102bd000e037800113321c744cb80b300850006001800100620054006400380060044046800d015a0e7c005809300261db43f0808d0afe001c33f80011d8a049c22c802f00ea005c05e83170106129c7874013a0a602f403a40118016004403f83a913ca00340008055002a02b401881e703c6079443b8889003a02f41648bc306ea2f2a008c00d0dba002c6f3809313ca15fc0008fef002a19fc01880191b9a00443b585c10ebe004a00cc0b3000211645198a3d13e202f4048803700e21db400787e10a82007c5128a3509423c3a008c00d0002005401886dd1fde07b409380b30016379c049857f002e01cc18b8019144a15040089083001d006636e800b001a379c0498001002a005c0bd89e5005238840f68127016611642bf84d30a82004444f8123032e15941a086c8802f1a746e540138fe634bc007401180023b14150857f08b21b7400588b514d6001c1808de7062e024c00a8a73003604fc0a380308017003469d899310ae1634003867f00023b1415081270cae11644c680b3132e372c36e806f12ea0054018869d06ae0c5c6d68613132203040828449094e3c3c00787dd0fc615043ec86270ea21c1c745901c800f00041ac8e8c800b1324007400183da00141c780110002001c018801700161df408b804500260064006859d1abe15042a2800f1d121d6420b827d00b1004e36e80170efa17cc00080450406009406b800700161c0c197800d03fe064402e80570102166c40a80210c8a004a010c0170efa17cc06b830080330984141828f04ee2dda008c01700020ddc0194005802e0012001cde70019000600b800100660a32000c0010016000c1c5885d187a1c02001c00d1a920034000800b1b960cbc00884350d49000600c804900060004351846c8007005c0068019009a09ec2f9800b1e963d3437087030d46000c0fd8541070e099c2214019802e09ec2f9800b04060d8c0008f4b0dc23392001c0270031000600b800d00020ec413d86651a92003c001802b04fa106c0108116800700346a48d5f0eb2000a019c00b010900ae2f884671e95009e000800f0f160e2c03040198be60e2c7a580e1022d005e0438007800e0032009c6651ad5001e0e8800680231ab43ac400b8afe0032004c4c3001d00160198dea800705345a4858b02fe0cbc40c40018096004400180010012004c00b8bb501ca026c01880270032019c1bc85e70016310400282b1066e086403d400b8006012c00b8c6b0022009c00c83790832003c004800100ce004c5da80e50062002c02388268033005c0018027001200440098bb501ca00c400c800a804f002400880130006005c5da80e50062002c0138000802f002c0438001002e002c013c02b021e192c22e8a0f08d2009a015c01300c5005e005801700120044009800301160394018827f0096334c2f288b300160da41bc8019821e2cca009c00100162f9c0048003010e040c59940098096002c0048b3100261e3400c401380160024598804b002600660338107010d004e008800316aa2d9c10e80530002002c0048b3117ce2dc40258b950bca22cc0098b9d0c0e0b1c39740138bce3d340c480870c12359c6324009801600240718086800b3d3400281888013002c01880190022000c0258b95000222cc0058067172e106400785e700a202ec54b802b00ca08643188b6700ee00fc39c8c8917390006008804b000622cc005800100260024033823d112610643e7873d006a00f407682af00a2005c03b403d8f1a00ac0438b670432038c0298076806b000444987cf0e7a106414c80f3006a0abc3c6802b188208643a940358bba005c1b440098012000c03c81568033043c5a34017843200aa009cb95053231aa001c0170096002c0368003011e019a001c017000600440258b95013e2e6420d803d001d000e00b80130022002c0018041048e09a404f800b0096004400980170006010401a824704d20064023c547008e002200cc019001100d612382690be618e401a80c9033a1a8c1268107021e2eba020c04b0016019c020806d020e0252020c5f3001e021c071810709962f3c5e98bbb1da23d340da81991781000e00880170be6004c025800b01ca00c4001809700ce043c020800f09963d345fe80a105a60b1466d40a181ca07ac4f34041801600c4025804100cd025e00880e50062005c04b809f801617cc123803d014e032204bc01700220394018800b011f)) (q (ReplayFast.packedGroup 3 0x22ec51f8537164a3734359896900d601c43b5876d024602d43fc87af0fc20ce4186859d094200140048a6d14ea02fc1998f0f01f20ffc33f809d0d1e230430e805f0bea01541c64011800202cc007800b150e379c04980070006016c504400f8002000c03e8013002216040078f2d0045004e03a8013005e005403f80b30072000403e80031bce160404983c10ed61d7c6978a17016a048c2ce80090106006479880228027005403f80b30072000c00980750766379c04980170782008c3b5875f009e285a009c57d0026003c2d140178afa34d43b5875f1a5e02d4002859c802b0054000807d00062c140118011002e) (ReplayFast.packedGroup 1 0x7600342c08003001e001c00a807f0752051405980010022379c0058093150e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24758 : (runProg 6 (evenMask 217) (s24758,get4 s24758 0) p24758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z927 90),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1789 43),(R Z7313 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2577 49)⟩,⟨⟨Z177,(R (R Z4498 u56 56) u120 120),Z177,Z177⟩,⟨Z1102,(R (R Z5863 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2020,Z7474,Z2020,Z2020⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z385,(R (R Z4885 u56 56) u120 120),Z385,Z385⟩,⟨Z1244,Z6812,Z1244,Z1244⟩,⟨(R u43 Z2212 43),(R Z7701 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5258,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1504,(R Z6971 u70 70),Z1504,Z1504⟩,(R u109 (R u78 Z2359 78) 109),Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,Z5695,Z995,Z995⟩,⟨Z1859,(R (R Z7363 u16 16) u94 94),Z1859,Z1859⟩,(R Z2650 u56 56)⟩,⟨⟨(R u65 Z231 65),Z4676,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R (R Z6258 u16 16) u94 94),Z1128,Z1128⟩,⟨Z2049,(R Z7531 u94 94),Z2049,Z2049⟩,Z2984⟩,⟨⟨(R u65 Z440 65),(R (R Z4962 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z6869,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2239 107),Z7798,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5336 u56 56) u87 87) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R Z7012 u70 70),Z1573,Z1573⟩,(R (R Z2484 u111 111) u128 128),Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3892,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1024 92),Z5756,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1886,(R Z7402 u94 94),Z1886,Z1886⟩,(R u49 Z2688 49)⟩,⟨⟨Z310,Z4724,Z310,Z310⟩,⟨Z1158,Z6442,Z1158,Z1158⟩,⟨Z2079,(R Z7569 u94 94),Z2079,Z2079⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u43 Z521 43),(R (R Z5017 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1392 92),(R (R Z6918 u16 16) u70 70),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u107 Z2273 107),Z3373⟩,⟨⟨(R u78 Z807 78),(R (R Z5412 u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u127 Z1611 127),(R Z7098 u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2514 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4272,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z5811 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1964,Z7430,Z1964,Z1964⟩,Z2759⟩,⟨⟨(R Z352 u87 87),Z4808,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1203,(R Z6775 u16 16),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7619,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5203,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z6943 u70 70),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,(R u109 Z2317 109),Z3436⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5501,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7218 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2530 49),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z953,(R (R (R Z5582 u56 56) u87 87) u120 120),Z953,Z953⟩,⟨(R u107 Z1827 107),(R Z7317 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2602 113)⟩,⟨⟨Z185,(R (R Z4538 u56 56) u120 120),Z185,Z185⟩,⟨Z1106,Z5903,Z1106,Z1106⟩,⟨Z2026,Z7493,Z2026,Z2026⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z396,(R (R Z4898 u56 56) u120 120),Z396,Z396⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z6830 u94 94),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u43 Z2218 43),(R Z7771 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u109 Z663 109),Z5275,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1514 u94 94),(R Z6976 u70 70),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2363 109),Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z5705,Z1002,Z1002⟩,⟨Z1869,(R (R Z7367 u16 16) u94 94),Z1869,Z1869⟩,Z2662⟩,⟨⟨(R u65 Z239 65),(R (R Z4693 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1144 u70 70),(R Z6314 u94 94),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2054,(R Z7535 u94 94),Z2054,Z2054⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4974 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z6876,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u43 Z2244 43),Z7820,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3320⟩,⟨⟨Z756,(R (R Z5359 u56 56) u120 120),Z756,Z756⟩,⟨Z1578,(R Z7054 u16 16),Z1578,Z1578⟩,(R u49 Z2491 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4035 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1029 92),(R (R Z5770 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 Z1892 45),Z7406,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2713 113)⟩,⟨⟨Z323,Z4748,Z323,Z323⟩,⟨Z1162,(R Z6718 u70 70),Z1162,Z1162⟩,⟨Z2086,Z7573,Z2086,Z2086⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5032 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1403,(R (R Z6924 u16 16) u70 70),Z1403,Z1403⟩,(R u107 Z2277 107),Z3384⟩,⟨⟨(R u78 Z814 78),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1625,Z7110,Z1625,Z1625⟩,(R u113 Z2518 113),Z3633⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨(R Z1089 u87 87),(R (R Z5828 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1983,(R Z7453 u94 94),Z1983,Z1983⟩,Z2770⟩,⟨⟨Z357,(R Z4819 u87 87),Z357,Z357⟩,⟨Z1209,(R Z6784 u94 94),Z1209,Z1209⟩,⟨Z2176,(R Z7654 u94 94),Z2176,Z2176⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u92 Z599 92),Z5217,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1458 92),(R Z6953 u70 70),(R u92 Z1458 92),(R u92 Z1458 92)⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨Z883,(R Z5522 u87 87),Z883,Z883⟩,⟨Z1754,(R Z7261 u94 94),Z1754,Z1754⟩,(R u113 Z2550 113),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u87 87),Z5660,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1840,(R Z7324 u16 16),Z1840,Z1840⟩,(R u113 Z2612 113)⟩,⟨⟨Z190,(R (R Z4576 u56 56) u120 120),Z190,Z190⟩,⟨Z1110,(R Z6042 u70 70),Z1110,Z1110⟩,⟨Z2034,Z7504,Z2034,Z2034⟩,Z2958⟩,⟨⟨(R Z400 u70 70),(R (R Z4933 u56 56) u120 120),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1276 u26 26),(R Z6849 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2226 107),(R Z7777 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R Z5294 u56 56) u120 120),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1521,(R (R Z6983 u70 70) u94 94),Z1521,Z1521⟩,(R u45 (R u43 Z2393 43) 45),Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R (R Z5721 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1877,(R Z7375 u16 16),Z1877,Z1877⟩,Z2674⟩,⟨⟨(R Z269 u14 14),Z4700,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1149,Z6402,Z1149,Z1149⟩,⟨Z2062,Z7544,Z2062,Z2062⟩,Z2999⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4997,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z6892 u70 70) u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u43 Z2248 43),Z3325⟩,⟨⟨(R Z772 u111 111),(R (R Z5386 u56 56) u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1586,(R Z7065 u16 16),Z1586,Z1586⟩,(R u113 Z2506 113),Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4108 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1033 92),(R (R Z5779 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1930 109),Z7415,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z333,Z4782,Z333,Z333⟩,⟨Z1166,(R Z6725 u70 70),Z1166,Z1166⟩,⟨(R Z2096 u120 120),(R Z7597 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u107 Z551 107),(R (R Z5043 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z6934 u70 70),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,(R u45 Z2299 45),Z3399⟩,⟨⟨(R u78 Z818 78),(R (R Z5469 u56 56) u120 120),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z7139 u94 94),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,Z2522,Z3653⟩⟩,⟨⟨⟨Z159,(R (R Z4356 u56 56) u120 120),Z159,Z159⟩,⟨(R Z1094 u87 87),(R (R Z5843 u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1992 u70 70),(R Z7457 u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2780⟩,⟨⟨Z365,(R (R Z4845 u56 56) u120 120),Z365,Z365⟩,⟨Z1218,Z6794,Z1218,Z1218⟩,⟨Z2196,(R Z7658 u94 94),Z2196,Z2196⟩,(R u64 Z3162 64)⟩,⟨⟨Z609,(R Z5224 u87 87),Z609,Z609⟩,⟨Z1467,(R (R Z6962 u70 70) u94 94),Z1467,Z1467⟩,(R u45 Z2331 45),Z3467⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5538 u56 56) u87 87) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1770,(R Z7299 u16 16),Z1770,Z1770⟩,(R u113 Z2554 113),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5683 u56 56) u120 120),Z989,Z989⟩,⟨Z1850,(R (R Z7334 u16 16) u94 94),Z1850,Z1850⟩,(R u113 Z2617 113)⟩,⟨⟨Z194,(R (R Z4608 u56 56) u120 120),Z194,Z194⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,⟨(R Z2044 u111 111),Z7508,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z405 u70 70),(R (R Z4948 u56 56) u120 120),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1286 90),(R Z6853 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2232 107),(R Z7787 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R Z5308 u56 56) u120 120),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R Z1541 u26 26),(R (R Z7004 u70 70) u94 94),(R Z1541 u26 26),(R Z1541 u26 26)⟩,Z2476,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1020 92),(R (R Z5743 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1881,(R Z7390 u16 16),Z1881,Z1881⟩,(R Z2679 u120 120)⟩,⟨⟨(R Z273 u14 14),(R (R Z4713 u56 56) u120 120),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1154,Z6426,Z1154,Z1154⟩,⟨(R Z2074 u56 56),Z7553,(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5008 u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1383 u28 28),(R Z6905 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2269 107),Z3351⟩,⟨⟨(R Z776 u111 111),(R (R Z5404 u56 56) u120 120),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1602 127),Z7078,(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2510 113),Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4240 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5792 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1955,(R Z7425 u94 94),Z1955,Z1955⟩,Z2754⟩,⟨⟨Z348,(R (R Z4795 u56 56) u120 120),Z348,Z348⟩,⟨Z1172,Z6758,Z1172,Z1172⟩,⟨(R Z2101 u120 120),(R Z7601 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3099 u128 128)⟩,⟨⟨Z565,Z5049,Z565,Z565⟩,⟨(R u92 Z1449 92),(R Z6939 u70 70),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u45 Z2312 45),Z3418⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1668 92),Z7159,(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u49 Z2526 49),Z3672⟩⟩,⟨⟨⟨Z166,(R (R (R Z4408 u56 56) u87 87) u120 120),Z166,Z166⟩,⟨Z1098,Z5854,Z1098,Z1098⟩,⟨Z1996,Z7462,Z1996,Z1996⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z377 u16 16),Z4868,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),Z6801,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2204,Z7669,Z2204,Z2204⟩,(R u64 Z3174 64)⟩,⟨⟨(R u45 Z633 45),Z5248,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,(R Z6966 u70 70),Z1477,Z1477⟩,(R u45 Z2337 45),Z3493⟩,⟨⟨Z922,(R Z5549 u87 87),Z922,Z922⟩,⟨Z1780,(R Z7307 u16 16),Z1780,Z1780⟩,(R u113 Z2558 113),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R Z5578 u87 87),Z932,Z932⟩,⟨(R u107 Z1815 107),(R Z7314 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2578 49)⟩,⟨⟨Z179,(R (R Z4500 u56 56) u120 120),Z179,Z179⟩,⟨Z1103,(R (R Z5864 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2021,Z7475,Z2021,Z2021⟩,(R Z2810 u56 56)⟩,⟨⟨Z387,(R (R Z4890 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z6820 u94 94),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2213 43),Z7728,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5264 u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,(R (R Z6973 u70 70) u94 94),Z1506,Z1506⟩,(R u109 Z2360 109),Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z996,(R (R Z5698 u56 56) u120 120),Z996,Z996⟩,⟨Z1863,(R (R Z7364 u16 16) u94 94),Z1863,Z1863⟩,(R Z2651 u56 56)⟩,⟨⟨(R u65 Z232 65),(R (R Z4678 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R Z6286 u16 16),Z1134,Z1134⟩,⟨Z2050,(R Z7532 u94 94),Z2050,Z2050⟩,(R u90 Z2985 90)⟩,⟨⟨Z459,Z4963,Z459,Z459⟩,⟨(R u92 (R u90 Z1337 90) 92),Z6870,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2240 107),Z7813,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨(R Z749 u16 16),(R Z5337 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1574,(R Z7018 u70 70),Z1574,Z1574⟩,(R (R Z2485 u111 111) u128 128),Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1026 92),(R (R Z5757 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1887,Z7403,Z1887,Z1887⟩,(R u49 Z2694 49)⟩,⟨⟨Z314,Z4743,Z314,Z314⟩,⟨Z1159,(R Z6458 u94 94),Z1159,Z1159⟩,⟨Z2080,Z7570,Z2080,Z2080⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z522 43),Z5019,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1393 92),(R (R Z6919 u16 16) u70 70),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u107 Z2274 107),Z3375⟩,⟨⟨Z809,(R (R Z5413 u56 56) u120 120),Z809,Z809⟩,⟨(R u127 Z1614 127),Z7099,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2515 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4296,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,(R (R Z5812 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1972,Z7432,Z1972,Z1972⟩,(R Z2760 u56 56)⟩,⟨⟨Z353,(R (R Z4809 u56 56) u120 120),Z353,Z353⟩,⟨Z1204,(R Z6777 u16 16),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7628,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z593,(R (R Z5204 u56 56) u120 120),Z593,Z593⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z6944 u70 70),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,(R u109 Z2323 109),Z3437⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5503 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7229 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2531 49),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z959,(R Z5584 u87 87),Z959,Z959⟩,⟨(R u107 Z1828 107),(R Z7318 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2603 113)⟩,⟨⟨Z186,(R (R Z4540 u56 56) u120 120),Z186,Z186⟩,⟨Z1107,Z5978,Z1107,Z1107⟩,⟨Z2028,Z7494,Z2028,Z2028⟩,(R u49 Z2902 49)⟩,⟨⟨Z397,(R (R Z4899 u56 56) u120 120),Z397,Z397⟩,⟨(R Z1253 u120 120),Z6833,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2223 43),(R Z7772 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u109 Z664 109),(R (R Z5281 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1515 u94 94),(R Z6977 u70 70),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u78 Z2364 78) 109),Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z5711,Z1005,Z1005⟩,⟨Z1870,(R Z7371 u16 16),Z1870,Z1870⟩,Z2663⟩,⟨⟨(R Z244 u70 70),(R (R Z4694 u56 56) u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1145 u70 70) u94 94),Z6334,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2056,(R Z7536 u94 94),Z2056,Z2056⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4975 u56 56) u87 87) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z6886 u70 70),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u43 Z2245 43),Z7835,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3321⟩,⟨⟨Z758,Z5360,Z758,Z758⟩,⟨Z1580,(R Z7055 u16 16),Z1580,Z1580⟩,(R u49 Z2495 49),Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4036 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1030 92),Z5774,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1918 109),Z7411,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z328,Z4749,Z328,Z328⟩,⟨Z1163,(R Z6719 u70 70),Z1163,Z1163⟩,⟨Z2088,Z7574,Z2088,Z2088⟩,Z3052⟩,⟨⟨(R u107 Z545 107),Z5033,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R (R Z6927 u16 16) u70 70),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,(R u107 Z2278 107),Z3388⟩,⟨⟨(R u78 Z815 78),Z5449,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u64 Z1629 64),Z7120,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2519 113),Z3635⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R Z1090 u87 87),(R (R Z5832 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R Z7454 u94 94),Z1986,Z1986⟩,Z2777⟩,⟨⟨Z359,(R Z4821 u87 87),Z359,Z359⟩,⟨Z1212,Z6786,Z1212,Z1212⟩,⟨Z2177,(R Z7655 u94 94),Z2177,Z2177⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z603 92),(R (R Z5218 u56 56) u120 120),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1459 92),(R Z6957 u70 70),(R u92 Z1459 92),(R u92 Z1459 92)⟩,(R u109 Z2327 109),Z3463⟩,⟨⟨(R Z904 u26 26),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1756,(R Z7294 u16 16),Z1756,Z1756⟩,(R u113 Z2551 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u87 87),(R (R Z5668 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R Z7327 u16 16),Z1841,Z1841⟩,(R u113 Z2613 113)⟩,⟨⟨Z191,Z4580,Z191,Z191⟩,⟨Z1111,(R Z6050 u70 70),Z1111,Z1111⟩,⟨Z2038,Z7505,Z2038,Z2038⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z401 u70 70),Z4934,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1279 u26 26),(R Z6850 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2228 107),(R Z7778 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R Z5299 u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1523,(R (R Z7001 u70 70) u94 94),Z1523,Z1523⟩,(R u45 (R u43 Z2395 43) 45),Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1017 92),(R (R Z5728 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1878,(R Z7378 u16 16),Z1878,Z1878⟩,(R Z2675 u120 120)⟩,⟨⟨Z270,Z4704,Z270,Z270⟩,⟨Z1150,(R Z6414 u94 94),Z1150,Z1150⟩,⟨Z2064,Z7546,Z2064,Z2064⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z498 78),(R (R Z4998 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1371,(R Z6895 u70 70),Z1371,Z1371⟩,(R u43 Z2249 43),Z3326⟩,⟨⟨(R Z773 u111 111),(R (R Z5393 u56 56) u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1589,Z7068,Z1589,Z1589⟩,(R u113 Z2507 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1034,Z5781,Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z7417,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z335,(R Z4785 u87 87),Z335,Z335⟩,⟨Z1167,(R Z6739 u94 94),Z1167,Z1167⟩,⟨(R Z2098 u120 120),(R Z7598 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u107 Z556 107),Z5044,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1446 92),(R Z6935 u70 70),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u45 Z2301 45),Z3412⟩,⟨⟨(R u78 Z819 78),(R (R Z5477 u56 56) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u92 Z1656 92),(R Z7140 u94 94),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u49 Z2523 49),Z3654⟩⟩,⟨⟨⟨Z161,(R Z4378 u87 87),Z161,Z161⟩,⟨Z1095,(R (R Z5847 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1993 u70 70),(R Z7458 u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R Z2781 u120 120)⟩,⟨⟨Z366,Z4846,Z366,Z366⟩,⟨(R Z1223 u56 56),Z6795,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2201,Z7661,Z2201,Z2201⟩,(R u64 Z3169 64)⟩,⟨⟨(R u92 Z610 92),(R Z5225 u87 87),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1468,(R Z6963 u70 70),Z1468,Z1468⟩,(R u45 Z2332 45),Z3488⟩,⟨⟨(R Z908 u26 26),(R Z5546 u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1775,(R Z7301 u16 16),Z1775,Z1775⟩,(R u113 Z2555 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5684,Z990,Z990⟩,⟨Z1853,(R Z7339 u16 16),Z1853,Z1853⟩,Z2626⟩,⟨⟨(R u1 Z195 1),(R (R Z4636 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1115,Z6122,Z1115,Z1115⟩,⟨(R Z2046 u111 111),Z7510,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2978⟩,⟨⟨(R u1 Z414 1),Z4950,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R Z6854 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2233 107),(R Z7788 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3276 64)⟩,⟨⟨Z724,Z5310,Z724,Z724⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z7005 u70 70) u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,Z2479,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z5744,Z1021,Z1021⟩,⟨Z1882,Z7398,Z1882,Z1882⟩,(R Z2680 u120 120)⟩,⟨⟨Z300,(R (R Z4714 u56 56) u120 120),Z300,Z300⟩,⟨Z1155,Z6430,Z1155,Z1155⟩,⟨(R Z2075 u56 56),Z7555,(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u90 Z505 90),Z5009,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1385 u28 28),(R (R Z6908 u70 70) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2270 107),Z3357⟩,⟨⟨(R u78 Z804 78),(R (R Z5408 u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1604,(R Z7086 u94 94),Z1604,Z1604⟩,(R u113 Z2511 113),Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R (R Z5798 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1956,Z7426,Z1956,Z1956⟩,(R Z2755 u56 56)⟩,⟨⟨(R Z349 u87 87),Z4796,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1173,(R Z6764 u16 16),Z1173,Z1173⟩,⟨Z2102,(R Z7602 u94 94),Z2102,Z2102⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z587 u16 16),(R (R Z5051 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z6940 u70 70),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,(R u109 Z2314 109),Z3432⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u94 94) u128 128),Z7196,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u49 Z2527 49),Z3680⟩⟩,⟨⟨⟨Z167,Z4470,Z167,Z167⟩,⟨Z1099,(R (R Z5857 u56 56) u120 120),Z1099,Z1099⟩,⟨Z2006,Z7463,Z2006,Z2006⟩,Z2785⟩,⟨⟨(R Z378 u16 16),(R (R Z4872 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1238,Z6804,Z1238,Z1238⟩,⟨Z2205,Z7673,Z2205,Z2205⟩,Z3176⟩,⟨⟨(R u45 Z634 45),(R (R Z5254 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1489,(R Z6967 u70 70),Z1489,Z1489⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨(R u90 Z923 90),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1781,(R Z7308 u16 16),Z1781,Z1781⟩,Z2574,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z5579 u87 87),Z936,Z936⟩,⟨(R u107 Z1818 107),(R Z7315 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2579 49)⟩,⟨⟨Z180,Z4516,Z180,Z180⟩,⟨Z1104,Z5866,Z1104,Z1104⟩,⟨Z2022,Z7477,Z2022,Z2022⟩,(R u127 Z2827 127)⟩,⟨⟨Z388,(R (R Z4894 u56 56) u120 120),Z388,Z388⟩,⟨(R (R Z1250 u87 87) u120 120),Z6823,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2214 43),(R Z7769 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u109 Z659 109),Z5272,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,(R Z6974 u70 70),Z1507,Z1507⟩,(R u109 Z2361 109),Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R (R Z5702 u56 56) u120 120),Z999,Z999⟩,⟨Z1864,(R (R Z7365 u16 16) u94 94),Z1864,Z1864⟩,(R Z2653 u56 56)⟩,⟨⟨(R u65 Z233 65),(R (R Z4680 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z6298,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2051,(R Z7533 u94 94),Z2051,Z2051⟩,Z2986⟩,⟨⟨Z463,Z4964,Z463,Z463⟩,⟨(R u90 Z1341 90),Z6871,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7818,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3317⟩,⟨⟨Z750,(R Z5338 u87 87),Z750,Z750⟩,⟨Z1575,(R Z7023 u70 70),Z1575,Z1575⟩,(R (R Z2486 u111 111) u128 128),Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5759,Z1027,Z1027⟩,⟨Z1888,Z7404,Z1888,Z1888⟩,(R u113 Z2708 113)⟩,⟨⟨Z317,Z4746,Z317,Z317⟩,⟨Z1160,(R Z6578 u94 94),Z1160,Z1160⟩,⟨Z2082,Z7571,Z2082,Z2082⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u43 Z531 43),Z5024,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1394 92),(R (R Z6920 u16 16) u70 70),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u107 Z2275 107),Z3378⟩,⟨⟨Z811,Z5415,Z811,Z811⟩,⟨(R u127 Z1617 127),Z7101,(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2516 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4298 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5819 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1975,(R Z7435 u94 94),Z1975,Z1975⟩,Z2768⟩,⟨⟨Z354,(R Z4817 u87 87),Z354,Z354⟩,⟨Z1206,Z6779,Z1206,Z1206⟩,⟨Z2155,(R Z7652 u94 94),Z2155,Z2155⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z596,Z5205,Z596,Z596⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z6947 u70 70),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,(R u109 Z2324 109),Z3439⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5504 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z7234,Z1731,Z1731⟩,(R u49 Z2532 49),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5653,Z971,Z971⟩,⟨(R u107 Z1830 107),(R Z7320 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2604 113)⟩,⟨⟨Z188,Z4572,Z188,Z188⟩,⟨Z1108,(R Z5994 u94 94),Z1108,Z1108⟩,⟨Z2029,Z7496,Z2029,Z2029⟩,Z2942⟩,⟨⟨Z398,Z4901,Z398,Z398⟩,⟨Z1254,Z6834,Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R Z7773 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u78 Z698 78),(R (R Z5288 u56 56) u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1516 u94 94),(R Z6978 u70 70),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u78 Z2365 78) 109),Z3519⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1008,(R (R Z5713 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1875,(R Z7372 u16 16),Z1875,Z1875⟩,Z2668⟩,⟨⟨Z263,(R (R Z4695 u56 56) u120 120),Z263,Z263⟩,⟨(R (R Z1146 u70 70) u94 94),Z6350,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2058,(R Z7537 u94 94),Z2058,Z2058⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4976 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z6888 u70 70),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u43 Z2246 43),Z7838,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3322⟩,⟨⟨Z764,(R (R Z5369 u56 56) u120 120),Z764,Z764⟩,⟨Z1583,(R Z7056 u16 16),Z1583,Z1583⟩,(R u49 Z2499 49),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R (R Z5775 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u109 Z1924 109),Z7412,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z330,(R (R Z4780 u56 56) u120 120),Z330,Z330⟩,⟨Z1164,(R (R Z6722 u70 70) u94 94),Z1164,Z1164⟩,⟨Z2090,Z7576,Z2090,Z2090⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5038 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (R Z6928 u16 16) u70 70),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,Z2294,Z3392⟩,⟨⟨(R u78 Z816 78),(R (R Z5450 u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u64 Z1634 64),(R Z7137 u94 94),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2520 113),Z3637⟩⟩,⟨⟨⟨Z155,(R (R Z4354 u56 56) u120 120),Z155,Z155⟩,⟨(R Z1091 u87 87),(R (R Z5833 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1990,(R Z7455 u94 94),Z1990,Z1990⟩,Z2778⟩,⟨⟨Z360,(R (R (R Z4822 u56 56) u87 87) u120 120),Z360,Z360⟩,⟨Z1213,Z6787,Z1213,Z1213⟩,⟨Z2178,(R Z7656 u94 94),Z2178,Z2178⟩,(R u109 Z3151 109)⟩,⟨⟨(R u92 Z605 92),Z5220,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1464 92),(R Z6959 u70 70),(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R (R u109 Z2328 109) u111 111),Z3464⟩,⟨⟨(R Z905 u26 26),(R Z5529 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1768,(R Z7295 u16 16),Z1768,Z1768⟩,(R u113 Z2552 113),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5670,Z986,Z986⟩,⟨Z1847,(R Z7328 u16 16),Z1847,Z1847⟩,(R u113 Z2614 113)⟩,⟨⟨Z192,Z4584,Z192,Z192⟩,⟨Z1112,(R Z6054 u70 70),Z1112,Z1112⟩,⟨Z2041,Z7506,Z2041,Z2041⟩,Z2973⟩,⟨⟨(R Z402 u70 70),Z4935,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1281 90),(R Z6851 u94 94),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2229 107),(R Z7782 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R Z5303 u56 56) u120 120),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1528,(R (R Z7002 u70 70) u94 94),Z1528,Z1528⟩,Z2435,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z5734 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1879,(R Z7383 u16 16),Z1879,Z1879⟩,(R Z2676 u120 120)⟩,⟨⟨(R Z271 u14 14),(R (R Z4710 u56 56) u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1151,Z6418,Z1151,Z1151⟩,⟨Z2067,Z7547,Z2067,Z2067⟩,(R u43 Z3015 43)⟩,⟨⟨(R u90 Z501 90),Z4999,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1381 u28 28),(R Z6897 u70 70),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u43 Z2251 43),Z3328⟩,⟨⟨(R Z774 u111 111),Z5394,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1599,(R Z7073 u94 94),Z1599,Z1599⟩,(R u113 Z2508 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4212,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1035 92),(R (R Z5783 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1939,Z7419,Z1939,Z1939⟩,(R u113 Z2726 113)⟩,⟨⟨Z341,Z4792,Z341,Z341⟩,⟨Z1168,Z6742,Z1168,Z1168⟩,⟨(R Z2099 u120 120),(R Z7599 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u107 Z557 107),(R (R Z5047 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1447 92),(R (R Z6937 u70 70) u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u45 Z2306 45),Z3413⟩,⟨⟨Z821,(R (R Z5484 u56 56) u120 120),Z821,Z821⟩,⟨(R u92 Z1657 92),(R Z7141 u94 94),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u49 Z2524 49),Z3656⟩⟩,⟨⟨⟨Z162,(R Z4380 u87 87),Z162,Z162⟩,⟨Z1096,(R (R Z5848 u56 56) u120 120),Z1096,Z1096⟩,⟨(R Z1994 u70 70),(R Z7459 u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R Z2782 u120 120)⟩,⟨⟨Z369,(R (R Z4855 u56 56) u120 120),Z369,Z369⟩,⟨(R Z1224 u56 56),(R Z6797 u94 94),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2202,Z7662,Z2202,Z2202⟩,(R u64 Z3171 64)⟩,⟨⟨Z618,(R (R (R Z5231 u56 56) u87 87) u120 120),Z618,Z618⟩,⟨Z1471,(R Z6964 u70 70),Z1471,Z1471⟩,(R u45 Z2334 45),Z3489⟩,⟨⟨(R u90 Z920 90),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1778,(R Z7302 u16 16),Z1778,Z1778⟩,(R u113 Z2556 113),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R Z5689 u56 56) u120 120),Z992,Z992⟩,⟨Z1856,(R Z7340 u16 16),Z1856,Z1856⟩,Z2628⟩,⟨⟨(R u1 Z200 1),(R (R Z4658 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,(R Z6134 u94 94),Z1122,Z1122⟩,⟨(R Z2047 u111 111),(R Z7513 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,Z6863,Z1306,Z1306⟩,⟨(R u107 Z2234 107),(R Z7791 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5323 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z7006 u70 70) u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R (R Z2482 u111 111) u128 128),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,(R (R Z5747 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1884,Z7399,Z1884,Z1884⟩,Z2681⟩,⟨⟨Z308,(R (R Z4715 u56 56) u120 120),Z308,Z308⟩,⟨Z1156,Z6434,Z1156,Z1156⟩,⟨Z2076,Z7562,Z2076,Z2076⟩,(R u107 Z3033 107)⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨(R u92 Z1387 92),(R Z6913 u70 70),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u107 Z2271 107),Z3359⟩,⟨⟨(R u78 Z805 78),Z5409,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u127 Z1605 127),Z7087,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2512 113),Z3604⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4266,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5803 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1959,Z7428,Z1959,Z1959⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z350 u87 87),Z4797,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1201,(R (R Z6770 u16 16) u94 94),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7603 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5052 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z6941 u70 70),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,(R u109 Z2315 109),Z3433⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5499 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7206 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2528 49),Z3682⟩⟩,⟨⟨⟨Z173,Z4472,Z173,Z173⟩,⟨Z1100,(R (R Z5858 u56 56) u120 120),Z1100,Z1100⟩,⟨Z2017,Z7464,Z2017,Z2017⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z379 u16 16),Z4876,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1239,Z6806,Z1239,Z1239⟩,⟨Z2206,Z7678,Z2206,Z2206⟩,Z3201⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5255,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1490,(R Z6968 u70 70),Z1490,Z1490⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R u90 Z924 90),(R Z5563 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1782,(R (R Z7311 u16 16) u94 94),Z1782,Z1782⟩,Z2575,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z5581 u56 56) u87 87) u120 120),Z941,Z941⟩,⟨(R u107 Z1819 107),(R Z7316 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2588 49)⟩,⟨⟨Z183,Z4536,Z183,Z183⟩,⟨Z1105,(R (R Z5869 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2025,(R Z7492 u94 94),Z2025,Z2025⟩,(R u127 Z2830 127)⟩,⟨⟨Z389,Z4895,Z389,Z389⟩,⟨(R (R Z1251 u87 87) u120 120),Z6824,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2216 43),(R Z7770 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u109 Z660 109),(R (R Z5273 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1513 u94 94),(R Z6975 u70 70),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u78 Z2362 78) 109),Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R (R Z5703 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1866,(R (R Z7366 u16 16) u94 94),Z1866,Z1866⟩,(R Z2654 u56 56)⟩,⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1143 u94 94),Z6302,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,(R Z7534 u94 94),Z2053,Z2053⟩,(R u90 Z2987 90)⟩,⟨⟨Z474,(R Z4972 u87 87),Z474,Z474⟩,⟨(R u90 Z1342 90),Z6872,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2243 43),Z7819,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3318⟩,⟨⟨Z752,Z5358,Z752,Z752⟩,⟨Z1577,(R Z7032 u70 70),Z1577,Z1577⟩,(R u49 Z2490 49),Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4034 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,(R (R Z5764 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1889,Z7405,Z1889,Z1889⟩,(R u113 Z2712 113)⟩,⟨⟨Z320,(R (R Z4747 u56 56) u120 120),Z320,Z320⟩,⟨Z1161,(R Z6586 u94 94),Z1161,Z1161⟩,⟨Z2084,Z7572,Z2084,Z2084⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u43 Z532 43),(R (R Z5025 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1395 92),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u107 Z2276 107),Z3380⟩,⟨⟨Z813,(R Z5420 u87 87),Z813,Z813⟩,⟨(R Z1619 u87 87),(R Z7109 u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2517 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4300 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R (R Z5824 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1981,Z7436,Z1981,Z1981⟩,Z2769⟩,⟨⟨Z356,(R Z4818 u87 87),Z356,Z356⟩,⟨Z1207,Z6781,Z1207,Z1207⟩,⟨Z2175,(R Z7653 u94 94),Z2175,Z2175⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u92 Z597 92),Z5206,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1457 92),(R (R Z6950 u70 70) u94 94),(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,(R Z7259 u94 94),Z1742,Z1742⟩,(R u113 Z2549 113),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u87 87),(R (R Z5659 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,(R (R Z7323 u16 16) u94 94),Z1837,Z1837⟩,(R u113 Z2605 113)⟩,⟨⟨Z189,(R (R Z4574 u56 56) u120 120),Z189,Z189⟩,⟨Z1109,Z6006,Z1109,Z1109⟩,⟨Z2032,(R Z7503 u94 94),Z2032,Z2032⟩,Z2946⟩,⟨⟨Z399,Z4932,Z399,Z399⟩,⟨(R Z1275 u26 26),(R Z6848 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2225 43),(R Z7776 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z710 78),Z5290,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1517 u94 94),(R Z6980 u70 70),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u28 28),Z5715,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1876,(R Z7373 u16 16),Z1876,Z1876⟩,Z2669⟩,⟨⟨(R Z268 u14 14),(R (R Z4696 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z6366 u94 94),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2060,Z7541,Z2060,Z2060⟩,Z2993⟩,⟨⟨(R u78 Z492 78),(R Z4977 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1353 90),(R Z6889 u70 70),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2247 43),Z3324⟩,⟨⟨Z767,(R (R Z5378 u56 56) u120 120),Z767,Z767⟩,⟨Z1584,(R (R Z7059 u16 16) u94 94),Z1584,Z1584⟩,(R u49 Z2505 49),Z3575⟩⟩,⟨⟨⟨Z88,(R (R Z4106 u56 56) u120 120),Z88,Z88⟩,⟨(R u92 Z1032 92),Z5777,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 Z1925 109),(R Z7414 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z331,Z4781,Z331,Z331⟩,⟨Z1165,(R Z6724 u70 70),Z1165,Z1165⟩,⟨Z2093,(R Z7579 u94 94),Z2093,Z2093⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z548 107),Z5042,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z6933 u70 70),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,(R u45 Z2297 45),Z3395⟩,⟨⟨(R u78 Z817 78),(R (R Z5460 u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u64 Z1640 64),(R Z7138 u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2521 113),Z3641⟩⟩,⟨⟨⟨Z158,(R (R Z4355 u56 56) u120 120),Z158,Z158⟩,⟨Z1093,Z5835,Z1093,Z1093⟩,⟨(R Z1991 u70 70),(R Z7456 u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2779⟩,⟨⟨Z363,(R Z4823 u87 87),Z363,Z363⟩,⟨Z1215,Z6788,Z1215,Z1215⟩,⟨Z2179,(R Z7657 u94 94),Z2179,Z2179⟩,Z3158⟩,⟨⟨(R u92 Z608 92),(R Z5223 u87 87),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1466,(R Z6960 u70 70),Z1466,Z1466⟩,(R u45 Z2330 45),Z3465⟩,⟨⟨Z906,(R Z5532 u87 87),Z906,Z906⟩,⟨Z1769,(R (R Z7298 u16 16) u94 94),Z1769,Z1769⟩,(R u113 Z2553 113),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u87 87),(R (R Z5676 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R Z7329 u16 16),Z1849,Z1849⟩,(R u113 Z2616 113)⟩,⟨⟨Z193,(R (R Z4606 u56 56) u120 120),Z193,Z193⟩,⟨Z1113,(R (R Z6066 u70 70) u94 94),Z1113,Z1113⟩,⟨(R Z2043 u111 111),Z7507,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2975⟩,⟨⟨(R Z403 u70 70),Z4947,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u90 Z1284 90),(R Z6852 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),(R Z7783 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z5307 u56 56) u120 120),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1534,(R (R Z7003 u70 70) u94 94),Z1534,Z1534⟩,(R Z2457 u16 16),Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R Z5739 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1880,(R Z7384 u16 16),Z1880,Z1880⟩,(R Z2677 u120 120)⟩,⟨⟨(R Z272 u14 14),(R (R Z4712 u56 56) u120 120),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1152,Z6422,Z1152,Z1152⟩,⟨(R Z2072 u56 56),Z7552,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5000,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1382 u28 28),(R Z6904 u70 70),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u43 Z2252 43),Z3339⟩,⟨⟨(R Z775 u111 111),Z5395,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1601,Z7074,Z1601,Z1601⟩,(R u113 Z2509 113),Z3598⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4238 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R (R Z5784 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1943,Z7420,Z1943,Z1943⟩,Z2734⟩,⟨⟨(R Z347 u87 87),Z4794,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1170,(R Z6755 u94 94),Z1170,Z1170⟩,⟨(R Z2100 u120 120),(R Z7600 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u92 Z3098 92)⟩,⟨⟨Z559,Z5048,Z559,Z559⟩,⟨(R u92 Z1448 92),(R Z6938 u70 70),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u45 Z2310 45),Z3415⟩,⟨⟨Z828,(R (R Z5490 u56 56) u120 120),Z828,Z828⟩,⟨Z1659,(R Z7142 u94 94),Z1659,Z1659⟩,(R u49 Z2525 49),Z3671⟩⟩,⟨⟨⟨Z164,(R (R (R Z4406 u56 56) u87 87) u120 120),Z164,Z164⟩,⟨Z1097,(R (R Z5853 u56 56) u120 120),Z1097,Z1097⟩,⟨(R Z1995 u70 70),Z7461,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R Z2783 u120 120)⟩,⟨⟨Z372,(R (R Z4864 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1226 u56 56),Z6800,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2203,Z7663,Z2203,Z2203⟩,(R u64 Z3173 64)⟩,⟨⟨(R u45 Z631 45),Z5247,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1475,(R Z6965 u70 70),Z1475,Z1475⟩,(R u45 Z2335 45),Z3491⟩,⟨⟨Z921,(R Z5548 u87 87),Z921,Z921⟩,⟨Z1779,(R Z7303 u16 16),Z1779,Z1779⟩,(R u113 Z2557 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R (R Z5694 u56 56) u120 120),Z993,Z993⟩,⟨Z1858,(R (R Z7362 u16 16) u94 94),Z1858,Z1858⟩,Z2648⟩,⟨⟨(R u1 Z206 1),(R (R Z4660 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R Z6242 u16 16),Z1125,Z1125⟩,⟨(R Z2048 u111 111),Z7517,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2983⟩,⟨⟨(R u65 Z437 65),Z4961,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6864,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2238 107),(R Z7792 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z747 u16 16),(R Z5335 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (R Z7007 u70 70) u94 94),Z1572,Z1572⟩,(R Z2483 u111 111),Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1023 92),(R (R Z5748 u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1885,Z7400,Z1885,Z1885⟩,(R u49 Z2682 49)⟩,⟨⟨Z309,(R (R Z4716 u56 56) u120 120),Z309,Z309⟩,⟨Z1157,Z6438,Z1157,Z1157⟩,⟨Z2077,Z7567,Z2077,Z2077⟩,(R u107 Z3035 107)⟩,⟨⟨(R u43 Z519 43),Z5016,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1391 92),(R (R Z6917 u16 16) u70 70),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2272 107),Z3372⟩,⟨⟨(R u78 Z806 78),Z5410,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u127 Z1608 127),Z7095,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u113 Z2513 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4268,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1064,(R (R Z5807 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1962,Z7429,Z1962,Z1962⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z351 u87 87),Z4804,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1202,(R Z6774 u16 16),Z1202,Z1202⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7607,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z589 u28 28),Z5054,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z6942 u70 70),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,(R u109 Z2316 109),Z3434⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5500,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7215,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2529 49),Z3683⟩⟩,⟨⟨⟨Z174,Z4496,Z174,Z174⟩,⟨Z1101,Z5860,Z1101,Z1101⟩,⟨Z2018,Z7468,Z2018,Z2018⟩,Z2787⟩,⟨⟨Z384,(R (R Z4879 u56 56) u120 120),Z384,Z384⟩,⟨Z1241,(R Z6809 u94 94),Z1241,Z1241⟩,⟨(R u43 Z2211 43),Z7683,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5256,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,(R Z6969 u70 70),Z1503,Z1503⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R u90 Z926 90),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,(R Z7312 u16 16),Z1784,Z1784⟩,(R u49 Z2576 49),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24758 ok24758)
