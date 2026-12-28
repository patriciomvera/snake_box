import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32564 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 25812566074) (lf 3589) (lf 3589)) (node (lf 14911036971) (lf 7473263518194712) (lf 14911036971) (lf 14911036971)) (node (lf 106063) (lf 13769684058164) (lf 106063) (lf 106063)) (node (lf 130687) (lf 22832763916) (lf 130687) (lf 130687))) (node (node (lf 7048439726935172) (lf 11564214669328) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 32528492194) (lf 25786610718) (lf 32528492194) (lf 32528492194)) (node (lf 60951) (lf 30115135546) (lf 60951) (lf 60951)) (node (lf 198961) (lf 11429460593700) (lf 198961) (lf 198961))) (node (node (lf 14433815) (lf 8738937776406544) (lf 14433815) (lf 14433815)) (node (lf 17068248617112) (lf 15417634483240) (lf 17068248617112) (lf 17068248617112)) (node (lf 62771943) (lf 16522791673928) (lf 62771943) (lf 62771943)) (node (lf 205711) (lf 8175441015762982) (lf 205711) (lf 205711))) (node (node (lf 7661178377) (lf 7259820821862424) (lf 7661178377) (lf 7661178377)) (node (lf 50691248) (lf 8458291189422124) (lf 50691248) (lf 50691248)) (node (lf 17487022116046) (lf 11425702497288) (lf 17487022116046) (lf 17487022116046)) (node (lf 26217568286) (lf 12668290232370) (lf 26217568286) (lf 26217568286)))) (node (node (node (lf 43324037) (lf 30117283400) (lf 43324037) (lf 43324037)) (node (lf 14914706959) (lf 22560657438) (lf 14914706959) (lf 14914706959)) (node (lf 10892384841) (lf 30118812724) (lf 10892384841) (lf 10892384841)) (node (lf 26405626245184) (lf 25517651980) (lf 26405626245184) (lf 26405626245184))) (node (node (lf 10615529999) (lf 7259819748120592) (lf 10615529999) (lf 10615529999)) (node (lf 25684176551) (lf 17480549957662) (lf 25684176551) (lf 25684176551)) (node (lf 59093717) (lf 16521157978170) (lf 59093717) (lf 59093717)) (node (lf 201023) (lf 6697147352768548) (lf 201023) (lf 201023))) (node (node (lf 8138255) (lf 15420849429520) (lf 8138255) (lf 8138255)) (node (lf 21723960603692) (lf 8739490753450024) (lf 21723960603692) (lf 21723960603692)) (node (lf 6489413298765219880) (lf 8742244364378188) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 199555) (lf 6697148158074922) (lf 199555) (lf 199555))) (node (node (lf 22726658697) (lf 20416325656) (lf 22726658697) (lf 22726658697)) (node (lf 101959) (lf 8953896059334700) (lf 101959) (lf 101959)) (node (lf 12956660217192496) (lf 8174887233413128) (lf 12956660217192496) (lf 12956660217192496)) (node (lf 33328787486) (lf 13081412925496) (lf 33328787486) (lf 33328787486)))) (node (node (node (lf 52240007) (lf 10464699887632) (lf 52240007) (lf 52240007)) (node (lf 8737020433) (lf 14591636559902) (lf 8737020433) (lf 8737020433)) (node (lf 32405562063) (lf 17066889344054) (lf 32405562063) (lf 32405562063)) (node (lf 208141) (lf 11426507803662) (lf 208141) (lf 208141))) (node (node (lf 6581132809) (lf 12526286301200) (lf 6581132809) (lf 6581132809)) (node (lf 7664855577) (lf 16521157978142) (lf 7664855577) (lf 7664855577)) (node (lf 24422989) (lf 7262025213843520) (lf 24422989) (lf 24422989)) (node (lf 218441) (lf 13491047004196) (lf 218441) (lf 218441))) (node (node (lf 7125357093) (lf 20413168664) (lf 7125357093) (lf 7125357093)) (node (lf 17062196783) (lf 23100677164) (lf 17062196783) (lf 17062196783)) (node (lf 17074703667368) (lf 8953351672225876) (lf 17074703667368) (lf 17074703667368)) (node (lf 21915265040) (lf 16378081343530) (lf 21915265040) (lf 21915265040))) (node (node (lf 31319216777) (lf 8738251655375896) (lf 31319216777) (lf 31319216777)) (node (lf 14114132489) (lf 14182002491438) (lf 14114132489) (lf 14114132489)) (node (lf 127731) (lf 6909211901459464) (lf 127731) (lf 127731)) (node (lf 13767023562796) (lf 15968447265852) (lf 13767023562796) (lf 13767023562796)))) (node (node (node (lf 27015844487) (lf 19340999696) (lf 27015844487) (lf 27015844487)) (node (lf 25950507665) (lf 15231006) (lf 25950507665) (lf 25950507665)) (node (lf 8459670569717904) (lf 8739904949361718) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 199973) (lf 13075775780878) (lf 199973) (lf 199973))) (node (node (lf 28089589385) (lf 8738250581634064) (lf 28089589385) (lf 28089589385)) (node (lf 16257413657) (lf 22562233384) (lf 16257413657) (lf 16257413657)) (node (lf 118467) (lf 17072545394752) (lf 118467) (lf 118467)) (node (lf 213335) (lf 11704606938150) (lf 213335) (lf 213335))) (node (node (lf 5299825683971458054) (lf 11565288411160) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331158589) (lf 7050091661656108) (lf 17331158589) (lf 17331158589)) (node (lf 17075330607) (lf 9776435043336) (lf 17075330607) (lf 17075330607)) (node (lf 26212318232) (lf 6697698719199280) (lf 26212318232) (lf 26212318232))) (node (node (lf 8200149547) (lf 8457463871340568) (lf 8200149547) (lf 8200149547)) (node (lf 7614145052117128) (lf 17483234322478) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64868023) (lf 12116652214284) (lf 64868023) (lf 64868023)) (node (lf 32263430190) (lf 14319186124862) (lf 32263430190) (lf 32263430190))))) (node (node (node (node (lf 99973) (lf 32255041594) (lf 99973) (lf 99973)) (node (lf 8468585999) (lf 8951007156935704) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485732878) (lf 30115135540) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6886012574026480702) (lf 15965762901004) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 11278859) (lf 7259544870211600) (lf 11278859) (lf 11278859)) (node (lf 8201201189) (lf 28476208158) (lf 8201201189) (lf 8201201189)) (node (lf 111255) (lf 14595394670650) (lf 111255) (lf 111255)) (node (lf 197939) (lf 11429478419492) (lf 197939) (lf 197939))) (node (node (lf 24467549830) (lf 7472850127589392) (lf 24467549830) (lf 24467549830)) (node (lf 16524801587) (lf 14041341785128) (lf 16524801587) (lf 16524801587)) (node (lf 64872167) (lf 8953350061613128) (lf 64872167) (lf 64872167)) (node (lf 215409) (lf 14315952306214) (lf 215409) (lf 215409))) (node (node (lf 6587435529) (lf 8737564460603416) (lf 6587435529) (lf 6587435529)) (node (lf 102083) (lf 15420856769580) (lf 102083) (lf 102083)) (node (lf 15195755089) (lf 11425720323080) (lf 15195755089) (lf 15195755089)) (node (lf 24470383646) (lf 12668308058162) (lf 24470383646) (lf 24470383646)))) (node (node (node (lf 51726981) (lf 30118872654) (lf 51726981) (lf 51726981)) (node (lf 6589012521) (lf 30108831774) (lf 6589012521) (lf 6589012521)) (node (lf 10892382737) (lf 16521157978164) (lf 10892382737) (lf 10892382737)) (node (lf 218023) (lf 31972685836) (lf 218023) (lf 218023))) (node (node (lf 27821153927) (lf 8737563386861584) (lf 27821153927) (lf 27821153927)) (node (lf 33200369319) (lf 17069305270302) (lf 33200369319) (lf 33200369319)) (node (lf 65389273) (lf 33344778298) (lf 65389273) (lf 65389273)) (node (lf 215361) (lf 12254094320676) (lf 215361) (lf 215361))) (node (node (lf 17055249) (lf 15421654738960) (lf 17055249) (lf 17055249)) (node (lf 8740697631) (lf 8739765631359016) (lf 8740697631) (lf 8740697631)) (node (lf 33483510503) (lf 8458845508642894) (lf 33483510503) (lf 33483510503)) (node (lf 211867) (lf 6486179362923562) (lf 211867) (lf 211867))) (node (node (lf 31319216807) (lf 14176633776152) (lf 31319216807) (lf 31319216807)) (node (lf 52792967) (lf 34124359726) (lf 52792967) (lf 52792967)) (node (lf 63299281) (lf 7330599735944200) (lf 63299281) (lf 63299281)) (node (lf 22591334440) (lf 16379960391736) (lf 22591334440) (lf 22591334440)))) (node (node (node (lf 70153) (lf 6765864145661968) (lf 70153) (lf 70153)) (node (lf 15179469329) (lf 17477865592862) (lf 15179469329) (lf 15179469329)) (node (lf 28105347729) (lf 8950049110786102) (lf 28105347729) (lf 28105347729)) (node (lf 211225) (lf 11701385712654) (lf 211225) (lf 211225))) (node (node (lf 10884489743) (lf 14175560034320) (lf 10884489743) (lf 10884489743)) (node (lf 16257413687) (lf 33344778270) (lf 16257413687) (lf 16257413687)) (node (lf 59093200) (lf 8739768852584512) (lf 59093200) (lf 59093200)) (node (lf 218445) (lf 22045292580) (lf 218445) (lf 218445))) (node (node (lf 5263725831013024772) (lf 13764315331608) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062194719) (lf 14591636560940) (lf 17062194719) (lf 17062194719)) (node (lf 120491) (lf 17488091872376) (lf 120491) (lf 120491)) (node (lf 13426105548816) (lf 13079551179818) (lf 13426105548816) (lf 13426105548816))) (node (node (lf 8175441434724488) (lf 14039194301464) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 5912387943877871624) (lf 17480549957678) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 126583) (lf 8176261622958088) (lf 126583) (lf 126583)) (node (lf 16515802652716) (lf 15969252575292) (lf 16515802652716) (lf 16515802652716)))) (node (node (node (lf 20573393541) (lf 13763241589776) (lf 20573393541) (lf 20573393541)) (node (lf 13217941246096) (lf 27669325854) (lf 13217941246096) (lf 13217941246096)) (node (lf 11969020535546948) (lf 8740317266225206) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 208165) (lf 16374323247118) (lf 208165) (lf 208165))) (node (node (lf 27955371144) (lf 14038120559632) (lf 27955371144) (lf 27955371144)) (node (lf 33470902967) (lf 16515252378664) (lf 33470902967) (lf 33470902967)) (node (lf 120483) (lf 8953898743689280) (lf 120483) (lf 120483)) (node (lf 221527) (lf 6274935152992294) (lf 221527) (lf 221527))) (node (node (lf 15829951401634) (lf 7259545943953432) (lf 15829951401634) (lf 15829951401634)) (node (lf 8740172337) (lf 15418977714220) (lf 8740172337) (lf 8740172337)) (node (lf 6597218146260130862) (lf 5992631513925640) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 21917362200) (lf 13080339183664) (lf 21917362200) (lf 21917362200))) (node (node (lf 8199099917) (lf 7261744967225368) (lf 8199099917) (lf 8199099917)) (node (lf 8177645701662856) (lf 17486992433198) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 13238136269754424) (lf 13078728558604) (lf 13238136269754424) (lf 13238136269754424)) (node (lf 26220194868) (lf 14319991431236) (lf 26220194868) (lf 26220194868))))) (node (node (node (node (lf 68101) (lf 14044996081728) (lf 68101) (lf 68101)) (node (lf 6319525391) (lf 8951419473799192) (lf 6319525391) (lf 6319525391)) (node (lf 32132931215) (lf 30117236788) (lf 32132931215) (lf 32132931215)) (node (lf 66972910) (lf 23638073356) (lf 66972910) (lf 66972910))) (node (node (lf 9434636550935556) (lf 8737288508952592) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 21173666605604) (lf 34124362782) (lf 21173666605604) (lf 21173666605604)) (node (lf 33074285718) (lf 17481623703610) (lf 33074285718) (lf 33074285718)) (node (lf 213303) (lf 11704338502692) (lf 213303) (lf 213303))) (node (node (lf 9857679021583368) (lf 8950593766330384) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 11056284949313066) (lf 15418976665640) (lf 11056284949313066) (lf 11056284949313066)) (node (lf 60657319) (lf 8458432923343948) (lf 60657319) (lf 60657319)) (node (lf 203659) (lf 6909215927991334) (lf 203659) (lf 203659))) (node (node (lf 14103628297) (lf 13764315339800) (lf 14103628297) (lf 14103628297)) (node (lf 28642218693) (lf 8458840945240108) (lf 28642218693) (lf 28642218693)) (node (lf 15195742769) (lf 6696731277808648) (lf 15195742769) (lf 15195742769)) (node (lf 26222821406) (lf 23924340786) (lf 26222821406) (lf 26222821406)))) (node (node (node (lf 10231303) (lf 32271074928) (lf 10231303) (lf 10231303)) (node (lf 8737021481) (lf 23097530398) (lf 8737021481) (lf 8737021481)) (node (lf 15187876369) (lf 33344778292) (lf 15187876369) (lf 15187876369)) (node (lf 200969) (lf 31172120588) (lf 200969) (lf 200969))) (node (node (lf 54075535) (lf 13213483686928) (lf 54075535) (lf 54075535)) (node (lf 8668436978558118) (lf 16520084232222) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 65385113) (lf 17488066179130) (lf 65385113) (lf 65385113)) (node (lf 200005) (lf 12254112146468) (lf 200005) (lf 200005))) (node (node (lf 20003) (lf 16522776993808) (lf 20003) (lf 20003)) (node (lf 17062723127) (lf 8458840408369192) (lf 17062723127) (lf 17062723127)) (node (lf 33483510473) (lf 17072549064782) (lf 33483510473) (lf 33483510473)) (node (lf 219519) (lf 12667216490538) (lf 219519) (lf 219519))) (node (node (lf 24876765861) (lf 17062862809112) (lf 24876765861) (lf 24876765861)) (node (lf 102985) (lf 30112508974) (lf 102985) (lf 102985)) (node (lf 32409232049) (lf 8175436989231112) (lf 32409232049) (lf 32409232049)) (node (lf 30115975208) (lf 8176268065409080) (lf 30115975208) (lf 30115975208)))) (node (node (node (lf 9808654857) (lf 7469551592681488) (lf 9808654857) (lf 9808654857)) (node (lf 5480321169996402704) (lf 25786604574) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 32405562057) (lf 8739492632498230) (lf 32405562057) (lf 32405562057)) (node (lf 220441) (lf 12113702576142) (lf 220441) (lf 220441))) (node (node (lf 12853773) (lf 17061789067280) (lf 12853773) (lf 12853773)) (node (lf 8739121705) (lf 17488066179102) (lf 8739121705) (lf 8739121705)) (node (lf 59093200) (lf 8458431312731200) (lf 59093200) (lf 59093200)) (node (lf 216399) (lf 13078745873444) (lf 216399) (lf 216399))) (node (node (lf 11842341913732) (lf 30104632344) (lf 11842341913732) (lf 11842341913732)) (node (lf 50429622) (lf 17477865593900) (lf 50429622) (lf 50429622)) (node (lf 120493) (lf 11700575672328) (lf 120493) (lf 120493)) (node (lf 14594739316752) (lf 14316501770282) (lf 14594739316752) (lf 14594739316752))) (node (node (lf 14376787499) (lf 16513104901144) (lf 14376787499) (lf 14376787499)) (node (lf 31327621829) (lf 30118287406) (lf 31327621829) (lf 31327621829)) (node (lf 65400563) (lf 14311938367496) (lf 65400563) (lf 65400563)) (node (lf 24470383662) (lf 16383181627452) (lf 24470383662) (lf 24470383662)))) (node (node (node (lf 27022135941) (lf 30102535184) (lf 27022135941) (lf 27022135941)) (node (lf 16518490706064) (lf 33317480478) (lf 16518490706064) (lf 16518490706064)) (node (lf 111317) (lf 17484859636790) (lf 111317) (lf 111317)) (node (lf 207143) (lf 7331837491841038) (lf 207143) (lf 207143))) (node (node (lf 27963499144) (lf 17061789070352) (lf 27963499144) (lf 27963499144)) (node (lf 25952604825) (lf 13766462826536) (lf 25952604825) (lf 25952604825)) (node (lf 16661580711074) (lf 8458294947518536) (lf 16661580711074) (lf 16661580711074)) (node (lf 207763) (lf 7330466323521574) (lf 207763) (lf 207763))) (node (node (lf 86569) (lf 8737289582694424) (lf 86569) (lf 86569)) (node (lf 33849917) (lf 7472853885685804) (lf 33849917) (lf 33849917)) (node (lf 32409243343) (lf 6696318960945160) (lf 32409243343) (lf 32409243343)) (node (lf 14182424550424) (lf 16378886649904) (lf 14182424550424) (lf 14182424550424))) (node (node (lf 8199096845) (lf 8739488605966360) (lf 8199096845) (lf 8199096845)) (node (lf 10891859525) (lf 14592978742324) (lf 10891859525) (lf 10891859525)) (node (lf 13238136266076216) (lf 16377276024844) (lf 13238136266076216) (lf 13238136266076216)) (lf 32255041588)))) (node (node (node (node (lf 9705989) (lf 30115987520) (lf 9705989) (lf 9705989)) (node (lf 14910510607) (lf 8742237385056280) (lf 14910510607) (lf 14910510607)) (node (lf 31998451342) (lf 14183613110324) (lf 31998451342) (lf 31998451342)) (node (lf 17347441265) (lf 23906509836) (lf 17347441265) (lf 17347441265))) (node (node (lf 9434640309819908) (lf 6415394811697168) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 5588619561984091158) (lf 14594320924702) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 14596199980090) (lf 23374361) (lf 23374361)) (node (lf 210235) (lf 8385584908751908) (lf 210235) (lf 210235))) (node (node (lf 48575113) (lf 8458287431325712) (lf 48575113) (lf 48575113)) (node (lf 8202775085) (lf 7261747114709032) (lf 8202775085) (lf 8202775085)) (node (lf 16270021161) (lf 8951426453121100) (lf 16270021161) (lf 16270021161)) (node (lf 215971) (lf 16377549216806) (lf 215971) (lf 215971))) (node (node (lf 14107824649) (lf 16513104895000) (lf 14107824649) (lf 14107824649)) (node (lf 7473132551373956) (lf 17072540151852) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 17343750705) (lf 6486037360566280) (lf 17343750705) (lf 17343750705)) (node (lf 28505319454) (lf 13080624921650) (lf 28505319454) (lf 28505319454)))) (node (node (node (lf 43848327) (lf 34150123134) (lf 43848327) (lf 43848327)) (node (lf 15183667759) (lf 13217241782302) (lf 15183667759) (lf 15183667759)) (node (lf 28105874065) (lf 17488066179124) (lf 28105874065) (lf 28105874065)) (node (lf 198925) (lf 7329638468569102) (lf 198925) (lf 198925))) (node (node (lf 4464141) (lf 30102543376) (lf 4464141) (lf 4464141)) (node (lf 8668436843023510) (lf 16520352668702) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42571) (lf 15420056703040) (lf 42571) (lf 42571)) (node (lf 211273) (lf 8175440747327524) (lf 211273) (lf 211273))) (node (node (lf 85667) (lf 8953342545420304) (lf 85667) (lf 85667)) (node (lf 8471211567) (lf 17072539103272) (lf 8471211567) (lf 8471211567)) (node (lf 17074703682760) (lf 16522794819668) (lf 17074703682760) (lf 17074703682760)) (node (lf 13420736819216) (lf 13079533877290) (lf 13420736819216) (lf 13420736819216))) (node (node (lf 31321313957) (lf 7190139271932952) (lf 31321313957) (lf 31321313957)) (node (lf 14112034313) (lf 33317483566) (lf 14112034313) (lf 14112034313)) (node (lf 32407659185) (lf 14311925774344) (lf 32407659185) (lf 32407659185)) (node (lf 12530072972332) (lf 8389848200695864) (lf 12530072972332) (lf 12530072972332)))) (node (node (node (lf 4758337233298133510) (lf 8947295231422480) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 23801975441) (lf 32241638430) (lf 23801975441) (lf 23801975441)) (node (lf 8459670569720008) (lf 8739767510407222) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 217375) (lf 12663458394126) (lf 217375) (lf 217375))) (node (node (lf 21242377) (lf 7190138198191120) (lf 21242377) (lf 21242377)) (node (lf 16255314473) (lf 15416292300840) (lf 16255314473) (lf 16255314473)) (node (lf 58987) (lf 8458843629594688) (lf 58987) (lf 58987)) (node (lf 212309) (lf 16377280781348) (lf 212309) (lf 212309))) (node (node (lf 23128786052) (lf 6063277284020248) (lf 23128786052) (lf 23128786052)) (node (lf 34141732534) (lf 15417635531820) (lf 34141732534) (lf 34141732534)) (node (lf 105133) (lf 14311925749768) (lf 105133) (lf 105133)) (node (lf 16518884679696) (lf 6697286402335792) (lf 16518884679696) (lf 16518884679696))) (node (node (lf 31452124834) (lf 7190826466705432) (lf 31452124834) (lf 31452124834)) (node (lf 31329723081) (lf 17070110579758) (lf 31329723081) (lf 31329723081)) (node (lf 66973427) (lf 12113699413004) (lf 66973427) (lf 66973427)) (node (lf 28505319470) (lf 31977430076) (lf 28505319470) (lf 28505319470)))) (node (node (node (lf 27022144137) (lf 6063276210278416) (lf 27022144137) (lf 27022144137)) (node (lf 15450532403) (lf 30112508958) (lf 15450532403) (lf 15450532403)) (node (lf 61017) (lf 13769684058170) (lf 61017) (lf 61017)) (node (lf 199979) (lf 5992772710976548) (lf 199979) (lf 199979))) (node (node (lf 55652484) (lf 7261194137665552) (lf 55652484) (lf 55652484)) (node (lf 13219017609368) (lf 17065010292776) (lf 13219017609368) (lf 13219017609368)) (node (lf 118375) (lf 8739907365280840) (lf 118375) (lf 118375)) (node (lf 201065) (lf 8175028698899494) (lf 201065) (lf 201065))) (node (node (lf 14103629349) (lf 11840166320152) (lf 14103629349) (lf 14103629349)) (node (lf 33849905) (lf 8950597524426796) (lf 33849905) (lf 33849905)) (node (lf 8953355324476622) (lf 11288281368584) (lf 8953355324476622) (lf 8953355324476622)) (node (lf 17064347627544) (lf 8386960908909616) (lf 17064347627544) (lf 17064347627544))) (node (node (lf 23667758244) (lf 15420583090200) (lf 23667758244) (lf 23667758244)) (node (lf 11687544482993164) (lf 28476208180) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 65385145) (lf 22295890956) (lf 65385145) (lf 65385145)) (lf 30112564790))))) (node (node (node (node (node (lf 5639) (lf 26222821434) (lf 5639) (lf 5639)) (node (lf 8468586023) (lf 15420851526680) (lf 8468586023) (lf 8468586023)) (node (lf 14919441935) (lf 14044563013684) (lf 14919441935) (lf 14919441935)) (node (lf 17347436095) (lf 13079533868044) (lf 17347436095) (lf 17347436095))) (node (node (lf 7048439728771718) (lf 6766963657297936) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 63530658) (lf 26862449694) (lf 63530658) (lf 63530658)) (node (lf 6165082517612825622) (lf 16518473613370) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 201009) (lf 6696460157996068) (lf 201009) (lf 201009))) (node (node (lf 40185479) (lf 8950044010512400) (lf 40185479) (lf 40185479)) (node (lf 8471737907) (lf 8456778824051752) (lf 8471737907) (lf 8471737907)) (node (lf 64869095) (lf 17072547491912) (lf 64869095) (lf 64869095)) (node (lf 209263) (lf 12666697445414) (lf 209263) (lf 209263))) (node (node (lf 14107824679) (lf 7470927055968280) (lf 14107824679) (lf 14107824679)) (node (lf 50688176) (lf 8739766168229932) (lf 50688176) (lf 50688176)) (node (lf 17486886587598) (lf 6696456399899656) (lf 17486886587598) (lf 17486886587598)) (node (lf 51141662) (lf 6697698987634738) (lf 51141662) (lf 51141662)))) (node (node (node (lf 51712645) (lf 30117299784) (lf 51712645) (lf 51712645)) (node (lf 5444222897855681550) (lf 22562230302) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15187877453) (lf 16520352668724) (lf 15187877453) (lf 15187877453)) (node (lf 199555) (lf 26324531212) (lf 199555) (lf 199555))) (node (node (lf 10615537167) (lf 7470925982226448) (lf 10615537167) (lf 10615537167)) (node (lf 25684176535) (lf 14595394670622) (lf 25684176535) (lf 25684176535)) (node (lf 56994505) (lf 17070915889210) (lf 56994505) (lf 56994505)) (node (lf 209815) (lf 7330466055086116) (lf 209815) (lf 209815))) (node (node (lf 10069198377856014) (lf 8458424870280208) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 97855) (lf 8950596987555880) (lf 97855) (lf 97855)) (node (lf 6489131342348980264) (lf 8953350598484044) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 201607) (lf 7330466860392490) (lf 201607) (lf 201607))) (node (node (lf 31317118629) (lf 13214557431832) (lf 31317118629) (lf 31317118629)) (node (lf 20746823) (lf 24441808942) (lf 20746823) (lf 20746823)) (node (lf 6633810031208865840) (lf 8385993467518984) (lf 6633810031208865840) (lf 6633810031208865840)) (node (lf 33337176094) (lf 13493731358776) (lf 33337176094) (lf 33337176094)))) (node (node (node (lf 43855495) (lf 10464701460496) (lf 43855495) (lf 43855495)) (node (lf 15183667757) (lf 30109882398) (lf 15183667757) (lf 15183667757)) (node (lf 30253883025) (lf 17479207777334) (lf 30253883025) (lf 30253883025)) (node (lf 197903) (lf 11426525629454) (lf 197903) (lf 197903))) (node (node (lf 10876100105) (lf 13213483690000) (lf 10876100105) (lf 10876100105)) (node (lf 16255315509) (lf 17070915889182) (lf 16255315509) (lf 16255315509)) (node (lf 48719) (lf 7473131447949376) (lf 48719) (lf 48719)) (node (lf 211277) (lf 14315683870756) (lf 211277) (lf 211277))) (node (node (lf 7124306437) (lf 20414741528) (lf 7124306437) (lf 7124306437)) (node (lf 17062196767) (lf 13766999694380) (lf 17062196767) (lf 17062196767)) (node (lf 120427) (lf 8953901428043860) (lf 120427) (lf 120427)) (node (lf 12528860032016) (lf 22850598954) (lf 12528860032016) (lf 12528860032016))) (node (node (lf 31321313929) (lf 8949357889481752) (lf 31321313929) (lf 31321313929)) (node (lf 5912387943877872708) (lf 30115135534) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 124629) (lf 7331424369671176) (lf 124629) (lf 124629)) (node (lf 30109882403) (lf 16380765699132) (lf 30109882403) (lf 30109882403)))) (node (node (node (lf 22722974343) (lf 12526286289936) (lf 22722974343) (lf 22722974343)) (node (lf 32397157033) (lf 25786607646) (lf 32397157033) (lf 32397157033)) (node (lf 8459670569193616) (lf 8951011183467574) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 202021) (lf 13488094214158) (lf 202021) (lf 202021))) (node (node (lf 28097979023) (lf 8949356815739920) (lf 28097979023) (lf 28097979023)) (node (lf 16255308313) (lf 12529507523624) (lf 16255308313) (lf 16255308313)) (node (lf 118435) (lf 17484862258240) (lf 118435) (lf 118435)) (node (lf 214359) (lf 6696735304340518) (lf 214359) (lf 214359))) (node (node (lf 24606232199) (lf 6766964731039768) (lf 24606232199) (lf 24606232199)) (node (lf 17071673) (lf 7190829151060012) (lf 17071673) (lf 17071673)) (node (lf 15195741743) (lf 7328125834763272) (lf 15195741743) (lf 15195741743)) (node (lf 11841667356696) (lf 6908804953305136) (lf 11841667356696) (lf 11841667356696))) (node (node (lf 6588487181) (lf 8738938850148376) (lf 6588487181) (lf 6588487181)) (node (lf 8177095005538440) (lf 32271032366) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 127609) (lf 12254091692044) (lf 127609) (lf 127609)) (node (lf 33337176110) (lf 15968453578814) (lf 33337176110) (lf 33337176110))))) (node (node (node (node (lf 83591) (lf 32263430202) (lf 83591) (lf 83591)) (node (lf 14914708015) (lf 15421656836120) (lf 14914708015) (lf 14914708015)) (node (lf 6020685853485730830) (lf 16518473613364) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6886012573489609790) (lf 16378081334284) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 11279883) (lf 7470651104317456) (lf 11279883) (lf 11279883)) (node (lf 8202250789) (lf 58749982) (lf 8202250789) (lf 8202250789)) (node (lf 126663) (lf 30117236794) (lf 126663) (lf 126663)) (node (lf 212277) (lf 6204153822991396) (lf 212277) (lf 212277))) (node (node (lf 78361) (lf 15420044120080) (lf 78361) (lf 78361)) (node (lf 8471209515) (lf 30108841000) (lf 8471209515) (lf 8471209515)) (node (lf 62770887) (lf 8953899817431112) (lf 62770887) (lf 62770887)) (node (lf 216433) (lf 15965226039334) (lf 216433) (lf 216433))) (node (node (lf 14105727525) (lf 8948670694709272) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 8739903607184428) (lf 100933) (lf 100933)) (node (lf 15195755057) (lf 6204150064894984) (lf 15195755057) (lf 15195755057)) (node (lf 26220194846) (lf 13080607619122) (lf 26220194846) (lf 26220194846)))) (node (node (node (lf 69127) (lf 30120429140) (lf 69127) (lf 69127)) (node (lf 8737021485) (lf 16515252375582) (lf 8737021485) (lf 8737021485)) (node (lf 15187877393) (lf 17070915889204) (lf 15187877393) (lf 15187877393)) (node (lf 220075) (lf 33585164) (lf 220075) (lf 220075))) (node (node (lf 37822086) (lf 8948669620967440) (lf 37822086) (lf 37822086)) (node (lf 25683650215) (lf 17481623703582) (lf 25683650215) (lf 25683650215)) (node (lf 59093657) (lf 34150087738) (lf 59093657) (lf 59093657)) (node (lf 217409) (lf 6697284791723044) (lf 217409) (lf 217409))) (node (node (lf 17052177) (lf 8458837187143696) (lf 17052177) (lf 17052177)) (node (lf 17062723131) (lf 15420855721000) (lf 17062723131) (lf 17062723131)) (node (lf 33481412297) (lf 8740320487450702) (lf 33481412297) (lf 33481412297)) (node (lf 213375) (lf 12254899627050) (lf 213375) (lf 213375))) (node (node (lf 24874667657) (lf 14588952209432) (lf 24874667657) (lf 24874667657)) (node (lf 60661447) (lf 24442858542) (lf 60661447) (lf 60661447)) (node (lf 63299249) (lf 8175024672367624) (lf 63299249) (lf 63299249)) (node (lf 12529536101416) (lf 24729647160) (lf 12529536101416) (lf 12529536101416)))) (node (node (node (lf 5509489161) (lf 7047339124469776) (lf 5509489161) (lf 5509489161)) (node (lf 15183667729) (lf 13655070) (lf 15183667729) (lf 15183667729)) (node (lf 32405562061) (lf 7472855227863094) (lf 32405562061) (lf 32405562061)) (node (lf 214297) (lf 6696732083115022) (lf 214297) (lf 214297))) (node (node (lf 4463113) (lf 14587878467600) (lf 4463113) (lf 4463113)) (node (lf 7664849433) (lf 34150087710) (lf 7664849433) (lf 7664849433)) (node (lf 59093200) (lf 8950875086690368) (lf 59093200) (lf 59093200)) (node (lf 210255) (lf 7331428127767588) (lf 210255) (lf 210255))) (node (node (lf 5263726380768838660) (lf 14039194287128) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062190623) (lf 30109883436) (lf 17062190623) (lf 17062190623)) (node (lf 62772907) (lf 8953905186140272) (lf 62772907) (lf 62772907)) (node (lf 14040688531472) (lf 8176266186360874) (lf 14040688531472) (lf 14040688531472))) (node (node (lf 8175442375036040) (lf 14176633779224) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31325523653) (lf 30117236782) (lf 31325523653) (lf 31325523653)) (node (lf 33354359) (lf 13487304640520) (lf 33354359) (lf 33354359)) (node (lf 17065558470700) (lf 16381571008572) (lf 17065558470700) (lf 17065558470700)))) (node (node (node (lf 22720877189) (lf 14038120545296) (lf 22720877189) (lf 22720877189)) (node (lf 16518490708136) (lf 28476205086) (lf 16518490708136) (lf 16518490708136)) (node (lf 11969020535546948) (lf 8951423500331062) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 197927) (lf 19092502542) (lf 197927) (lf 197927))) (node (node (lf 14317311564936) (lf 14587878470672) (lf 14317311564936) (lf 14317311564936)) (node (lf 24878338713) (lf 17065010289704) (lf 24878338713) (lf 24878338713)) (node (lf 124611) (lf 7262026287585352) (lf 124611) (lf 124611)) (node (lf 210267) (lf 6486041387098150) (lf 210267) (lf 210267))) (node (node (lf 15828072088710) (lf 7470652178059288) (lf 15828072088710) (lf 15828072088710)) (node (lf 17070649) (lf 8457466555695148) (lf 17070649) (lf 17070649)) (node (lf 6597710727469374510) (lf 6203737748031496) (lf 6597710727469374510) (lf 6597710727469374510)) (node (lf 26212332568) (lf 13492657616944) (lf 26212332568) (lf 26212332568))) (node (node (lf 8200149541) (lf 7472851201331224) (lf 8200149541) (lf 8200149541)) (node (lf 20748875) (lf 17488066179118) (lf 20748875) (lf 20748875)) (node (lf 13238136269746232) (lf 13491046991884) (lf 13238136269746232) (lf 13238136269746232)) (node (lf 42759220) (lf 15969258885188) (lf 42759220) (lf 42759220))))) (node (node (node (node (lf 3412485) (lf 14182435036224) (lf 3412485) (lf 3412485)) (node (lf 14910510631) (lf 16522779090968) (lf 14910510631) (lf 14910510631)) (node (lf 32132402831) (lf 16519547359284) (lf 32132402831) (lf 32132402831)) (node (lf 66972862) (lf 13080339177484) (lf 66972862) (lf 66972862))) (node (node (lf 4830535838627795972) (lf 8948394743058448) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 93751) (lf 13769684058142) (lf 93751) (lf 93751)) (node (lf 111193) (lf 30118287418) (lf 111193) (lf 111193)) (node (lf 214327) (lf 6696735035905060) (lf 214327) (lf 214327))) (node (node (lf 40185481) (lf 7262018771392528) (lf 40185481) (lf 40185481)) (node (lf 11056284949046314) (lf 8457466018824232) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 8671741968485542) (lf 15421670467660) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 211321) (lf 8175853332626470) (lf 211321) (lf 211321))) (node (node (lf 7663276553) (lf 14039194295320) (lf 7663276553) (lf 7663276553)) (node (lf 27567426181) (lf 8740315924047916) (lf 27567426181) (lf 27567426181)) (node (lf 17343763025) (lf 7330049980126216) (lf 17343763025) (lf 17343763025)) (node (lf 26894700574) (lf 6909217538604082) (lf 26894700574) (lf 26894700574)))) (node (node (node (lf 18619911) (lf 33344800376) (lf 18619911) (lf 18619911)) (node (lf 6589010449) (lf 23099103262) (lf 6589010449) (lf 6589010449)) (node (lf 15187874321) (lf 34150087732) (lf 15187874321) (lf 15187874321)) (node (lf 201993) (lf 5992632319232014) (lf 201993) (lf 201993))) (node (node (lf 54075014) (lf 13763241597968) (lf 54075014) (lf 54075014)) (node (lf 8668436978558102) (lf 17069842143262) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 48733) (lf 7191381591232576) (lf 48733) (lf 48733)) (node (lf 202053) (lf 12666411184164) (lf 202053) (lf 202053))) (node (node (lf 22051) (lf 17072532811792) (lf 22051) (lf 22051)) (node (lf 8740691487) (lf 8740315387177000) (lf 8740691487) (lf 8740691487)) (node (lf 33483510441) (lf 17484865928270) (lf 33483510441) (lf 33483510441)) (node (lf 221567) (lf 6908804147998762) (lf 221567) (lf 221567))) (node (node (lf 23800924809) (lf 17475181242392) (lf 23800924809) (lf 23800924809)) (node (lf 14112034373) (lf 17066889341998) (lf 14112034373) (lf 14112034373)) (node (lf 63296209) (lf 12662670913544) (lf 63296209) (lf 63296209)) (node (lf 16518890971176) (lf 13493747091512) (lf 16518890971176) (lf 16518890971176)))) (node (node (node (lf 4757210232804084740) (lf 15413601644560) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5480322201191731216) (lf 26862443550) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 30253879953) (lf 8950598866604086) (lf 30253879953) (lf 30253879953)) (node (lf 210207) (lf 6697144399978510) (lf 210207) (lf 210207))) (node (node (lf 21242381) (lf 17474107500560) (lf 21242381) (lf 21242381)) (node (lf 8739121689) (lf 7048716735240232) (lf 8739121689) (lf 8739121689)) (node (lf 52837) (lf 8739906291539008) (lf 52837) (lf 52837)) (node (lf 218447) (lf 8177090014781476) (lf 218447) (lf 218447))) (node (node (lf 23129574050) (lf 16513104886808) (lf 23129574050) (lf 23129574050)) (node (lf 34141732534) (lf 14041878652972) (lf 34141732534) (lf 34141732534)) (node (lf 123597) (lf 12112894105608) (lf 123597) (lf 123597)) (node (lf 30107574288) (lf 15965769224234) (lf 30107574288) (lf 30107574288))) (node (node (lf 5370334616419582986) (lf 17062862812184) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 28104297097) (lf 17069842143278) (lf 28104297097) (lf 28104297097)) (node (lf 66974455) (lf 15961205821448) (lf 66974455) (lf 66974455)) (node (lf 42759214) (lf 27950882876) (lf 42759214) (lf 42759214)))) (node (node (node (lf 22722978441) (lf 16512031144976) (lf 22722978441) (lf 22722978441)) (node (lf 8457467242565776) (lf 34124359710) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 109253) (lf 8742241411588150) (lf 109253) (lf 109253)) (node (lf 208167) (lf 8176262428264462) (lf 208167) (lf 208167))) (node (node (lf 78469) (lf 17474107503632) (lf 78469) (lf 78469)) (node (lf 33470902953) (lf 14041341782056) (lf 33470902953) (lf 33470902953)) (node (lf 27576901) (lf 8739769926326344) (lf 27576901) (lf 27576901)) (node (lf 220075) (lf 8174891259944998) (lf 220075) (lf 220075))) (node (node (lf 6587436581) (lf 8948395816800280) (lf 6587436581) (lf 6587436581)) (node (lf 17068593) (lf 15420051460140) (lf 17068593) (lf 17068593)) (node (lf 34288819919) (lf 6907425195051016) (lf 34288819919) (lf 34288819919)) (node (lf 30107578392) (lf 23655905328) (lf 30107578392) (lf 30107578392))) (node (node (lf 46488235) (lf 8950594840072216) (lf 46488235) (lf 46488235)) (node (lf 10891856397) (lf 30112508980) (lf 10891856397) (lf 10891856397)) (node (lf 65400505) (lf 22045280268) (lf 65400505) (lf 65400505)) (lf 33328787508)))) (node (node (node (node (lf 18094597) (lf 16518897262656) (lf 18094597) (lf 18094597)) (node (lf 8468057615) (lf 8953343619162136) (lf 8468057615) (lf 8468057615)) (node (lf 16383207115918) (lf 30118287412) (lf 16383207115918) (lf 16383207115918)) (node (lf 17347441217) (lf 24711819276) (lf 17347441217) (lf 17347441217))) (node (node (lf 73231) (lf 6767238535206928) (lf 73231) (lf 73231)) (node (lf 5588619561984085014) (lf 30115135518) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765065) (lf 16520352668730) (lf 31765065) (lf 31765065)) (node (lf 212283) (lf 11704356328484) (lf 212283) (lf 212283))) (node (node (lf 56963721) (lf 8739762410133520) (lf 56963721) (lf 56963721)) (node (lf 8740170285) (lf 7472853348814888) (lf 8740170285) (lf 8740170285)) (node (lf 15194165801) (lf 16522792722508) (lf 15194165801) (lf 15194165801)) (node (lf 217465) (lf 6274935689863210) (lf 217465) (lf 217465))) (node (node (lf 5335924988247820296) (lf 17062862806040) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 14045668541572) (lf 17484857015340) (lf 14045668541572) (lf 14045668541572)) (node (lf 12956660217204816) (lf 12112897269768) (lf 12956660217204816) (lf 12956660217204816)) (node (lf 58803742) (lf 8176267260102706) (lf 58803742) (lf 58803742)))) (node (node (node (lf 52236935) (lf 10464695693328) (lf 52236935) (lf 52236935)) (node (lf 15179472401) (lf 13766999693342) (lf 15179472401) (lf 15179472401)) (node (lf 30253883081) (lf 13218583966774) (lf 30253883081) (lf 30253883081)) (node (lf 199949) (lf 11289086674958) (lf 199949) (lf 199949))) (node (node (lf 6581132813) (lf 16512031153168) (lf 6581132813) (lf 6581132813)) (node (lf 94777) (lf 17070110579742) (lf 94777) (lf 94777)) (node (lf 63059) (lf 8458018995867712) (lf 63059) (lf 63059)) (node (lf 213321) (lf 8386546981433380) (lf 213321) (lf 213321))) (node (node (lf 87715) (lf 8953892301238288) (lf 87715) (lf 87715)) (node (lf 8471211551) (lf 17484855966760) (lf 8471211551) (lf 8471211551)) (node (lf 17074703682728) (lf 17072550637652) (lf 17074703682728) (lf 17074703682728)) (node (lf 21915253776) (lf 13491852310570) (lf 21915253776) (lf 21915253776))) (node (node (lf 31317117577) (lf 7471614250740760) (lf 31317117577) (lf 31317117577)) (node (lf 14114132549) (lf 34124362798) (lf 14114132549) (lf 14114132549)) (node (lf 16593398636720) (lf 15961199507464) (lf 16593398636720) (lf 16593398636720)) (node (lf 13424770706476) (lf 15967648272440) (lf 13424770706476) (lf 13424770706476)))) (node (node (node (lf 4758337233298133508) (lf 11564209945616) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 25950509713) (lf 33317477406) (lf 25950509713) (lf 25950509713)) (node (lf 7895689420968080) (lf 8950873744513078) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 218399) (lf 7331012858114062) (lf 218399) (lf 218399))) (node (node (lf 10884489737) (lf 7471613176998928) (lf 10884489737) (lf 10884489737)) (node (lf 16255314457) (lf 8456091629279272) (lf 16255314457) (lf 16255314457)) (node (lf 6381115388755739682) (lf 8740318608402496) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 217429) (lf 6204154091426854) (lf 217429) (lf 217429))) (node (node (lf 7394316839) (lf 11565285265432) (lf 7394316839) (lf 7394316839)) (node (lf 66682550) (lf 8738254339730476) (lf 66682550) (lf 66682550)) (node (lf 32273701036) (lf 18287171592) (lf 32273701036) (lf 32273701036)) (node (lf 17064345530384) (lf 7330605104653360) (lf 17064345530384) (lf 17064345530384))) (node (node (lf 61429410) (lf 7261195211407384) (lf 61429410) (lf 61429410)) (node (lf 29180138121) (lf 30120388654) (lf 29180138121) (lf 29180138121)) (node (lf 64874167) (lf 19074653196) (lf 64874167) (lf 64874167)) (node (lf 58803758) (lf 7331843934292030) (lf 58803758) (lf 58803758)))) (node (node (node (lf 5921439234722948) (lf 11564211523600) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15450533427) (lf 16517131430942) (lf 15450533427) (lf 15450533427)) (node (lf 45591) (lf 14044563013690) (lf 45591) (lf 45591)) (node (lf 207147) (lf 6203878945082404) (lf 207147) (lf 207147))) (node (node (lf 77335) (lf 7472300371771408) (lf 77335) (lf 77335)) (node (lf 17068248624296) (lf 17477328726056) (lf 17068248624296) (lf 17068248624296)) (node (lf 29151847) (lf 15421669419080) (lf 29151847) (lf 29151847)) (node (lf 202089) (lf 12254380581926) (lf 202089) (lf 202089))) (node (node (lf 7663276583) (lf 6767239608948760) (lf 7663276583) (lf 7663276583)) (node (lf 5769115597764849712) (lf 7262022529488940) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 17487022118118) (lf 6203875186985992) (lf 17487022118118) (lf 17487022118118)) (node (lf 22591328286) (lf 13492673349680) (lf 22591328286) (lf 22591328286))) (node (node (lf 6589011495) (lf 8458288505067544) (lf 6589011495) (lf 6589011495)) (node (lf 11687544482990092) (lf 58750004) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 33481405113) (lf 12117457523724) (lf 33481405113) (lf 33481405113)) (lf 30115982390))))) (node (node (node (node (node (lf 69253) (lf 58803770) (lf 69253) (lf 69253)) (node (lf 6589009423) (lf 8458425944022040) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485732934) (lf 14182002491444) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6886012574028586078) (lf 13491852301324) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7048439728771716) (lf 7048438636105744) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8202250803) (lf 27400369182) (lf 8202250803) (lf 8202250803)) (node (lf 111303) (lf 17068231524410) (lf 111303) (lf 111303)) (node (lf 203057) (lf 7329778860313636) (lf 203057) (lf 203057))) (node (node (lf 48050839) (lf 7191375148781584) (lf 48050839) (lf 48050839)) (node (lf 8471737899) (lf 8949360036965416) (lf 8471737899) (lf 8471737899)) (node (lf 61198023) (lf 17484864355400) (lf 61198023) (lf 61198023)) (node (lf 211313) (lf 13078997006374) (lf 211313) (lf 211313))) (node (node (lf 14103629321) (lf 15416288106520) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 8950872402335788) (lf 35395) (lf 35395)) (node (lf 123505) (lf 7329775102217224) (lf 123505) (lf 123505)) (node (lf 42756126) (lf 8175442626375730) (lf 42756126) (lf 42756126)))) (node (node (node (lf 84613) (lf 30118331980) (lf 84613) (lf 84613)) (node (lf 5444222897855679502) (lf 12529507520542) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10892384785) (lf 17070110579764) (lf 10892384785) (lf 10892384785)) (node (lf 201607) (lf 27938289676) (lf 201607) (lf 201607))) (node (node (lf 4865508142411944966) (lf 15416286009360) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 33201943223) (lf 30117236766) (lf 33201943223) (lf 33201943223)) (node (lf 65385173) (lf 17483234322490) (lf 65385173) (lf 65385173)) (node (lf 211265) (lf 8174890991509540) (lf 211265) (lf 211265))) (node (node (lf 8139281) (lf 8739899849088016) (lf 8139281) (lf 8139281)) (node (lf 8740697655) (lf 15420587284520) (lf 8740697655) (lf 8740697655)) (node (lf 6489413298765205544) (lf 8953900354302028) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 213919) (lf 8174891796815914) (lf 213919) (lf 213919))) (node (node (lf 24876765863) (lf 13764315342872) (lf 24876765863) (lf 24876765863)) (node (lf 54366919) (lf 25786607662) (lf 54366919) (lf 54366919)) (node (lf 12956660215619632) (lf 6486174799520776) (lf 12956660215619632) (lf 12956660215619632)) (node (lf 34142485534) (lf 14318368225336) (lf 34142485534) (lf 34142485534)))) (node (node (node (lf 52252295) (lf 6414020422152208) (lf 52252295) (lf 52252295)) (node (lf 8737018385) (lf 16515789248542) (lf 8737018385) (lf 8737018385)) (node (lf 32401366673) (lf 15418980335670) (lf 32401366673) (lf 32401366673)) (node (lf 206095) (lf 6204150870201358) (lf 206095) (lf 206095))) (node (node (lf 12853775) (lf 13763241601040) (lf 12853775) (lf 12853775)) (node (lf 8739122729) (lf 17483234322462) (lf 8739122729) (lf 8739122729)) (node (lf 65119) (lf 15420593576000) (lf 65119) (lf 65119)) (node (lf 212301) (lf 15964957603876) (lf 212301) (lf 212301))) (node (node (lf 13569905189) (lf 20416314392) (lf 13569905189) (lf 13569905189)) (node (lf 8470158879) (lf 14041878649900) (lf 8470158879) (lf 8470158879)) (node (lf 29152811) (lf 17074701267056) (lf 29152811) (lf 29152811)) (node (lf 21915268112) (lf 7331428933073962) (lf 21915268112) (lf 21915268112))) (node (node (lf 8175442375036068) (lf 13214557434904) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 5911824443228325896) (lf 16518473613358) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 127701) (lf 8175849306094600) (lf 127701) (lf 127701)) (node (lf 30109943340) (lf 25534954556) (lf 30109943340) (lf 30109943340)))) (node (node (node (lf 27017941639) (lf 19342572560) (lf 27017941639) (lf 27017941639)) (node (lf 32392958609) (lf 26862446622) (lf 32392958609) (lf 32392958609)) (node (lf 43603) (lf 15421664700470) (lf 43603) (lf 43603)) (node (lf 204069) (lf 14312731080718) (lf 204069) (lf 204069))) (node (node (lf 28097979017) (lf 13213483693072) (lf 28097979017) (lf 28097979017)) (node (lf 25952612009) (lf 13766462823464) (lf 25952612009) (lf 25952612009)) (node (lf 124651) (lf 8742242753765440) (lf 124651) (lf 124651)) (node (lf 217431) (lf 7330054006658086) (lf 217431) (lf 217431))) (node (node (lf 31052354215) (lf 7048439709847576) (lf 31052354215) (lf 31052354215)) (node (lf 17071665) (lf 7261197895761964) (lf 17071665) (lf 17071665)) (node (lf 17074789935) (lf 8172550771186696) (lf 17074789935) (lf 17074789935)) (node (lf 13423423281176) (lf 8175442357940272) (lf 13423423281176) (lf 13423423281176))) (node (node (lf 8199099941) (lf 8950045084254232) (lf 8199099941) (lf 8199099941)) (node (lf 8177644761352328) (lf 33344778286) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17345860153) (lf 12666410125324) (lf 17345860153) (lf 17345860153)) (node (lf 34142485550) (lf 16380770442302) (lf 34142485550) (lf 34142485550))))) (node (node (node (node (lf 99975) (lf 33328787514) (lf 99975) (lf 99975)) (node (lf 14911036943) (lf 8458838260885528) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853350202382) (lf 17068231524404) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6885977045520137278) (lf 22850589708) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10346570253) (lf 15415749136400) (lf 10346570253) (lf 10346570253)) (node (lf 10840917302076452) (lf 32241644574) (lf 10840917302076452) (lf 10840917302076452)) (node (lf 102039) (lf 16519547359290) (lf 102039) (lf 102039)) (node (lf 220469) (lf 6274522567693348) (lf 220469) (lf 220469))) (node (node (lf 14955017) (lf 8458012553416720) (lf 14955017) (lf 14955017)) (node (lf 11052161512006698) (lf 16515252384808) (lf 11052161512006698) (lf 11052161512006698)) (node (lf 62770855) (lf 7473270497516620) (lf 62770855) (lf 62770855)) (node (lf 218023) (lf 16377544472614) (lf 218023) (lf 218023))) (node (node (lf 7661177353) (lf 20414749720) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 8951009841290284) (lf 11428729413) (lf 11428729413)) (node (lf 17343766097) (lf 6485625043702792) (lf 17343766097) (lf 17343766097)) (node (lf 42759198) (lf 15966836652082) (lf 42759198) (lf 42759198)))) (node (node (node (lf 3936775) (lf 30120445524) (lf 3936775) (lf 3936775)) (node (lf 6589012497) (lf 17065010286622) (lf 6589012497) (lf 6589012497)) (node (lf 15187876425) (lf 17483234322484) (lf 15187876425) (lf 15187876425)) (node (lf 222127) (lf 25534954508) (lf 222127) (lf 222127))) (node (node (lf 27686674054) (lf 19341007888) (lf 27686674054) (lf 27686674054)) (node (lf 25683644055) (lf 14595931543582) (lf 25683644055) (lf 25683644055)) (node (lf 65385161) (lf 17074673999930) (lf 65385161) (lf 65385161)) (node (lf 220481) (lf 8175028430464036) (lf 220481) (lf 220481))) (node (node (lf 83491) (lf 8740312165951504) (lf 83491) (lf 83491)) (node (lf 8740695599) (lf 8739903070313512) (lf 8740695599) (lf 8740695599)) (node (lf 33481412265) (lf 8951426721556558) (lf 33481412265) (lf 33481412265)) (node (lf 215423) (lf 6697285597029418) (lf 215423) (lf 215423))) (node (node (lf 31321313959) (lf 30104643608) (lf 31321313959) (lf 31321313959)) (node (lf 54365831) (lf 13218583964718) (lf 54365831) (lf 54365831)) (node (lf 32409244369) (lf 12662653087752) (lf 32409244369) (lf 32409244369)) (node (lf 22591337512) (lf 7331430812122168) (lf 22591337512) (lf 22591337512)))) (node (node (node (lf 9804456457) (lf 7188076613873680) (lf 9804456457) (lf 9804456457)) (node (lf 5478632320136138768) (lf 24441805854) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 30253882001) (lf 15420054081590) (lf 30253882001) (lf 30253882001)) (node (lf 217369) (lf 8174475721856014) (lf 217369) (lf 217369))) (node (node (lf 6581131785) (lf 30102546448) (lf 6581131785) (lf 6581131785)) (node (lf 16255315497) (lf 17074673999902) (lf 16255315497) (lf 16255315497)) (node (lf 115416) (lf 7473268886903872) (lf 115416) (lf 115416)) (node (lf 213327) (lf 8175853064191012) (lf 213327) (lf 213327))) (node (node (lf 5263726381305709572) (lf 14176633764888) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5733016363415923758) (lf 16515789249580) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 123627) (lf 31172120659) (lf 123627) (lf 123627)) (node (lf 14044983498768) (lf 13491868043306) (lf 14044983498768) (lf 14044983498768))) (node (node (lf 8175442375035016) (lf 14588952212504) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31327621831) (lf 17069305270318) (lf 31327621831) (lf 31327621831)) (node (lf 31780407) (lf 8177086256685064) (lf 31780407) (lf 31780407)) (node (lf 42756142) (lf 26340263996) (lf 42756142) (lf 42756142)))) (node (node (node (lf 27015844485) (lf 14175560023056) (lf 27015844485) (lf 27015844485)) (node (lf 16516476129424) (lf 58746910) (lf 16516476129424) (lf 16516476129424)) (node (lf 23376993233490) (lf 16522786955318) (lf 23376993233490) (lf 23376993233490)) (node (lf 200999) (lf 8175850111400974) (lf 200999) (lf 200999))) (node (node (lf 27963499150) (lf 30102549520) (lf 27963499150) (lf 27963499150)) (node (lf 33468804777) (lf 17477328722984) (lf 33468804777) (lf 33468804777)) (node (lf 124579) (lf 7473132521691208) (lf 124579) (lf 124579)) (node (lf 212315) (lf 12116923801638) (lf 212315) (lf 212315))) (node (node (lf 8104935117636742) (lf 15415751233560) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17070641) (lf 8738941534502956) (lf 17070641) (lf 17070641)) (node (lf 34288819947) (lf 6485212726839304) (lf 34288819947) (lf 34288819947)) (node (lf 13426107645976) (lf 14317294483504) (lf 13426107645976) (lf 13426107645976))) (node (node (lf 6588484109) (lf 15420046217240) (lf 6588484109) (lf 6588484109)) (node (lf 28088907) (lf 24442858548) (lf 28088907) (lf 28088907)) (node (lf 13237654827085880) (lf 14315683858444) (lf 13237654827085880) (lf 13237654827085880)) (node (lf 58803764) (lf 15970869497936) (lf 58803764) (lf 58803764))))) (node (node (node (node (lf 9703941) (lf 14594751899712) (lf 9703941) (lf 9703941)) (node (lf 8468059663) (lf 17072534908952) (lf 8468059663) (lf 8468059663)) (node (lf 31998451398) (lf 17069305270324) (lf 31998451398) (lf 31998451398)) (node (lf 66968766) (lf 15966568210444) (lf 66968766) (lf 66968766))) (node (node (lf 9434640309819914) (lf 11839089432592) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 7664854567) (lf 14044563013662) (lf 7664854567) (lf 7664854567)) (node (lf 23374409) (lf 17069842143290) (lf 23374409) (lf 23374409)) (node (lf 219447) (lf 7330053738222628) (lf 219447) (lf 219447))) (node (node (lf 48575127) (lf 7473125005498384) (lf 48575127) (lf 48575127)) (node (lf 8740173365) (lf 8738940997632040) (lf 8740173365) (lf 8740173365)) (node (lf 119401) (lf 8458845240207436) (lf 119401) (lf 119401)) (node (lf 213369) (lf 8177090283216934) (lf 213369) (lf 213369))) (node (node (lf 14107828777) (lf 14588952206360) (lf 14107828777) (lf 14107828777)) (node (lf 28642216581) (lf 8951422158153772) (lf 28642216581) (lf 28642216581)) (node (lf 17343762993) (lf 8385581150655496) (lf 17343762993) (lf 17343762993)) (node (lf 27431573534) (lf 7331430006815794) (lf 27431573534) (lf 27431573534)))) (node (node (node (lf 37556871) (lf 33344816760) (lf 37556871) (lf 37556871)) (node (lf 15179472425) (lf 12530044393502) (lf 15179472425) (lf 15179472425)) (node (lf 28105874121) (lf 17074673999924) (lf 28105874121) (lf 28105874121)) (node (lf 206089) (lf 11289068849166) (lf 206089) (lf 206089))) (node (node (lf 74257) (lf 14038120553488) (lf 74257) (lf 74257)) (node (lf 8668024526163094) (lf 17482160576542) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 47691) (lf 7261750335934528) (lf 47691) (lf 47691)) (node (lf 206149) (lf 6697697108586532) (lf 206149) (lf 206149))) (node (node (lf 26147) (lf 17484849675280) (lf 26147) (lf 26147)) (node (lf 17062723119) (lf 8951421621282856) (lf 17062723119) (lf 17062723119)) (node (lf 32407655081) (lf 8742244632813646) (lf 32407655081) (lf 32407655081)) (node (lf 203137) (lf 8175441552633898) (lf 203137) (lf 203137))) (node (node (lf 31319216805) (lf 6767926803721240) (lf 31319216805) (lf 31319216805)) (node (lf 9816541705) (lf 25786610734) (lf 9816541705) (lf 9816541705)) (node (lf 63296177) (lf 13074970474504) (lf 63296177) (lf 63296177)) (node (lf 23128202284) (lf 8177092699136056) (lf 23128202284) (lf 23128202284)))) (node (node (node (lf 4758337232222555140) (lf 8454714018508816) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5480322201191206928) (lf 28476202014) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 32401363601) (lf 15420590954550) (lf 32401363601) (lf 32401363601)) (node (lf 213279) (lf 8174888038719502) (lf 213279) (lf 213279))) (node (node (lf 10884489741) (lf 12526287350800) (lf 10884489741) (lf 10884489741)) (node (lf 16257413685) (lf 7189454224644136) (lf 16257413685) (lf 16257413685)) (node (lf 54885) (lf 8951012525644864) (lf 54885) (lf 54885)) (node (lf 221519) (lf 14315696463908) (lf 221519) (lf 221519))) (node (node (lf 11842341913732) (lf 17062862797848) (lf 11842341913732) (lf 11842341913732)) (node (lf 34141732534) (lf 30109886508) (lf 34141732534) (lf 34141732534)) (node (lf 123565) (lf 18269345800) (lf 123565) (lf 123565)) (node (lf 30115962896) (lf 6486180168229936) (lf 30115962896) (lf 30115962896))) (node (node (lf 5372023466279846922) (lf 17475181245464) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31329718981) (lf 14596199980078) (lf 31329718981) (lf 31329718981)) (node (lf 65400551) (lf 11289062546444) (lf 65400551) (lf 65400551)) (node (lf 26894700590) (lf 16386402865212) (lf 26894700590) (lf 26894700590)))) (node (node (node (lf 27017945737) (lf 17061789056016) (lf 27017945737) (lf 27017945737)) (node (lf 91699) (lf 24442858526) (lf 91699) (lf 91699)) (node (lf 48729) (lf 8953347645694006) (lf 48729) (lf 48729)) (node (lf 216361) (lf 8177087061991438) (lf 216361) (lf 216361))) (node (node (lf 109209) (lf 7050087903559696) (lf 109209) (lf 109209)) (node (lf 33470902937) (lf 30108837928) (lf 33470902937) (lf 33470902937)) (node (lf 27576869) (lf 15420864109640) (lf 27576869) (lf 27576869)) (node (lf 197987) (lf 6486178826052646) (lf 197987) (lf 197987))) (node (node (lf 7661178405) (lf 11840163174424) (lf 7661178405) (lf 7661178405)) (node (lf 17331155505) (lf 8458016311513132) (lf 17331155505) (lf 17331155505)) (node (lf 34288293583) (lf 7329637663262728) (lf 34288293583) (lf 34288293583)) (node (lf 30115967000) (lf 6909217270168624) (lf 30115967000) (lf 30115967000))) (node (node (lf 45438629) (lf 7262019845134360) (lf 45438629) (lf 45438629)) (node (lf 11687544482993220) (lf 25786610740) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 65393369) (lf 11704602217484) (lf 65393369) (lf 65393369)) (lf 34134096948)))) (node (node (node (node (lf 18106885) (lf 17068653080640) (lf 18106885) (lf 18106885)) (node (lf 14914706983) (lf 8953893374980120) (lf 14914706983) (lf 14914706983)) (node (lf 31998184590) (lf 16520084232244) (lf 31998184590) (lf 31998184590)) (node (lf 17347437121) (lf 15967641956364) (lf 17347437121) (lf 17347437121))) (node (node (lf 6316368399) (lf 7048713514014736) (lf 6316368399) (lf 6316368399)) (node (lf 25684176563) (lf 16518473613342) (lf 25684176563) (lf 25684176563)) (node (lf 23368217) (lf 17070110579770) (lf 23368217) (lf 23368217)) (node (lf 198973) (lf 6486041118662692) (lf 198973) (lf 198973))) (node (node (lf 56980121) (lf 8950868644239376) (lf 56980121) (lf 56980121)) (node (lf 11122667829094444) (lf 15420050411560) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 16267907625) (lf 17072548540492) (lf 16267907625) (lf 16267907625)) (node (lf 219513) (lf 6486041923969066) (lf 219513) (lf 219513))) (node (node (lf 23800925861) (lf 17475181239320) (lf 23800925861) (lf 23800925861)) (node (lf 14595424355460) (lf 8742240069410860) (lf 14595424355460) (lf 14595424355460)) (node (lf 12956660217204784) (lf 6697143594672136) (lf 12956660217204784) (lf 12956660217204784)) (node (lf 58820126) (lf 14317575512114) (lf 58820126) (lf 58820126)))) (node (node (node (lf 39657095) (lf 5921439209238544) (lf 39657095) (lf 39657095)) (node (lf 8737020457) (lf 14041878648862) (lf 8737020457) (lf 8737020457)) (node (lf 32401366729) (lf 14180660311094) (lf 32401366729) (lf 32401366729)) (node (lf 203021) (lf 5992769758186510) (lf 203021) (lf 203021))) (node (node (lf 10876100109) (lf 17061789064208) (lf 10876100109) (lf 10876100109)) (node (lf 8739122741) (lf 17482429013022) (lf 8739122741) (lf 8739122741)) (node (lf 63051) (lf 8739493974675520) (lf 63051) (lf 63051)) (node (lf 214345) (lf 12666429009956) (lf 214345) (lf 214345))) (node (node (lf 91811) (lf 11565283687448) (lf 91811) (lf 91811)) (node (lf 17062196791) (lf 8742239532539944) (lf 17062196791) (lf 17062196791)) (node (lf 16524007542952) (lf 17484867501140) (lf 16524007542952) (lf 16524007542952)) (node (lf 26210221072) (lf 14316489177130) (lf 26210221072) (lf 26210221072))) (node (node (lf 24876765833) (lf 15417630288920) (lf 24876765833) (lf 24876765833)) (node (lf 10890807817) (lf 13769684058158) (lf 10890807817) (lf 10890807817)) (node (lf 126707) (lf 16373517940744) (lf 126707) (lf 126707)) (node (lf 23128208428) (lf 13494536666172) (lf 23128208428) (lf 23128208428)))) (node (node (node (lf 20573393543) (lf 11839088901136) (lf 20573393543) (lf 20573393543)) (node (lf 32397157037) (lf 34124356638) (lf 32397157037) (lf 32397157037)) (node (lf 8458639374389392) (lf 15420859391030) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 220447) (lf 8175437794537486) (lf 220447) (lf 220447))) (node (node (lf 4902734445166467080) (lf 15417628191760) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 8739115545) (lf 8737566608087080) (lf 8739115545) (lf 8739115545)) (node (lf 120551) (lf 8951424842508352) (lf 120551) (lf 120551)) (node (lf 221525) (lf 6274522836128806) (lf 221525) (lf 221525))) (node (node (lf 13836767783) (lf 11565286838296) (lf 13836767783) (lf 13836767783)) (node (lf 98881) (lf 30109889580) (lf 98881) (lf 98881)) (node (lf 122479) (lf 5991119685426184) (lf 122479) (lf 122479)) (node (lf 17068640497680) (lf 12255722759216) (lf 17068640497680) (lf 17068640497680))) (node (node (lf 88621) (lf 7472301445513240) (lf 88621) (lf 88621)) (node (lf 31327621769) (lf 16521157978158) (lf 31327621769) (lf 31327621769)) (node (lf 66973415) (lf 11429454825484) (lf 66973415) (lf 66973415)) (node (lf 58820142) (lf 8176268870715454) (lf 58820142) (lf 58820142)))) (node (node (node (lf 7047339141565572) (lf 11564213096464) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 5516420955310679586) (lf 17066889341982) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 60999) (lf 14182002491450) (lf 60999) (lf 60999)) (node (lf 216367) (lf 6274247689784356) (lf 216367) (lf 216367))) (node (node (lf 8139287) (lf 15418970374160) (lf 8139287) (lf 8139287)) (node (lf 17068248624280) (lf 6767928951204904) (lf 17068248624280) (lf 17068248624280)) (node (lf 27577895) (lf 8458844703336520) (lf 27577895) (lf 27577895)) (node (lf 207209) (lf 12666679619622) (lf 207209) (lf 207209))) (node (node (lf 6587436553) (lf 7048714587756568) (lf 6587436553) (lf 6587436553)) (node (lf 25954185905) (lf 7473128763594796) (lf 25954185905) (lf 25954185905)) (node (lf 16524813913294) (lf 6274243931687944) (lf 16524813913294) (lf 16524813913294)) (node (lf 26216517662) (lf 8177091625394224) (lf 26216517662) (lf 26216517662))) (node (node (lf 8468586027) (lf 8739763483875352) (lf 8468586027) (lf 8468586027)) (node (lf 54893253) (lf 33317483572) (lf 54893253) (lf 54893253)) (node (lf 17144228196536) (lf 12254897001484) (lf 17144228196536) (lf 17144228196536)) (lf 16517144830006))))) (node (node (node (node (node (lf 83589) (lf 58820154) (lf 83589) (lf 83589)) (node (lf 14911036967) (lf 8739900922829848) (lf 14911036967) (lf 14911036967)) (node (lf 6020121941324106766) (lf 14594320924724) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6886012574028577854) (lf 14316489167884) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 3938827) (lf 7189176125509648) (lf 3938827) (lf 3938827)) (node (lf 7664330277) (lf 27669328926) (lf 7664330277) (lf 7664330277)) (node (lf 126681) (lf 17480549957690) (lf 126681) (lf 126681)) (node (lf 207153) (lf 8174203796737060) (lf 207153) (lf 207153))) (node (node (lf 48049799) (lf 7261743893483536) (lf 48049799) (lf 48049799)) (node (lf 8202774059) (lf 13766462829608) (lf 8202774059) (lf 8202774059)) (node (lf 61197991) (lf 8742243827507272) (lf 61197991) (lf 61197991)) (node (lf 213361) (lf 13491315439654) (lf 213361) (lf 213361))) (node (node (lf 7663276581) (lf 8456089481795608) (lf 7663276581) (lf 7663276581)) (node (lf 101059) (lf 7473266202549292) (lf 101059) (lf 101059)) (node (lf 17343766121) (lf 8174200038640648) (lf 17343766121) (lf 17343766121)) (node (lf 51144734) (lf 8386548860481586) (lf 51144734) (lf 51144734)))) (node (node (node (lf 100997) (lf 30118348364) (lf 100997) (lf 100997)) (node (lf 90673) (lf 13766462820382) (lf 90673) (lf 90673)) (node (lf 15187877449) (lf 30120388660) (lf 15187877449) (lf 15187877449)) (node (lf 203659) (lf 31165806604) (lf 203659) (lf 203659))) (node (node (lf 4866635141830415366) (lf 8456088408053776) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 24878337687) (lf 16519547359262) (lf 24878337687) (lf 24878337687)) (node (lf 59093705) (lf 32271032378) (lf 59093705) (lf 59093705)) (node (lf 213313) (lf 12116673191972) (lf 213313) (lf 213313))) (node (node (lf 17055257) (lf 8951006083193872) (lf 17055257) (lf 17055257)) (node (lf 8740697647) (lf 8458290652551208) (lf 8740697647) (lf 8740697647)) (node (lf 6489413298764681256) (lf 15421670991950) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 210303) (lf 12117478498346) (lf 210303) (lf 210303))) (node (node (lf 23800925833) (lf 14039194298392) (lf 23800925833) (lf 23800925833)) (node (lf 60658375) (lf 58746926) (lf 60658375) (lf 60658375)) (node (lf 63299305) (lf 12250336224264) (lf 63299305) (lf 63299305)) (node (lf 13423427475496) (lf 15967641958456) (lf 13423427475496) (lf 13423427475496)))) (node (node (node (lf 6977933276680327) (lf 10464703033360) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15183667753) (lf 17065547159582) (lf 15183667753) (lf 15183667753)) (node (lf 30253882057) (lf 8457467897872438) (lf 30253882057) (lf 30253882057)) (node (lf 216337) (lf 6485625849009166) (lf 216337) (lf 216337))) (node (node (lf 21242383) (lf 14038120556560) (lf 21242383) (lf 21242383)) (node (lf 8739122713) (lf 32271032350) (lf 8739122713) (lf 8739122713)) (node (lf 48671) (lf 8458293873776704) (lf 48671) (lf 48671)) (node (lf 216397) (lf 16377276037156) (lf 216397) (lf 216397))) (node (node (lf 13569907237) (lf 13214557420568) (lf 13569907237) (lf 13569907237)) (node (lf 17062194735) (lf 14179318127660) (lf 17062194735) (lf 17062194735)) (node (lf 122603) (lf 17487018130544) (lf 122603) (lf 122603)) (node (lf 13216054804496) (lf 8386960103603242) (lf 13216054804496) (lf 13216054804496))) (node (node (lf 8174891678910600) (lf 13764315345944) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5912387943877872648) (lf 17068231524398) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65135828) (lf 8386955540200456) (lf 65135828) (lf 65135828)) (node (lf 30115977260) (lf 14319978842172) (lf 30115977260) (lf 30115977260)))) (node (node (node (lf 27022135943) (lf 13213483678736) (lf 27022135943) (lf 27022135943)) (node (lf 32397157009) (lf 27400366110) (lf 32397157009) (lf 32397157009)) (node (lf 109141) (lf 8458842287417398) (lf 109141) (lf 109141)) (node (lf 207141) (lf 15962004813838) (lf 207141) (lf 207141))) (node (node (lf 23660403848) (lf 13763241604112) (lf 23660403848) (lf 23660403848)) (node (lf 25952611993) (lf 30108834856) (lf 25952611993) (lf 25952611993)) (node (lf 120515) (lf 8953348987871296) (lf 120515) (lf 120515)) (node (lf 218455) (lf 11704624763942) (lf 218455) (lf 218455))) (node (node (lf 12529537205382) (lf 7189177199251480) (lf 12529537205382) (lf 12529537205382)) (node (lf 17331158577) (lf 7472304129867820) (lf 17331158577) (lf 17331158577)) (node (lf 6597710796861000750) (lf 5851894024521736) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 26212326424) (lf 12668039622704) (lf 26212326424) (lf 26212326424))) (node (node (lf 6051088909) (lf 7191376222523416) (lf 6051088909) (lf 6051088909)) (node (lf 8177645701663880) (lf 34150087726) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 13238136269754456) (lf 22027454476) (lf 13238136269754456) (lf 13238136269754456)) (node (lf 24470383668) (lf 8177094309748804) (lf 24470383668) (lf 24470383668))))) (node (node (node (node (lf 26080775300) (lf 13770118172736) (lf 26080775300) (lf 26080775300)) (node (lf 8468059687) (lf 8740313239693336) (lf 8468059687) (lf 8468059687)) (node (lf 32132931271) (lf 17480549957684) (lf 32132931271) (lf 32132931271)) (node (lf 34290392767) (lf 12668020744204) (lf 34290392767) (lf 34290392767))) (node (node (lf 9432437527680004) (lf 8455813530144784) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 21173666605618) (lf 33317483550) (lf 21173666605618) (lf 21173666605618)) (node (lf 126615) (lf 17069305270330) (lf 126615) (lf 126615)) (node (lf 210231) (lf 6485628801799204) (lf 210231) (lf 210231))) (node (node (lf 23360025) (lf 8739487532224528) (lf 23360025) (lf 23360025)) (node (lf 11056284949313074) (lf 7050091124785192) (lf 11056284949313074) (lf 11056284949313074)) (node (lf 64868007) (lf 15420865158220) (lf 64868007) (lf 64868007)) (node (lf 219505) (lf 22313728038) (lf 219505) (lf 219505))) (node (node (lf 14107824677) (lf 13214557428760) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 15421662079020) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17343766065) (lf 11700580406280) (lf 17343766065) (lf 17343766065)) (node (lf 51147806) (lf 16379155085362) (lf 51147806) (lf 51147806)))) (node (node (node (lf 10228231) (lf 32271058544) (lf 10228231) (lf 10228231)) (node (lf 15179472429) (lf 17477328719902) (lf 15179472429) (lf 15179472429)) (node (lf 10891858449) (lf 32271032372) (lf 10891858449) (lf 10891858449)) (node (lf 198921) (lf 27950882828) (lf 198921) (lf 198921))) (node (node (lf 27686674054) (lf 12526286298128) (lf 27686674054) (lf 27686674054)) (node (lf 6697699689188502) (lf 30118287390) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 56988313) (lf 17486992433210) (lf 56988313) (lf 56988313)) (node (lf 222127) (lf 8386134664569892) (lf 222127) (lf 222127))) (node (node (lf 18979) (lf 8951418400057360) (lf 18979) (lf 18979)) (node (lf 8740695583) (lf 15421661030440) (lf 8740695583) (lf 8740695583)) (node (lf 31333388969) (lf 16522793246798) (lf 31333388969) (lf 31333388969)) (node (lf 217471) (lf 8175029235770410) (lf 217471) (lf 217471))) (node (node (lf 31317118601) (lf 16513104898072) (lf 31317118601) (lf 31317118601)) (node (lf 8106588688450694) (lf 14592978742318) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32409244337) (lf 7331012052807688) (lf 32409244337) (lf 32409244337)) (node (lf 30108894760) (lf 13081430228024) (lf 30108894760) (lf 30108894760)))) (node (node (node (lf 9808650761) (lf 7258445358575632) (lf 9808650761) (lf 9808650761)) (node (lf 5480322201191733288) (lf 15227934) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32401365649) (lf 8458017653690422) (lf 32401365649) (lf 32401365649)) (node (lf 218393) (lf 6486038165872654) (lf 218393) (lf 218393))) (node (node (lf 10876099081) (lf 16512031156240) (lf 10876099081) (lf 10876099081)) (node (lf 16255315481) (lf 17486992433182) (lf 16255315481) (lf 16255315481)) (node (lf 115408) (lf 15420862012480) (lf 115408) (lf 115408)) (node (lf 215375) (lf 8386959298296868) (lf 215375) (lf 215375))) (node (node (lf 23264053893) (lf 14588952198168) (lf 23264053893) (lf 23264053893)) (node (lf 34276212407) (lf 17065547160620) (lf 34276212407) (lf 34276212407)) (node (lf 120525) (lf 9776422983688) (lf 120525) (lf 120525)) (node (lf 14590444349456) (lf 8177090820087850) (lf 14590444349456) (lf 14590444349456))) (node (node (lf 7931189803) (lf 30104646680) (lf 7931189803) (lf 7931189803)) (node (lf 28104298121) (lf 14595931543598) (lf 28104298121) (lf 28104298121)) (node (lf 33353271) (lf 8388192490790920) (lf 33353271) (lf 33353271)) (node (lf 51144750) (lf 15970863194172) (lf 51144750) (lf 51144750)))) (node (node (node (lf 27017941637) (lf 14587878456336) (lf 27017941637) (lf 27017941637)) (node (lf 16518490708112) (lf 32241641502) (lf 16518490708112) (lf 16518490708112)) (node (lf 23376455574596) (lf 17072542773302) (lf 23376455574596) (lf 23376455574596)) (node (lf 202023) (lf 13075793083406) (lf 202023) (lf 202023))) (node (node (lf 14317311564936) (lf 16512031159312) (lf 14317311564936) (lf 14317311564936)) (node (lf 33468804761) (lf 13216704915496) (lf 33468804761) (lf 33468804761)) (node (lf 100003) (lf 15420595673160) (lf 100003) (lf 100003)) (node (lf 218459) (lf 6697147621204006) (lf 218459) (lf 218459))) (node (node (lf 15829951136902) (lf 8455814603886616) (lf 15829951136902) (lf 15829951136902)) (node (lf 17331157553) (lf 7191378906877996) (lf 17331157553) (lf 17331157553)) (node (lf 34288819943) (lf 11288263542792) (lf 34288819943) (lf 34288819943)) (node (lf 14040690628632) (lf 15966568216624) (lf 14040690628632) (lf 14040690628632))) (node (node (lf 8200149517) (lf 8458013627158552) (lf 8200149517) (lf 8200149517)) (node (lf 105037) (lf 14043220831284) (lf 105037) (lf 105037)) (node (lf 6777925770114281528) (lf 15964957591564) (lf 6777925770114281528) (lf 6777925770114281528)) (node (lf 58820148) (lf 16386407586920) (lf 58820148) (lf 58820148))))) (node (node (node (node (lf 18092549) (lf 30115186240) (lf 18092549) (lf 18092549)) (node (lf 14914706987) (lf 17484851772440) (lf 14914706987) (lf 14914706987)) (node (lf 27971652750) (lf 17481623703604) (lf 27971652750) (lf 27971652750)) (node (lf 34290130110) (lf 23655899148) (lf 34290130110) (lf 34290130110))) (node (node (lf 9434640309031940) (lf 11839091005456) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8470160935) (lf 14182002491422) (lf 8470160935) (lf 8470160935)) (node (lf 31765077) (lf 17482160576570) (lf 31765077) (lf 31765077)) (node (lf 220471) (lf 8174478674646052) (lf 220471) (lf 220471))) (node (node (lf 24870465161) (lf 15420580993040) (lf 24870465161) (lf 24870465161)) (node (lf 8740173357) (lf 7191378370007080) (lf 8740173357) (lf 8740173357)) (node (lf 16270021193) (lf 8740320219015244) (lf 16270021193) (lf 16270021193)) (node (lf 214393) (lf 15965232353318) (lf 214393) (lf 214393))) (node (node (lf 14105727497) (lf 30104640536) (lf 14105727497) (lf 14105727497)) (node (lf 14595962014402) (lf 16522784333868) (lf 14595962014402) (lf 14595962014402)) (node (lf 15194169905) (lf 6274931126460424) (lf 15194169905) (lf 15194169905)) (node (lf 27700010014) (lf 8175854943239218) (lf 27700010014) (lf 27700010014)))) (node (node (node (lf 39654023) (lf 34150106750) (lf 39654023) (lf 39654023)) (node (lf 8737021457) (lf 23100676126) (lf 8737021457) (lf 8737021457)) (node (lf 30253883085) (lf 17486992433204) (lf 30253883085) (lf 30253883085)) (node (lf 208137) (lf 6696319766251534) (lf 208137) (lf 208137))) (node (node (lf 2285640201) (lf 14587878464528) (lf 2285640201) (lf 2285640201)) (node (lf 8668436978551958) (lf 30118812702) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 63069) (lf 7472856570040384) (lf 63069) (lf 63069)) (node (lf 209221) (lf 7331015810904100) (lf 209221) (lf 209221))) (node (node (lf 84643) (lf 8742236311314448) (lf 84643) (lf 84643)) (node (lf 17062723103) (lf 16522783285288) (lf 17062723103) (lf 17062723103)) (node (lf 33481396905) (lf 8953900622737486) (lf 33481396905) (lf 33481396905)) (node (lf 11221713563664) (lf 12667234316330) (lf 11221713563664) (lf 11221713563664))) (node (node (lf 24874666633) (lf 7049401782529048) (lf 24874666633) (lf 24874666633)) (node (lf 10890808841) (lf 58749998) (lf 10890808841) (lf 10890808841)) (node (lf 63283889) (lf 13487288907784) (lf 63283889) (lf 63283889)) (node (lf 23128205356) (lf 14318380818488) (lf 23128205356) (lf 23128205356)))) (node (node (node (lf 4758337233296296964) (lf 8736188997316624) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 25950509737) (lf 58743838) (lf 25950509737) (lf 25950509737)) (node (lf 32405562001) (lf 8458292531599414) (lf 32405562001) (lf 32405562001)) (node (lf 215327) (lf 6697281838933006) (lf 215327) (lf 215327))) (node (node (lf 12853769) (lf 6767925729979408) (lf 12853769) (lf 12853769)) (node (lf 7664325145) (lf 7470929203451944) (lf 7664325145) (lf 7664325145)) (node (lf 54887) (lf 15421667321920) (lf 54887) (lf 54887)) (node (lf 211285) (lf 15964963917860) (lf 211285) (lf 211285))) (node (node (lf 22591915140) (lf 17475181231128) (lf 22591915140) (lf 22591915140)) (node (lf 66683071) (lf 7190141956287532) (lf 66683071) (lf 66683071)) (node (lf 63281837) (lf 13487288883208) (lf 63281837) (lf 63281837)) (node (lf 16514589712400) (lf 12255704933424) (lf 16514589712400) (lf 16514589712400))) (node (node (lf 5372024290913567754) (lf 7050088977301528) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31325522569) (lf 30118812718) (lf 31325522569) (lf 31325522569)) (node (lf 65400503) (lf 11701380979724) (lf 65400503) (lf 65400503)) (node (lf 27431573550) (lf 31172120636) (lf 27431573550) (lf 27431573550)))) (node (node (node (lf 27022140041) (lf 17474107489296) (lf 27022140041) (lf 27022140041)) (node (lf 7933291059) (lf 13218583964702) (lf 7933291059) (lf 7933291059)) (node (lf 45639) (lf 8953897401511990) (lf 45639) (lf 45639)) (node (lf 197931) (lf 15962011127822) (lf 197931) (lf 197931))) (node (node (lf 109189) (lf 7190825392963600) (lf 109189) (lf 109189)) (node (lf 33468797593) (lf 16515252381736) (lf 33468797593) (lf 33468797593)) (node (lf 26511909) (lf 8458432386473032) (lf 26511909) (lf 26511909)) (node (lf 207203) (lf 6697285060158502) (lf 207203) (lf 207203))) (node (node (lf 5513169417) (lf 6415395885439000) (lf 5513169417) (lf 5513169417)) (node (lf 33849913) (lf 8739491290320940) (lf 33849913) (lf 33849913)) (node (lf 34288291535) (lf 8174062599686152) (lf 34288291535) (lf 34288291535)) (node (lf 16518886776856) (lf 7331429738380336) (lf 16518886776856) (lf 16518886776856))) (node (node (lf 46488229) (lf 7473126079240216) (lf 46488229) (lf 46488229)) (node (lf 5984022775292528652) (lf 26862449716) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65393337) (lf 12666678561804) (lf 65393337) (lf 65393337)) (lf 24470385718)))) (node (node (node (node (lf 70277) (lf 17480969944128) (lf 70277) (lf 70277)) (node (lf 14910508559) (lf 11842310131742) (lf 14910508559) (lf 14910508559)) (node (lf 107089) (lf 17069842143284) (lf 107089) (lf 107089)) (node (lf 17345864257) (lf 24729645068) (lf 17345864257) (lf 17345864257))) (node (node (lf 10611335695) (lf 7189451003418640) (lf 10611335695) (lf 10611335695)) (node (lf 24878343847) (lf 17068231524382) (lf 24878343847) (lf 24878343847)) (node (lf 31765017) (lf 30120388666) (lf 31765017) (lf 31765017)) (node (lf 205117) (lf 12116655366180) (lf 205117) (lf 205117))) (node (node (lf 14868143221896) (lf 7473262444452880) (lf 14868143221896) (lf 14868143221896)) (node (lf 21723960603700) (lf 8458015774642216) (lf 21723960603700) (lf 21723960603700)) (node (lf 6489413298765219912) (lf 17484865403980) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 221561) (lf 12117460672554) (lf 221561) (lf 221561))) (node (node (lf 24874667685) (lf 12527360043032) (lf 24874667685) (lf 24874667685)) (node (lf 14595961226372) (lf 8953346303516716) (lf 14595961226372) (lf 14595961226372)) (node (lf 12955629020815408) (lf 7330462296989704) (lf 12955629020815408) (lf 12955629020815408)) (node (lf 32263430174) (lf 15966842966066) (lf 32263430174) (lf 32263430174)))) (node (node (node (lf 43851399) (lf 6062176698642448) (lf 43851399) (lf 43851399)) (node (lf 6588486161) (lf 14179318126622) (lf 6588486161) (lf 6588486161)) (node (lf 28105872017) (lf 30112511030) (lf 28105872017) (lf 28105872017)) (node (lf 206093) (lf 6274244736994318) (lf 206093) (lf 206093))) (node (node (lf 4464137) (lf 17474107497488) (lf 4464137) (lf 4464137)) (node (lf 7664855593) (lf 30120388638) (lf 7664855593) (lf 7664855593)) (node (lf 12182189159523402) (lf 8950600208781376) (lf 12182189159523402) (lf 12182189159523402)) (node (lf 216393) (lf 13078728570916) (lf 216393) (lf 216393))) (node (node (lf 84517) (lf 11840162642968) (lf 84517) (lf 84517)) (node (lf 8471207455) (lf 8953345766645800) (lf 8471207455) (lf 8471207455)) (node (lf 17073763356840) (lf 8742245438120020) (lf 17073763356840) (lf 17073763356840)) (node (lf 26210229264) (lf 15965762910250) (lf 26210229264) (lf 26210229264))) (node (node (lf 31321318057) (lf 8456776676568088) (lf 31321318057) (lf 31321318057)) (node (lf 14112033289) (lf 14044563013678) (lf 14112033289) (lf 14112033289)) (node (lf 124595) (lf 18287196168) (lf 124595) (lf 124595)) (node (lf 26217575468) (lf 14319173532732) (lf 26217575468) (lf 26217575468)))) (node (node (node (lf 22720877191) (lf 19339426832) (lf 22720877191) (lf 22720877191)) (node (lf 32392960657) (lf 24441808926) (lf 32392960657) (lf 32392960657)) (node (lf 8459670569719952) (lf 8458429970553910) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 198949) (lf 12663476219918) (lf 198949) (lf 198949))) (node (node (lf 23794622089) (lf 8456775602826256) (lf 23794622089) (lf 23794622089)) (node (lf 16257413673) (lf 8948672842192936) (lf 16257413673) (lf 16257413673)) (node (lf 124647) (lf 16522789576768) (lf 124647) (lf 124647)) (node (lf 210263) (lf 6485629070234662) (lf 210263) (lf 210263))) (node (node (lf 5299825134215644166) (lf 6415121007530008) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17071677) (lf 17065547166764) (lf 17071677) (lf 17071677)) (node (lf 17075330639) (lf 6202225919532040) (lf 17075330639) (lf 17075330639)) (node (lf 21917350936) (lf 12668021796912) (lf 21917350936) (lf 21917350936))) (node (node (lf 6588487205) (lf 15418972471320) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701663940) (lf 17070915889198) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 66973367) (lf 11704333781004) (lf 66973367) (lf 66973367)) (node (lf 32255041582) (lf 8177093504442430) (lf 32255041582) (lf 32255041582)))) (node (node (node (lf 7048438653193348) (lf 6415119933788176) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 47802018) (lf 17479207775262) (lf 47802018) (lf 47802018)) (node (lf 36375) (lf 14594320924730) (lf 36375) (lf 36375)) (node (lf 220463) (lf 6485353923890212) (lf 220463) (lf 220463))) (node (node (lf 14430743) (lf 8457462797598736) (lf 14430743) (lf 14430743)) (node (lf 17067308306584) (lf 7471616398224424) (lf 17067308306584) (lf 17067308306584)) (node (lf 29150759) (lf 8951425916250184) (lf 29150759) (lf 29150759)) (node (lf 209257) (lf 7331016079339558) (lf 209257) (lf 209257))) (node (node (lf 14105727527) (lf 7189452077160472) (lf 14105727527) (lf 14105727527)) (node (lf 50691256) (lf 15420588333100) (lf 50691256) (lf 50691256)) (node (lf 17487022118094) (lf 6485350165793800) (lf 17487022118094) (lf 17487022118094)) (node (lf 23128201246) (lf 15966574530608) (lf 23128201246) (lf 23128201246))) (node (node (lf 6589011471) (lf 8950869717981208) (lf 6589011471) (lf 6589011471)) (node (lf 54631108) (lf 34124362804) (lf 54631108) (lf 54631108)) (node (lf 33355323) (lf 12667215434764) (lf 33355323) (lf 33355323)) (lf 17066900647990))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec8bba27855bf56c899a25592b2243899e50f824a43ca10a22b889a56f8c22845ca8e2ad611322889932538991356cd5e356610f3978da33868da17fbcb9a1619fed842e08a56e8c3256da10722b899d840c93628b8bdd832c98a1a5a0c983fca0e29e60fb00f80ba00760f7222883532ecd5e32e49972268995349ce323494c9738c8c952e8cbaa2e889e1817e05e39360f310c9ee183bc8721ff60eb2a3a0e72d38ab5042c7522484107041800a04246432808641838c4ee7c860df11c9ee5836c09a1e260d32e98b828345f1713b9f15835ca022a3a065834cc22833cada2b789e1832cac230460c7160853134bcd5e34b60c32568a622fe60bf3948e4d82ec98a2e7869230360b719c9f3182bc1e6007608b80495b181fc4ee1474db336c8d773928d7581eca0230860672e089e132dcde632d605f3948d490a4c03a0a44cd702a8cd63908c5d344ca22287892118ec272288863913fc27213f85522488a2234444ff09c82d217d8baa13f605b27489ba01c82d5327cde6327602381f8cc1803c07e0555ba32868af56e7c95a2485b3f2da8a0e0d48a756c9ca8a10c81160ea5ab328383528234e03006815535ac15601e892134fce0234f4d432808af534ec11610883a9344c08a0b54cf33788d6933bc2f26c2450709e8505328ca062784c4b1be84e1311c7520074b17044812d140c27a14049b3043817604746d309ea0591a6c94624846432d38a7918ec08a0b644ff288892113ec04e80343af09ba0426cf8ca20b8a05e8289b26099a0220cf83466d79b9a0eb9b721b484fa6e1860a3508cee33c8c463128d02127849a2c59b9e2869ab205d9ac601f82de149869913ee0426cf8ca2808833e6d79b721b483ae0d19b9a81782e213e8cee3118d026e8849d13ec3ae808826e82b9b5215584fd0ebe0a26c9a04281ea0666d4a08a82da042828a07a8199b526c98526099a05e19083ae26c84fa3448c4618e9b710ebe0b68289b26099a05e1909b726ac811234e83ad82de0426cf8ca2808833e1b99b5d37dce2237d607b808a0a26c9a0426cf826e10083fe6e79ac6286807e0b760236aca0a2810a022190a07a6cf4c773918c7582cce5238960af8289b26099a08a35060ab1a78af5829c9ca2bd4417105849d828c3ea09ba09f2a483b181ec1e20689159814e0621294ca309ba07a8144c5b3168ca10abc26e0ab4d3b33b8c4618ecd3a18e473f1c3873d826c08a24860972808a79824ca0229d608f01f82d5820cc7681fce46341606b0b489ba0ed60530a99b2609b9b72814860e81f60536c9864209b82ae002a06a81495c181adb268109b3e09ba02210082d62869b9d814dab26dc80220448266190a0426cf8d428148cee1228c4631c811d190dbd6190a06a6d4464382083ea1909b26822c60e6dc60873908cd5820c26e09aa07f1419b510a9c26e0fa82a581ec3ba0a94643190a07309b804a0ab4cdf09b80520ab46436f583ea81c9b263508cee311a0768109b3e1909b71049c1a20494c4f3138cdd81dc3ba6f5607381a9b52810a07681ca02181de0426cf826e81b9b5e0cf9b0a1038b026e7475f1c480822098a161d760730cf9b5e81bc50a6dc605b2df85016e8cb2a6e84d43810a05a6cf469b3418d42127869a2c28b163009b9e2a38af5819db268199b3d81ac26e141606780883fa1559b85818ccd63908d01817dab28109b3e0f79b71190cd3a19086de6e8605b6ac83a704483c60e960573918cf1814c1120f4863a0e9a04634e604f8118c71812c70e0148739811ce4233b60430fb9bd709b9bd580fc75207c895e1f34c7f3788c7d80ecc7a359ce22359603709b82a50a8c26e0a842ab09b80520aa4cc73888cc5141cb7e1414a972a583b1688c94226559ef099806210882bd329ce5232959d72418cae38c8dc5482d9d6688920a216884249159d7675920a486884648359d767599e221299ed675c86221599d580cc27a1415a23219885e2149a21482d22648c884e4825b8f01789fa0af5b4756e8a365bb5b3b2c987826835b176c59b8e6ce842e6d15b8f10083fa6e35b176c59b2a1059b2180bca720e5602b2a483b5806ce2e38c8d515a0c3c21839681315e01a513955228c954d314ce3638e8c523158d7e327878e23f8221809ce1a35f60236c29b3e0fd9b25807c94e2298995806e01a5168a2e515601b28d8a3a56660170bf82e66bb601325489991eac86e20b47971ea879624847d32a58af91f1c7d224287c5803c70e239873d0acc26e0ac528304e92820509299293c95e08f4a4b3928db1269ca4e2698a491fbc7d61fb4da73158da5802c94e21d8991801c74a21a882d800c74a20d488f22389917ffdaf66cc83066d04b032a583b52bfcb0226e8afd7fec5de258823d7fdca9e2785ff32a889e17fbc4ee14c5feb07f82213f4cfd23f389e17f9c93e1678bd57f8d9c2564825249949676709592093942923ac8ca23a89662365bd701282b16b9c25e0a45aaf6b9803200a9aad6b9dbd60099ae5) (ReplayFast.packedGroup 6 0x2e58b9a63562ef2e58b9a4e162eb2e58b9a63862e750a824a56462e309291a18b7d43a568824a49d62db220899d8b5cd2e39962d3225899d815c67a7fb4d078158d058b3e1ae85e62cb1d2887a1f362c703c85d60828a4d8b0c5d22eba0c18afc59e51a62bb2568a621ef62b724aa1e18accac230562af88088158aacbfe1a08c0d8a9cd1e32462a33e2a0d18a7c7662f6629b2b988298a5c90a20a62931c69f8d87fc68287f628f30c9735297ca5e2786163309a16230a4ddb3768cf21c7628b1718a322f8628729b8bf98a0d71e24c930989acaee2ba89e15b4ca2e24d8b9626287d61d18abe2028d9e368a26a3978976302513744da1265b456db04f96d9877c8d687787f589fc8d68508bcd89acde235e8dc62f7878e07d857689a627b05c880d89dcdce38e627332e8e3d89bc9161f3626b024823d899c74a20a6263082823d897ca3216c8be11fcc97a1fc625b3788d7a6e362578698c21894c96217ba246247823e893c0c682b624b1d18e51891c96229985ee2fe6243054801d88fc73a83b623b01f82dd88dcba62fe56d71dd8a2a1df96d588cce162cf622f2e98c2188aca6a889c8aa1f1a223013873d887c91e08f56c3051824551cc20600752f71d288bd44dd6c244d92f60929471886c9be2e362171c689821e4621315888d9883c1fe1608221882c80a8438c09881c06a03e62033688cb1042c07a04261ff2b08c1187ec9022f561f71f2a1f32458bf987bc906809878d82ee0ba8479fe587ac03e03e47931e48db2235615f1d2882d5b6c74620356d70eb83995b3c20e00756c35b496c25b2c83e26756c702f80d600756c34bda15e5b4889a22988ae22196c65b096d65b2893a1d1a1ea5b68a2e87696cd87ae0125b461e78438809878c71a23587ea877cd8e36d61db260871a865e196235497f25f8e61875c80a2cd8da73698e1d5b3d6ce874c942266606f3718e5a3065b5381b9b51873c13607461cb85088d5857c99e5b4609f25489a181aca1a0b7603f04d880d805cbfe3035b8f6e38bcd7fac0520ac5b8f23e878556fcae63084fd38338c21394c7d62024e4b0138735391cac21a38c15390cabe2024e333338c7e04c4e2f08380762484d871fa880a3658d85388cc3256f4c5324e8c51386c00a80f4e072e18fd137fc48e8574def24c9fe90a4c9ee0a44deb09ca09d379c27681a4d3b0988d392a5c2762a54d5f0bea0150e9c30a6e3426709983a50afc2620af43ab09983a91c7c70a1c748df23288dd0a6c25e0a6480f261880d236c8ca2364c0f2628c0d091c98e0914c132628c11302c98a3024c1b2628c19206c98620648172618815202c986202481326188110a5c25e0a54d1b3578d1925fcde625f4dcf3798dcd360cde63604c673888c65358ce463584cc33918cc1363ce1a3634c8f3868c8d33ace1a33a4dc738c8dc5378ce3238b4dcb3928dc9362ce4a3624d173928d15375ce523754d333948d31351cd463814ddf3518dfd35bcd4635b4c8b3788c8931acde231a49b739089b5321ce4232149b737a89b5376cdee26d497f377897d375cdd625f4dcb376897d241cdca2414dd33748905371cdc62414dcf3738905370cdc224142c309882c1305c98a3055fe72e69fe585dc96285d5b270999b25823c272823602b09da029871ca1a1f44b0309d8b011cbc70e1cb473b1c387390b6c2720b642df09c82dd0b5c2720b542d309c82d10b3c2720b347331c387311cdc70e1cd43b709d83b50ecc2760ec5aeb0eb9ae96d4c5066d45ffb0829ff96acc2726ac488f253888d1c9c7261ff61c3253899986fc74e24861bb1d2887e1f361b700f81f186ce1661e261af8478bd586ac9be29d607b2eea079833cb8683361a72a6a109868c74a248619f1248b45364cde63644d771d187ee1e28d76362619b0ad9e1d865cdb21e14d7f38688fa35f878d864e1422f6618f1668b9a2f5601b80686f5862e05e1bd4d7b38c8d79861e1661e161832a689e1393cbde3898e522628e4e303617f13b9ead85ecbfe262867a2e78c0d85dcbae1778bf985ccae685bcc2230a8bbe1a8616b1668b9a2f761673658d71235c8ca23561632a3a109857cc3e28c9efd856ca3228e96e9855c71a7f561531d1878d853ce2e38c8e11852c71a1e161470cc9af1822e0263264d973948d95800c09602792f956fc98a2e595bd7ffc27682755bf2b08b4630595bb82f8e0956dc8f623c8535385ce1a38555b32e98c2556bdde60cc9ffd33fcd5e33f55ab0ad8535569c87a8004cfb3868cf9158e1422f5455f157891e158543f2ef8c254acc82205850f303a8a4d3d3d43e85192b256ca14a25095ae56f824a43ca01e569a08a56e8f4e26788ae22695b62a095aa28b871a7f5804e1cc614b26695b1851e12656c61432928e2984fc4ce1c1613b2ef869e309613716a8bd584cc532187a12f3488d373928d35234c8ca1c688d184ae0b214c4d1f3948d1d849c95626661232f5a0b382c8d1d847e0be389611b1d18dbf3948dbe241610b)) (q (ReplayFast.packedGroup 6 0x46684c26f0864620462773788bdd879caca1d187d68798c19204cfde3f6801e02f94da07381e226381360548246610974e32b8cb2368881225c87d637198361d1a20e608481320f88122038ac61d1985e22a9821884c24a5364fd38698fd1883c89207861ef03b81dd334cdde33461e30929199877c91224687c9864c0ee22487c5846c75a054882d82ec9ca2e360b7080a05785ea2d6815607f75483be795606f22a81e1716c67608093866fdcd2a32d82456f0c4c21c05a8729180aa69bcc6a37e5a5b20888bd695c7d620459f31169c21658d42e30c9425652d26230c9269390c85a1f58746390594712b870164ec886267593324b89364f559236968ac65f058ef89d8bdd635e02a0fc58bf2ae8c2162dc98684658b3261874687b58a724ba1922365897226899d4e1c2024e158831d1993161ecb8e5fec9ca2ad57e3051975f8ab82455d4c9821c6a1dd4e1c6767fb4e3f092935d374c39e7a449073318c7923ac8ea374890678f83e26fd4dd30ef83da0f59c01241c3ca0f39c2123ac8ea74f9bc20f49d1523ac8ea6ef83de74848eb0f183c26f3476b00281f11d9c5e217286d217985768ca98b2266899e1c098ea2428926253844e12b84c2131837a0df81f200281562e389be2728ab62bd87aa37489061d9876a23a8e3e1a5868253a4e3f52686865d548eb634867a1a4949d1dad3866348e3d1d9cdd2241883e61e975e1d9876a5f888ea60b476b61e876a8c888ea6294e3f5d497765fe94b91d9cdd2241987a38f876630c97727169cde05c91651d9c76667e577330c8ac27f24e3f262987a07f98a25f88e3e8ce575f61e938662f975e63398965d9ca2e38849075d98905374d8b68b78b9e37493815d9d77262098ee1a097655dcd8d25dc867652d58d31a286721a39521629d8c662997fa6468c3264858a76278c3262958c75538c3255557fb19d82027fb987a09297f91dacbd638a8a4a345938663493aa652992207f87694e1d8d66319385634e07e13ba0b65a858b38ca85e217985ca15d98d213084c663aa2e68d198b28c7a14264aa30e2ff867a30ca34964ad42e565824a49a58b3653995630c98b163acc262de8b8d634e32a1c058c303b87c562ce2ea8d1987e4e7993e5459956884a0b9628c8ca1da8dae36e8a4a36f8c5a38a82221dc8bd961cc13609157fb3488d1607f97fa61ca07e8c598ea465587347598ea47357fb45198ea44e54fb2d981e1374c83e63098a253e98d234b98b2226a33534bc9821f5a1e1241e2ee24198c2628988263b98e653e98d226187462ff8abe07e88ca81b49078d5890656898726589a8669b9a1626384ee232a2cd241cdd22419856695994634b9a7d374d82a6479a0e67c8d2f13b8bfe8d44907232898a24197fa61a984a2ff8abe1d1a06d241c8ca241993a13b98ea14c4907262883e1d18dd22418c5a34b8da2883853202684ee478995a2268abe39499298bbd41e4d8943a4e093a650393e2232898a8d584ee8b3c7468d7853161ee2f28b3937e61e93858b3c8ca8b394364f992ae5048a2e26382021d1a2ed8b3c8ca8d6938e4f78c328b3635b262a35a4d793a24a9940a08087467fba35f34b8dd18d6cc3228b8bde389a0be85e8c162af93958bcd3564dd941a508929e4f5820238f629f30599378478bdd38fcc3228b8bde3898d1e82f9fee3058abe64c48eb07f98ea1da8a4a38a8bda28b986e7fb995d1dac8ca23a88de1da82223248c5a36f8e3e8a7476b1da877e8bb58eb2328d2234a8a4a32788ea23782221da8dcd1d9c98a07f88ca8bc87663898d1e36f87466119fee64d476726281fe23298ea61199367fb8bda3488d2a2928dce1d988dd63ad8ea2f662f307f9826646954e7fb8d220928a4a486a34222699e163ac98a23287463708dd22928c5a088877e23758bf23298c6262987a62794f662f874607e8dc23748dce2928c5a38e88de088877e2f6587b30c8bd6389a0be3038c162ff8abe61e58c723298ea62998c653f874628b898607ea2ef36f8e262f658b720f88fa2e6a2f22e598ea6298a2e87698b6226a2ed8d5c20207f92a98d4cabe14ca2d6306634f30c994d8d2e2ea2f58e26347a0be303959665598e20809fed8d1c92e24f94158d0c982236479b1ec879a248633f2828a06248607f18ca07d8ccc24a4d36317462934a09294c9850d4268c5958d616c9825fce14223657e35fc93565f8985261694d62ffa3318c8e33a30c99fe8c8925e5088a2e0269b558ced256506824a560633709291c1884c96e88462ef2e5a2ee53f633330ca0b98cbc4ee46e63078c191998cac6fa17985ca8ca800a00f804e01286b62e389be2728b7a0b783b6308838e0fc8b4e2ad8afa29c886a1ff632b17881f18c9c3ca0f59e4d8c8d8d613b99498c7d37a53c824a46e631b545939e09291d98c5c24a49863136178c32619630f466a30b536a30709293598b9e2e649962e34d8a2e2538630324ba2ff260a2118becb9a88462ef2e6a2ee09291c58bdc24a49762f3) (ReplayFast.packedGroup 6 0x3cea13a3fd9c5a3f763f71c48136051883a41463f32f1870e1c48a2a28c8f561f280ee3d863ef23987398faca5a27863e74c2a3e309291498f7d1fa662885e65c63db30c958d471d1e619d91c58f5c00a05963d35f397ca30c97c56d1d7162b297410e9c0626d1426309883a58f3c9ba0ec63cb09d83b2273801d8f1c24e52163c309393098efca0e0b4429b00c82998eecf623d7a0f98edc0420a863b302a8c6a33363af26e8ab56d5c3c66d563ab28682d90a6e3620a663a754c871a54963a343b8652479616385895418e7ca1a0b4639b01f82cd8e5c696643639319b86925d6635b283a3598e3c0720b5638b01c82cd8e1c0728e0ca0e0b5637f05b805a029560b8df945e1a296098dfc6961a394498dec76222c637719b866219594e98d8c906047635b0b5801a27861ff1a4867a5405e5f0179e5d858c676643615b28682d50b0c05e0b060e777c90b5818ca8a0ea5f2f018843e7975f2701c801d7c6c21a0295e5f27f82bd796c6ae1594ddf1839615291c2be2918dde3395e375149df34b6824a4465dbb04583fe341cd061265d5b286a08d755c9622fe5d531a0869651b5d43256896204042270898211746c0361c7a03a0485cfb00a9ae5703c08a01f882d6feca920f983b16d5c1126d55bdb2a38a1a2d488222be5bc700c9ae56d5ca8a10084a2341cd060ea5b4710284a281882bd6bdc0aa6bbcd6e31b5ad704483f60ea5947255899563acaca30457532e58c32302455b2478c223098a1a15682dd404c84621399dd3e8c06e0898ffd3e7c92a5d44f972ffa1fd3e4c0461eb87353e0ca920fa8ab53dcca3228b96393dac5b216185b64af4f5b3d6942a16098dd3d6c58616d937933ccb968ab460712e8af50fed06241a8ff63d88fba28c859a0ad9e01096c25a85889ce30a83fa1c08b562ad84ae84e86fe56c98ea07a85fd101c40675c9d0e0c09aed101c4060ba831a6c344076d882ee78043fb30a8ab22a58ab2096a16200482b22ac860684e83fa1b48ff90fec25a8588c26243899a3e3425b1818c262438c2a09e826e09d89d209684063fe83fa2ad8f8a1fe89a10fecb560fe8f69101c7028d68c262ee95b212b84ba29d8fa10fec27609c827a0fe9e5a76e840678d425b3e78c262ee8c2a56c8f823d68f8209d827a274826e09686063098bba30a95b20b899463fe8f727559f2600e89ee0a48cce33ca0e61f78aa61c78f7b1d88a713dccf7a84e8f7219c8f693e0c27609e826e1818fa28ce99463e09d5a7c69f2e79783ca1828f793e0c9d22ad827609b827a18195b23fe8f963e48a2e3e0888e3e24fa70fc8f4d3e8c60609d827a09b82726b590127469d527559cfa1078fa23e95ad7309890e2668f5d404dad6003827209e80160bc90120c780f608c9de96b5c27609e827277c9f1a7cb9e5e182841e3e955e357b8a2e5785acf6b583160bf832e6b35ad76b583220bc9af56b5e3626b55afb75383e270b501b3d3a15a6d19739404d0120c882f26be501377c82ee6d54fff00f81013fecffa3ff9e560f89bf93ffc3ca0f39c313fedd1a75483d26f14fef3fb9d860f39c493fbc3d20f29bd93f8de7a70383e274a4fa3755860a7464f7f13387013ddc2f20bf9d3d3dbcb4e29d4f5b29d8b5e1c04f5741a8a2e4114f1b7909d420f29ed13a1d062411884e4144e0770d8bca715460730a8a8e56c98ea1818c262eea13a3dda1623a18e063db8fd63c28aaa19d87023f88fe609c84ae3e68a763d482b63df4e8784e95b2309860663a8f7685880163e78bba8dd8aaa3c68ffe3fb8e863fe8f121c084ae0558fa229d8f5604e867e28c9cd93c6e13a18195b230998ea3dda1628dd8aaa2ee84ee4048f1a1c0901a09c84ae3e98a763d682b61a28f7f28c9e253ddc1ea1bf870217f881212b8f7e13b8f758ddcf7213b8f793e7cf9e8d6c4b61c04f9f3098c2a2a395b263a8bba3e746073098bba30a95b20ee98ea2a386063e7c7022d58ab62be887223987fd181cc2630aa37e0ee890e8d686068dea38279ca13a3e7a16209c9dc214b899a3fc4f9f3098c2a8df83ba243a35a181a38284e8f9e2668ff53e7c4ee8dd8f9d8e0ca9630a46070ee8606183a3820f88a9670163830ee8a96749501771583ce7a150134049016858637f309890e56c98ea07a899a8c6637b0ee861671083ce8d69d7d8ddc6720e79e718dcc76617f636f20485fd8cdc6768cd635b2a3a35a0ac636b36e8d1a1485d170e79d158d9d74e0e797f58d8c30a73d5d171149d158d7d86265484ee63763574e186768d543fb8d783fa1079dd18d7deb20fd9ded8d6c00e004a1098d5cd2234d861988eca1a88e63532419ae58d2c7be0e187c18cec4c61c0633719c94958b2ca6a8b260172e5a0158cac27209b838d8c8c9c22738af98c5c0d607862f31ad9bc1204e2ce20462ef25c88098b7ccb23688cae263813e1d18dc625c880d8b3e1d21d9497b25e88098abcbd68478c09884c9461f348131d981ee178935a17297e607f85e66188b9a24fa212))) (q (q (ReplayFast.packedGroup 6 0x1f165575b3a1a1951c83220e874a23161bb86ea54656381ea84e9a8e69c8b9624b994e1a18bfe303a553395a54f292a341951e546563654b3788bd5951d8da6178b9a161994e4e18d1e389a4ce07a9a7194dc1ea61e6123161a12187bc5868c061bb563942686ea53607ea1426368b9a167994e19d9fe65f18e263298d1e091853604d81460ad9a5e59b887e130a1ed86ec98e94da13a509893e07e83fa8509a8e417994e2e586862ff8c0e3958e5a3988de232d824604da54602d9a7207b8946007985e03085b62f797c628a814686e9a5d951c7d69299a5d950c63294fc39e1886537563a536509985e65398da94ed3863478e267f9653784ea53a0fe9a8e8508b96509893e680905e65385621a18bfe69c8c0e07b8e5a0078de22f78a2a28ea53659b653b50985b6617653717284c202f82c60e5653311c864e2b186f62d1a52f3858d5594ac5aa17093498ddca2e28c9109621c65e194988553fe37653f9521949cac69488da62d065232b19a55947c00a055651b12384863d347f33828e0e82f8d8a303896e1fc4d9307b801d1fdc86204687f62d28d92387627f24d89821c6a27d928c7d61d1a4a1945c71224865134f0953a09291fd943d38a540824a472650b55093ca941c24a48161cb24ba1c9940e3ae29d64c769e98ca931993d93fc75a22c64fb69e993264f64f72109a4d8dae36a8d064f3081808d93bc9c68888a7687764eb1c68a3a7f564e758e96767b3cb961585ec309e827215a46cb1b286d61b99ee51b2dece1b69f551b1c6ca1b586c61b99ed11b2c6ca7b086da7d046cb1b286be7af64e31d4808d53fc65253f64df1cf87c1936c1ea415905a82b64d73f78fda82b64d3494825255f64cf24b8bd5932d19a09494d9931d9322ff862a13b8bd33958d3618740b7232898237240b36958da62d1400302c800202d48f32f488f22f864c32168a2e88564bf389a0be64c64bb2e5a4b72af8c168439a5592cc98224b8a2e1c6a1cb8728be1848cb9a848938592bc20a039a4ab175823d3c4cf123c5801d158c936260871a15864a721fa15d928cb962ff8abe882424326387d61d1878635c8d9636f8242203649f260871a24fa1ca840649b18b84861bd649724fa2fd924d07e094927d923c62e1bd648b26088d1921ca3228b92c953fc64a19594fd920d2a209490a58d6c2728d6635713ba3558a2c93e8a2621724aa215876c92a876647b24fa479910c5e691064072a4a40587fc66287f63931a5a3916b5c3c66b54e472e78e4537bc58237b593330da4813dbca023db455b0218559089c06e089429324f9931097c25e0a44deb0f98de9920cbfe195a47f2e58c0d158c5622354d871f58d8591ecb9a1678bd991dc71291cc96291bcba624864171c38012275a03284f89ce270a43e90582b22be83fa3c38f3e3cb8f062b19d5d91ac0ee22c646720e88b1916c9ce1c489c2221a459918c70e1c489c225388a61ef87c203b8a75917c5ea2e99d55916caf620a645722487fd912caf620e43fb8ff83fa8fcc1ea7ab63cb0d982a17abc9d62e343fb0fea44a00680122aca3ca62582b23e3a07e13088e90fedeae912a3fe00489ce2ad84b690f870215d864607ca1d22388eea27081fa41a90620fe893e8fc8be23898e3a914cca6327a44f091822204d8092073644b8ff89d6912a1d22e3644b3aa824a3ba64232db899d7abc01227581f28749ead3d5cf56418641b22aa421357dace9068d5e74383126c34fef1c3871225787c93f8cfee3f863ff2e280128ff870617a81f12f9cbe624864471ad86fd8ffc0128048b8a07c85ea90489d680c89c23f7a3fe3fd64431318a660e5643f12d8705900c85e3e75eaf7ab80120ab8aaa81fd00e3f78f62004801a3e3a3ca18c82829009d217abc4c63f787061728ff6140900e7ab86322aa8f8d7abcfde40384ee7ab8aaa004801a0ac8f8e8f2a07d90ec76690dc4c61c1643312e870590bc5e61c1642b1c4a40f2efa40d909ded673183fe79d64231c3871203a895e1f0641f222a2998a4c8428a4629b1c4a299906dace6d09d4a0bb9de58aec70e1c4a2b9905e0ee1c184b62ad641325887122eba40f0828921902c6a256c64070f98ab575dc9e20fe906a75d903230e90722e995b240c87123ce824e3ba8962248a3fb08286a182cc24e3ce5d772788fde82c89e280c80128c883fa41a8b0a8fe86fa8ff8ff61a78fba2bd90722b09d5f757a40675d85127d46407143850a76363ff403801200684ee8ffa3ca3e38632795a4030e78fb98ffc52600684ae3d882da3ee857e0ad9de98fec6fe17aa3f70049f1f2e281f1757dd5e7c385167c763230ac84ae0ab60b327883fa41a801a1c185e617485023f78f620b68ff63ee82b611a9dd213b900d0fecf3a3ee83fa8fda3f90fecc3241c8c3e40c825a3ee801a84e82de3ce8b0a3fd8bc61c4a3228fe813604e882e3aa887e29c90463d5a0b21be84c20fe60b324d8b9a4038f3a1c185763f78bda82c93858fecc3e40c8c3241c900e) (ReplayFast.packedGroup 6 0x28c939e8a2942e09686fa64d628b2e58bfe1a18e4d64de34615d87664e7932e4b68a322c28bc611aa28a50b8b9664d8f958a2defe7a4e07a29d5e2f78b853a953a28978bcb3a95b86fa07e853a1d985761aea44e2c2a3461f784b6096a29e78b973665597ce0e7a4067a4628b14e8b3a1d985761aea44e78b9df264aa13a8a28e2634781fa092a31e97f917195bc53a2ce85768d186ba913a56e2e5a602925993d980cb961d985762ff868691f8e5a3788bde28ca496597629f2e58c0296aa6025db96162b08a328a766032e58bfe91f8e5a3988de232d8bde0918a323dc813657381469299655616d85a897656f14e8b3a1d9a56e96de55a2a883b595bcb3a1aea44e14e87662f1a56e95fe13a8dc656f2c287de2f196765f38a3211aa5027bf655b81c83f178bc646096a5a92cecb3a4e78b3a78b942e14e94168d1a12b2ff8686954a47d377c60e84a4b3b3778b3a14ea54f300a34696aa54d377cb3a377859e95b9929377cb3a14e824a64aa13a46e8b9a95f4b3b1c184c2377a5a61c184c212d8b963008706113853a1aea44e8d1a5aa7ff9e6e956976e5858ac228c8b39956cb962ffa47e3968de22f78a323d3839e5734ddf1c184c237785c696da13a59d4ddf1c184c212d86ba9138b0a1f78bc6956a13a7d59ffe5fea50279b9f761408a323779f11956c4b65cd97ce655839e95641bb02481b9977c7ba2a0654f8c68bfe91f824a395a54e4944b3b30595ba2ce65cb03b8395938dffe23a630775e9e6e0f29f558bcc13a4cb62af2748ab5878c1ce04d9c5914ee1d214e5f3f28ba6017aec2ce0b48086344568300f873514ec6ba91387de14e9f3e09686fa84e83fa2f1a36e1b48b0a7ae825a19188e213e8bc684e85fe15d81ee5a0a5ee09b836e0dc801e07881ce977815222c568307b82b22ad89d22a38a920078c2223a80be2e496824c25f3f14e9e2f1aea44e2c287de938870684e8f5a1b49f567c4a4068c6860e79b453b1aea44e14e9f3e87885ca15d9e2d878c53a07b86ba913870687885068c8a2ad878c44e96984ae8f9a5aa87890a650b932e21887f30468b962b087f22d062af7c49f5675e85128c15f3f3d69ea68ab824a8c69f3e46662af7a98f5a4d69f3e4e75da324f81fa08846131d4869914ec1ee1aea44e938857614e86fa13084b60a8a5aa7689f8a1419f3214497f6619935a5d386122e5a2ad14ee4e214e8bc68bc607f1ad87015a0e5ca073453b93886ba91387de17281ee0ab98d617281ee0ab8b0a2f1a50281f8ab61c0853a15185ca2748a8e2a4968200764e31aea44e1f7a4e18abc93e2b0a2ad96fc26e09d83f1938cb0a2f1870690f84c2940a0366fea5a67dd9d7a79b9f5628c83ca3d35ebb8c7a31a13ba53a96f9eb978bde2e8c6868664a5f3f8ba9f3e2ffa47e3968de23498bd64e1893e4de5f3f50ba53a6385ea77a9868619d98e17a9d9561a4987d78be31a64a9df22ff8a3291fa11e23c56831c0854a150a4e23dc9f3e7eb9efe7a99e2e7f7840e5a064e325180c2042a4e1972c1369726607243891215a55ff847a47d4ddd376171859e57f660311d8e2197fcb9a56a65fb2c28a3257865f7449824a4b965f312b870597bc4b663565eb09294194ddd2d61669375979c90e244856595dc912243856a7b0a575978d4224b9a4ea4f965df1d480ce1f251c704f880d46ad1c61a1869246a65db01a80f5975d4221c693e596cc24a44765a7969935a16c92d93d6cbc63d6a5b24d665d380c855d973c85a96e65cb24f81fa2f5a5c789c8245970c24a4b765bf42984764cb65bb218921596de5b64de859a4b665b716785c658061e316da1e196cc59e5f95117092911595cc92e24d99f5958c6fa7d5655b7ff9e6d8bce2f217f644f913a1ba95882024e7867695c8ee63ba8fd2956a34650594064cba3420518dae329824595cd42e8159359958e44e86ea562878859e2e6a30296ca53a95c993d96cc202815a31995ce53a96c9955958e1ba91385262f1a57286ea44e1498bc6958852696d86b63df65b794ea5b3403900a3f4659718c9f55913e1ba913937a965a13a50b65974e7935a2ff868691f8e5634d8aaa9659309913e44e86e658f0929171952ce5a0248c96088644f9138bc6952a56f84ea31d952e13a84f8ff63fc8fd28dc644f913a5aa8c6893e64a8b962ff824a91f919a39685b6952644f133a44e61f97f6655976e16d8b9684fa4962aa85ca64f96ba58581ee963644f96a84ce07e893e84f85762aaa56e2ffa47e3968e623258cb691365af86ba47d95bd8665f397367ffa56d96ae5aa1a186965db65ab655867e5f365a716d85c657a658f0a8a58d968c88a20c659f7a19e4e0f59d35966c75a20e659718c8622964c39e4cb658f0a08452753658b6458a3a58565871d28699960c5b6925657f925925195eca3a260871a87265770b1801d95ce36e84f656f18ca56b0e79e85959cb9692565572ed89da95565638dca13d957c686805655b2b9a25586ee1ba66f52f71f292f6)) (q (ReplayFast.packedGroup 6 0x695c1fa24f81ba7db99c62ef8c222ae8ae666787d6051824632b8cb23788c963688222695881a024883e210874223e99722f7a49628aa21266b5f6f24f8b9686ba2a97cec1ba4e65eff2cda1d638488fa89d5e9b1f5893e92588fa8d0880a79bcda236d5e2f23ca14e2cd5cef73b990219b995573bc6521a199c56a6c65e61f59ff2b9a5a167ed9ae194993d64dc90209159136409883093939d60bd3be194939d5fbc36e0788822073539b4e697c319986525db539b640937719f97854cae58a28e865265c52d309291f93fbd6ce1844e2f604824e4d6453b16a85b64ef41bb14ea12606e4c8f079a4ee51c8c8e3fb42db34482d9323c9c229d47e32708a711d7c20a7b0a51638ba0ad077c9c21c489ce91241bb14e81e607a81ba1ae87de2f181de86e875e2e389be27689ca2758b7a5fe8c2258d8f6e2be82ae82b875a97b8206248895e3dc88c69739fd91d7e2ea7a98b3a911857617894224b48bfe28ca47e8a28e5a24b8d26323984d077c53a07981ea06e87de2f1932a13e8aaa0ac8b8e26f8b7a3088b562d48b4e1c185e208e822a08c82d224887c6357875e57a81de1f8532b8ba9ea62cea44615d85e250892d22ffa47e3968de23498c8e61397e624ba18d323e3024e198c91f8d11a58595ce580813a71641bb14e86ba173820a84e81ea1bf86464e681ba86e87e24ca8a4d1f8c7de2f1872e3dc8a827dd87e2613994260847e316c937506ec53a4e685ce079870611381ea84e820a263a13e12e82a25f0984e61995ea5fd919a5d396aa2608b962ff813a8aa811a5fb892e3958e5e6088a4a02d8c8e29388d61f881b95fbc09e2178a3a88557c34dd85b27d59d7a14485067c4539b1f785ce1c181ea1ae84c6130a2c686e88c61cba5ce7f49fa67db939a14285067ce54238c0993d2cecb3a619539b613871a608537759d965e585892e84a536f8e3823d4b4d61658082024b4532b032a4da935892e26088da36b8a4a82f8e2a897967680596154b4d5ea59da056580517f16697e5370ce2a8974b3b8ba9a7a87b98e11fdc06a05547f303aa06d14ec7de2f1853a2ce8dc22c2917e266890e249894e267872e20f87f284e8c222a38aba2ad96369218a822cd8e1237888f22f393762e699424db47f31f7899a253872e2678b0a2f192d222e87f29218a82041a5e26e987f6425817e73b88227f78ac24c847f765092d602790a11fcc99e20f899a253876658d87061bf844e19187f642593224f987f24be47f728b939a4ca89821c687f64ba8e224c5532b4ca8e22508539b42c8e2242052d31f7899a253872e2498b0a2f1967e9218a8297892d215da28a4e699424e352d31f7899a253872e59f8bc62c28a82978a486267888620f87061bf844e1918e224b4932a93a932159fc76659ac4c21c156371d9a5f158cc09e6e4517f37087de2f19632266894e1cb917e15d8766041a57e0928bc62c28a8224fa3767f5963659aa28a1c691cd58dd9fa64d922145fcb0a266894e1f7899e22e883e2438bc61c1917e0418a8258d824a8dd517f1bf864611387de1cb8b0a12b9ffe45f8c222ba8ab545fc24a24f917e59f97c248391664738ac256ecf9656e8b415f0d2125d9916d59fdf6679b966a1c6913a459839e473566b48491d628ba28945fd222455917e497967e47947a31e987a20e69647014873d58ccdc22c287de2f19e9a58c56377dd821a6e95633807893e3708b0a1f78bc61c1872e1c0993a15d87661918a8295f96362328982650963228c985a60ba28a5fb5633263960e58ca29e59156372f18b0a2a0893e59a99fe644963628ca28959aca2e7bf9a9a59a81fa24f898e2e5a28a62098ed59ad66a11a97c1650ca2e855520f086a4c1445c5b692c4dc31f78bc63709942266894e1cba42250693de1c6911612b930e4cc9ffe48393a1650cdc21f7899a253872e78ba44e041a42209292564869942447644f1f78bc61339e9b12d987978bc7de1cb84c613084ae7ff9e2e092921978bc24a49591de45d914e59fc71a483c39e7a64dc31f78bc6370920e26687061c0890e249894e15d8766191872e59f941a44593dd59fc7de1cb899e8b6967e684cb52308567f041898e4b49e2e684a44e4e393d659f93d1913ca3a027a28a6e5a2f71c69399684d08e684909578bd0b297593e60279b954b4c98e4b592c24b492e659fc8ca260a29d483c7de2f1a106807941a4f787061cb8766445d2de2a0a4e9370c7de2f187061d9967e266894e1c081061cb864695f876615d8bc678b8dc28b68a8296c824a64d9219370cb9624f898e370824a44588ca2609942473920e8a7cbfe1f5897e91f51174759a124844dc307e911609288ca263910a44491021f587462ff80b63705e2f67ea2f6650824a48859fb0929125650c71a0289b9564dca3a0289ba559fc7061d985761f78bc6841a01e1cba57e59f8b9624f9936925994267e9a1328ea28964de496598567f2f18a8259f9a1293a9a812cec53a1aea44e8d18b3a15d876678b92da) (ReplayFast.packedGroup 6 0x158861e6328202815993d187c20a19b993e93e862a2ff909e3958a3a34d965e18785d692b84ea2439e591b6e57216a87de69e9a0a260871a158a4b236188d6872a2ea6a380e636e8a2a17584ca346839a1cb827e7b186da148536706e91fa671981206e8d5607a99ae2e5936686e939665ca302425c576161909643c539728ba27d4d9d9ae2e587de4d9997203aa30216ca22a5885367260892e2e5871a2358dae82f97868aa9901425c20a6224d871d889821c6a4e628ea1c9355c1ba355909636153571c69f654d4ce2693350970948be2425a1c24eb50972f8a1d24ee898224b90964f2871a4d4a2da4ed9f3a5b653534ee87621f78bc64f0872e650933b81e8a71425cbe22e590964ed813e212a1d24ee933a260892e5b68d9a29288d14ced3ae84493c292d86964c750972f8909680293ad425cbe242593c224d8a2e4e2909f2e586862ffa47e3968de22f350971f7a11222093ae688885e4ee871a4d54d8706e8d562f898be8638d86427933a4d490aa211a1d2428936687090954d9c7de1d8871a22e93571cb9fd14d4e112425908624d88421d185aa87490a2260871a15888d62e48dae3088d965de53433138c794cecbe28638d8642c909e1f5a1d242888ca260908e25fc98e25f4d872f8a01e841933a266a1d2267890e249883e3098c221918aba36193de4f493d694a93427f593214d0d3426954d873618a2e4d985aa4d487d61d1880a3678d7a1e1871a4d5536728b9efe92c9401361d40a5068746260871a361533b2f8a1d6807933a4f993d219b884692e934305193214cecbe2875885a4ce85aa4d4934292893654cee1d62168a2e24d933a2e5a28a840996a4e5533b28b93aa504936618aa5324ce61d7841940a50da10680793de4e8866e2e588422ffa1e64cc618f2f8993a8b690aa423a18e42ca00a266a1d226790962438926428883e28b871a3088aba420847238ba25a384618f2e599323968de2863614b216a149863e00a425a10216a908562fc1ba3558be242498be64e93b562fe01e4eba1064f0885a28b87d61d1a18e4f2899a24398be875618f80793ae216a4a24e25b8f2358db6292a02638a9b8d1fbc84a1fb5f3b79b88d55b6c85e1f596d97a6c44e073599b1c48c455decaba3944be30938be25de85b65fa577b2f8999a643977a943599b2f88b9692598fe250a50e2e5a01e84198f22689906221a10263e996b3898d963904be32f885b607e974a7ce996a092918565ae10664e981685398092f8cbe25dea1d265a824a87091f692c91e965ac24a944899a8b6899e47d890e47c883e3088aba7a6577b24fa01e841993a266a1d2267890e20f8c222ae977a6669e9a92c9969666d96e6668a2e7bfc7d67bf577b66c9e9a6684be32f8824a9428b96925a1d247d511731d8c612f8e01e841a18e2f8911665ba56665f511724f8a2e8a2981e44599b92f8e01e841a18e07e9a222218be265f996a1a1a14e5de61af0249da12f8da22221a106863893e28ba28a66a8be23679fd65e44be33788be1863c93e6738b962ff868696b4d7f35f8c997f7cbbe3085f6f2219a217d7c3be7645f3b5fa867e5d25a9b2e685922f558c31f580b5616c66e19798e1335c2620178cd560bc6526a652d34b4847212196954b4d7c6115972d3fbcfee5f1848e5734fef118847259b4f5b57384563d34d5706e99123558f5a06e8fee4ef935a60b937a18a9386716a3563478d4a1bd83fe4cb4fef3558f5a2f181ba17e81ba093988a19d86a27d74d5706e8d566444e2f28b885a2d14d5706e8d5638b497f2ff897e64c4d573fb862a06e853a0939f3a4cb825242992d250984721bd8d4a3538d523658a4a3789fd65018d568d19416260a4b2235a25e23c93da1c592da28a887e6304d5706e853a3fb824e4cb9f3a4b4942618a84721bd8d4a3659fd6501a0be3e5942e3558e1609490a63b98eea61681ee7db5fd72118146948585b2ae8b423b98eea21693da07b8946955a2694b4c1ba14e824e4cb92d250b8bbe85c8c225018aba1f581466169416695881a23f88fa091a2729335a573678daa3788cba64dd936933585b2ef8c223b98eea83352d318a8bfe64c8e5634d86220e78aaa8f04fef06e93be14e9f3a5e19a5686e9fd64b481ba07e9786695a1ba853999e40c902e61681ee3fb9f6f0078152966408f00796ce0b180be054875a0234fef06e9786695a1ba07ea14e667985a2ef8aee2ba8fed616c1fa24f81ba66ba4b2616a34265c962236b80ee21f8ca687382453fbcaba06e81fa5e19a5686ea14e667893e40c902e07b9fde7db962228c846a2d18e1e3278222028801e3fb99717dbc1ba07ea14e667893e7dba18e44d84b22cd8e0a9148e1d863c45e2d28e12855cde223c614f2118146091a202948612b2e19ff181bc4b20fc5f6f28a8a2e7db99717f7d03240b885a65c81ee251a5562785fd75e193be24f853a2f186ae6719f5e2e5a28a5dc86029258a2a28b824a2bf99ae65c91fa7dbc87e251874a03b87cd)))) (q (q (q (ReplayFast.packedGroup 6 0x5e58aa668099fa425963a3528d520398ca637888f6091813605181d221c99e96e3c1ba677453b093853a80798964f3c1ba4f35a57266890e309453b67d824e4e7932e4e681ba4fc935a14e862a69586f63528d523298de223d824604d81468019405695c44e118a20e03b92d9693c2fa79759fb1238a324d559f709393d9355c95635559e31d188421e255ab080868a56a596b21399431d18d5b0518ac6356591b088a08a85447ab04d87a9595c84e1d1814659558bf06e998d5fcc93e1678b9a63b579321c882d5dec67e5e456c328b8a3a589565719f8ac65d7472b007872a1ff562f0a09d6525bcd36292862225b88d9587c89e078560f1ce87fd508c6665d5541322781d91dcc71a1dc9403210a2494f5c24e4fc53d31daa1e94e5e12617e5367118935780688f14d4c72286443870e181e14cad32a6788a3a593532b28c8a2e58b509719984721bd505725589a1356cb46369881523dc8f687e4d5722b89a1187c85a1874d3324d8a2e4274c8f28c8a2e587477379b87712e4c71a1dc41bb355a12606e461f260871a28b861d146d60e28c991906ec51a09481b91dcc92e26088d51ccc5d657a46db5f18ae65eb461b03ca2c9158cbc286f41bb06e8d5615881ba604990224b861a8489889186cd56186a2c6260892e06e981214696221b68aaa86e97f289746db05a91360a0847e80d84d2753461b06e98121b6851a65c885e24d990218699ae260871a18788d628b8dae66f8d1e36593865b6988a6678bbe56f46db06e99c665c8936355990273b8bfe91f8e5629281ea92299ad158c1ea66b451b146856246e81ba47e85922e6861a1b64563146919a355851a158a2c6476851a446861a49481ba47e85aa260892e194862a236a36a36e8a4a3568e2a1bd831623c461b07a8d55158c51a06e91fa3559216158911a16f81ea95e9251158c51a48581ba47e8d5607a925218691ba2e68592158461b17591fa18685aa466461f24d9b8d186d216494871a1f7872e7d9451b1878d5618687322e481ea57a984e16f892e260851a8be97e5146c732355851a25781e63f6820a2ef87712e4c732355851a03a895e18687de8b197e6197820207a81e6399984288a985e853974d1cccd5614680ea25781ba1f78bc61cc81ea0798b9217d90f2246a4de22a8c8d2e4cd56146873207a861a16a80ea1f78b9224b89828bf88da2408a4a38a88f228aa22634689822368dba3568dae329865218a82461bd81367a64d1b585a25e6534b932ef8d56082851a07a895e07990561dcd99a248473318685aa355851a06e87de8b181ea079873224b8b911ccc0ea2578e668b198ca693993e71681465ed451b1868d5606e81ea95c851a608984e1c689822358a4a38a873257a85be28e8bde23ea1da2168842617a172610473335581ea146984e260a572608871a2358a4a38a8dae36588ca1f78fde0798732186898e0398d1a5f98b9a16482022f78dbe1dc9b95346d8223f6974e02398421f587462109351146c51a18685aa35581ea95c81ba34689822368dba2928d5a38a88f23dc90962aa8d31425d66e95e9a0134cc5aa425a58a95e932a18a96e611e86f5346c51a18685aa35581ea06e99f65978a3a34c8aaa67e993e69c862a216848e2d2a52e1bd451b18685aa35581ea95c81ba0398d1a1468b938bf8b924d9451b632851a5c784b2878993d146d93e18d820219785aa7fb84ee8d58d223478d16352851a0ef86f5346cd56039861a16a87de07a81e61cca5720828bbe92b85d67b0939626088da36e8d1a4d590464f4a5765b984ea18d851d4e5c7de41699f65ed93d2199971e18d84561bd8d4a365808e693a4f61f587464d4c146203509726085aa58e96161c6856292c8652235890259b8dae85c8ca657396c25954d3316a99f65c7993e5978a3a11e8b3a8558d51186cd5606e861a07a981242599ae260892e2368a4a38a80ea1f7a30223c8b9a28a988a8b1962228ca22666f48d33479351186c1ba40c902e35587de65c89364e5857607a81e660499ae16185b2260988a58888d2039a4ae36b8d324f491365e19032640939a18653d312c8aaa078808e22c461b18c839e18684ea95d539765c87de07a81e666b87328c089821c68b9a872988a28e96221759f654d9c6a2309506f43c820a5f94b3b194a48d25fc4be1fc461f4d9861e4668d561f781ea2ce895e03a81e6619984e232898239998421f5897e5fd4e671d2887e9374d8764ca05e9264b3b35581ea95c9866613982226088d236ba0be64c97f5187cd564d9861e49a8b9616a81ea1b6e302494461f16a8d5607a861e1b68b9619b8b3a8c08d8669c4dc366687c9361c5aa8c0942293e862a399a4c6356a2c61bd848e5974b3b03a895e16a87de90688aa079a302937905631146db1878d5607a9a7a24b89821b69a8e2ce88da8b18a4a37096751b6c7de35581ea41b907218780ea25788aa0798c46937461f35581ea16a86da2e5861e8c099f5187cd5606e81ea1b68b9695c85aa) (ReplayFast.packedGroup 6 0x35d5357242a1f14d4c13e04e97b14d3c352138531f6d49b5d483c2ae0fc506f2ea8bf9390c01207c4e3b00489e1388ca562fe4df38fa84b20e64dd321c81d5356c01a1c4815620b4d5319f9875353c3d27934b3728b8b3529aca6a1ef4c9f6bd871d28acd6237c49971118cfa32c48d32ef869e30b47331d5a0f5121c1f6121899665188d21cc8a2a66f8a2e65187622ac81e644da23e5e18c9e6674d4b6e69da60bb9e29327c84e4d34bdf3528e551ccc486265994607d88d22f7981262299ae16187326404bdf1218c9e2658a2a03aa2c62f74c9f07d8486265994665c4a2b2a9899712181f606ea126662496f11a8e21234c1ea121489f2ff8dfd1eac90e887472b28ca1691bdd20e92745932168e422af87d61d18d9e8828976371448716484861bd81f61ca87aa4f2938a1a18ab244d86ae4c79ffe37447ab07d898e07e893e227a01e2268996688890a2348a2e1ea85b6356a28a66e88f26288e2638a8e3a23e8d962928c9e23688de768896a1c5877a024a0ee074a03e66a47ab263981e5fa980e2e586862ff88ca91f8e5a3988dc632d874609187aa60248d365f98f2600996e2e586862ff85b64d9489f07d889e73b990267199ae2ff8b9691f8e5a378981216da4cd227c93e07d9902671909e28a8a2e4d499711cac1f61ca81ba4ec472b07d88d28078be2659999628b8d4e63d46f7121859207d86f641b81f626381fa24f872a841a01e2268996673990665d9a222428b961a18bfe66ca47e2328e5a3988dc632d874609187aa668472b24f81fa07d981266f9cee64099c616d84ca2278bfe078a54a91f46f707d86f607d896d121c5921218d5262581f64ef81f63548ab244d81fa1ca889203ba20e074844e04d99024e69786091839e32c8cfa1118aba2b1a266667472b24f81f63548ab244d981216d997228b872a66b88f238a8e3a2928c9e2379da21c5877a83b93551cacab244d872a20f88724d5d99e5e1934f11799411cad02e40c872a02f81d20789786054844e65a999d354c1f6234a01e2669a5606e899e64e890e19193b2659998220f8c2207e87462ae975e051977d121c1f61218d52234506f2a993c1354caa666f4d4b34d8621164c59207d86e62f186022c28d4a80781ba3544d5b64398f263f8b966284d532f18a82625932a7dd4d4f24f909d352c1f61b98bc618088d22ac9136604a596640496f84198bd1b9c6e64b185b24d146e716d85c6577459312181f616486e62a988d307d86f706e99891b9e1ba605998e64186322ac9135164cbc6180a5a67d5448707da10662598bd07dc8d24d3906e07d876206e848616485aa1b993d607a81e6651a23e617984228b87462138d5a5d34487352934e41b81f624da1263548ab21bd8a2e4e6848618a8a2e4b49355121d6ba18d84851bdd94e5cb865218a81ea69c97c64b4839e1bd896e3534d5306e9a366498a2e194862a5e884724d54d4b234934e039906e07da1266178b3a5fd8ab219496aa9268d4a3548ca6378a102240824604d974e074814621c98414f5d8365f7895692b534f41b81f64d385aa09381ba584534f09381ba57f95e628b934e2ac9896093935a4f5a3c14fac04e8fb53d718a865228b848712193554d3c1ba09393d64d3862a267993a20f93ea94c9325584d35a625934d57fd42662593f5579d39e6259391508c65e508536757fa4cd41bd5e641ba1062a993662ce55e723484ca41b85d61b2536706e81ea621992541be10606e8aa64f54d1b3518ce52cec1ba60d48d32ce88d207d906e34685aa57a99465794d1b06e9366194a12659b964a28b8ab23d3a51a34655e706e95e54d9d616651961141bcb3a84181ba2a996493fbc1ba5924e4f1c6824137fcb963934b3b41b88d206e81f61d88bc62a0a12616f8a3a4e693663fb8b3a2ac84d637f4b3b60d862a2ce4fef84985be617862a3fb93554d9c5be28e97f6649994e123935618d8ab25ae506f234a12616f81f628e81ba4e68aa664998365e8862a4d94d1b18b9355234c1f6234a10662587622f18a82346906e14e9f7541bcbc61804d1b1d88a2e28e932a2f892dd234c1f606e93d62a988d123de2f64e448d31d88bc62a0853a18088d2093935a4e7862a7d348d328b8a3a09392dd14ec5aa16f85c24ae41f707da12614e47332e688d24e141f714e88f606e81ea41b80ea346865207d862a1cc9886224a20e074844e04d86f67168d4a35498ca3298de264d588768998aa60bc92e848473341b80ea8b181ea07987322ce8bdf8838ab21354b3b59299fa68d473325780ea22a8aa6412999a93741f7346865241b81ba03a983607a8892883984e074844e24b81362ac96aa2ce8d4a3548ca6378824607d890208090f22f797e61cc8a322a9985d346c1ba03a992607a889264f81d224b8136346987e60b82029719a99346cbc65fd81ea64f892e22480ea257a2c62a98d1a38a8a4a23787161f187c22828a7541bc57616485aa41b509719b988523dc53a6459b8e608862a16a8652)) (q (ReplayFast.packedGroup 6 0x48f81ea5ed892e2f68e263479e6d23cd23e1a797ce2e588f22f6892e07a97b523cc69e5f3923e5db88f230c97c612e969613195ce08286fa1138e3633a92565e58a4e024925d495ce3633a84ba5a584c6573925645c923e113809e497c3360a0974d23cc8f2847a55d495c69e5f3820a48f8bc61be84ce13090f25f18a8230c9f7548fd23e45c84c2497523f5f8923e49597c6131925d495ca3228b95ce5e5a2c6495523f49784c65f1923e4cb974e16197621a7a2c652b97ce5db979630c8936427523f24f859e5d8869e52b97ce48f976d497d25e573618f0c6830274061532808a8e75d5e4f78482ea76157e347d932d5f7c36a80d575f16595ce4e1c4c2963525f16c974d496c6325d352575d885865d3525324d8a2e48fcc32427521345c91f709294ad475c85e1c6879146dc746214813e5d75197209816145bc96217ba285451c23200f837a06fa5d913fdeba15384fd437c40e2b44c0b23e8c09428c57e56a45370fd85353a8c7465f84e9f79391b64968e9e49491d64378ea247da12684e90a249781fa1a18c32495914632a82468b69211451d1b64968e9e3a891f684e925e30c925643791d61a18bfe4658d36475916e9508aaa4514e9f3a790dd46de15246d521348f814645b51b747590de49497de49790a246d91963a891f6804899a267925a53fa1c224393864848d1e30887063898b624958a2e91e57df46d867642881fe465858213b8bfe2e785323488d2a3498d3632d8e5a1899b96306843245b4bd313b8bd285e522b8698b563084ea39348ea24374e9f4968e9e06e92294d9c98e1d181465f79365861c08a0b5616b7fe85de0828ba688ba1762e0850628089e215a835e81661577a6a0ad3a7ce9e854e12649461337c89d9214385ea7d55e9b08180ca2934e9f47590a27a68aa64958e9e4978bfe4379252804888e49692120a4899e30ca47e28b883e21b8e5a8a2923e35ea123086a1517a6ce9e49791d61a190dd3a7ce9e4969e4f80492513a7de9a3a78ab245b91f645191d62a5839e793a2d29345e4f45b91f6451845649584de30f9e4d7bfcc3e7b95e9b45b8e9e84e90de47591b62ac91462a5839e7a6925a7b19195265c9966e55ec718ca3557a6d1b64758b82140996e4654ea3849824e4284e9f3a78ea2666ca9e8428c21227c6822274ddb1c28dd9599ca0e823565b0ee8ab51e6cb721e68a81594c9ba29e4e4f7bf9e9a7b18c326714c8b2da8a750e9c9fe0b983a52fdc8ca39347b32fd87b22a041170459b260538c8a33d40070af80060ea545b257999a00780ca1f0512307880da030801d34bd45a4b8912259c989659ca10659e8d2e594564336b95fd34bd45a4b89672807964224e993a874965a34b966583dcbfe13ba131516e12659c5123448824a516608b924825609390b9817e4ca60452f712392f6231603f476a32e466601b92093bd7fbdb7e1df9f997f5c74e1f2448f2568952231448b123848a1249789123d17612391617cec7824865eff6709a8a30e9a917b1d9be7a6cc3630f9a8d6e3dc5a5854dc337080ea07a87662939e9a1d98206905a0ad370c1e603a895e07a84b6883a222370874e6e387c9370c0ea12da20e25781ea8889e9a25f8a763705e9b12da5bd79bd76e4e1974d3d6c39a0e280720b7447b3d6846211e96956bbdaee1c75e5701082ad76fc2b657a5c7f77e9dbe0f49bed6e6c81290d55e397e95e228e98256e5c20219d82456a6c05a009816e02a4d6327982621c78d62336596b01a815d651c5ea1c1996a6518b6a917596b17a87061bf9a9a2a3a22e65a5a9b2e09a9a258a1266e69b9675d5b9b17aa12669ca13a3f68706849827209e80164028ff23cd8fb613b9b9a3e284b612b8ea60558f5e04e82b671f5b9b09d827a18c839e7955a9b6a68a8e6e65cef08f81e651c5b9b88b9a716a6c9626a69b972ea968e6e3c9c6270a0ae081a33d6a6e126418905e8194e3b09b8e3a8c85a7317a86fe65a8705675c57e0ad84ee77a596f0e7863213b9e5565ad68a1ad594717a87061bf8b6a85d86b5650c93e1708bd564fcae688b593720a88321d68155643c3166f158f3018840a0af58cb74e9d720bf9cfd62fe5d64ff58a31ae8c3612158872e6859a56a58778db85f9600c5ce43c57df25d99d6091569b15096995ecc77e1c756a30fa82b15a6c33e0b35693179a4355a3c5ea755568b17a820a7fe8bae85d85060e0a38615a568724f968a841912a266a11225096868b69692217871a026968e2608d7667887461f58d72365a279577d69a5ec96a230c8b965a2a01e5a195de4ba97de5a3888668886f65a457df24d8c322e5898a16481fa51855df807968630c895657789a2221968d5ecd69a5a2a126266a1d28078292243899e5a49686308883e2218a2e1c68aba5a394021d1a1855b4c20a2eb85de7b05613005815553fe37217e509742594fd57fc92a92255e724e98a1577c8465b44d2f2138d2d4f5c0e68ee539b214a2dd4d9c842879479324a879135dc842) (ReplayFast.packedGroup 6 0x84e847a0e88eca0a2948511ecec624f82ba0a1a13a2258f4e15d899e13c883e11e898e07e851e5bc8a3a02895e635f9da1147c1fa263857630c8b965799f16092913911ec93e14743a33b1893e0ae828684e88963d3857615086fa11e899e20f84f20e8851f52494762e58a3a0288c522f643a32258f4e0e896f228e80a2092a21645598965c243a307e898e2258f4e15d8c322e583a257996de8b496e913cc99e20fa1d224f88963d385765ca96e25208c3228e80a207e9722646a2da5c3447b0a1912a1be854219182ba84e8ec62258f4e15d96e652197365ae80a207e8b962ff9da23248ca682f8246306841a10f84327ff9db50aec286173a13a8708eca3e294860ae86fa3e3a3e622a91210e8c93e260a3426298dba6b38c5a86b42bb0a1a13a87094863b285ce0a2cf7e8f9428722586023b1913630f88963d38576849a1f25aa8f8e3e2972e2ef95be30896ba309912a11e94865c48aba18a8646051a0ce5c7892e0a1824623f89020a2881a3668d9e36a8d163788cfe2f6844a0bc85210a2c7d683d428744d96aa18a8f8632a8cb23458a4a3688cfa111844a0e882ba87ba342147852223784f20a2828637661ef500a0f72a996fd3b1cec64c4a1265cc4ec72258ec608586013b1d732173931283d971664e8ec583de13a5d0a1ee841a0f62af973987bcec64c461e7092915183de01e87498965bb97264df97057c5e1065ba543f09291553b1d152092948d225c8963b185ca17691367c5943e5238c365245f172258ec617285d617691367c5943e09393157c5d13630da1e53b1e0f68498ec5192c64a7c560f787ba0123b1465f2e78202197862a83d61ef3b1a1d253f61a730f8c3a5d053975ce8c365cf4ec72258ec644d939656c973230f8c265cb8f8a3e3a1a54e5cec644da1f217ba2013b1c896179825a8ce8ec9225d12a884889620485ca1d9a2ce3b186b63e38f8a3f44ec73b18ecb5cca28e5cb4ec75cc8b863e38f8a5ac94865ae9c5a04d8146364971289aa599225e21e8849396887913688485d6152a22630f8c362258ec63b2930e4c5a11256f8c224be93022aea0ce4c187728b492fd225e1d244d88960939481225d136267824e225973e22ba1ed225cc225228aba2b9a112225947e51d937e51e62272c49135887d1361a885d687d4b132c49311884c5e617ba012880e1f644d61fb3e3a2a187de3c64c261f35cd8c365cc61ef0959155879c24e4c45a6f1d8872e8a44b13093948d28fc05a1df80aa69b89a528ac9e61dd8b121c78a2a28f4a472a38b562ad422f64d816101bc06e08b80f5018c2f227e806229161e30d4a0fd875c37a08c8601872c0428f2619f28a89a5864c0e66275a4755a86ba0949a3e48ea1066399a45813c62e94f603b256a1f571ec95a2eb85da8a158e730f84854dfd37e57f58db30f81b9633ca9685b589f258989d62bc7462148815627c5ee08f588f33f8da9581cd2656d54f730d98614dfcdae365940146fca6e6ae47936368792623a1264df824e53d4793636a03a46f9c7a4dfa01280798e66279896874899e62b98ce59f883e260871a5818a3a028879180ed4f671e824a4df5f032568bf979bd47208f5c7b84998d96e7cb02483472722487256afc6822b28bfe3065abb25687cd6abc8222bf5aa7447912630c8d2e8049119679cc3259b57b327997b15f8c2e20ba831e0c69c7a726a3866ae575f065811d001c9fe2a284260014d3b821a04667b89ae34e575b0df8a795d5de7e7858422733427f09f9d0a0c28d4909fc27e0c88d495a7dac61df9ce15a1c02e6ab562f7ec9e861099e1d577c0f229354eb28ca19d526e04e0ea546343381ba47b54230948f454e1d97a28d99c948fd23e4e194ea19394994e1c64a196949d4cae03a04b52eb05f81726a9525f28d921d496d9b61c69979495d32a34b9a4228d99e548fc65250852136af81966ec51f75da94a219d975914bc616107852e5d551b72e5a4cd44ad69684992ea46d989644a51b746d91f684996864ba51f784992ea804969e577912b44a824a51851b7804969d38dca963084ddf29e8a762eb9b9d23cd76e23c97ca38d97625a294ae4cb938623c97ca38d97625a2932e1be8dde5a5925a5a595ce5d3a03616b962d377ce365d894ae23c97ca5a28ddd38dc52638d86b545bdf5676482ea7874e3738d916e45c84c2484516f23c97ca2e991f64cb8e3652b82021918fba3ed8b8288b974e2aea26a15f97ae57391b645b9795484d5ce15f974d47dce365d794ad38dd4ae14988f25f286fa2e0974e14084ee7c09f1218c96966518ddf12da58e4cb4b5f2d7a22d23cc6fa23c932e38d97ce5db869e5d891f645c84c25738b9a52b81fa24f923e2f186463ee8fb66fe922a5f19e9228c9f4e2f68dde79a4e374848c3238d97c5484cb9623c932e24f923e1918bd6389a0be91f8bfe5db4e3723c932e133921123cd4ae1be88f238d97c613195ce28e97967a68fba3eda0ad38dcfba3ed8a2e855979523cc8f25d88b9a))) (q (q (ReplayFast.packedGroup 6 0x3165acf0889a12874874621e95be455972a84198965cf851e28ba1d9684c24a026874621e89366848d9e35e878e1e28222874876221e8bc65208eca1c6a2d251e5a1321e95be088949230c948a8b4947a44a8aca5004dbf36f82214e5c87a2f195be088a1a630d9396841915536fe10636f913d147c87a56f851d36fe2d2088487b21e8dbd590c7d6375964136fc2225238dbe874972536fc22284993125d78dbe67fd706226a1e536fd5be5d08dbe5ce822230e913684993120a286fe191a1e6088a1264c481fa64e9716853912936fcdbe4548222849899a4c4a1128b6899e249a2d25bb971620f970602687465b6871a86c4dbf84182212e4cdbe36b8b914e6d39a6e5591b2438c215d7c99e0885697523a2be49f55bf088887a266a1d2243899e6848c222a3a11621b936f8868af93b2d48a5238a2e51d4e6b7809cba1089e69376ca8e2be4caf522a11251d4c9b09c826e0e2487b8048221206c92a1c688421d1a195088c87a20682220a2a44521ed13608896b220697365aa857a37644eb2a6a065088d12a088820a20697360a284ea44da1f230e89622eba1765cb8a522999ffa8e38c9913accae13a96ba088820a206828a21e8eca2eba1767fe8dbb15a8ceb0d7a38521ec81a5cd82220a281ea651971e1c1973224b84c63d396aa16c887a3958a4a33a487b2e5892e1a08bfe3069abe2ae971233a8a4a38a8bda28e96e621ea26533ae34283d4caf088881a32b914a33a99463b24ceb0a2a13d32bc222082881a0a299461c18eca5cc84c63d396aa16c8cae29396e602785066d24caf07a82361d78bb62e34cab0828c9b1418569325c20a4db4c47081823d294cbaa2948bf9088e202088881a0a286fe14986b5310c10e5d74223521881a0a297364c296b23108bae2e286fe1c188f22e08c465cb8ac20888c96130a3e1325d72e4c296aa3e2828a3d385ae7d4876a325895a8548bf9325cf4e4c296e63ff80a26d64c470a2833784fa3e1088cc420a28b8a20697363e286fe2e096aa1c188f22eb8ac2088895a71e8bfa80da1521419d5d088d30a07ea3e25b9930a5aa844e8a084c23d385ae0288a360888c9a33a833680c85121da8ffe6d24c432068eca0a28706133a3e5206cc422df8c42206930a140a13a3114c435aa96ba325913684e96b213b8c41325c81a87d4c4332596aa3109732206930a16d94865ae828a5ac9c5a093824a44d914a5a58a9632b4c975aa8c425cc881a4c285b652196ba0a28c227f78bb25ac850271684ee093824a44d914a5a58cae6fe8705206cc425cc96aa52196ba0a2881a5ac9c5a13b85863258aba30889162ec87aa140912a2ae8136051813a10697124529eaa0728835325cc425cc96aa20696b216196ba13b9486716828a325972e30f91365a5813a4528caa2a586d232bde520ff84227aa9dea1308d1532acc227c38bb21404c9731097325aa881a5ac96ba5219c5a36e9129206cc425cca13a44d8c3e5cba0f62ef8c425cca13a44d8c3e5cb95be5c4948644a8dba7f78aba082828a1f58c962068d9a292825245281ea43c971e2e496e5325c7421d1a40e25796e5310d4863e38f8a56ca22e1918b8244aa26a5c48c4287e972e85381fa080930a85a96b1310cf8e3e2a22e44a94862e0a26a5c481462e2971e56c86462f196aa5ae8c020a2a0d25cb991a4c2a28209381fa44d8c42091a13a39a8caa32b96b21408d662928c9616084ee37ba1522379f0a5ecc02e5ec591b3e38f8a56c994685a86a1629c4c2972572309294855c3de020c59dd55bae18e6c056e382291353e1ddda728842278f4d771c68d7533fc2b633f48970ad85f776d9dda1839dd10a2c28a17d889617785ea90248970a28bee22585f60a295b288b8ec63e18f4e80d91d73578b8a86d4f8788b95b21be8b561354ec7150a39d324c00e07c45f717da0120a245f732485f644d828a15d97364c285de5aa96b2376d48619796b935fc23213e87c9324c5f6311e3c644d45f75cd94865ae828a17496b21a485ea4c281fe2e796aa15d8bfe13b85323488d2a3498d3632d8e5a1899b96306843244a428b2258f4e324828a5ac973244a94866218d2a32d868a0808d7e28c972e17d8c461c084ce452813a0914c4732488963d3828a3e38f8a31185f70a2889617d4d7f0a2889617d8c923e38c922258f4e0a28d7e3e28c461c096b217f823a5a594860ad868a2da9eba7894c471be85fe80d81e608e81ea08c822a3118d5e88682d1311cb8e26f8b7a29f8c462484dbb04d813a051914a67f971135fc28a32496b23b288963d3825a1be96967a48d160ad9de611a972d345c2d28e78bba3084cff19c9ded32cd2ee080927d324c28a225a12617f4c5b3d3930e5c080a20e84c5351d947e28e98b1148c24a3a7451f5c28c325c044f35bc8c325ba447b5ca8c325c843a320fa2150aec71a6e4428b0ae8286173a13a3b188963d3828a4c592fa4c28c3228ea1d24c39306841a2d241f92fe8008982475428b225828680d85ce) (ReplayFast.packedGroup 6 0x27389d627789c23d5906275d8f3a07d8e863b8801a3aa815a230813e73a4d7b02d906932ec1fe5fc480f02da1d27ab478f28b9ba503fce922c280fe841a1264558e720948ec103fd04603f8aa6413478b193a04d0a1c2863aa40ff02d906a3b880fe3a487de2108cba3aa88b61e3878a1df8f221c3801a0579ce11e2cee202d906a1f788b6210878e3aa870e004801a1e280fa3ee815e050969d1e2c8421f5874620389363678d7a1e2871a375478f3aa88421f589361d18daa1e38d72365880f2038f230508fb936aceaa0268eea07a905a206c9822064cbb41a81f63ce40ff3b88e920a180fe3aa90463ce84ca2a9874641387d62108cba0518fb932ecf3a3b8801a2038daa32e9b9609386f21bb8ff63ba85d60599c9d0a1c2523ce40ff02d8ee200489c20068a7e0a1816a03f815a41a90463d88f3a28e809e04f9ac90a1c0b641a80b62708a7e3a48eaa4118f6228e85be3a48f3a1948f6202d8ee227389c200683b63ee82d605984620518e6a72a9c9a73684be0e782861a84edb03d87c13a4ceda3a48f2240da10640c4f233b68e9202d903a3b889ce27589de2708b0a3c8848675d8c32918903e407899a874890e625902a3088caa4084a6b1c3871229a4edb3b6903129ac94e2288a693b6e1263b6824a3c84fdf25685e68a14e3b40c83fa3ce4cab2ae937d325c70e91540b78fd80b68048c9617a89d6149850227389c21c1994638e8fde145c4ee145a13102de01202d9031325e01249f4b135f89c8d235c5ea2588bae3258ca902de01240990523b88eea2c480b62359071375c1ea41648d71c4896290386ba90240b71f5898627389d627789c22ff82523aa81ea41688ca26080b63758e5636b92ee75d906290690461c6892a23552ef85e927f9048ff52c4d04e2c48aa64184b134148eea40986ba904a40a3fd89d627789ce2709d7619490722c48fdd455c2560938e7a3cea1063cf51430259b7d22ac8aa8ae505309390278048f393cbcbfe2af8c113b8d0523b89142409824e3cb50538499051454c37679551430fe8f2d44fd7ce193995544ec42e5dd5133194995d44bdcb671c831a6b150bb0db82ad41fcaba951501b0fb97dd3b2db3638bc18a6b04da71d1871a1f599e2859880d32cccb24ad809a5724cb3025809e4c8451775885167c44caf7b982fe7874c531d987052fddade0be9d012f4c2b677d9dce1839e1d2c4cbfe18a8bd121ec67a2e78da685e44f33978da2500447b28b8dfd0a2c47a804887a088828a51a96b662581ba5ab428b11ea01213c8b1244fa1060a28762804824e44d993a874899e62597165c9967e20f97061d1901a8764b13841a0120a2a12664ea1d2267989620f913a2e6893628b8b124c093062fd92fd2c4ca2e080898e0888b125bd96fa1d18cad2c4c22206e44f3841a0120a28222523948a2e6a12649fa1d262594821bd947911ee12621ea0120a282228229136266a1d2267892611e915242e907e13c913244b8e9e2e6859e26381fa21b8a2e23298ee1d1914111ec99a249899e804828a2c4931249f92ee32c8b9a11e886e4c092f204f93992c4c99e20f899a249a1d20a28762088809a0929696523948251a8b9a23281fe2c4a2da8b48c521cb947a3d3871a8b39f652c4c8ca523883e1d882225228eca1bd98b251e886e51f487b38b915684e91362c4912a08892fa841989664e828a07d947a522887a51f52fb38b9156849a13a5b851572c48222849931652481ba5c2989650f4b13455a13a84991368048b11455e0125d0497b1d1884e2af897a5d4513b0889139453c2ea7b2513b5ce81ba5c04e2f38b913944fe1264c4513b44ea126804931144ed12a849927e0a2899e1a5847a20fa2d2226930e7cf907d38bce2e44a512f42e84f28b4914d38bcc02088828a804a1d22679d5238b948e5af97262ff912e3e58c125cea2da6d1512f3958a4a57f99fd38be1d238b8b960889466520946e16d91b6847a2a938bcb96874828a262822207e824a06e912e38b8e9e62596f944bd12e62596a538bc5b65794dbf2eb8a661768bf9369e2d63164caf23297f1316c1fe13ba0c521ec74621084722b18e2e3698e51147c71a83644f3088913e06e91510a2e126870828911ec2224bfa01206e93110a2d2fa088a0125bb828a44e947606e98965b7428b0929475088c22221e828a11e8c3284984f2844a10644e92fa0928cad13cc2220a2887a56fa1c213c447b088828a56fa1c25bc428b088a1d20a2887a56fa1262678c5a11e972a5c6888621b8882455851e5cf809a930447b0a28222849899e316887a30d8c3244d847a36fa2da450824a51f4dbf21e8c3644d8c3211e828a088a1262678c5a453824a5224c5b21e95be08893164c08c32220930d0a2c87a56f82220a2a12636f8c5a4c58c3630c91365d7930e2db870536fd6ca0884c5b21e89360a29a124e591366b38b9630c847a4538dbe1bf90ba191912a07e936511ec222267a1d2849876221e8bc656fa106625847a59f901a)) (q (ReplayFast.packedGroup 6 0x7a68a4e037801d512c4ae3d88f5e12d9e3612e86b65248d2e917a22e2e0a07a2a8a26a2be530f12b84b611384ba18192d643e94524b0d2c2849927a804a1c234b8c562a0944e04185b64c352c3191824a84992c24ad92de804a1c204e8d2e4b29c5a2199766512869e51750fb43e944609292ba84995e956be1d284981f152fc9be82952d71bf86074b5a0121be92d612b84ba12da12687494fe096899a242890e244894e2678ab22a888ba2e389be2df860615ca08e20e52d71be84ae12d92d652f825a19854bf1739e354b5c4ae12e84b61be95ae17385d24b5825a34b945e30c94bd517e5f651755af12b95ae51495ae12b84b656fa12649e55cb576967156bc6fa12d84ba12b95ae17a8d2e572a126576c25a0a155cb12b84b656b85ea34ba12657395ca04e9491572c4ae12d95ae17a8d2e1be90fa43f82020969126815910156fc21656bc5fe8049e3552fd5ae52f92b609290f556bde368708a823159fc552fd4be06e8ab244354bf78d824a04e92e673797724ac899d512d0fe4af824a5124663582866257152d74b7911e09294554b3d2ce1c692d5524d5ea5809b8e514548f21f8af94bfc4ce587523f4bf95e93d1e01a5238f4609295353d1e01a095948d354d23e3d18d5219c868a5404d5335494ed220c882827548f80691fa09390e1522c06a20881c205754833f18c6151fc9ea0c89ae540acab240a4cd70098cd551ed7865f18c3e5f2547720881c6058546f252892151aca022a38af6307943e1e5892229c894a9478739519c24a4c6543f01e8155508c95a1f0539b0d19d594e5e29626853438cd934252f53237e293227c8534319d867e5d153231859e854c5d6d23fc527f49f9b0115bc2ca15b53131c480b63b68e022b988394c3c09a6d8530708298014c0c3f223a82214bfd60213b961549fd27e78552fb88e9e1d4bcc42210c9e194bbdb360c29edd49fc32274046635768692510465b19686625f451f782084a1455cc7e068813140ec2fe40e514f0cf8ec542ec2fe4d09039418c5428e65053100a061049c4022a283aa33d8c7e049503f08c81f140ec9fa63c502b011873d409cb6629e50231039a4d407c23286d4d631df8d61401cb563764183016818202a4fcb14a8fcd3f1cc760484ad33468ad13f0cfb266545bb16e95f13eee5ba6774fb36919a493ebc6a27f786ad3eac02606780a93c1c34e3674ca32ed8ca13b3c5da1404e7f89aa22d1e3cfba02da2da02d8fba1e38fae21dc86e267478f1e38fba3f080b61c38012006a012266a1263f1a00a250933a2678ece3ea8fb22218a2e1c68e7e03e809a6e4478f3eea01202d8fba1c489ce2708af620a88763ea8f0639f90063b3809a006801203e8fca3f08fc629c8c321e350078498fb93d5d85e0a0966d3d2cb62696411710c81153d1d23e47d4d6300b8d6116fcc3e16f4ebb30c8eb93ccc0268df465f15e865d3cac6ba6394e372ef8e353c9c3da6434f230249685077c1de02d4f0791680b53bec04242e4ee38a680b53b6e41e02d4ed78f3a08d090c8420904593262859116fc5be67e4ec3211a5253aec84692840b321180b11e8c7a21cb4d5b260a2b51b9cd5a02d453b14e86e53a6e10e62b4e93849974d3a1c2de021a099375c35e8e346cf2ea8a0e75544171b38415367c0728564b930a09ada75c830a73f4b072c18b9275182fe7694b930bc82e67be4b0778a9de20c59d0929aca6a2c195ae0ca83266c34b0729a9afe775832e7804a6b29a8b060be82fe6d84b0729a9b320c29ec929ac2f60c183026d048a329a88a263282f60c19d4929aca6a5c3830e0c79de529adcfe73d832a74348a30b982f245347e3429942621893f10e8c28659e415b24b88ca26187462e440b702d87e20e8900e401a12605647e30fe83a1114cd9e39689790e8c0b63c7415b0938ed503fc95a1f240b702d815a3d183fa03f415b03f83fa05680b68fc415b1f880fe3b889ce00683a21148e7a0568aa62aa8f2a0ed8f063c0811a050839e6eb445313389ce27589c2006a13a2aaa41629a85020b783b63c18f020e784523be996e20444530ad845276d43a31f880fe2c183a28418f390e8cf3a39e8ec2228a1d28b487062678f263cc8f2a8b3809a3be8a3a0e84b073d28ec203f8ee200489ce270801a13384ba1318e7a03d83b23c08efa3c18b06025839e2b29b2936ade7a79183d674a47e33cf80b603f8f3a8748ee2004801a8498ec28708f261f88a2e36a967e39e815a03e809a6b281423c14dab8708f2628ba1263b080120068efa04085c60289ba66d88c323d2a13a17f4287679967503fc0b63a480fe375828636aa1c23ce4dab0948daa6368e86918888e3a64e873aa8c964134dab3aca4624184a6b004801a3c4428703f8e9229a80fe3a4a112906828529acdaa80788a31c380121c4801a2538a6a2288ed939cc95e9034dd702d906a02d8e9203fa01e5088eb936ae0b23ba49df27389d62778d7b270880f75d906103fc80e35e880e02d80fe1f88e92) (ReplayFast.packedGroup 6 0x2024c0b2ff94123958f2d202c98a3728d9a3958c0a20258ef70d98eb75983ce79858e72af97ad632d9761c6998d630dd8e71483ce7a04f733dc909d428cb9e391a2d6428578b564958e5148a3256594ae11a8ac27b8a0927b757835e28ac22af97815e2d9a22b2978962cc3f61039e862c09fb113cc68213c4cbb1668cb92f0d1526df456f2f0856d62bd0be11c90e54bedfb24be9cd51cacb968aca11e1ca580379f9f821079e151b6c13a04f86d92b3ca8a01789fe10982be3468acd5fcd7a20e79925184c61293f89215f8c4b283757bb1d19245297c66a195949d25ecaa27fc8a5e7f5446f11b95d1213c84e28b8abe2d18e0a365a0be25e57275b4a169437c9fe437475f08c875d3c0c6ba3c04f4b0718f495a6c2da85c567f874967d51fc02a51f4f2701f96992b7c9ea3c94adb88b8ada2b7993e02da06535fc7de69b423b08e8d7d2f8c2162f8475f08d875d44fd72644f406327a806109fc09209f41f71ae81f552dc5aa17092854d4d35252d814255d522b49d8c3a49b4ee348a8b6e3b849771c489755eac39e5cc579f7d49e6210c9cb10b1e1d23a7420f08382c615a57735b4896290aa0d15d9c0b622295d95d7cb627e945732eb894a15c856513ccaca13c98e915cc57217684fd5d4c82e02d574765597ce0e79735369c92a2108da5169d4e216992a95d0c71a7e6573f7b486ea7d0461b25786195cec13620c457b15e960216897e55cadf9e76182f2784572719a86565db571b17694515c5c20602e823d5c3d5061c69509344c922344a1855c2d17a43a926e8b68162492814673557071c695515c0cd1678756fb5a19ee55bdcc222a8a10928adca283c9e3d27dc9f628a56ef26f96ed162e26a058457b162857a57a56f376f97e55bbc9ca2be56e328d8b4556dc71a5534cbb0ad95b61ca49872618b9a1678a2e213a1021d18e2632e8d968bb56df11c8ec125bca3225b507f04d907d5b2d6de5b29a522b097a94d9cb961a593655b7d9226a056cb2b28abe5ee56b795188bd3a6dabe2b281423a6555b2808bf92d7c5ea9178b5e1c153ef2199f3d36ec20a1739ffa2eb968e1418db93a8c39e3a852cf2e78bdd3a8dffe7a148d785d8a6617a896229488d525dc83a02d49730419b65148da2684993ee55696b6661897268a82da1484973556a1264fb81fa3a89a3226292ce3a7993a804a01e686899a68b99da2af884e1d189262e58c321148dc625d89714b3d55a84992cd3a8c99e20fa1c2676a1264fb91022ae9a56191955a5e7824a07e8e9e3a8993a68656b78049a2e0948e9e68996b63ca9a295adc24e35593ed4b3c24a4fb52cb4b392c925cc9728824f2f1a18f2d3f2c50e3f24fa70038016258895a03e4ae323a8fa51cccae21cc561f0bc9df957edb7e76483227eb54f7798842272c4f033c085b94d8de067dd830a6d94dab34b8daa58852c761994f660452bf4b185a615e92bd4b1d5fa16092c53c0c53a16985a24b84eff5f38c365f245bb14e936216e981936acc3659d43bf36a8efe0f283bd0b6c4ce3c082da84f85ce81f4f030b6a13e17a8f023088b7a53ec1ea2e34f0308c84ce2d481e13bfd61e76142db2aa82d9152e39a8e281cd0e1c05e27e9a850b6d4fa1339bd623a8386152a13e3bf8b8a1798bf21da81f23d3821200f82da3574eff53e84ce6f588ea088828a2a98efe5bf81ba5cc4eff152a13e53f8b8617f8a9a3df94fa1339bd623a83863bf8f025b196b60e356bf7a0841a72456b75ad89e22878a1a30886b528fc02e28f56b700689c20b756af2f29e615a9db1e7a0969f4089dc15a5daaa71490226fc56875a19e860f79c195a1c3c60f09c550e1cb6615284ce84f838607881da01a8ffe29885fd0e1e13e1338b660e1561f36a83c275143bf79e83be7b6560b967960a7d79ee5582e3260f09d4d576c71220a80b556fc36e1c154fb2aa8a9a0ec544f7109c260f59bd123dc8f64e343db0f69afa0f583de6f943db7159d920f69ee54c3d30e96a94ae1a09595504c986630454b51384ce1c185d2152a1062aa82225cc948606e94125bf544f13387060ee9ffe51388e9524c40a770454b15283ba5249ffe13388e9524c4ce80d945e222a3160ac545f8f582b1152caaa152a13e513c5ca80d454b3df84ce2aaa13e151854a15085ca3d3944e53e8d5d513c06a00f8ffe059a58607c544b2588a52819531b2b09e8d3a4ce924c6530f96a95152f7cbfe0e786822f7a2a94b5c0420ac4d432a38b4e35052c30d1a035356c7d635650fb283a38e43e51272e99f01440d91a26650ff026944d43ec20a7fe8a4e2a0507b87088b93d8c1ba34b46070a18d2d161d2d612d84ba12b90fa181911e43d91023d8a1d23a785861a79aa64498f963968de2849a01241e8d2e16d91b5161d0b626390fe080a01234b8b9a161a126266907a25395e64424f6312b84b6446860712b84b64b5844e12e860643e92c278d930e58595ce3d7966e3d8813a07a965e512869e082968a59d8d2e30c892e4278f72))))) (q (q (q (ReplayFast.packedGroup 6 0x48b421f112821e14da01223d41430509cd523dc44a08785364db88f64968dff093970123dd6ca266a1d287088f6249872e7e68cba46d95461708dfe55895b65605547559970656151b75c3951137fc65664c8bfe37f8e5a28b8de246d95455d1d93e3a7871a43456cb87498f14dbc44a08785364db96ca093844a08785364db925b496992e12199915b2c5365b2936d5c9d3b206e93c55b2d6ca5c0c2525b7848664656df42b81ba42656cb49693b14dbc8f6440a1d2870872e4ce9f9a7eb880a0958966495d93a2a3936d259d0d243a8a2e43948f7874a1c21cb996d14dc53637246235d099ad17ec9328d0453714d8b8217e862207e824e56c864666299be40b90325e18e7e853999d188cb8288b93be3ba8ee64fc942689a94064cb81465b745fb88b8a8e2ad8b8254d8f3a3cd958e5579ff289a8a1a55b94ae80a9e1e11c9e861088ec114dcf4614d85fa4a89536545959656499322e58e5a378994114dcf4614d85fb121896514dcf4654d958e56485362ef9fde309a11619185be52b97e2514453754d92a256485c217e9f55087c21e804821e14d844a188a1c226689421cb9f9a23d993a59f8afe2a09fb27eb96ca49581ba1c69a0e5e68ac268548f723d824a870899a250872e5c0a2ce58d9f561c1828a7ff821a7a19b7e0d992fa76457032a081067eb9fee4958ea306e921d23de1c226689421cb9f9a23d94ea3a896362a09fae49581ba507871a4f84ea33a8828953ad32606e9335188e1c226689421cb9f9a26786227d58706657821a6df81ca04196360d99ffe0a2901676452fb0f39c5532ed56a562871a555485706e9239188c99a870a2ce1ec990d087c53611288564c39f8a1ad8b8a1749f561c188f2087862212d9ffe7a197468459fb22b0994e0e7972d188c44e64aa31a8508bfe2b08f967ec8e563978e6234d8e1632d862232e81fa08682466df84223c19e1d32ee1421f88b41087d2a2545958e557959655f821e9548f95215d30e7e286b62158d1e2f79a8a32e97ca90f84b61729ee611a96712f7c1ba68f99264fc97a22ff8b9680581fa3958e622f78d3632d96fe188824612d83fe7b948574c39f8a1ad9516557959652b95928058e5e38599fe563959652b8ac25648856438a43e12d85ca5e24857218847653a85867b94537215853548fc3f60ff84024be485784e825a870a012874933a4409fae84596365c0925631581ba34b82fe0c1a5627b94537112885614da22e2e2a1162c0a13a1b49f2221596365c0923e5c984b6956572780fa31e3a1c24a0ad932d14dc25a191a13a3a193f268e97a262a85365b4e02a7a14e8706e906a6868cb9347d9da06ea2e5215e13a09692a23ce8f3653c94ae68496f62c09e8614d95922e08e8514dc1fe191859e7f98b9a7d58e261be8d1e14d9ee5112e126215844a372485784988553dccd521a89f89215c44a215896288b95b22e98b82845a3fa1a8a47624896d22859ff133ed5b28fe86a291d9725215c44a2154b4b38da569215c8565fea1167f785027c88e8633ea35d215c8562d28cfb06e84866784b4b7f899c26a2906641a97ca83e847207a9ee62e384b20fba1aa57e9671215caa254d8f3a3cd958e55795928428c2619185be51486a207aa2c655f861e552444b2159a722d28856849844a32e81ba68f99265bf8b962f797a132edffe32e9e85112e12611281ba68f992668d99fa90f8dc207a85e295c8f71112e1266a499521a19f8a6a286b65f285ce07a8ac23e59f5690f870658d9fb2397926611385868248cfa04e9fae0c184492d2c85669ca126557958e5648b4a6844e87536951653c85028384b4b8499596545930e52b9f8a8058ac21ad8e5e1738e1690f8706438858621894e9215e12684e8b4a2158ba688b8b82258a45e17a86d281e9f567c88e86787852a3fc8ff639f90061c1485784988565eadffe7a18cba06e97f25bf4cbb65497aa5f248570fe825a191a13a8498aa20ed9a1a412a10a32e97a268d922e661885604e895e868943e7355a1b06e9a8a41998de5f296f6080a14e698a26a2dfa35e7c84b4b8498f3a3cd958e5579a122a88b4a84295925a3a07a8195a1352b951667fcea25214b4b849a13a53c94ae09686462a883b62d290e232ec4b690f81e60fc85e20ab4b4b2d284763828e127b98d1e3788cba1614b4b2188b4a7b9847652b4b4b1138b4967eda7268f992668d998668e86867e286b6173a2c67d5964a679c5b260d59e348b82526624b4b2d28a3216159db48b824a4fc485748b88be68788567e9598748b88c667788667e9596f7e6995f4a5929e1c6929164fd0d6095929564bcf46874992e63ce1c21cb98f164bd922496e1d2870872e8049f9a06e9259648d3b209291ed646e01e874899a1cb89527e693e24fe871a507590719590c963cc80a7e6513364198f244c99cd643cc567eb4f2f3cb9996194992d641d53a567865654658f319b86866414f2f19b868663d4dcb1ab930e7e2480b8e995291f5c7d62af8846) (ReplayFast.packedGroup 6 0x499fb22d48b5a7eb89e626c9e86044812e3728c7a1d88c4e3679e1e40e9cd60708822881a12623049b3000830e0499fb22d69fae010814271587fa7e680367b983ea52282a2735834226c90ba78741270c3814271587fa7e680367b987de3108112049430f05083da7649c561fe9f9a00d9ee61f7830e7eb8cea2b7430f05083da71587fa7e680360009ee61f787ba0c38ceb4558ccd328c35e5994bc331f81292d8d1520004b5b1ee837526bdfae1f4dc5606a803238c8add156ccea000449b08c8ffd060c02604394826a640037b98002052c3ba7ff9685000c55a6df9ee605087de0529fa606d9c56009813231e8c7231f8df6319a046343849a1f49fae0cb87822cb89a612a8faa0608002170805e7359f56787833e75647d3050855a7b99b7e0529c5600987de7e981b604c8c7a3138c72811849a1f49e8636f89ae2d69e1e01782fa0fd82bd2d6cb4e2808a8e4e683461908a7f8018af91f4c1421569ee66df814a71580261f79fa606d813231ca04612687970fa8a95126dc567b99fb28288bc1052c1421f787fa7e69c5600b819a04c8c7a31c8c7e3138d66319a04634397b27eb849a787805e0be90227ec814a7a18dbe0fd89ae0af449b71587fa7e687de283834640987621c789aa36f82a67a1414b321819a0098b5a28087d2735805a043879678782fa10280a6126824e0524797280a1c60d1a00629e455b6df9ee605087de764802a0c49c560f68b620669f9a04c870e1fe8c7a31c9fa6331a0462b79cfa7eb89aa2ac8a7e7ec8a8e2d38a022a59e860449ad60ea9e1e48f82723508ca2819855a1e58a7129fc19a2c88a7d3dfc02a8d8947d0ddcb5a0dd4f731509f89154c5522484b732dc87ba2d74d1b4088d1a4374ea30ff83f67359e1e0d09d59310e0a27a141830098c42445818138dc3ba7fa4d9f0d08d9d37fc3ee8724dcb00d932a1c74dbf0449ad60ea9e1e0ff8a0e0d1a08e7354caf06787e67464c2f0ee82b12f7c2e20a84bc37a181124144a7f6d596d10c3dd920978ade0b8830e0b99fae7d59e1e2838bee29f4377280837629e4b6371580267b9819a76483da0c489ee8d481312d7c1ca2314b4b0449bfa7a14ae76df9d9257e82ee8789e1d298c6ba1188489169d4b616946db1b6929125fc30a7eb47d320887d11a4d85a671869262248f72af937d235d01267a885a687480b216922d19cd78645c82564cb453714d8ac263945376998ac65f3421f65598e219c97cd050c21e14d81411b6d3ce4f84563158929202792791b2d2962179291188d16602890f5158c09643f42f768f81ba6a44143050a126841a112874a0121cb9f9a0bd925a20242f7874872e7e6a12637f9746095995d050cdca05085622e98f725dc8f4664486da12f82f671e85da36f86ca25284fa662862265c42f77b999120bd824e5f086ca4b688d67e242f75e196224ef867e7e288d67d5a0c208682f66df9e1e01c8ffd235c5422989e1d1b6ce367a186da093a5928f046db5e1839e44d414354595361588f7252b81421b684be7b986ca11897191b6d4ae2d29485158cdca56d8142545959254d8f7252b864e7e285624a885c27d5854278786da13298b27b946db54d95924a885c21809f55158d55e07a957e158954a1cb9741158c20a07a957e24b955e8b190f2514857625f94da52182828da4143545953652b864e7e281422b98fad14dc6da0878536158a0124c39f8a1ad85d28b09692235a13e3df4563804930e7e286b6174a2c2235a13e1c196ca4a845371b6821e14da126870a106266a2da250872e7e685620589cd630b824a3a792261c68ea1158e1c226689421cb9f9a267a2da841a12632e91b67e6995e0589cd64369ee613196ca2dc81067e29fae7fb868252945371b6821e23d930e7e286b614d84ce7b9870617385421728bde7878a6259c453734785ce07a870612e84c614d8fee34b45377d585621cb9f9a14d81ba6794563082895e7a6856229382d68ed916d23dd30e7e286b656482da52b9f8a43888f651485ca90d48f71199ee61be9f5616c94d91b6cb62804821e2d888f60b686d9298c2fe0b982fa7eb8bc276446db2d78ba65a4a31a77c86da8c786767e28f7e8308a6225686fa7eb9eba32b4f7f77c81066df8f7e09280a24854f7f429809e4f648f70878b6252b936e53c8b5e4a888f61339ee65a4923e5149e860ad956d23dd55e2e990e223d8a661798fde88d954a252872e5d0957d23dd45223d91412d8c21e3df8b628b68b0a849a1060589cd630b824a48981ba5c2522745a81464894c2f5b7928253a4b638b6a126870a106266a1d21cb890e2679f9a657816273590da7b98b625b28c2d436c18a3a790d243690d652a841a4df56cb13186fa0419f560869b7d52ad4a61c694a93dfc21e3df95b72aa97a93dfcaaa68446db2c288d21a78ae67e28f7e058867e73586da45c556f3799e1d4dbc8d21a78ae63df814352b956e058814243848f751494f252ba38a866453768e9a761c69a05112c1ba)) (q (ReplayFast.packedGroup 5 0x746403704a800205087de76480560b881266df8f0678782f27eb86421d887ae7e6812e00e89ee1c79e8635b8c8271583ce00d41277648a8e2d580920bb95fa2b99e1e2809ab229f4057764812a00081421f780566df812e7a19c5600c83ce00d8c7a3319ae609789ea7e69fae0e087ae1904057764812a0008b5605087de00a8056787805e0529fa604b9e8671583ce00d812631e9fae3198a023ea876204c975a7d5414b76481421f787fa7e69c5627b812e7a183ce00d890673e4057764809204a800228690060159c0e0b583527eb8dea7a192fa0494057000812a28690062d581426f6886a7159cd6878814900bc092286833a75682d60aa9cd60159f9a7fb97b200b8d6e31b80aa05a81865d784d904cc05e06c9f1904ac00205087de7ec812a37f9b7e04c9fae0609e1e0c29c562d280266fe962e3589e5e7e68cda1fe8c767e9819e048418304c9fae000812a37f9b7e0fb81421f7833a0aa9c567e69fee2d289e67468cae05a9fa62db84d904cc002406812b76481324059d9204a9ffd052dfae05087de6df95fa05b81821e09fee1fe9fa504cdd9205087de04c9fae27a812e7a1814a78782f271580362419bc5052c1266df9fb22a2812a00081421f7834e3d3831e7d59c562d2803631ca0466c983aa735842e3dca399049c1421f7947e0498ccd04cdd927ec800205087de04b9e862a2813258b9c562d2949a00d41330009fb205087de6ac9cd66c98cf6049cc7e049412f6fe800104adfb200081421f783ba0f98aae7159e862d28a8a00d8c7a31c8cc681183aa6c9962e10b9cd67e29ab27eb89ea51f9bc66df82e20c781be3129f55049dc5600dc0322c540037b9814a7b980367e981327eb8b2e04b812600081421f79c5606a87967a18ea2044812a31c8c7e8118d0e09984a20b882fe0ca9e1e7d580728ea914e14f932104ccb6204bc3da7649ee604b9fae00d9fa605087de1f4412f76483da7b98142000812604b9e1e0b980367e987de0c39e86715803206a813231e8c72331a0466b989aa6b5430f2c0812504bca02375412700081260ee92d60f6412700d9fa67b99fb205087de0499e8671581aa044812e4144127049800201096a104bcbc233d412700d9fa67b981421f79d9226b9d9200d9fa67b99fb22c88126735819215683a6787412700d9fa67b99fb22c881421f7812678782e61039c5600c81aa47d8131049cca20004037000830e0108c2e0c38002010814271587fa7e680367b987de) (ReplayFast.packedGroup 1 0x5087de7158b4a009802e787805e01587fa7e9819e1e0812244580a9015c1421f7800200d83ee37f9b7e5f79fae7158b4a7e69fee2798196))) (ReplayFast.packedGroup 0 0x2f000812a00d83ee5f79fae37f9b7e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,46202940),(1,5378642594998538279),(11,33585192),(13,43057212),(24,2021311946117892623),(27,6520674013221508),(35,3735818858037584516),(44,1182631125187361529870),(45,105667),(63,8776878598490248),(65,13766483845257),(66,16934035070599),(69,2002345645007969798),(74,62455868),(86,2183899827332747798),(110,17211628063),(119,34154317454),(125,9981535748639),(131,8668024526164615),(135,17484859636799),(136,45154860),(137,47787657),(139,31998419087),(142,8176820127625881),(144,558200063828077570197535),(145,19662099983374),(150,66945726),(151,20075359784997),(152,20217631100425),(159,4186670233060135433),(161,4584116886454989352),(162,59070508),(164,14595412521561),(165,10280715587439108),(166,1803272466924050954),(168,23129574020),(169,44912805),(170,26486067365),(171,44124804),(172,45173380),(174,2143357926891024847368),(175,10351220965264902),(176,10351222039006729),(177,30236780560),(179,24471752326),(180,30917873831),(181,30914203270),(182,63275665),(183,30917873286),(189,4584398366263278623),(205,2226874689399418797593),(221,8425104671328905),(225,529875304121149771747844),(232,2347212527856511148072),(235,14315832778760),(236,61429931),(237,119979),(239,7330466882428973),(254,51216927),(257,4185825808144715817),(261,2806232904897579472936),(274,4042412790846340624),(276,14786179920862793),(283,4329374322105012241),(286,605636480077699454630968),(289,13213634720287),(290,8457462781074473),(291,8777430504675472),(294,13768769737350),(314,17143556572322),(316,1182883747260702946863),(318,104645),(319,14869225361575),(320,63532211),(321,179),(325,602958175212077654794333749),(326,4330504077833441338),(327,1549749397164411139404305),(328,28507678796),(331,12515413874215),(333,17484865921647),(334,13216728019513),(338,12530611211921),(340,7613455705919126),(343,13081444705446),(344,7048439698825737),(347,8140671397221014),(348,4493092719804900502),(350,15417634488889),(353,25950509608),(354,4602202687999123599),(356,605636407736911246168598),(361,17062848393758),(366,8738941006017076),(367,4265083064055849),(381,3212767088782106662),(382,45656349209),(385,4584399468469748264),(388,1163919806914533717519495),(390,16589229740697),(391,4511929872980553),(392,3608800578192547849),(398,26757124263),(400,32139219112),(402,3429003009867935285),(406,8953338234437175),(407,4472889954560543),(408,17479218789928),(412,15418972512302),(420,8952249490898463),(422,16933632445590),(433,25549692993),(434,3681984626592067601),(435,17142202322585),(436,93363),(438,4474762206587686936),(441,54625936),(445,1182775522469694706201),(457,27567399557),(458,605636461780104487132713),(459,28507738309),(460,16592452526734),(461,27432946308),(462,28506688132),(463,28507736708),(471,33065611913),(473,28504847017),(474,55652487),(476,4264879594445385),(482,11056285351697965),(483,99886),(484,32260022326),(485,62740133),(486,4476242225621454998),(488,3826420063039217833),(490,33200091784),(492,8460290119529128),(497,15970888681608),(501,1182883749599180791373),(504,4331350980835713560),(507,5984022706571452940),(508,16588417872529),(509,37822089),(514,4042412788822610448),(515,2236387737539795829889),(516,25952604724),(517,11759150178274318),(518,7158254836297),(531,2310319754713010736),(533,2346416510019664363024),(541,59088589),(542,4512334934207001),(544,33483506383),(547,59087561),(549,842207615721697510972969),(551,1182883713795790499887),(552,8175442374248489),(554,17143548970641),(564,34288009911),(565,7895482993009233),(566,45658189909),(567,45657139780),(570,23666968621),(572,15419116970542),(573,4476191985408585),(601,4476028842903092240),(603,2292093695781527081),(604,1847994978135932170248),(605,62490254),(606,1144808565018006951117960),(607,8171578481462793),(609,1182775346340869467673),(612,59089097),(613,520033226969903348071950),(617,12674635349135400),(621,7011619336587609122),(631,32271074945),(637,2165640512876349956),(650,4293630996130062383),(655,1108825956161721212425),(657,32131605164),(658,213845),(659,13837351070856),(660,17143556845752),(663,17062723102),(664,16512018833961),(666,8175442374234153),(677,62740651),(691,2273762495512464905),(692,5318195852086909998),(694,34290918050),(696,12117489043496),(703,34154340046),(704,122539),(705,4186670920545378345),(708,3320640432813394446),(717,6633810581368905801),(718,7895335332767775),(727,4331351331427148425),(732,8213379964560009),(740,1097289120650281943849513),(744,17144362927266),(756,1644828519716555087401),(759,23128770601),(760,4060003876428070425),(761,17140192735894),(765,2996169743511343652),(770,1182883431013940491807),(771,13449243308649534),(772,13449243308645438),(773,13449243307596862),(774,13449173917031486),(779,43321389),(785,14868143214727),(786,8457399598141584),(787,203559),(788,28504842409),(789,8742243840086558),(790,5588619562386745881),(794,207625),(801,199439),(802,17073763345064),(803,3609646662479565376),(804,55658136),(805,27567425169),(806,15967660888739),(807,472938924028930770078724),(809,211743),(810,16435384195657),(811,1804294742154155017),(812,7048439703020041),(813,219935),(814,4583130353941121566),(816,201509),(817,203557),(820,185125),(821,969752721797568010761),(823,51728549),(827,1921456566119264700936),(828,2310319824514363448),(830,34290892953),(831,1755653094604706176553),(833,501162027321578617839626),(836,16934026432150),(837,34273317031),(838,2021525393110224393),(839,4475466168911593503),(841,215863),(843,33330098216),(844,2310319754711430687),(845,213819),(846,13689750181400079),(847,204605),(848,66707177),(849,208751),(850,2143575159334322085929),(851,3176524285216840205),(852,50424895),(853,32405533329),(854,5851913689673),(855,8174891275718697),(858,16934034284687),(861,850138490570293909512),(862,4367944799069488257),(863,3826376685183603260),(864,219977),(865,605636461778523940220973),(866,213837),(867,217933),(868,28639315078),(869,211791),(872,217935),(873,2996110820121608),(874,4584398364663153192),(876,174921),(878,33470901913),(880,8739562842305169),(881,7588219999861902358),(883,7732335187937758230),(884,7297276175522952),(886,32275025102),(887,4331669433075191958),(888,215929),(889,24472539303),(890,46487207),(891,9857472736277000),(892,308833296705165083475008103048),(895,46484105),(896,51191951),(897,12660651620364),(901,217969),(902,8177370823725191),(904,8777844702417592),(907,5005534751367688),(909,51726893),(910,58820160),(911,8454709707816465),(912,55674520),(913,13449243306257967),(914,53579973),(915,8953905211867265),(916,11759150178277958),(921,1996074709655453241476),(922,2143142954645827121199),(924,17550496329369),(927,8989158567412898),(929,4040577075765853713),(932,13655064),(934,2291985805262741009),(935,28491950096),(942,2292093695651254843),(944,2309824282445766158),(945,16449639108775),(946,6202225922679304),(947,17143678985897),(949,11842745355919),(950,34288797329),(952,34288788130),(958,48581257),(959,8953903039414830),(960,17065018688057),(961,32124522121),(964,12524964572190),(966,3428939870628241453),(968,26349670917),(969,13150294198927),(970,9980594127391),(971,8950875073576479),(972,9291426235685385),(977,30115180688),(978,8424486197093007),(979,23129511976),(981,8459665042070053),(982,4187445528637821604),(984,8737286350196767),(986,6415121025102389),(987,33348768424),(989,6203733590430247),(990,17074703682633),(991,1893062500639052809),(992,32265819813),(993,3176526907431739439),(996,31326309001),(997,13449243306260015),(999,5851913163276),(1000,26887663241),(1001,17140317757577),(1003,62488767),(1004,8953900354279489),(1006,4042416641282449992),(1008,8953900371606604),(1009,13832683062039556),(1010,6414764658675237),(1012,17555868976290),(1015,17144220058281),(1016,14316511207469),(1022,12254926890029),(1023,13766483841670),(1025,32138435761),(1031,55669385),(1032,20218437193225),(1033,16042563047592),(1034,28505889417),(1039,28502725252),(1045,59089049),(1048,13150294462095),(1051,17142348886200),(1054,8459739289196688),(1055,4331351193973480975),(1061,34139046463),(1063,2310319753507403295),(1064,1182883428948858655263),(1086,4331666269962063513),(1088,66968801),(1096,7332188093760657),(1097,17556947702456),(1098,45112364),(1099,1921781813005000921614),(1100,17487009734719),(1101,25814925356),(1102,8945504079344683),(1103,34150056511),(1105,24876752521),(1115,6485353942775849),(1119,7893822547978281),(1125,32130277519),(1130,8949356799213072),(1135,8775229331034760),(1137,6019629290723229201),(1141,4493760120136740905),(1154,8458432946446417),(1155,12117892223108),(1156,6202225919533582),(1162,2347212522353716134416),(1172,4476745497736735),(1173,8742249089575057),(1175,2291004219652992946704),(1183,4185192348230111782),(1196,32132898959),(1199,3465179634828864040),(1200,31317905061),(1201,8953903055962676),(1202,1959036857548855857176),(1203,2310315555570867757),(1204,16522784309809),(1205,45173385),(1210,12112894108175),(1211,4185542257601958439),(1212,8385296055686671),(1213,1178087050759530154631304),(1214,8804157904421),(1215,16588959195784),(1216,23666968705),(1217,13838566896273),(1219,66699327),(1220,66970307),(1221,17141257286198),(1222,2198591270574049746474),(1223,7331012052806152),(1224,6697285614336059),(1230,17556815598280),(1232,24444171828),(1235,8460286755688080),(1236,17070110548495),(1237,33481133752),(1240,4185825804384497705),(1241,600858159392839809383958),(1245,7894502093911583),(1247,7570571696713),(1249,2291726770866951061545),(1253,32002908367),(1268,14595412533385),(1269,15413736182312),(1274,102597),(1275,2292093694842002961),(1280,22967089928777),(1284,28672418684493),(1288,8775229331048584),(1295,39657615),(1298,4494080768978535577),(1299,6697147352766988),(1302,3754080443860333188),(1303,27694025359),(1304,3681702608191651856),(1305,10452351860241),(1306,2217922941680556515471),(1307,17144223206550),(1308,13353361944196),(1309,32132915855),(1310,8742247067615790),(1312,9329083434669060),(1315,4331880818487431825),(1316,3068292482136298511),(1327,34155127023),(1341,3320640435233250855),(1342,65135769),(1343,17070932978840),(1361,4475043962882656798),(1366,8777845780099256),(1385,16593392079502),(1386,5588619149530911263),(1387,115332),(1388,66974398),(1390,1182883432732056903727),(1391,13286525717129),(1394,2291727615370012459560),(1398,62496963),(1399,13837355266710),(1400,8458015777018420),(1401,1118157028665491206678),(1407,45656349257),(1409,14818745019035174),(1410,12117487976493),(1411,14596500197508),(1412,42803343),(1415,3320497155124253221),(1420,2143357926889411858961),(1421,28504840873),(1424,1126947984770588252745),(1425,28507736741),(1428,16524276764840),(1429,2038411621419466262),(1430,32273700909),(1434,25952342673),(1439,30249669265),(1440,27432946313),(1441,22850593325),(1442,17137101791897),(1443,17144228184729),(1445,5304618468047348236),(1446,34288803473),(1447,2714739674823610618889),(1448,44911236),(1449,2715964798449518404138),(1451,3320639550080186410),(1453,4331844944100663438),(1455,4293417954743442986),(1456,4330222602856731200),(1457,13354303824521),(1459,13356182875780),(1461,1921782237072898429509),(1462,11757019470249489),(1463,2291076560373268885520),(1464,3396510735975716249641),(1466,2996169743513440806),(1467,32677945038),(1468,7893828854898215),(1469,17555461331618),(1470,12117478504493),(1477,14868143219335),(1480,15416259785233),(1481,2291077968297916907032),(1482,4186670233060145193),(1486,31998451215),(1487,3429221753224985660),(1492,27969291918),(1493,4185333223974271023),(1497,32408962705),(1502,4582421288110028319),(1504,8458431316680256),(1508,14252498297486),(1511,4293912471106777135),(1516,22279223282185),(1518,4330713533582183952),(1527,31319218341),(1531,4312737145558485649),(1534,32677927084),(1536,4186037189515180079),(1547,2310106167325256223),(1564,19672979750422),(1565,17067308298292),(1566,17074698164396),(1568,15413580952607),(1569,10915477798539807),(1571,171823),(1573,59087505),(1575,17133872688264),(1576,9981401530911),(1577,4186425800589134993),(1579,8454153642982416),(1581,7444104398663094806),(1583,2346562741221358864920),(1584,8385584908761133),(1585,4584115231950934046),(1586,2217291276224692521536),(1587,34275940523),(1588,34107846191),(1589,46226084),(1590,8330243506719),(1594,3320641947061737997),(1595,6485628802854957),(1601,5075285695020048),(1608,3681703160083152927),(1610,17484851781758),(1612,26267917517371),(1613,31998451344),(1614,59088529),(1617,33470886529),(1618,4584116883233763856),(1623,3826243860230847512),(1624,4584116884307505688),(1626,27686674057),(1638,17555464225954),(1653,1700312862383578308137),(1659,10351220562611727),(1660,6196578976277004),(1661,7895063663247903),(1672,59091664),(1685,66962110),(1686,4331880128472752271),(1702,9293627406424585),(1705,4584113034943025168),(1707,17487022105231),(1708,31319215759),(1710,8776879538801800),(1722,14311925762056),(1723,9330740770671108),(1725,5857215541300956164),(1733,4294123993434185224),(1737,20493313791503),(1742,2291726766537624035849),(1743,33347166887),(1748,7327705995700744),(1749,2021521471400058893),(1765,19661703626254),(1766,32397152820),(1767,16447622697092),(1768,17487022118055),(1776,25953915537),(1777,10280714513697293),(1781,88229),(1782,32132910735),(1789,21380086901774),(1790,90795),(1814,4261370867760654),(1822,33472999081),(1823,6485629070236198),(1851,7613180688282248),(1861,1626381700530844226084),(1872,8775843361131652),(1877,17144228180121),(1878,32122162831),(1879,8386548874665013),(1885,4367733417950380657),(1902,978832084474884268047),(1931,2310108098328567864),(1933,15415751286824),(1939,3752846776486359593),(1941,44124809),(1942,4584325795825935510),(1943,10351839440555529),(1947,3897948512400511108),(1956,17556815598248),(1958,27026076295),(1961,17484859604511),(1963,65120451),(1966,29038825639),(1968,16929735394966),(1969,2181821884297139231),(1971,2310319750954390072),(1983,6200779727992880),(1990,4757809466641222660),(1991,65351812),(1993,13354035384964),(1995,20218434833935),(1998,2217217242807318880265),(2011,30254931601),(2037,8178677567555720),(2039,66968759),(2040,17072545407096),(2042,51730597),(2044,16661034392226),(2045,16661037286562),(2046,33468265096),(2047,88235),(2049,27836912270),(2050,59088585),(2051,43851919),(2052,127713),(2053,13449243308358715),(2055,59085457),(2056,156453),(2057,217929),(2058,171),(2059,1173364647401716808240264),(2060,124083),(2061,45174949),(2062,8776878597959816),(2063,15417628190224),(2064,90789),(2065,199467),(2066,28506688165),(2068,5318192614606393360),(2070,31585291913),(2071,30115176500),(2073,17142617048226),(2074,32125832838),(2075,11911330875537),(2076,86181),(2077,84525),(2078,66966247),(2081,199463),(2083,30914203279),(2085,16524813635752),(2087,65389264),(2088,87717),(2090,4331880818483232439),(2091,26080785030),(2092,30115922457),(2093,2310319747458951711),(2094,65132244),(2095,211839),(2096,17144230548152),(2098,6886012574027243039),(2101,17143288923298),(2105,7892864658853904),(2106,32139221164),(2107,27836909713),(2110,13353361941129),(2111,16523999662247),(2112,6777925770116633144),(2113,63292049),(2114,17556679787682),(2116,63292105),(2117,32275011756),(2118,27971625607),(2120,3027142627266276913689),(2121,115353),(2122,15834118970018),(2123,161591),(2125,6777925770110075445),(2126,66945719),(2127,32397160593),(2128,16522779107440),(2129,2959155240359973412),(2130,3027305320353377849926),(2131,2038411896700026390),(2132,4367909545969255025),(2133,13838701380761),(2134,32122162822),(2135,27971654286),(2136,8950041578339895),(2139,66968768),(2141,33481125529),(2142,26268053304887),(2143,3212759515277322800),(2144,16662520235170),(2146,6904022703862214704),(2147,5851883828957705),(2148,17133872688273),(2151,11443182326026280),(2152,16934036673174),(2154,17075108172456),(2157,55652489),(2158,4331345753986341440),(2159,16936052298390),(2160,115401),(2162,23801711241),(2163,27955367951),(2164,115413),(2165,17068248621705),(2167,15969947823752),(2168,16523999666855),(2170,13764334260870),(2175,25803128375),(2177,7047339143139972),(2179,14114516705928),(2181,3665026610401800),(2184,55679173),(2187,66974446),(2188,14961138229878832),(2189,17556947710136),(2190,32125832847),(2191,7473339381654148),(2192,7296518382231172),(2193,17144230531737),(2195,13354303828617),(2196,8777496126637209),(2197,17555875529890),(2200,14868151087752),(2201,31998451401),(2202,8988677128422562),(2203,8706511870202504),(2210,1182883713795790499871),(2217,159513),(2219,32265820323),(2225,27025822361),(2227,30249677481),(2228,63292109),(2230,63292111),(2232,17062869135412),(2233,17072534921336),(2234,17484859634295),(2236,7891748875411983),(2240,4511930544069176),(2241,6485628820680749),(2242,30104643601),(2243,30104690740),(2244,8953353283629620),(2246,30104690746),(2247,15417630335030),(2248,25950505604),(2250,15966585308808),(2252,7188067480780305),(2255,31333396630),(2256,45657139789),(2258,3898442266683994793),(2259,8459659811549754),(2262,16661581484199),(2265,30078425643),(2269,3608800588281991696),(2270,8459670569719881),(2272,31316856454),(2274,24471752329),(2275,30914203273),(2276,13218600484383),(2277,4582417027366936095),(2278,24471752335),(2279,32125833383),(2280,8946743043718672),(2282,16448426692230),(2283,32272914604),(2284,5280754788997532676),(2285,23129574025),(2287,31320527015),(2288,7893139516053535),(2291,60643499),(2292,8953905211834926),(2293,54075013),(2294,8459659811549726),(2295,4042416647733027392),(2298,4494115958587740834),(2301,65373848),(2302,25819951767),(2303,65373889),(2304,5851509432844),(2305,32265822891),(2306,34290892982),(2308,33471426201),(2312,63292081),(2313,3537026258733922351),(2315,33470898345),(2316,32397160621),(2317,32397160617),(2318,32402145961),(2319,25952344721),(2320,8777495992421512),(2327,17556947698329),(2329,2217904611379554389134),(2330,2217651881828673725065),(2331,17556943506582),(2332,17556938764950),(2337,3608801138037805592),(2345,27835835022),(2346,7612422758411400),(2347,14868013200017),(2348,2310108094966043192),(2351,25924320133691),(2354,30102553140),(2355,13238136269744696),(2359,1996074744839839223940),(2360,23667492909),(2362,2143357646584279241257),(2364,6977933679333511),(2368,8742248278743208),(2369,4582422533382356505),(2370,8950045089004608),(2375,37822085),(2380,310019597908537092518735919),(2381,17074696050841),(2382,2310104380081454617),(2385,4331844943832227982),(2391,13449243308357151),(2392,6803733023324216),(2394,5990147416677933),(2397,3915962913735135876),(2400,2310108438563416601),(2410,34150055455),(2413,46226088),(2415,46226083),(2416,4329377077189950993),(2420,16655663066790),(2422,5921439236297348),(2423,8742248280051849),(2425,14937676148402),(2426,4330925189573393937),(2433,14936870577318)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32564,get4 s32564 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32564 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b467312e8b6e57684c62898f3e28984ba3ed8a9a2e8a24619c4f3f1228fb63b84ceb17686a112ed3023cf8cea12e84ce12d82225738a2607198c23f88b1a59b44bb33a8f3e12e8fed489cb0e47ddd8a71383ce79f501375f9e720f39c413efd94678d44bb3cf8cea2db84ba0888fe25738b2e06991193cfd3024048cea3cf84b60888fbe4968aae3cf8cea4048fbe4898bee47d525b07298c248fcfe22c697c5489c8f21bf51f77a4a3d13efca2610e81be1be8d0d3cfccea3cf8fbe451caae29f85ea2e2841700f84153efcf3e2fb8cea4048f3e45186fe3ef8dca13688f22ac8f922cb81a6498922e2c687e67e54fbf3ef8ab213651472fb8d0d3cfd01233a8f3e29f86fa10e8c2a8f44f3f4048cea7a49146977a3d235b8f3e43d8b1a0699c5146fc1a66ed514734386fa10ea3d143dd94a499501333a93020b68b6a2db8a7e5ca86fa10e91720698ccd33accea4c04f773d78daa8429011279ddda78f84267b842e70b99dda3dd9edd049c9e60499dd933ad0f645184e2135915607181be35b843a5768cea4508f5e5bd4ceb33a8b1a41796f61ab514745191be3d78ee146fd5ce46dc6ae10e51472da914643d516706991f9451caae4518a7d43dca2643d91575f1947a88b91535e18c3a5f350f75738b6e2da90f65ca91522018cd33349c81454cb6e20c97ad453d62259b8c3e59c5143588966e30e9675445d26230e8ea65bd926943fdc9271a83ce6ed50f77869faa0bc9d8d43cc5421c05037021a3bd28aca0e29d41430508a293ead7c60e892621198a29060c1827b79ebe0cc9b3504bd7c60e89262119812e74f412b04a9d3e6cd83227b74a3f6cd9ca27af9ed67b78bca28f4e073819c4d32cd03632c4087283a3820228085110c4423ea50df2ef8d15408e1761b382dd31bcc421508c6e0c89d2210b9d7d3b2d1764918aca49c459f618859e4d6414b0528ec9100c4028149aaa4089c51405d0166cd414b052817e72850db1dfa19e5ec50bb414841e700819e79e50537df819e710503b1089c0134ecd3a32f4ddf1bb8ddd40dd036712816e732503706781866ed501b732842279e4f871bb99bd1c7c71e3e150170659c21404cc2236a42ff4bb82fe0be9b75279c1262799d3d009c05e0094b632d89bb605f9aa93d9dd763d94fef16184d93efcd0e2dc8a7d333ccce6fc4fab30197d13dcc1a63d6ce066a24f3f49897c635b81a62cb4eff06c9aa93bbc94a256a0493a8dbf26c0819e7844ddf06c91f9021c0863774e331b38bfa256810538bc4fa4bd4df70778a263ef830d2c8cb221be8c41375c8364829e7a7e884327324dcb7939f4914bdb1e6c09b6a14b9b4d367c6fa3674dbf1be8a7e1614d9f343858535bde1279e84267e84d67755a2060e44d632198fb9343cd0e5ba9df9343cd0e0bba18e7594d0f6b782ea6d64ceb7869d8e0bb9b7931fd35646f4bc333a8c7d2b4db1e2b49b7929fca7e2f09f4e0ba9d8932cdb726aa817a6b04b232c89faa73384427e0462332c86224204d032f2a2e533dccea7e48c7f1e09b6d10ac42a31f4ceb1dd877a6dd4cdb53d9df9334dcce0bc9c69333dbce0bc9c4d328dbb67209cce27e9c69320df9e76183226dc443708c9d5510ac42a720841e724442b10d842a7704c7f7309e0a1089e7131ddd22740842271a4bc32f08a7d31bde7e10b9f81310cc427629ade0cc9d65310cc420c6831e6dd4c6714e8f0216b93c5310df4e0c89b592fddfaa79f84327334bc30c182f27594b6305c81966b04b5b7149c0210c9bb52d2c2ce00282a12cbdc526fc84267004b2329083226de9ac21109b69290dd8e71a844275f49fb27e89ea2908cd26f14aaf2ab927d2c5e3ce0b44aaf2ab82f20c29add2b9cba22fe4adf6c79b7a10c9ac12b4c4266c04aaf7629b760bb9e1510ecaae10e9e1a1079e812abde727e184267824a7f7859d020c79df910ec43a10b9dc122dc83a03f88b5298dbf205e9c81289ca267869dc210c9c81289ca264bc84267344a277a0843e72449e70bb9b3526cdc2205c9ca10e9c1b60e949af40d8eee0938f3d26ac70639342e726a82e60bf9d8926add020c59e15241c0f23d1448b3bf978511bc46e298848a11991fd11bd11e11b96251f4de7a0fd9e111ebc3ba0ec471f1c79c920fd9c81102c1761029bf11c7c3fe52441b706d819a712455b0e28a1a3d644a35b38569127c3721c144171da80f5009c02602a4403714840e6fc43db0cf870501bc06e1c143ab7a48e4d0e9daaa06a83ad0cac90a20e43270669b790c4e12687081050c3e0662e88bfa2428a25099c32e0be9e15001db1e6de9b020fd849e3428d02313a04600141830609b760c99f4d060c32e0ca9b59052c1ae38b41435af84020ff9cd104cde7e1009fa904bdede0c79ebd04ac12a6b7832e762412b0c583126dd41272fd83120b99b01048c3561c1405728782dd00dc9fe2b49e5d00bdcc67289cd2730825e8088415000c00204a803637f83ee6df97de7eb802e0b8830a0a89e1e002a159) (ReplayFast.packedGroup 6 0x1038a8e0978af62848afe1d59aae19c842a13884da2ee968e1ba8aae16146eb041a5da25680461ef425f10380062a3825e1ba84b62bf8af61d589175e4a3ad1bac42a19c825e2ee91463ef44e76c783ce6b7425f19c840e0018bba09791422a38aae0728afe2bd875620b425f45084e60bf83ee0974673350800510ac0063db840e18184ba1818e4e3db8a8e10a84b62bf8af61d5a3ae21c882e06fa0ee0aa8aad10ac6063938f6e43d84da0f983ee36f8cce8f4842a51d81a65ca425f3348172333419b1c1836e0784193762825e7e4417b064819a05e41b706d9c2112ec2e67958265129dc467839d8227e9f91127c11a67c449b7df9c421f99f79103d23e103447f25693d110ec7125d4440f2aa80062d584037ff9301064c1926ed417b728817a7b643732a4827617b8d9287a902a256a34a1d3a06505dc17606d41937088192712430f37f8b610bfd26247e8c3a49a42876628fc230d9a3906dc2e67769d3e27e9edd01dc49a3e8876a01d946d06ad1fa4998c3649a419b06a8176732415f2a482762ad8b822039ff5001e02a00140e3038815e7b681b66dc415f06781aa6cd40e370881b66aa4007038800637f82860bf40530dc8199001c00688b830e0bf8006038826e31385e610093560e5a3222e084c20028012014928280e8a9e231882a482815e7e79fa232c8b0e3b2440300182fe31385e6038836a1c143a34bd83a6446430f03882fe001a44237d42ff00180e209b83a20bf80420c99e560db8b820ac8aa235e830d0c9caaa0ac42ff00183a288b83262cb8266450839617682fe88b86a90bfc43a45542670bf826677643a3001a22e0e891b645543a300180e22998df50c9e042038428756f8c4d001c28603880060108b2e0ac826e0e8428703880062cb8a263428e4d098cf5a713419b7b88b0e7b7400728980060a18c020c982660dc819a05a84021ae84a6098440328982862cb80e209b915610382220e8c9de5bd419b2898286038826e0669bd61e396f50c9ddda78f9ee26cd9ede0bf8b0e2b342870018b2e2898e4e1ae828605a832609984a609883732c78b2a7ea4263099826210042670bf82650c9c9e68f442872cb8a2603890f60a182e20e990160c98b1e26a80272ac9bd5001cb2e28980e20e880061279e91001c0e22898b2e00183a211f802605a826e453837281ea02e19c887e02d86f25bd8222129c4a62c79e820f19c5111fc2e27a440270e8800605a8b2e2899dda7b889e66cd9c227a482e27978ce231a80261d88a722818c210e8cb2e28980e239383a212786050e8c0e20b8a071066c71e1038e025bd8221001c47e30080e20e883720b88b2e289826e308a07a2ec84ba0018b1e75d9e1a7a09c527d483262a183f604483c61ba8d05001d2624bb819a6c79b5a0f186ea00146733088916243826e57687c25bd9fe912eddda78f9ee22799b3619c89fe7978a8a12e9d763399eda2a78d4622f88022b543270c99c5126ace4e1ae90f622f8802346819a489800511fc0e22898b2e0e8837226a43a32cb8a260389e920a1d0f60e9847e0a183a25758476279447f43d901611f84920888ab222f88020688d19342cefa1c14c4f81c80e1099c2666c044ab4c4a255098c4aa0018d0a31392f27869e827ea83f609852f36d5969d129c40e1298d0a31396960f196a5346dc526fc9c026aa8a8a34643a70e99b36708819e7b652ef7149bf27008ace6aa467319c9dd92cbd23e038440f2798b2e0f1840d100dc221009bf149fc06a007523f2aa9bd537dcaaa80d4a2703883ee2898df6459c4c280d5117658942937dca260388df63fbe16e3934df70fb84ca80d4a2703883ee289a51e0ac4a270388df637f826e25d8a2645ca3d232c8c225ad8a9e8424df737d84c63cf8fee2894df70388bbb0fba035038c0e24c0440f770840e7a04ad365c8842667467378f9ee22b39b3512ecb1a2cc9ee1038c4ba03884ca13091563eb8439038cdf612e8ad212b822263080e2234867230a8c2238096121be891e2ec8bba1409ff63fe88f24598b1a3f888c6577a31a0e791168c751671e4822e23195de8c6839e445ddc214a9e6137dcad20388a2623c8c292b4c67213791562898b2e44580e212e8c222ac8aa22ec8bba2318ad25849d752b4d26206589062b440e319c84ba45984ae08898c237d927e038923e5848b822a792822709d7548fc4ba19c916612b82226308df649f80e24bb8b2e2e08a9e48f8eb23ab92814bbc78e2e08a9e3ed9283179a3ea0c340e312e867245984ae08898c237d927e179a2ae2ad89ce08b88c629b839201a80e2007527f8f48b2e49f8b0e2b0926a0658ad20e09e161099e7d49fe3d22cb926248fc1961fd8ad1489d2620469a3537dc22263084ba289a3d2179923e289a3d208898c212e8b822a7927e4898df549fca268f489763eda3e948fc2225ad923d459c4de4558e4e2ac843a2cb91162319c7a1ac51175768d6e45981a6445527b2c98b1a7ea51bf06391bd19cc6723fbcb6e)) (q (ReplayFast.packedGroup 6 0xddcd0e0749616580945204d839e265410b01a81ca0718006018807612d82221308a8e09683b21be98ee343810a3db8d2e5738bca5d5410b01d81ca09686fa3438a8e12d83b263ba13a07184c22e0a1162248642140a45e3fe810a0978c76139850e08692b9042d5c64ad8582570407712d916501bca8e28086422be8826508406b042806e01a80060dd87060e28f6e01d438b2fb80772c780750ddcab280d410b01b806a01880062a3a13a2ac8376088810a0e283be1c185e220486d28c6a1428c78b3285f438b01a806e00181272ac8bb901bc06a01b80060e28f6e2c7807601a81260e28f82057a51e0ab438b1028062001806a04986e609b8f82057816289a819b2e18c51057c71e05e9171049c06e01a8062001810a3db8b1e81c82e6572967a1a794565868792076813671695ed042c06a066840901dc2e659b406f018806a001a42e2798f82845806e2c784ba4838076574a3d61c7406f2a38a0201d8af901ac00601a810a049806e0e28a8e4ac815e0b983762b8415f2ac83760a8871e0108266573406f049810a001806a0e29a5a11f8062001806e307825901bc00604288be2079a5a23181263e0871e45c814a010806e1ed8921049c10a0018a8e0498706057830f0dd9301057c36e2c092b2057412704280066968706279836e0c3410b001806a0e2810a049a072042c10a21c870680a93020db81ce8f58ab20ac410b001806201a838a2a383968458afa22c8dc22858a120428126018800601a838a0e588b28458dc22a38afa2858a1281c810b84e80ee6298766251869a073810a0844397001806201a838a2088396103847f0b9841e573440f001806201a838a0e588223e0871e12e95cd0e5c8222bb8396102e02a4c0439709b8f82845871e1e39ff22e196350e2ca8e2808a722be87ba208887e052917280a871d0c3cf82057c71e052917101ae42e01a800681c81270b98b022b840d72a389a901dcaee2a3807501ac0062a38a022be882201aa42e40987ba01d81261c185ea052a0e501dc26e0ab8012819406b0018a8e2808afa21f8872190a0ea179a43d018c00601d847e018806a03581e20db89e5035c30e01d806a17b806205780d67c743772ac83b1057c30e01d806a19c847e0e3a32a10380062a3815e2088af226f80260dcc0b684588b22fc8b8a5918979057c47e073806101ac40e19c806211f830e01d80062a383963268b822ec89c25b1406311f830e01d840e0018a8e3508af6284806201a85e6057839501ac47e0018d4210380626ab8a8e2bd8a12270830e01d82fe038806a057836e4c083722a5415f0e28bfa7558042256a205018c006350847e01d830e01885e60e5838a010840e2a38af62848fde4b596a22ac871e231817a2c79175018c0061038a8e2bd8a12350847e0c380760bf814a05e815e0db930201881772ac9ffd018c47e01d840e0bf814a001830e3508a8e2bd8a1205e815e0db8bc60b8a11623183ba1d88062454847626c406332881b605d840a6fc9bce0189c4d057cbfa0578ab2123415f05792d60e2415f2808a6e0dd815e4c041937859cce79f8d3a064447f0c3807610380062a389166fe8d422bf8af6284847e12c84c206f82228eba0ee14b836217686b2404913e1a4953514bcbfa3bb839111fc0061038a8e2458af62849aae350830e01d847e17984ae3f7a3ae2e287fe2ee960e011839111fc006245840e6ab94be6fe830e01d847e0de85da1ab82fe3a8850214b90ba313d1525f1447f103800613783ee2a38af62848d420c380762fe9d562e2847e0e4491701d89160c3840e0018a8e12b8af62e285e62848fde350968e6f584c235093d20e443a30e8825d245c0061038a8e2bd8a122858afe350830e01d891612c82fe3139d563d1491724584dd313c37a2d84bb3203a0650c3c0761038006393830e2bf8bb21c197ee2794bbb7fa87fe8454bb3103830e2ec80066ab90f61fd80e12ecc30e10380068f4841f2c0871d0c3c40e393807600184ae1308222350a3d243d830e6ab841e37f83622898b2f71281966dc441f00180761038e4e12b8222350a3d213090f60c39aae6fe841e0de8fe2289c1a67138b263dc442b8c49861107c00601d840e39384ae0888d428f484c243d830e6ab9bfa0e486fa17298021078b2610a441f7849e7a1079f7d10ac7921b498d2414852d0c3c30e09784ae2a383b20e8cc760f38172724425f6fc9bb66fe903901dca267958006103842a09780762898d42099a0363378ab20e89aae07844a7593966258f872e1c684a52b5df9e6dc877e7e34acf2a39aba28589a901dc40e2b3914210a8ad609780062a38b2e1c185ea2bf8af69298a1201d4b2f2b5825e0734b1f2c78b322c99edd2c7deda2ca9f9d2b5c25e2898ace4469e560524acf19c825e12e4a270978a0700189e72c0930126acb823d9a0651efca8e1bac3b24c0425f103800619c825e6fe9aae1ba81be1ef8bba12d8aae0888fe259b8b2647d47bf45084d60fb8aad1bac006) (ReplayFast.packedGroup 6 0x2e28e65035c70e8358005033c032009806a13583ee03580ce0038f5e2ab8a7e2e2903d033c0d6033843a05a80e22e2a0fa86d40e300180622a38032009806a13583722bb8ab20fb83e60ee8bc62ab8ace2e2872e12981922359c4a7329b72761810e3df40d700980062a38a02190a4a62be40cf00c802601a84d60fb800607280ce2ab8f5e00c802601a806213581ca00180ce2ac80d62bb88b225684fa7f540d700c802601a84d60fb81ca00180ce2ab80d5033ca8e280948e1904033009806a0498032009806a018800604280ce696a1162f183ba0578b1e11b81b679580e2099911d057cba62a38a021908afa256943e86840cf00180260428032845a5be033815e05e8b1e12e911d057c06200980062a388be2bb84ba26a40cf0018026042a11696f8a022a3841e0334033009806a0498026001810a8458032001806a009810a0578b1e2f183ba0849e560b981b61bc9625084c032078415f190a0ea07880da6e74033009806a00c81270ea84ba453403300980062a3810a00c88220708afa22c8a022569fd62e2a3d61cf410b2a38ab280d830d00cc02607382127959301009c02601a8062001812600c810a13783ee2ac8f4a057837a0e080762899f9e0e29f490e0cba688d91263e98b82359996a0048e7d057c15e098c076097cb2e0698efd057c3960e4410b00980326fe812612c81c606f822204283623f891f60978b261c3905e01388e64fa8e1a007410b00984b200c81be049838100cc12600982e201a806200c84de0ee83e60fb815e0e8837a0ef947a01d8cda5d5810a31d8bca2988b2627e82610efcba688d9126755894a4f443a3057802601a803213783ee04980620e48cb201d839733a95b1057c02601a80321378ab20fb83e60ee812601882e2231815e0de87a6449819251e8cda0e2cbca7f8415f009806a00c84de04981da2ac8e2d00cc126009806a0018a8e12c822200c815e37f837a0ec8fe263b8f861bb8b265d59785097cb261f18bc2680415f074803300984b2049806a0018a8e072a1161f787fa057947a09783b212c822205a82e25d583820d88c7613980320f39dc279d805e1df9af65ec43836f58391057c0620018a8e0578afa2848c2600984b2072812601a9bd633a8391057c02612c800621c8a45049c02601a8006280900605788220e084de2ac812629c84fa1b9a51e584945a3d1412700983820018a02401815e20981260184383009800628090060579bfa0df836a01a8a8e12c822283a98ee83b86ee1c3902e8198a721c9a241057c0260018a02401838201a815e1378ab20e2806a0018a8e32c843a01d8ea6819438b2318a6e076cb6201d415f2808a8e12ca0ea801887229c843a2e2a066003960d049cba62fa8d69009ca060e581da0018a8e0498afa2808b1e0098f82058817a1c79175049c396001812600180622bb826e0e581da01a8f82845829e0e2807605783a203889d649f439710281da018806a0018a8e09b839684587fa0ef8afa2308a022c0847e51e81621c7447f449895a0db9fd50efc062001806a2a388220ec871e51e878e2e08e7d0e5c26e076806a01880062a38ab20fa88be6968aee1c780ce51e438f0ed9301076c006279838e01a81da51e80062a383962be8a022858b1e6f58ab20fa83be10380ee1f187ce2519645103da0268d884269743bf1f49ed90e5c38e0018126001806201a81da51e8aee0e5815209ba1160a783a2275801d0e5c7961c7438f0018a8e0e58afa28083be0c3a46a0e343bf001839601a81da51e8b021c7945e0018a8e0e58afa01a81da51e8a122c0871e28589be2ac88b22e3869a01e81650e5c1da00188220e543a32779ff10e5c00601a841e51e41db0768a05084cb0200141db084838a07681e202f81650e2c06200183772bb826e2a3a066275880d0dcc43a819421300189e601880062a382122be89be280802609b88b203b8372449421309b80620018a8e2bb88722088f821c780cf1e3a06501dd26247e8c3e499406b01d806a01880062a3825a1be80ce13683ee36f8ab21618d9e2808a762dc8dca1b9a0663a9961246f40cf0dd806a12b806209686fa01d80060e283960e487f6001806a01d806209684ae0dd82226fe838a0e586fa0338fe228991724988b265d540cf01a806209686fa0dd800601d84ae6fe838a0e58392307a13a0e887b603c80ce1e7821224843a31be84ae08883960e498ee23c83a25d589662f283fa8b98eb68934397280a0ea4018a7221aa0061d2946a1ff438b0dd806a12b8222018825a6fe86fa0018c1e84e80763f78b822e2838a0e0a45e4f4438b0e48bea0e2919635a438b1408ffa2d8a03d0ddc06a12b9bd5042d01a784407701a806209686fa19180062a384b60eca13a042807608884c21138aba63b88f20dd81be0e28f6e29f97562f28d2d0e2c006018806a01d825a12d82220428a8e0ec8fe223c8aba11384c284e86461be837606f8c7663b8b8209785023d583ce3fe8b2679f9dc23f2a151))) (q (q (ReplayFast.packedGroup 6 0x1827208484de0d28ab22a892f6123870e2b942130228026001827205282fe88b8a8e2868afa2e08e7e75d8eb1075c0260018272283934e0d18a6e07593022a383e9033c2722a38a1a401a26a2bd408b00980060ff808a0338cb208484da0f98ab20b985d218ea39e45c9aba37542e70ff8026001808a033821213683ee32c8c42446421332c8b1e45d911e04a81820a9a0360b98141033c00600983fe022827203384da2ac8aa24bd88be1c3a066286a545033c00600983fe022821225680ce1749eb9084c8c60428ab2174a0362c59301022ca0e8e0a3be29e800a006808a84e8b8a25682123508a9e5ada4dd0ffc02600185e60ffa42e12b833a08880ce32c8c7e7ff91f63f881262c99f39033c10a449a03a07787fa03396b5042d35609c88c62308a9e20e8a1a2bda06656c869e04243ff09c8a0e0d4834629b93022a483eb0dc817705d88c50efccb247d8fe2049901263083221e08c0671a922220195a649343ab15385510e8c97689543972e8a0c10e2c2728198ba238c435b0098aaa446a03604a431725d84e90b4e25606a41d7001835e0d4802688b804705282fd00cc2da36a402700182720758976011a25600981d601182d20c584be80d82220018dea00c8f3e36a80860a092c500cc1d625d80462a6800609c8ba22e2835a2a980260c584be80d82222db8b6a3f880320e0c54e2fc8d1100cc63a8e29aba1cb8cf667797962d687e600c435b0118a9a00981d60b4831612f82222da835a3cf8daa0ec81b50d6c0462a68aa600981d60b4831612fa0360888b6e25d800609c8ba2819a0c21cc83b23f898ee1bb8ad26624317009831680d84010c5caaa01142d301184ce00180260b490f215242d384f80470758026001837a0c581d625d802600180460b48e4e45084d645583e60fb8ab22a8835a2fd80860c88ade072a38a018854214f854e68d857240a913212642d30118316075802600184b61be82220b486068f4a036290828210a42d308885d280da3be2c598c240491f62c38c066a340470c581d625d80260018046393914213591560f983ee2a8979e0848bf60c780870219d8d084c272283a065011c316075802600184b608880466cf86068f48dea06dcbf65e783320c78ade87298c2021dc6a10c9d21011c31612d9ffe00180260c584b680d81d62f182220848bae630808685d8bfa47d895a2c382d201ca38e07281028eb8fe2496802201187de27d81b50b4cc4259b42130c584b608881d600980060b4a3be8e28b4a287a3ae3108bfa573895a0844317075802600183160ded0de308431700981d60c5915605082a62a4800639391420de80d62e0a3590dec316009914239381d625d800609c837a060807279593022a48ba22fe803e750437b25d8272283a0662a88a924b093010c5c1d600980060c588d215243171c181d600980060de86068f481420a98a2a035c05204aa38a1508a420359ca20c59ccd0dec5d2152435b09c8a0e8198a75075c0260018a1a0d68b562d4a38e075435b0018a1a2a380260d68af60de83828e78bbe3b18c250e0c00613583ee28682d60068a8e8e78f0609c80868198c42453437b2868a8e2bda13a8e7435b00180262a3835a2868afa8e38dd10d6cb028458a1a0b5800a48342e7174920e002a3a9099ca1a82aa39d018d27a2c39fa100cc1b67e5402700984b208884c213280060d3834a0d4833a0b8827200c897645580627ff82122248c7e6668e4d084c7de2b798ee63091f62f28b0e43693ea06ddcc610c9e75018c02613284c200c915612c8222001834e0d283520ce82e237a8ade63b98c247d8b5a2f28b0e01887622698dfa31a9a9a72483ce71a4063001802637a8e4a00984b213284c200c8222001834e0d283520ce98c247d8b0e3fb935620e80621038fe100cc02612c822213280060d3834a0d4833a2a38a1a2be8a9663b91f62f2803221ca0063f8882e4d59b3a049c4e66aa403300984b229140270098032001402704980060098342100402700981260758b666f58399049caaa009402f73383fe79f402700b802625d800609ca22e5bd8126064d47a057dffe0504127001802e009827225d96f67ff81421c1835a01497c5042c01a81a40272c080060099301038d8ca66c402f00181de03380e231381422a483b2001803200181de03380e231381420fa8ab20ee8a9239382e209c810a290812626f8a0e37c805203b9682035802d049c272819410b09c8a9281982ca1ac40e300180321c140d70359ee21109ed1035c41a1049f85033c2722a38a1a52f89e101bc3da001406380e935691940330d581cd009c342073400700180262d580624c08a8e00c83b101ac84a667406348f802500ccaaa009c02601a8032138806a009803201b80620ea914e2aba1d629f406f0fb84d5018c032018802601a84d60fb80ce06f806e2ab80d68f58b8a33e81f1035c0263d780620018a8e2bb89a901bc1be071802601a84d62ac80062a38a02190806e2be895a035800e) (ReplayFast.packedGroup 6 0x2ff84f1060c1824ba9211060c1ae06281a26a7407701d99d105ed46248041776489529050c1428589891059c08e481415f1a18682528408f02390cd050e392050414b24d8479050e1fe53b4133093951d04bc66e641408b093808903ec0fa50c412b04a90c2095928504ac24e0949085042c12a04292a504ac24e09490a9048c93e8d0410b093825643940fb4a981ba4fd40f71958d85033c0ce05c8da5033c98235d408f1a191c9022c25643b407f082a4a901dd54206e999501bd7264a3406309395a1015c2564ab4053014825609492a9014d0ae09390e900bc02e025809e4f8402f48780a242b40275b79075000c002001c006009802e01481be803405301b8052009802e6fe80066ac82720158b562db8aaa3b88a9a5768222018a08e8e68a2204991f66308fe21e080766ae8f7631b848901dd63a31b9795018c05600b84ca001834a2db8aaa01b80526fe822204998ee3778fe1015c06e0148006009802e6ac807e09c8062756a08e13884d60de89c228881c62ac80564509aba320927a6808d921cb8cf5018c06e014802600b9bfa0019ab20d280760188e4e7f79bda022822247d98ee3f88b263e1408b12c8261018c00601d82ca00b834a01b80520099bfa6ac807e09c90222e0808a2ec8aa2018408b09c8a8e0339d7626b4077001802e0d2806e01480266fe9ab201fa23a0b78a1e3088e4e2fe8076018c22213781c647d98ee0188f8501dce4e12c8ab20bf848e097406f001802e009806e8238a22756807e80381c620a816501bc02e0018026130a00d014c00600b83ee0cea03500bc02e0149e5610240570de8aaa3934053001802e0099d5a0de807e8e08056014930204a9ffe2aa9141014c00600b8026756837a01fa382015a0a201b8f2680d8aaa45091566c5805278f9ed210b9ee101bc05600b818237d9141015c006009802e1c190621c040530cb813100bc0060098052015834203e83561c18e4e803827200b81c27ff8b0257696f5015c40a48f808a0148006009807e01b8e4e01d83a66f68055022c052001802601f806e393808a015cc227f78055022c00600982722a38a1a6f68afa88e89de2ee829e02340530018052022834203e408b0148006022833e03e40d733d8ad5022c052299923e0e6405300180520cf8409014c40a014800688b8a8e28683762be4053001802601f834640887063138072014808a03582ca1e480f6196973d03dd9ce4f098161a385827d040d70d18b820b78bae2fea032979408b1c186ad01cca8e6e8402f0d09301009c00600b8072009808a0d38f0637fa38a8e0837a0358aaa2db8dea13482226308fe203d86fa1739012301992903dd1be088911a06d9171035c00600b808a0d38f060de897601ca3828e2a05a37f802613884da0f980d6181a3d20218bf60c7979e173803e03d40d71748389022c00600b8072009808a042a38e8e08a1a0de80d62aaa3b681686e9035c0521818faa8f482a6035812d042c08a009800609c810a2a98aaa088814225da25604882d20a1849e12241430428aaa00b80060d087bd042c08a001827204289760488e4e5bd8191048c02e0488005042c02e001808a009835e0d083561568a8e2868af684e80760c3817a24188c5022c00600b808a8169e560e3408b001802e0d0808a03ecaaa100408b001802e0d78026022a22e25d835609c80fa04291560508a922e8817a2fe895a05d410b00b80060d5835e009808a88b80fa25d834209c930205e8a920428ba23f740fb00987060bf408b01c835e0d590220d082722a38a1a156a06671e801203e402f022814a2db802600b8aaa1348b562da8cb2446917280d8b21052c02e0758089011e03623a402f0228046009800609c802e2db8ee21318cb206a402f0228046009800609c814a05781aa0e8814a009815e0b8808a2aa82222c280062d38b522a588ea45c833e7fa802e1f18a3e90984565b591e9057c14a0228aaa009819a0579171066c08a00182722868b5210e819a860408b0118026001808a2d8807643da13a345408b01180260768006022834a0ce835212b8b620848046009917243d8c227ff979e2fd87aa340421308880460098a8e0ec98ee47d8b622f29265022c046009800609c814a45c90f6022897605096f67ff408b0018046009814a01d8b020f6930100bc02e7b7404702280462aa822200182722e28a9a2a980260848b6a2d584d22db8ee280d8cb20b986fa37a85d240483be19842e73a7897631093560e5910e442883635f9111084c08a01181d7001814a075a3820d641d72aa800a0c98401022c0060118a662aa822209c8b8a2a68aa6009808a2d5833a0d28b6e25d839632c872e7ff8fe233d9215022c046299800609c808a10e8b7628684e9022c0462998aaa00182722e28aa60098b520c58a22022833e100408b1e888b5011c026001808a07584e201182720de8a8e2868afa0b58b820068e7d075c08a009800609c81d632c82fe88b8a8e2868371075c08a0758026)) (q (ReplayFast.packedGroup 6 0x50c802e0ae40a3150859658d8a8201980a27dd921e8dd921915cc0661bf4553781a38a6d940a3019854258d85960288971150c066161870514cc2b63a4857e75e85127c4431b7819b120c69d11139ddfe7da830a6d744a71718f6a166933d062c18a618857e637449f296906d031c0c6311448b5f994da1a2974d0b9d1da0b991b911bca6a79588a1119e00a041412f256812d110cbaa2568e210dbc2ea6bc435776b9f760c69ba50d1d08e42090aa42b868225b42f716682f50c4c1061888a826d842f70ad8e461a383565818e590b9d1726759199062c5b245f407b72f9c860ba9c75019c06612d807a179a5b501ec06606285ca6f086b60198aa206287662388b862ac81ee59f881217284b696f82da80a83f20db81ce078813601e89c2203853e3ce8ff6716906901ec01e842807a184418b01984b696d41178d39955019caaa06284420bd85d2179a0120198b8a54595964a8945243894f2536957e0d180962e782e637b40670bd8ab280485d2110818a15d83ba2e280668c681160928bfe7a993f2505a31e4d682022e784ee14c8d2234a8d265048cb639694066e5907e3064117092942d019c98e3a791aa232922e476926a42991ba4668bfe07e89322e7848a3168d2234a8d265048cb63738e5a6e5806604542f7110818a0c4876617288122aca1d20bda31a56592a2103887a18142f78b98552129860615c82f50c4c4420628ab2119846e874899a267894e1ec83121cb8c5612785626e99b9232e954630c98c6558871a560449f43b90b643a90e64358e9e12790d111bc466110818a15d9516565959256392a2514840e28c893e22794ad119cab2110818a15d8466150a1d2266899e249894e1ec831213986269708d2e09292e6921846e8a246271cb8576189802e13c864b09282bb4fe941e4f88a360ae4627189824a190d3f650693de0278a3a0ae462728c862609285f5189cc328a245f762f96324f944e719085f613993a517dc5f6189464309293a117dcc3217d462709293a917dc1ba0929391150c18a11084662ac854215cc24a4454467110818a15d85f6874899a2678ab23a7892625387b220f83121cb8572119910e6a98f6112ece9e119c46649b802e13a446711984e242a44670e886261198c3248e84ba48846278a2841115cd1e647891de15c91d117dc442156cab2154c55a499449386e9231110e13a0968ab21be8aa20ed8552179a0122e086d23458442124951653c94da13b8625124d0c643290b6439864242f4443154a13a06285e634586d22e0a0122a883b609686fa1918ab2124a31a8c79e361108e8617d449312491b9190c46a22545ff78d824a153455309686fa1918ab284e818a17f987653f86d28b38b868c685521e494f24de8ff63fc98aa5d881fa5bda14e89a98b9154c4ee1248626154a2e5189d58e5578f3a3cd94ae21896f611d9eb689a88bd154dc5a092a2f1124d2624388eaa3a9922e45c82025bda14e89a9241062caaa17386d284985ea154818a1be85862ac84a612486064c384ee7cc90f6103a3d204e8cfe8039cad062c55284985ea2ac818a124d4da61898368c481b9062c5ea17885ce84984a61b4857618184ee08c81ea0629a8a564926659c849219d86b67ac418b18184ee8ba855a189840e716817e0629b2d189c2f6557a30255f46071e494f263898de62a857330c81b90bde0b60bd455b43d844b11290e1129d94e129853d154c1e6178825a1be8aa20ed920d153d37a4cb8202621813a6fd454b8749585150c24a10e453f654951606e9925122cbfe13b8b9e1228c5914bc24a546451b224912113ac4ea3a744f3092943113ad23648783a20ae44e709291e1138d2324868a3a12ec0a288544a76548c32655449f30ca4e9126c0067eb43ff0b883fd123c0067c8448b3488d36189421f0b882b6122868e087448b7778de68e7a39a7909ef210c9ca511fe1aa2e3447b56394f20d594ad110c44245c84925f1446f4b892e630c92dd119d0aa30c90b1111c1a250e4443119846a498443b50a92a206e93f1107c24a50e441b43181ba46c441321590ed103d5928f69595077ce02077440b57895f261a8a3660a440316c9f75045c11630643ff28e85190fac2e216682b63459e050f6c23207843bf28c859a7dd43a732396c265d43a38dd925d0ccdab670f8332718412f2eaa1bd03dcc3203d408f04b808d00cc032181439b0b88c650e5c77a32b438f24aa1490e2c8d6103438705a8d610decc3221343770c283850dcd0fa8ef435f0c28cd50d6c62a19243571a387290d3c44662388150d1c67a1a194f10d0c24e557415f195815d0cfc252498433b09291e90c9c2564f843170959291056cb9a056430f229905506bc1ae4d142e78a98c59033c93202680cd0b4e12642442874f1828650c42a709295990a1cc3e30e9439098d97e30c9979050d09605042132e58e99076dec27c984a1075e12604a41c309390e506dc66e29741af09294c5068d2ae06e93fd066c24a54f4193) (ReplayFast.packedGroup 6 0xb3d3ee2a9972d0b2c28a5c742bb640937654d427f09f8d4a33b9ae9099dab66f9832271842270b2a605077dbbe6ff831e704417f08d8fe1025d8622ce94d900bc02e12d8095028c59e5f9407b11a96e101ccc9614640671c3a0ee02d402f019a43201e802e80499468c3802e028a13a0778b8a01e9946804806602584ae0fb8b821da8c9210585060559ff226e84420ed8ab223182364c78622089a35a288807220d9d5e150817e44b422700b8bae019856a2448542089912e757843e10c9dc908dc386485880a498417f05f84323b28b0e7a740a301e809612b83ee00b8b8280499460198b8a1058e421da82ce3249ff21108ab223180a2019802e1108e7e81e920a1508d4a09f84e60c19b09089cbaa55641a37af8bca7b7418b4e88c324ea410741e899d00bc06690c807a2ac80660688226849899e266a1d2870854220f892658d872e08d81062a0818a00b826616685ae8b842672a084ea49b418b0418a82171859a05c84ba06242370418a820d182ba190a48630c85f5089c07a068822644590f6092840d089c07a019870612b8ab21bf854207981a28f490f6077840e1ad813a07a83ee1418b8e26f89da2ed84a2172875e82388c60e1912d068c06684e825a2ac86d22a882260858236874899e8708706150910258d847e20f947604183e60fb8266068a2e200b85ae6d69b4a1449ad9068c21604185c616681a23a78a32138423708982168b982f608da13a3458226085825a19186d201985420b985fe536423784e8d16089821609686461b48066150a31a0b985fe52b99d653c42272a8a13a1b48ab20968066089a126874899e8708706150910258d847e51d81061cb83e609982ba04184a606895e228c86424229082675908d089c2264d682360bdc2e2150423708992a284e86d20198d1608d93a64cd92e2675938108de13a0968646429854e150422784e86d22ac80660798706150a32212b9e9234581ea7ab8b8e26f89da2de96f682b90060819e9a1d688c6248823608984e609f9b521028d49089c3860b941a339a8311062d0e630c90ed05cd1e64778c3247841170459951025c0661c1407b019a43201e817280487061bf844e23c809684e951656590e25638f962b08e5e3858ab255788622d0409701981721c1a0121bf88f206284ae150807a43892a253c809616582b6154418b05c807a019870612ba07236e86d21bf81e62588216150a4321ad8d1688b8ba6917916e81ea0964019e9a1d289223c4822614c831905cc07a019a43205c818a5648706266899e87084ae161890e244879a041802e3159ba5062e126564417305c807a019a432062958e1c1899a267a126874a1c212b858624389121e68ab2041872e19085c6166418b05c807a01981a20628706266899e87084ae161890e244879a0418a321589ba5062c07a05c81a2062a13a56594ae5458ac22ff95964a8893e53685b633c418b06892a215094f224f806690c818a11e9595068e126068a13a56594ae4c38ab24fb955e55288628b1896e51441a3150a12653c806690c818a56582f652b418b0b89e920ef417301e8172062807a43b4173019a43243a90e243990be05c86461bf418b01e806684e90ea15090c60fa90bd01ec06690c807a062a0121c186fe11381a22ac86b65a2992a23ca1422b0824a8c687e256e41a301e818a01986fe1c18b8a191844e804a4323a78ab21ad968a06888f2498922e47690a62b08f9630281fa3978e624908e1632d824604d86062d041a3062807a8049269062c06690c818a06883a20cc9a8a84984f10e8d7ca849824a4cd4333019a43201e818a06883320e88ab28b98706267a1d287084ae16188ba1cb84662a0802e19243a32b0847684999522ac8f9668e8e5e2188e162d043336a4a12610741a3062806601ea43245e927649b91e22b08f963978e164998706267a1c211384ae161883e0e88b45062c40201e806690c81de06281a20cc81ba2ac824a4fd440301e806690c81de06281a20cc81ba1008ab20929325100c07a019a432077818a06883321a581722ac8d1d0ccc1ba019a4321aea12696a8ab217997a284981ba01993ee2ac99de412a155068c18a06e807a0cc807a0928ab206843338498ab268f418b06e806690c818a0cc8ab248c433301e8332019a4321a58172156433301e8ab2104418b2ac916905cc99e20f896e15040a31ad857101ec06690ca13a2ac870615084ae345818a267a126804a1d2440a1c27a4947604183ee01e833205c8026028841a470418b84e80661c184ae34585422ac825a90c83ee1b4818a88b8b82162807a100813a23c4403019870615084ae84e8d161b482e5062e13a345825a7a4840223c813a01e818a1fd9361100e13a1ae8492100915e0ef9179100e13a1004493124926d100c40247091e267591a1100c3ea28c8402460458b5848e0216243470d190b10e1c386680885e68d460720f885a8578fb9179e1ba68d45cb082895e1d7823d166c0966d8824a31542bb)))) (q (q (q (ReplayFast.packedGroup 6 0xa880461c182e200b82323578ed607340470b8802e0118221106d57e06e9a750a8c1e60a844174af857e16885ae4da44131d88a79103c15e5de95410dbc53a3c096290c6c31a10383020db440f6d982ee75e44038c686328c343fb6fa83e273c435f00b835e08843eb74c83e2705435f0d783bf0ef83ca4be43bf76483d26f9435f00b82220cadc1a74d83e27a142b71df835d09cc99a0ca810504bc01204ba065090caaa08840172aa862e088400f0038fda00582424198f360ad81f60948ea5090c00e4028fda005827209e82423b9931613b848d090c0160038241005c016003902d0decc3618a85aa86299310adc00609cc62a40242430938f35055c27609ba5be23a8221019c57e2e440170198016003802e08882721be815609d826e09e8ffa09d826e090427300b822209d826e23a4243142851274783d26f2415700b822209d826e09e80067649f22582850e9584067019900a003c00e56b4067005802e088863209d800e09e932256b8005005c02e08880160198fd60968fea08789d209d89c63e68af60e786824c6406700b822209d826e23a80663faa13a3f38f9a05580723b4802e088827609c84c21be8f520ad859671f406700582423008156005821e00b8222274827609b8272271960a13086fa3e68af63d480662b09db20ba9e31090c21e3f68c328048fe5055ce823c28fda092a1263b440173f58f9a0b68e8200b822209d826e005839e1168f0a055813a19f9c967229c6613186fa2c48f51087d4de09098160de935e094821e467437b0de82430ef82424d743bf849985d090c3a261b985e804986a2e5893e092919e874a01e6259852609983a232871a64e984659f840a09043a361794de0e8919e8498e3d0e8c3be0e898690efe01261743a3617a01e625a1d264e9102609983a61498462ae87710dec24e60543372a080ea883a5010b7c02e938822101cc0128498fda01c896208782cb17a82c9087c07233e821e08285de1ab8bae1418565087c01284981e63f6807233e94da25886aa0b7822283e947279ba19257a857661997e62e797f62ff981219b974e13f846208796f256a84be7828d2661786e2396a0c90b7c01284998123f6807233e97e65fd986618b82de894985e5d38c3a4b342df5f98b9e2ff94da57a857a5d3878a84b95a90acc0067e24073849986201c985e0b694da12192c60aca12660882da5a6984207a984e2a998361dc8aba85b42b3849807261782da61894da1218fda4b18ee21fc407384998620b798120ac982200b8b0a07a987a00493065f980ea257802e0888fda01c84c257a9eba5d39ffe8d9848a73b82b61be9dc50b7cf2a53642b30b7a1266188a2e1d88b0a0ac986600b82221d8a12607a81e688f9bd6610a4e211383790acc02e088a1264cea3667ff81e679f9c120ac82f70f89d2d0b7cb0a84998620258c3e604802e94d40b760c984a63694d1019c02e8c18221004c0120198e39004c2de095824e00480b63ce9f6e39e42df00481ea8748ee9019e1d2004401b0cd96f9004deae004801a27389c20e88af5004c06600495da0718975019c2de004801a01989ce2ad8b8a8ff83b60fc83a21ab82f61b143a38ff95b21a8a4128fd42df8ff82de40c42f781c85ee39042df00480b6221a09d006c0b6220801a40c82da004401b00488aa41180123b6907282c86ba1e3866a26280b6004878e5d98aba3b6888a1c389c20068eea3cea41207a80660e88ff60bd82de1ac905a413820230688ca1c6892a3989e227ed8dce0ad876e4f59b810e8cbfe40343871dd9b89004c0128fd43375a18d4e70b401300489ce275a4120cd802e08885020ac83b23fe83fa3c58f0e13b8f1d0d1c6de001433702da4122738712270801a05586e61a8883a56c8b522bd43331b880050c4df2a1429f590bdcff62e790710b9c2e6527977619b97690b9c2e6199a3950b9d52219a95010b3c65219394b90b2c1e65c5801d0a2cb9684d42230a282223e38f8a0b2930a0b396aa521a3c244d82e65ac85820bd97365ae84ee88b86d27ff8a8e44aa0662e29f1228687662f48f4d0bdc2ca4c296aa0b996b2088887a5ae42e70b294868f091360b3a13a0b997350b3d7325aa82f65ac82ca521a3c244d82ce452822206e96fe5ae930a24f8f8a0b6a13a5cb97364278d3228c96e63d384c201c42f70b2948608896ba94e93090b2d4865aa82ce4528f8a3e3822207a82ca0bd973206e84865bfa0fa5ae92fe60b972e5ac930684e96e634c97350bdc2ce4528f8a3e382f683e9ff90bdd6b25aa96ba0c486d244d86a20d642cf0b382f644d42cf0b397224c242cf52182220c4973206e96fe5aa96ba0cc96b207aa13a0b297361a1a0162e58e5a378a4ce16c8f4e8b196e60b391290ccd6ba716813a44a43135aa96ba08885ea0798dba1b482b214596b10bdc25252142e74c28b8a5ae85d20b2912a2ff82220b9a0ca0cd972d0b9c68624c81fa3958e622928cb617e88de09196fe1c5824a051914a83b9711) (ReplayFast.packedGroup 6 0x159e07623a439b5f594ba06e8fb10dbc5ba0e6836d040c76204045633a791ea1c691ed156c40e0b945532169971106c41a14843a301c93590cfd2a615494360e885621e4855a4f0802e4e893320e79ec650ca0120cf455b156855250d81f604291028749255158c55250d855a84e93c27f781f68748b8e5bb993a042455b80481f5154c55a4f092a63008551156cc0203e433f0cf93a1154c252062454f00b81e630b45432589716011453b84981f5088e06e08843bb0eea4e1004c0120884533635822100bc02e0884493124822114bc3ba8eb451f0eea115146c3ba29145170ee97dd13cc3ba5fe44df0eea2ad136c3ba2a542ab0ee82a9135caa208843ef0fb82210a7c29e08843e70f98221134c3ba13444bf0ee84d512cc3ba13643f30ee9ffd0c0c3ba13742a712f822109cc3f2088421312c8221070c302088418b03e81f606281c2804959a54e8c3656741c307099ce849824e50d41c307091fe30da01249b41c38049896807a1d264e899e20f81c230d9a426839a7e3569a69070d98e65d99a235699b1062c1f680480fa06291fe49c926e47799323968de207081ea3a7892e0a2821d070d1fe07090a9062c1f603ea01e625818a6729a966839a42262959a6568bfe093943241581ea2219a7e69a88ca2609641062c486625a01e849818a4a9954e54e956256785c27b3418b874958103ec1f6804826684980fa49b82a650c40fb07d826684980fa477852e4e840fb07da012874899e266818a20f8926849827213c821203e943650692a621ba55e5028e5639787462928da2471896a23644f307d818a09c8266874899e2668926849927242a8e9e43988ca2e5898a07d81ba07ea55e48c8e5a21b97ba371421308481f509ce1c2849826648693de084c24a145418b07da1c2849851609c818a09293dd062c1f609c8516874a12697a81f609c8516849a01213c8272145824a09c818a267883e00b82220468f9d062c272267a12680494364fd886e502818a084933109cc516267899a249a1c2874a126804826649c90aa49b8e9e4868b9607e851a48c91de2ff868609c8dae0484273329a0be0918c1a04d8aba09c451b23281fa2e5898e20f886e49198b63898d721468bca579451b8488bd9145c99e20f899a249a1c2874a126804826608790e64a9959e5669582553898a2e585b657988fe5468516558886e55c821252c45170488db2147433f00b82220cf821d140c0067a144e70f19c4107dc1f6087802e088994e0cfc63200041f756385026a3833e07d9a8a56c84e61a8433f0cf86e266f41f707d99bd0cfd58e001833e14584e61219a89139c5026a384e608899be4178b820c0824e81ea17650945171409a8e145a40a6a245170cf958e00184850cfc33e56345030878c0256386ae66f994e18a866e0ac44e7139958d13ac3ba7ff9e3d07dc25207d9261139c3ba66f821e65392d25f1864e1399a8a0de9a8e0ee98ce66f824e509833e14084d666f994e5f1839e039821e13984ea6a285d68b181ea16a9b1a4ce9a020799e6a1df873a79945030ee98ce66f994e5f1864e0e783ba4b49e421a8824e08784e65099a8a16a9e3a175966e3d5a036745433f0cf99bd13ac4e66a297c61e4994e0e79ec656344e713984ea9029a8d13ad58e1e499be197994d139d9be0ee92d2563824e509820a1778252498a19259b84d63d5a0361689d39138cab208844bb0eea03512dc3720b743b300b83b112bdc2a0f49e49062c18a4e944a78ec8295004c01284a44a3004a155076c012076449300496f5123c012512448b0048ba111fc012860447b0048fd111dc0125b14467004a575118c01251c443f0048d91107c012894432b004a2690c6c012819430f004a1090c0c0127fc42cb00489e1007c01200742a30ef83290a0ca4a57f42678049896841a1d200b987900cc0321789669011c01282b4033004800e00c89620b2403300c804634b403301c8266011a12600c930658040338498266011803284e960100ce12601182da59ba126011963a84980462f180320a0967634c96150a0c0468499451099e1260998046514426701181ea00b8222849965e099800618c9615099d82e58540676b49cf20c09d1d011c02e0c6804617a82e280d82da65182a1011c0720a082660c680460b6802e088a1260008632019a13a045406700b82220008632045802e088800218c82e20969e92345987e1be80650a0c1e600b8bdd099c31a0b682e2099828217380026df89560c39eba2a0897e78742830c682da0b8802e80d82a1099c2820c6804600b822210782650ffc3fe6478a36656441f0b8837300ba035099c2660ef83e20dc4283011802e08897de0ef80720a083736fe9d350d5c3066ee431f0c782f26fb43370cd831e58743377408306759431b01181ca41581be03a82da00b8222872831a291a40620c838a3f8431b01181ca03a93ea1ff42a30b8831a0dc83560a8831e0c89b650a8e14675e40471c185ea0b682e200b83360b8802e)) (q (ReplayFast.packedGroup 6 0x8048172300818e062805205f82d1063c17230e8c32480417f05c81ae014817243381fa4808b9684491ea26285b687495e63a7417305ca012001820e00b417300b8c0205c90f6870899e062883e30c91e2487803221b924a2af874645e839e1a0845e15c834d05cc2f600b8006476816318c809d046cb560c041170da8bf9028c0322a780a2625a0120ec8706266a1c226786fe21b85060419b3e4cea6061ad41070d7802e056816204190fe15c8e062f298e9041c1620198bca15c83920f4817d028c02e00c8a9e04183b209c800201985063fe850a077a13a003821e0c38c2202882ca8548a1a0568bca0c18116651840213095e9045c02e2e38d2e07a84c210040a300381de26f8b8202898621288bca29c8159041c0322a7802e0418b821eb81de0458001041c0322a7802e00382ca1eb81de000a0323fe8066142821e10a994611084024faa0ee2bf85360c740670ac83d20f1403b0f09d260f8835500cc11a00c856600b403300ba07600b81725968032804a1d282e403300b8172146831e1418ffa14b810600081de00e8032130818e05681a629d90360f18b8a88b83fa14284e607c821e2b0803e57d82ea019418f2c381f500ec02e00081725968a8614685063fe84fa041802e077831e1ae81f62c38b1a0568fe223196b61ee9ab20fe89fe00e818e083d1da18c919900ec26a6ef9c0a6a885121c2803a27b82ee0a58cbe332a08626d8d3e0b084f618f418f0f881966b4417300b84ce2d58b6e267817105fc3e271941733f8831e08b993606392423a991722b284aa49a410700b837204184ce2d58b6e0c7899e00083d223c843208b8391041c3721be802e141851a3fe83d604188d2308820e61f817e000a31a0f283d213082b2345852a6ee41070dc802e1418ffa0f586fa0ef810600083d20ac850a5fd4107804a126099810605c951e09293a50f5c02e183839e000a012870a1d2099810615a97a50dcc02e0dc83c340483d20d5437300b83be0dc84f2096a0321478ffa0c78c0618591390dcc02e2d58b6e0c7899e10b8002182976d0d5d01270183ca6f4431f0c798c10cdc2721c1a2ce0dc417f247827200b80321ea84b25778b5e05f431f0fa83d20c741df0ef81de74d83e2140431f0f29be1045c11618c8429069cbee32240c70118962031418f06381a60e442b30ac9c350c1c3360c783e20f483c60c19cf10c7c2b20c783550e8c03e00741070998105083c3a200b410700b82f60f08106874876612c415b47d815a0f4820d0f1dd1e6ff83e2798410704183c30bd802e09c8a9259643a314791010e4dbae6ea83ca6ed420f0f29bdd041c02e0bda12614b84de2f1899a87086fe041890a2438a72147883a440a51e12c86b68818392155820e00742f70bda4221c142f7267a1d21d98b6e12d42df2db8271068c01a06882de0f783d212b8bca78e41a300681a238183c65ab9e7d0b7c2de70783c26ff42df0b78bca0f09c290b7dc122f29c190acdbfe0f29bc9077c3be706415b0bd9c11027c1ae00b809e6e684b9027c1ae0b7a422027815a1ad82b2077800e3b882710acc1ae061e07600b415b06b802e81d818605682b1061c09e0e8415b07781ae00b81863c684c606b81de00b81863c684e62d5809e05683e2116418712083d6749415b077809e06b802e05684e65138b6e2d5845a0f29e8a06196f277141878e2a39a6c88186725445b7499d9e10c842671ba39a74143a31399342530868a5f641df06b811b0fc802d027c1de84981de8b4809e06b802e05683a2046a3310e8c1de027815a139813a06b802e116816a8b6899e0588b6e6ec41df06b802e0e885ce90d870615383f257aa3662a981ae00b815a60d811a2da81dd0e8e30a056409f536a012536a11253694ca87483a2511815a02794e228e94da8b494ce217a21653543a36e681ad0b6c1ba60641af0568016604a12606b415b0b6815a005a10660442db0b6815b430919a00591860e8a13a4608202003847a3a78aa6463a012844a2da468918a05691910e8d1a6466a2d2849a112463908646281fa24ea0128b684e6468936646441d71778025005c016075a4c9009c9621238a52272847d005c58a161801605a85820e880268b4a01235584450e8c58a0e845431778541162c58209394e601494d9005e1060058005161c5825ff80525fd44eb115862e0e784e9160c582075857e2a98095160c1d6001824218b97f5075e106075457f0038ad915ed35a09394d9139ce925d384e6456857a099974915ec24e52544e75d394968499465120c3c2139428b30d8289052cc32052437b2108d590b1c6560de427323a8271034c0d202e801d09ec27a2df82c9014c2c630da106849a01201443170c590d10b1e1d20b1a126009a2d2844857a1b2872e6579fd209084822db9ef515ec25600942c7094802784182c6009824e8b4a012009a10643590ea2e5a5824304027841a1268b4a01200945734d4924a43a814645e456b5e6917a5ef811a90042f30bc9b05) (ReplayFast.packedGroup 6 0x28b8936662855240b88ce260871a20695fe1cb9fce6678db629288c68098d8e3858e2a05a87861fa874223e87da2f6857603e84920bea02a06840fb00b9fce2ae851e2088b022cf9ce65e19e9611a9db9038c02e0cc80d288b8b8a2ae998a66b99720d5937e66740d300b80d20bf800e0d88e4e0018b8207089ba03e8236231810603882c2244856e1b4930e0c440e300b8e4e2e080d23b385da2fc810603e88c608d836200381c22ea82fe00180e204581420db40e300b8e4e2e280fa03483620038b8207085da04188c608d8a5a05080e1041c02e39380d20d8800e2e081c200b89ba2e0800e1aaa03204185da08940fb0d880fa03440e300b872e7ef9eee7ed8b2a0d180e103ec02e3938b8a0038b82070811e26e83b6088829e07c40d300b800e0d88e4e450822a81c80d22e08b8a0708baa0c286ae075818d034c0d223188b229ea09628280fa0bec1c620e40fb81c836214c40d381c802e39383620bf914208a80d20be8a7a0038bee2fa80fa8cf802e3e8931e0cb841677f82ee75b432f079846103ec02e03e42fb0be83ee09f800e135848a2e2830b10da1b50bec2fa2c19e560eb40d300b822a450836239382360e2830a034846e0f6a07247540d300b800e0fb86ae075818e034a11a3ff430b29ea09628288290bec30a0be832e78a430b7be830a778422b00b82fe0038362393800683f850608a802e2e081c22ea86ce2fe89120dc84161aa81427c1851281c9d6908ac02e393838217c863a258822a2f9438300b8e4e2eb83810dcc02e796436f7ca8512765436300b80060d886360bf436300b835f0bf833700b83360014357003a22e2ba8aee0c6434f095833d09ce23236d425b00b8f45018c4d6003830e30980331a8802f00ba07600b80320fc8061028c0a209c825a01884e2625800618d833718c990109cc4e22a980620c08271096c3360d3a4ca096434f0cd825a01c8579096c06209684e260794c65fa86861ab80390cdd89609c84e2018809e0c042ff066981230e9865028c2a21384063018825a1388aa602882721be930e00e425b0bf825a2a982721be80a10bfc2fe09c43231a88d5200e42ff13882fe0b484e20c883320a8432313882a20c1c006640863260442d30b491010bfcaa60c084e10bdc9be53e42f30bda12600682f206b805202242f385b82422d582c902be1260cf40371099e5e3388c6a2a2805e02b80a6214886600d42db1de87e66bb9a990b4d896841851d0b2e0760ee41d7075855903fc1f2407804e03f42b30fc8039087dfc21af9fa5061c90e89b410717682c103ec6ae1578b7e97486d1018e0120b2818600ba1d2041899e870a0ba2e3821e01289be0ac83f203e886e2bc80610b2c186874876690e80a1018c0620a842c312783190adcb6e68842b326f8a790a2c28a6e19fb61df9fbd0a2c28a6e087827ee428b1de83850a1cb860b2426b38d87c501ac06a662426310882b5087caa600c419b027821d047c96217b849d018c31e2c38159009cb0a393811e009a1260a140272c28e4e047806209899d266498960668025098c0622c28e4e0478c3a3ec989609a40630478062098426b0959229018cc3a01842632c28e4e04799d2874a1c266d826206681ae64e88f6669411f2c28bc63938c3e30c811e3f0a1264f295429418b0a2f18e4e30f8c32807993a874826266a837a66e411f2f18c3e2c28e4e30ca126625a509012e0ba5964023008853201295ad008d5ae625a01e849800a00881ee012803e013a0120a982121808a820db811e315840a0a28d2e09a84860e986e27d1428b2a08c420ff862a0e9938509acd2e4b2824e0e9411f084836e1809c3a7d8811e79aa0ba0ed411f75c89ee6d8821205a8112047839631e8c727da8cc681181c66f19cba1019b268569f7106ac2e6103864e057839900ec03a404418f06a818d099d4c60b6980508bc9ee01784a5083ca8e0c341af0838f4606b90cd083e12647e41af80492022f181ae22391ea8b491fe481925247241672a38319023c08e8e8816506bc1ae05e41d71b0800506bc02648141ab06a9e260bb9b8906ac3220bc418f0639d99069c252514418f741830a6b8406701998ed041c032266890e041a1d21d998968b4802e30983f23128335041c2f600ba01200c83f222398964ce899e21ba07604141170d8811505fc24e006d086069909205f863606390b200690ae39b908211581aa3b884ea42341ab0cf83027bf401b069909206390b205f8e6e42186368048ada00183f20c08019069c18e42c817e420908e0e781a642ba01288b84da140863242141a705f818e42c908e420839e41da13a4229ec6421418f423802605f908618c90820fca56905fc02e090833e3d1802e4249076138909a636a01242b417392f8289005c6360054027300817205f80260bf8016476862a0014027300817205f82fe06a8e8e06381d605c91ae300817e06a818e25891863a382fe107910647286aa13b86d2009916213f8cfd063c1723d1817f))) (q (q (ReplayFast.packedGroup 6 0x35c0d64fc40e381c80e214c40fb073818200240e312e83b9023c16a02381f5035c3420e9408f0b48189022c1a6100401b1f180d602b400b02283d6002808a0e5400b02280fa18a800603f8122112808e00680e201184e200283f230b80a1023c216096808b03f812202282f202383ca39d80e23ab98da3a540ff022a22e00381662858ba680495b209689620f6892103ec0fa048a01247640fb3a2808a2f191da023c17a083408b02291da023808a06b81d603f8385023c08e03e8122176800e02280c609640fb02291da04a81ae0e0801a07a8e9e03ea4c9023c08a476812a023812206b828a3a7892e05c83450a2c08a0a2438702291b903fc3d61b48359023c1ae022808e04a91ba43891da1978345023c08a0e0801a177919a02281ae023911a47682c203f438302282160964347022a4ca06b412b49a808b06ba126006824e849801a06b808a849801a06ba012048893e432817204a432b80280ad0bac74a02b428b07a825909ce1c202b417f25380ad05ee126006817e0e181fa0bc838209c86460f7828a11784e205e8b2a0e6839e0d1a00a0ca933a2e18b7e80a872e0ff9f927a5860e7cd417f09c82f262ba12605f4273191a12600682f204883de2ae82ea0e083860a281fa0e6839e0d1a00a0ca887602b8b860e48a2e3a7885a09c95fd0e7c2f20e0965685380ae22383910bae1260bc810a849801a04885c20bc8c3e0939102870899e2598aba20f9e2d048d0ea048a126006824e0e7420f309820e30a411b7da82ea78a402f00b8119101c02e8f7417700b81750c8c02e0c8440300b9621023c02e02341af00b81ad009c02e00943ff00b85610fec02e10343f700b8cf90b9c02e0b942bb00b82b9057c02e057407700b807505ec02e05e406f00b806d0fac02e3cb43e300b97810f7c02e3eb43db00ba3f90f5c02e81743d300b8be10f2c02e3a343c700b902d0f0c02e13443bf00b84bd0c0c02e0c043b700b99810ecc02e54a43af00b998d0e9c02e662439f00b92010e6c02e472439700b91f90e4c02e47b438700b90cd0e0c02e47f437300b99a50dbc02e4ed436300b98f90d7c02e54b434700b91f10cec02e667433700b98fd0cbc02e4ee432700b99ad0c5c02e66d431300b93b10c3c02e4f1430b00b93bd0c1c02e64242ff00b98f50bec02e4e242f700b99010b7c02e40042c700b98110b0c02e1ab429f00b977d0a4c02e5e1428b00b91610a1c02e5e3427700b953d099c02e54d423b00b953908dc02e54c422b00b9501089c02e528422300b928d075c02e1aa41c300b99c106ac02e67141a300b9889066c02e03586ae0a281aa1b08559008c02e00841432468d1103ac2de3f840b703a80ad01cc0b6050a4ca01c80b615e814300b981202dc02e874899e849a1c226680ae243895202d980e4d194c60929186221980a625802e0669806099802632a8c2102de12604a899a254a1c202b899e874989622180b6050837a06694d66369855050c19a60f8f2a53340b702d819904bc7c602b412300b9fe1047c0f202b411789980ad03dc0067e640af047811602b80f684981424f9411702b955603dc11e00b811684981220c58122093a126075812102bc02e04880ae05a8c02047a1060628c3a80480f6647848654140f700b811e02b9896849812205a8c02841818a30ea01204b86da17080f6008412f047a012554811e804a12606840af047a01202b812e48740af047812284980ae08a91cd02bc222047a1260a480ae048822605c918902bc12204781c202b422b095938d089c122125811e095812e0b1a1264d2412f04b811d088e1d204741d70948019070cc020488256047805206241a305093e1063c02e1a986c502bc05202b4143093812104bc122849a0120c94123047a01200ba1264eb9526092899e47a88ae65d811600b8122659952684993ae65e80262f8412300b952684993ae6258339047d91600b812207d954a0479a0a65c824e4f682524858f2a33e9a05048c02e65c811e682904209097963b884e9047d54a00b811e485997204898a2681412300b997267d802e65c811e4859042608865e1509899047c02e65c8252552406b00b8069045c2d2008410700ba40903fc62a1689f4103ec92e05c40e309b8276028406301884e201883f2034e07602840630cc802e0348062393902e03880fa2e28b820708a56110874e03f40fb00b80620d740e300b80d20188e4e40b82fe0cd8b820708a56110874e08e406300b806203880fa662999e04182f6376410700b81f654d802e4ef81fa40b8a8e0c38c26191a14e5e140fb00b902e04140e300b806267080d285b802e1d29536662902e2a38aee0a1830e66b8c2619186a239c93be04881fa36b8f463299872929406300b902e03495b288b81662a3851e110812e1518061034c02e07d833203899c265c8a2e662855240b80d24ce80fa66b8b860418aba2a3832a0a188b2667978628694020ed9e2a3659e9e38283f62cf410700b830612440fb00b9972) (ReplayFast.packedGroup 6 0x3ac24a027c09e8498049027c06a01282fa804808e4e9928a636939101ac06a0084087021989d012d51601282520bd404b012809e03a404b0bd804240280ea258804a61f85de89880ba01140eb02380e9012c12601280e1049d516149961600180225fd976e00c90a256c9955027c2f6001812661f8016042814e027939e17b80321b1414f005810a04995160bd857e62085ee06341270bd80421768962021a261027c24e1638022545a01254780de542809e68889a2544a4b205f409f804951e2e6893e07f8122027950e26185922ae910254840df0499a2226887fe05f804e03741431cf80d904fc2ea20b400b078800904ac1d200240d70358009034c0d200240b702d8009049c89a00241232218009046c1c6002410f22b8009042c21200240bf02f800903fc15200240bb02e800903cc1be002404b012800903bc00610640c717b80c503ac00614f40130058011039c01613540df1d8873902bc7ce02b40db1f080ad035c87e02b40d303b80ad032c0ca02b40cf03780ad030c94602b40ab1d480ad025c95a02b405f017809500ec05e10e402300e8016002802207d403b14e816a00e40a70058491028c0ae8078009027c0ae2298009023c0161384087039800901ac0160904057094824a01b402f003801d00ac11a769401781d83ba00583f281d8fe200b8056072802a01a808601082f5021c63218b82c501ac0160fca07601580a203a84f2079a0320ef832292b85d611940570fca07600580ea0c0403b002833e042824a08e402f0fc801681d80ea0c082d20b0803600e401700b8056005a2d20c04017015801602b802e00288662a981f5015c01602b802e002885e0158406094955d015c01602b802e002885e219a12600280560d383ad00bc02e01284de00580ae20f851a0ef806a846939600781e6023885a035406b137852e02b883e0e2a09e29c82d211d8e4a0664017027883e0058e36021401701a8015027c01600bc83e00b806b0fc80a1005c016002883e01a809e1458269027c016002a01e00183f2077406b01280da03084de007401705a830284483c2005861a096401705a83c20c0a11201a825a03c801600a40870f083660da87c5019cca682f8c123038aba240973a0914057002a1262678086019805201580660948009019c066844899a25080ae002a1268b6809e029824a0db40a7002813e5b68d9a362824a0cb871a2608da606587ed027c0ae002822208d80ce0d740672678086804a1268b48065021cb52440406705d80523ec406359295fe59740070188242018809e00186320cc82f5017c006018805e0588062019805e4028ee20b240670178006018806605882f5019c05e001862e03f405f0908061016c95e02b404b01280360a982c213284ba0ac403700d83fa0b9404b0038ee1010d882545403706d82ce0b9402f1ff802e38d83ee078402f09b804211d82ad00ac12681d80a600b803671a816e00281d281d83f202982ca049802e00d9c6a05b9d22043805a06283be0b8802a0df83520199d0208684223cc8c5e8218c8667b9f2e05389f27638802376402b06282ca0efa0760fc80a6049802e00d9c6a05b800a748802a760815a098877e74080ae0d28892229a1de0198a4e147821a021932d00dc3f206282ca067818a00d87de000a1d2804804900dc2ca029812600ba07643f816e00283ce00a9e7627b8f220b68fe2016812a06280367988fc631880aa1d881220df8002226816500dc16e08694823cc402f0b29bfa029818a049802a81d8f220ef83020b8816a071801a3f8835200b837e0c7806608680360f381820179e7605c822d00ddd2200d9d01017c28e0f3818279d817201787e632740a7062802a0b280a66ed80d26ac8141034c2ca0299bb600a818a034814300681c60c040d3049a0766f39bf20bb805e0b29bfa700802a0628f2200b9c5227f84260af8ce231a83be0c0837e05a9f1a70d402f147802e280a0ee37640a7034812600a9c4681d9bce0628f220b2800a069818605082e201689ee02b877e713a1e20df9bf270d821a0298c5e318a0863309f2e0a59c521438a8e280827a70c418781d802a711818a04981861d8877e713965205987ae02841870618009069e1ce002419f0b883bd062c02a0b28b6e2da8019061c0ae050c8a6000412b043811272441270fca07604940d304d8b6100ac14200a80d207b812a1cd40d306180d100ac02a0c082c9061c14200a82ca90187224fa4143050804e1ce418377083ce6fc414305087fa8884143264800100ac2ca2a9802a1cb83f259182a2844800500acb6e2da802a0ad80061269c567e99b7e1e0819e02b800a061894613281421f3417b1f280ad05cde761de9e79059c52e29e412b8078001048de7e1df9e7500ac02a02b8122001849a6df87827e94123841812900ac7620068b0a048816a0a984ca84182aa001849a7649b7e00a9e1d048c992048412b0978009048c00a0019b7e06c9fa500ac9ea00a837503fd95230d9955)) (q (ReplayFast.packedGroup 6 0xd58165030c036031809a7e99c5e0309fd200583ee0f99daa7a889ee04481560a640c302b8126026812a03f81320a340af023803602b81de031809a26780067f6821e0b381c6005810a0b0835634b40af0ba80e202b812e01680c203440e3031809a03c813d031c0be026c25200d4093093803501bc03609482564a8403701ba01201b803606a80920fd8309024c08e0a482ba099803606a806e07e82b20d5833901dc08e05182a5010c0d6010813e03c805101bc08e01b80e206f81de031809a02480360618076141899e6959102266a1d204888222ae8c1e244803204681ce11380fa00f901e076411b0238e0e0a0824a0cb40e3024832a06140c7026a12605f406f026817e031809a849806e09280b602440c70268092001a1260c3824a02d409b061a1d202482760ca80b6038809a0318235038e12608840c702381be077a21502dc1222674093061803601d9102874816e2e340770098075022c37a023407f08281e601680b608f807e00381ea00780e202a83aa050811a93c403700d808a0c2808a300805600d811d022c1ea056816a849813a061808e84983c60749ffa02480c6037808a071a21504ee1260568c020158022068a17a19e8266398820232d824604e829105ae1260c9415b05aa12607a832605aa126061816a84981ea00381e600780ba09980220a3815905acc0201580360c2811f804806d019c10e05e4057047800500dc08e0858c0200d816a009817600881822ff88ca26082f606282760dc86860ca95fe36b80660158121062c08e300816a009803605d818226088ca0088bfe0bd83d22e5835e0a78329060c08e0c583d208d41770238c0205a802600d81c20c98b9696082c505ae01200d8326085802209981f2034803e05d815b02380060b7833a0568dae57f82e1056c00682f828a0a4403700d815a8048175056e1d206140370238c02003843e00882c200d8b8a009815a06180a2048818208983d20a1415b3008026053816a0589fc9023c08e07d808e056823a84980a200881b607e899e048825a0b48189056c08e083808e84981f5052c05a050408f023822a052a01208b414b023822a84981ae06585c209580a200881be0528153267910220f8aba0ab414b09a8152041cbfe052408f093808e041825e0238016098800609481ea0908022067865218a982e16a82be05681ba06385d6042819a7af4107093808e09881ee094819e008804602e9ffa1b4810607f81d60d6408f849808e8048219023e126084808e06c825202882f2008408f06580a62ae8252028899e06f808e20f9fae1b582ad0b8c096010420f06d824a08e41170358115039c0e60c6411f804802501fc05a047807d072c0a62ae81c9056c1fe849820d054c6560b8826901ac15a01a40eb0548069027c09e01a408f03a8069015c08e015417301a808e05c41430238141018c08e0184027009806903bc08e03b416f05b80690bdc7d601a407b01e80690bcd25201a405f023805d0bbc08e111403b023803901dc08e01d406f023806d0b9c53601a414b05280690b8c08e0fa42df30280690b6c38e01a416b05a80690b4d65601a42cf63680690b2cb3601a42bf16f80690adc61e01a42b385380690abde2e01a416705980690aae4b201a42a73b080690a8ceba01a429f1bd80690a5e53201a40b302c80690a3c08e888428b3e58069058c16201a427b125806909bcac201a426b0239569098c08e4fc425f0239a39096c08e0ed4243023852108ec08e0ec422f023956508ac08e557421b02393f9084c08e3b7420f023937107fc08e62a41f702383a507bc08e41241e32118069077c85a01a41d32188069073cb3e01a41cb2d08069071ca3601a41bf28b806906ec08e59241b7023831106cc08e4ff41af0239295069cac601a419f0239835066c47201a419730f8069063c08e5e8418b023829d055c62a00840bf05580e200280be0e8405301480e1061c17e0994183064835e06e837105fc08e00183a606e81c105dc24a099415b2c28159054cb0a054409f2c2809d03acb0a03a41732c2a37905bcb0a5bb416b2c283e1059cb0a7a441632c28afd056e33e10441532808dd9053c75a03f882d04cc00e10f41270238f91004c0122bb80a502fc0be002410f02384f903ae01281e8f79037c0ce032801d034c04e07c409f2808411014c0d2002404b05f89a1010c2ea03580d9008c04a80480520278132014809e08580420378022014809e095810d037c09e014824e012805230f809e023950a095a1d2028861e5444053014830603780ea08a81ba02382fd03ac0ea0cd800608a8bbe027808e30882fe2ae899a267817e1dc8362092812103ae1d200140df01482de00c820d014c04a01483060498022009822a03a822a06e80de0bf4127027822a092810d014c09e053800600980220148125043c10e267414f027804a0538256027813203780a2014802202785c22e5824e840950a378a4b211495125438122688414f02781270939521) (ReplayFast.packedGroup 5 0x4a6804e00592aa0018ebe0298aba4a880263828e123658de202788ee23e80362f54027003800a3af80a62ae80164aa800607282ca01480a1004c00a00380164aa80063af80264ab80124a780ca0ca92a1009c00a00380164aa8b960258e5a37892a2002800e00592aa001832a06f89362f34017804800a00392a1001c00e002801e001a0124aa400f002a12600894da00f8001002c02600b803a002835604381ea03b800e01b8022017803e03d400f002801a02680d5002c03a034800a3ed97ca5eb896207aa22e5ed8aba03980ea28580ce0378065002c03a034802202681ea003804607982060028172016807e02aa46e00c86d263780da017400b005820602e800a04a810a04d8082052a47200a800659c9a6207181a602b403b96a803a0b9816200182c27f2403b008803a07a97b696a82c2026801a04380d601b8062139403b006810e07aa5aa00e9a7a00882c202680d601b9866018c03e7de403b008826e00681ea20f8006026828a0358e563978a4a385800e079807a0308462018808603b402f009803a4cb802e01d94060d5942e0b08b8a505809a005826e006810e20f802a00180d6023806e4b6810a7ba4077009932e00a800601d408f071807a3828e1e82f8d8230588fa038402784980d2009a0123bc80a62ae80f2026899e874812250780ce503402703ca012034a12600982ee4cd809a849802202380b650340f302680a1023c19202340371698035038c2da02340db0d68035034c08e0b38035033d37e02340cb0ad808d031c2aa02340c357f808d02fc2a202340b30a5803502bc0b2023409f394808d025d93200d406f1c6808d01ac5c200d405309e8035013c1e2023404b077808d010c25600d403f18a803500bc66600d402b0668035007c19600d401b00a801e006804a01b402b00782ea016802a03680ce032802d00ac1ea0a3401f00a801e84980ae536402b023801a00781d200da12600181567e9401f00680ae01b8036095808e00da09e4aa81960ad9a224a7401b043801e0068016042802a03c804204b81160258f6d00ac01a04f401f014801b02f806a00680c2027401b030803601a80ae053a15a00583ee00a8ef6008801e00f804e511862a006402b02381de071827e00a823200f810101ac83202b80f203f882a1d58069030c016042406b023803607780160fb83e604282d601a827e5108d6e008862a511406b246890a01a40af023809a267800603081de02b80c60458016350810a))))) (q (q (ReplayFast.packedGroup 2 0x2c0060248006000800a028804a008801201a81be0318152005958a68894e6048803e55e80b252e40170578105004c002002a012028899e8748122561808a55d400f0248005002c0420014003008800200f8071001c022002800e00592aa004929a00192ae02f82724a84007002800e) (ReplayFast.packedGroup 1 0x280560008006003801a0108121003c002004800a003801e8048f420298aba55d80ce152401309c8001)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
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
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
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
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3795:=zb 51 2 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3826:=zb 55 0 (by decide)
  have Z3827:=zb 55 1 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3831:=zb 55 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3858:=zb 59 0 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3860:=zb 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3862:=zb 59 3 (by decide)
  have Z3863:=zb 59 4 (by decide)
  have Z3864:=zb 59 5 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z3889:=zb 63 2 (by decide)
  have Z3974:=zp true [7,11] [16] 1 0 (by decide)
  have Z3976:=zp true [7,11] [32] 0 1 (by decide)
  have Z3982:=zp true [7,14] [16] 1 0 (by decide)
  have Z3984:=zp true [7,14] [32] 0 1 (by decide)
  have Z3996:=zp true [7,22] [32] 0 1 (by decide)
  have Z3998:=zp true [7,25] [16] 1 0 (by decide)
  have Z4002:=zp true [7,26] [16] 1 0 (by decide)
  have Z4006:=zp true [7,28] [16] 1 0 (by decide)
  have Z4010:=zp true [7,31] [16] 1 0 (by decide)
  have Z4012:=zp true [7,31] [32] 0 1 (by decide)
  have Z4018:=zp true [7,37] [16] 1 0 (by decide)
  have Z4020:=zp true [7,37] [32] 0 1 (by decide)
  have Z4026:=zp true [7,41] [16] 1 0 (by decide)
  have Z4028:=zp true [7,41] [32] 0 1 (by decide)
  have Z4030:=zp true [7,47] [16] 1 0 (by decide)
  have Z4032:=zp true [7,47] [32] 0 1 (by decide)
  have Z4034:=zp true [7,55] [16] 1 0 (by decide)
  have Z4036:=zp true [7,55] [32] 0 1 (by decide)
  have Z4038:=zp true [7,59] [16] 1 0 (by decide)
  have Z4040:=zp true [7,59] [32] 0 1 (by decide)
  have Z4054:=zp true [11,14] [16] 1 0 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4062:=zp true [11,21] [16] 1 0 (by decide)
  have Z4064:=zp true [11,21] [32] 0 1 (by decide)
  have Z4068:=zp true [11,22] [32] 0 1 (by decide)
  have Z4070:=zp true [11,25] [16] 1 0 (by decide)
  have Z4080:=zp true [11,28] [32] 0 1 (by decide)
  have Z4084:=zp true [11,31] [32] 0 1 (by decide)
  have Z4090:=zp true [11,37] [16] 1 0 (by decide)
  have Z4096:=zp true [11,38] [32] 0 1 (by decide)
  have Z4102:=zp true [11,47] [16] 1 0 (by decide)
  have Z4104:=zp true [11,47] [32] 0 1 (by decide)
  have Z4108:=zp true [11,55] [32] 0 1 (by decide)
  have Z4110:=zp true [11,59] [16] 1 0 (by decide)
  have Z4190:=zp true [14,19] [16] 1 0 (by decide)
  have Z4192:=zp true [14,19] [32] 0 1 (by decide)
  have Z4194:=zp true [14,21] [16] 1 0 (by decide)
  have Z4196:=zp true [14,21] [32] 0 1 (by decide)
  have Z4200:=zp true [14,22] [32] 0 1 (by decide)
  have Z4202:=zp true [14,25] [16] 1 0 (by decide)
  have Z4204:=zp true [14,25] [32] 0 1 (by decide)
  have Z4206:=zp true [14,26] [16] 1 0 (by decide)
  have Z4208:=zp true [14,26] [32] 0 1 (by decide)
  have Z4210:=zp true [14,28] [16] 1 0 (by decide)
  have Z4212:=zp true [14,28] [32] 0 1 (by decide)
  have Z4216:=zp true [14,31] [32] 0 1 (by decide)
  have Z4220:=zp true [14,35] [32] 0 1 (by decide)
  have Z4224:=zp true [14,37] [32] 0 1 (by decide)
  have Z4228:=zp true [14,38] [32] 0 1 (by decide)
  have Z4232:=zp true [14,41] [32] 0 1 (by decide)
  have Z4234:=zp true [14,47] [16] 1 0 (by decide)
  have Z4236:=zp true [14,47] [32] 0 1 (by decide)
  have Z4240:=zp true [14,55] [32] 0 1 (by decide)
  have Z4242:=zp true [14,59] [16] 1 0 (by decide)
  have Z4244:=zp true [14,59] [32] 0 1 (by decide)
  have Z4252:=zp true [14,62] [32] 0 1 (by decide)
  have Z4256:=zp true [19,21] [32] 0 1 (by decide)
  have Z4262:=zp true [19,25] [16] 1 0 (by decide)
  have Z4266:=zp true [19,26] [16] 1 0 (by decide)
  have Z4270:=zp true [19,28] [16] 1 0 (by decide)
  have Z4294:=zp true [19,47] [16] 1 0 (by decide)
  have Z4296:=zp true [19,47] [32] 0 1 (by decide)
  have Z4300:=zp true [19,55] [32] 0 1 (by decide)
  have Z4314:=zp true [21,22] [16] 1 0 (by decide)
  have Z4318:=zp true [21,25] [16] 1 0 (by decide)
  have Z4322:=zp true [21,26] [16] 1 0 (by decide)
  have Z4324:=zp true [21,26] [32] 0 1 (by decide)
  have Z4326:=zp true [21,28] [16] 1 0 (by decide)
  have Z4328:=zp true [21,28] [32] 0 1 (by decide)
  have Z4334:=zp true [21,35] [16] 1 0 (by decide)
  have Z4349:=zp true [21,47] [16] 0 0 (by decide)
  have Z4350:=zp true [21,47] [16] 1 0 (by decide)
  have Z4352:=zp true [21,47] [32] 0 1 (by decide)
  have Z4354:=zp true [21,55] [16] 1 0 (by decide)
  have Z4358:=zp true [21,59] [16] 1 0 (by decide)
  have Z4370:=zp true [22,25] [16] 1 0 (by decide)
  have Z4372:=zp true [22,25] [32] 0 1 (by decide)
  have Z4374:=zp true [22,26] [16] 1 0 (by decide)
  have Z4378:=zp true [22,28] [16] 1 0 (by decide)
  have Z4388:=zp true [22,35] [32] 0 1 (by decide)
  have Z4392:=zp true [22,37] [32] 0 1 (by decide)
  have Z4400:=zp true [22,41] [32] 0 1 (by decide)
  have Z4402:=zp true [22,47] [16] 1 0 (by decide)
  have Z4404:=zp true [22,47] [32] 0 1 (by decide)
  have Z4406:=zp true [22,55] [16] 1 0 (by decide)
  have Z4408:=zp true [22,55] [32] 0 1 (by decide)
  have Z4412:=zp true [22,59] [32] 0 1 (by decide)
  have Z4420:=zp true [22,62] [32] 0 1 (by decide)
  have Z4422:=zp true [25,26] [16] 1 0 (by decide)
  have Z4424:=zp true [25,26] [32] 0 1 (by decide)
  have Z4426:=zp true [25,28] [16] 1 0 (by decide)
  have Z4450:=zp true [25,47] [16] 1 0 (by decide)
  have Z4452:=zp true [25,47] [32] 0 1 (by decide)
  intro h16 h48 h70 h78 h79 h87 h90 h94 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u77 := (R (R (R (R u78 (R (zl 13 1 [12,15,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R (zl 13 1 [15,9,5,29,45] (by decide)) u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 (zu 44 1 [46,12] (by decide)) 77) 109)
  have u105 := (R u109 (R u77 (zu 44 1 [40,12] (by decide)) 77) 109)
  have u101 := (R u109 (R u77 (zu 44 1 [36,12] (by decide)) 77) 109)
  have u125 := (R u109 (R u77 (zu 44 1 [60,12] (by decide)) 77) 109)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u125 125) 126) u128 128)
  have u73 := (R u77 (R u74 (R u65 (zu 8 1 [9,12,0] (by decide)) 65) 74) 77)
  have u10 := (R u74 (m.sepC 9 (by decide)) 74)
  have u13 := (R u77 (m.sepC 12 (by decide)) 77)
  have u69 := (R u109 (R u78 (R u77 (zu 12 1 [13,4,44] (by decide)) 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 (zu 12 1 [13,28,44] (by decide)) 77) 78) 109)
  have u114 := (R u122 (R u118 (R u113 (zu 49 1 [48,53,57] (by decide)) 113) 118) 122)
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32564 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1152,(zp true [11,38,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1996,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1996,Z1996⟩,⟨Z3211,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z191,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z191,Z191⟩,⟨(R (R Z1304 u73 73) u90 90),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3545,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1465 u90 90),(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [35,47,55] [] 0 0 (by decide)) u48 48),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3823,(zp false [18,27,51] [] 0 0 (by decide)),Z3823,Z3823⟩⟩,⟨⟨Z997,(zp true [11,21,38] [] 0 0 (by decide)),Z997,Z997⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp true [21,37,55] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R Z2838 u87 87),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R Z4196 u79 79),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R Z4196 u79 79),(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [35,47] [16] 1 0 (by decide)) u48 48),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1168,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u79 79) u87 87),Z1168,Z1168⟩,⟨Z2050,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u90 90),Z2050,Z2050⟩,⟨(R (R Z3287 u48 48) u62 62),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R (R Z3287 u48 48) u62 62),(R (R Z3287 u48 48) u62 62)⟩⟩,⟨⟨Z310,(zp true [7,21,38] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1391,(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),Z1391,Z1391⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3608,(zp false [17,23,30] [] 0 0 (by decide)),Z3608,Z3608⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [7,38,47] [] 0 0 (by decide)) u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [19,35,59] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2650,(zp true [37,55,59] [] 0 0 (by decide)),Z2650,Z2650⟩,⟨Z3866,(zp false [20,23,30] [] 0 0 (by decide)),Z3866,Z3866⟩⟩,⟨⟨Z1018,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1018,Z1018⟩,⟨Z1784,(zp true [21,59,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2864 u54 54),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨(R Z4242 u79 79),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z4242 u79 79),(R Z4242 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1215,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1215,Z1215⟩,⟨Z2083,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z2083,Z2083⟩,⟨Z3380,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z359,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z359,Z359⟩,⟨Z1416,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1416,Z1416⟩,⟨bk45.2.1.2.2.1,(zp true [31,37,38] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3658,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3658,Z3658⟩⟩,⟨⟨Z894,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u79 79) u87 87),Z894,Z894⟩,⟨Z1587,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1587,Z1587⟩,⟨(R Z2680 u114 114),(zp true [41,55,62] [] 0 0 (by decide)),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨(R Z3998 u90 90),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z3998 u90 90),(R Z3998 u90 90)⟩⟩,⟨⟨Z1034,(zp true [11,26,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1856,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨(R u126 (R u122 Z2973 122) 126),(zp false [3,30,33] [] 0 0 (by decide)),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩,⟨Z4334,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z4334,Z4334⟩⟩⟩,⟨⟨⟨Z174,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u79 79) u90 90),Z174,Z174⟩,⟨Z1244,(R (R (R (zp true [14,25,28] [] 0 0 (by decide)) u79 79) u90 90) u93 93),Z1244,Z1244⟩,⟨Z2100,(zp true [26,38,59] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z3489,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z386,(zp true [7,26,59] [] 0 0 (by decide)),Z386,Z386⟩,⟨Z1432,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1432,Z1432⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u48 48),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3718,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3718,Z3718⟩⟩,⟨⟨Z960,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z960,Z960⟩,⟨Z1629,(zp true [21,31,35] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨Z2796,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩,⟨(R Z4056 u79 79),(zp false [23,27,30] [] 0 0 (by decide)),(R Z4056 u79 79),(R Z4056 u79 79)⟩⟩,⟨⟨Z1097,(zp true [11,31,55] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1885,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,⟨(R Z4408 u87 87),(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),(R Z4408 u87 87),(R Z4408 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1156,(zp true [11,38,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2020,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u90 90),Z2020,Z2020⟩,⟨Z3235,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z3235,Z3235⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,19,38] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1312,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z1312,Z1312⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3553,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),Z3553,Z3553⟩⟩,⟨⟨(R (R Z559 u73 73) u79 79),(zp true [7,35,41] [] 0 0 (by decide)),(R (R Z559 u73 73) u79 79),(R (R Z559 u73 73) u79 79)⟩,⟨Z1473,(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),Z1473,Z1473⟩,⟨bk113.2.1.1.2.2.1,(zp true [35,55,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3828,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3828,Z3828⟩⟩,⟨⟨Z1001,(zp true [11,21,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2846,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2846,Z2846⟩,⟨(R Z4206 u79 79),(R (zp false [24,27,63] [] 0 0 (by decide)) u128 128),(R Z4206 u79 79),(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1202,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u79 79),Z1202,Z1202⟩,⟨Z2056,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z2056,Z2056⟩,⟨Z3335,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z333,(zp true [7,21,59] [] 0 0 (by decide)),Z333,Z333⟩,⟨Z1395,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1395,Z1395⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3616,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1575,(zp true [19,37,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2659,(zp true [38,41,55] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3881,(zp false [20,24,27] [] 0 0 (by decide)),Z3881,Z3881⟩⟩,⟨⟨Z1022,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1022,Z1022⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 Z2869 118),(zp false [3,24,39] [] 0 0 (by decide)),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨(R Z4262 u90 90),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(zp true [7,11,31] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1220,(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),Z1220,Z1220⟩,⟨Z2088,(zp true [26,31,62] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z3432,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z363,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z363,Z363⟩,⟨Z1420,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u79 79),Z1420,Z1420⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp true [31,37,59] [] 0 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3677,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3677,Z3677⟩⟩,⟨⟨Z906,(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),Z906,Z906⟩,⟨Z1591,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp true [47,59,62] [] 0 0 (by decide)) u48 48),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩,⟨Z4012,(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),Z4012,Z4012⟩⟩,⟨⟨Z1039,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1039,Z1039⟩,⟨Z1863,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨Z2999,(zp false [3,33,51] [] 0 0 (by decide)),Z2999,Z2999⟩,⟨Z4354,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z4354,Z4354⟩⟩⟩,⟨⟨⟨Z178,(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),Z178,Z178⟩,⟨(R Z1248 u87 87),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u79 79) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2176 u58 58),(zp true [26,41,59] [] 0 0 (by decide)),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3496,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1446,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1446,Z1446⟩,⟨bk113.1.1.2.2.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3724,(zp false [18,23,24] [] 0 0 (by decide)),Z3724,Z3724⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,19,38] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1636,(R (zp true [21,31,47] [] 0 0 (by decide)) u48 48),Z1636,Z1636⟩,⟨Z2810,(zp false [3,17,20] [] 0 0 (by decide)),Z2810,Z2810⟩,⟨(R Z4070 u90 90),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z4070 u90 90),(R Z4070 u90 90)⟩⟩,⟨⟨Z1103,(zp true [11,35,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1889,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨(R Z3074 u58 58),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z3074 u58 58),(R Z3074 u58 58)⟩,⟨(R Z4424 u90 90),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),(R Z4424 u90 90),(R Z4424 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(zp true [31,37] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z1160,(zp true [11,41,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2032,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u90 90),Z2032,Z2032⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(zp true [7,19,59] [] 0 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1333 u10 10) u58 58),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3574,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩,⟨⟨(R Z589 u10 10),(zp true [7,35,62] [] 0 0 (by decide)),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1490 u13 13),(R (zp true [19,31,47] [] 0 0 (by decide)) u48 48),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨bk113.2.1.1.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3854,(zp false [18,30,33] [] 0 0 (by decide)),Z3854,Z3854⟩⟩,⟨⟨Z1005,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1005,Z1005⟩,⟨Z1768,(zp true [21,41,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2850,(zp false [3,20,30] [] 0 0 (by decide)),Z2850,Z2850⟩,⟨(R Z4216 u79 79),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z4216 u79 79),(R Z4216 u79 79)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [47,55] [32] 0 1 (by decide)) u48 48),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1206,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),Z1206,Z1206⟩,⟨Z2065,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u90 90),Z2065,Z2065⟩,⟨Z3352,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u70 70) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1408,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),Z1408,Z1408⟩,⟨bk107.2.2.1.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3633,(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,47,55] [] 0 0 (by decide)) u48 48),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1579,(zp true [19,41,55] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨Z2671,(R (zp true [38,47,59] [] 0 0 (by decide)) u48 48),Z2671,Z2671⟩,⟨Z3885,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3885,Z3885⟩⟩,⟨⟨Z1026,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1026,Z1026⟩,⟨Z1837,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87),Z1837,Z1837⟩,⟨Z2876,(zp false [3,27,51] [] 0 0 (by decide)),Z2876,Z2876⟩,⟨(R Z4296 u48 48),(zp false [27,33,51] [] 0 0 (by decide)),(R Z4296 u48 48),(R Z4296 u48 48)⟩⟩⟩,⟨⟨⟨Z161,(zp true [7,11,41] [] 0 0 (by decide)),Z161,Z161⟩,⟨Z1224,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u79 79) u87 87),Z1224,Z1224⟩,⟨Z2092,(zp true [26,35,59] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z3439,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1424,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1424,Z1424⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(zp true [31,38,55] [] 0 0 (by decide)),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3684,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,⟨Z4028,(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),Z4028,Z4028⟩⟩,⟨⟨Z1057,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1057,Z1057⟩,⟨Z1875,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87),Z1875,Z1875⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,⟨(R Z4374 u87 87),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z4374 u87 87),(R Z4374 u87 87)⟩⟩⟩,⟨⟨⟨Z183,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u79 79),Z183,Z183⟩,⟨(R Z1252 u87 87),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u122 (R u74 Z2197 74) 122),(R (zp true [26,47,62] [] 0 0 (by decide)) u48 48),(R u122 (R u74 Z2197 74) 122),(R u122 (R u74 Z2197 74) 122)⟩,⟨Z3505,(zp false [6,33,39] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1456,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1456,Z1456⟩,⟨(R (R u113 Z2521 113) u114 114),(zp true [35,37,55] [] 0 0 (by decide)),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3756,(zp false [18,23,39] [] 0 0 (by decide)),Z3756,Z3756⟩⟩,⟨⟨Z989,(zp true [11,19,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u16 Z1641 16),(zp true [21,35,41] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2819,(zp false [3,17,30] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨Z4096,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z4096,Z4096⟩⟩,⟨⟨Z1112,(zp true [11,35,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1944,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1944,Z1944⟩,⟨(R Z3078 u58 58),(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),(R Z3078 u58 58),(R Z3078 u58 58)⟩,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [31,47] [32] 0 1 (by decide)) u48 48),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1164,(zp true [11,55,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z2046 u101 101) u111 111),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z3269,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z3269,Z3269⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,21,26] [] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1383,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3589,(zp false [17,20,54] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨(R u74 Z605 74),(zp true [7,37,55] [] 0 0 (by decide)),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1524,(zp true [19,35,38] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨Z2646,(zp true [37,41,62] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3861,(R (zp false [18,54,63] [] 0 0 (by decide)) u128 128),Z3861,Z3861⟩⟩,⟨⟨Z1009,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨Z1779,(R (zp true [21,47,59] [] 0 0 (by decide)) u48 48),Z1779,Z1779⟩,⟨Z2860,(zp false [3,23,27] [] 0 0 (by decide)),Z2860,Z2860⟩,⟨(R Z4232 u79 79),(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),(R Z4232 u79 79),(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [47,62] [32] 0 1 (by decide)) u48 48),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1210,(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),Z1210,Z1210⟩,⟨Z2079,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z2079,Z2079⟩,⟨Z3372,(zp false [6,17,39] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1412,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1412,Z1412⟩,⟨bk45.1.2.2.1.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u48 48),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3652,(zp false [17,27,51] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,55,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1583,(R (zp true [19,47,59] [] 0 0 (by decide)) u48 48),Z1583,Z1583⟩,⟨(R Z2675 u114 114),(R (zp true [41,47,55] [] 0 0 (by decide)) u48 48),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3976,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3976,Z3976⟩⟩,⟨⟨Z1030,(zp true [11,26,37] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1847,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),Z1847,Z1847⟩,⟨Z2885,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩,⟨Z4322,(zp false [27,51,54] [] 0 0 (by decide)),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z166,(zp true [7,11,62] [] 0 0 (by decide)),Z166,Z166⟩,⟨Z1239,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),Z1239,Z1239⟩,⟨Z2096,(zp true [26,37,59] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z3464,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,26,37] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1428,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z1428,Z1428⟩,⟨bk49.1.1.2.2.2.2,(zp true [31,41,55] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3708,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z3708,Z3708⟩⟩,⟨⟨(R (R Z934 u90 90) u114 114),(zp true [11,19,21] [] 0 0 (by decide)),(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨(R (R Z1623 u79 79) u87 87),(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,⟨Z4036,(zp false [23,24,30] [] 0 0 (by decide)),Z4036,Z4036⟩⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(zp true [11,31,37] [] 0 0 (by decide)),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨Z1880,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1880,Z1880⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,⟨(R Z4400 u87 87),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z4400 u87 87),(R Z4400 u87 87)⟩⟩⟩,⟨⟨⟨Z187,(zp true [7,19,21] [] 0 0 (by decide)),Z187,Z187⟩,⟨Z1261,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u79 79),Z1261,Z1261⟩,⟨bk43.2.1.1.1.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3519,(zp false [17,18,20] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R (R u74 (R Z509 u73 73) 74) u90 90),(zp true [7,31,38] [] 0 0 (by decide)),(R (R u74 (R Z509 u73 73) 74) u90 90),(R (R u74 (R Z509 u73 73) 74) u90 90)⟩,⟨(R Z1460 u90 90),(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2575,(zp true [35,38,59] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3794,(zp false [18,24,51] [] 0 0 (by decide)),Z3794,Z3794⟩⟩,⟨⟨Z993,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z993,Z993⟩,⟨(R u16 Z1645 16),(zp true [21,35,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2834,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),Z2834,Z2834⟩,⟨Z4110,(zp false [23,30,54] [] 0 0 (by decide)),Z4110,Z4110⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (zp true [11,37,47] [] 0 0 (by decide)) u48 48),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1967 u54 54),(R (R (zp true [25,28,41] [] 0 0 (by decide)) u90 90) u93 93),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u122 Z3094 122),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u122 Z3094 122),(R u122 Z3094 122)⟩,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1153,(R (zp true [11,38,47] [] 0 0 (by decide)) u48 48),Z1153,Z1153⟩,⟨Z2006,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z2006,Z2006⟩,⟨Z3220,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3220,Z3220⟩⟩,⟨⟨Z192,(zp true [7,19,31] [] 0 0 (by decide)),Z192,Z192⟩,⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u43 Z2225 43),(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3546,(zp false [17,18,30] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,31,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1467,(zp true [19,26,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.2.1.2.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u48 48),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3825,(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),Z3825,Z3825⟩⟩,⟨⟨Z998,(zp true [11,21,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp true [21,37,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R Z2839 u87 87),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R (R Z4200 u79 79) u87 87),(zp false [24,27,30] [] 0 0 (by decide)),(R (R Z4200 u79 79) u87 87),(R (R Z4200 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1172,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u79 79) u90 90),Z1172,Z1172⟩,⟨Z2052,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z2052,Z2052⟩,⟨Z3318,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z320,(zp true [7,21,41] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1392,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1392,Z1392⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3613,(zp false [17,23,39] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨(R Z750 u13 13),(zp true [7,38,55] [] 0 0 (by decide)),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1572,(zp true [19,35,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨Z2651,(zp true [37,55,62] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3868,(zp false [20,23,39] [] 0 0 (by decide)),Z3868,Z3868⟩⟩,⟨⟨Z1019,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1019,Z1019⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2865,(zp false [3,23,54] [] 0 0 (by decide)),Z2865,Z2865⟩,⟨(R Z4244 u79 79),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z4244 u79 79),(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1216,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u79 79),Z1216,Z1216⟩,⟨Z2084,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2084,Z2084⟩,⟨Z3382,(R (zp false [6,18,63] [] 0 0 (by decide)) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z360,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z360,Z360⟩,⟨Z1417,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1417,Z1417⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [31,37,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3671,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩,⟨⟨Z897,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u79 79) u90 90),Z897,Z897⟩,⟨Z1588,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨Z2681,(zp true [41,59,62] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z4002,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z4002,Z4002⟩⟩,⟨⟨Z1035,(zp true [11,26,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1858,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87),Z1858,Z1858⟩,⟨(R u126 (R u122 Z2978 122) 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩,⟨(R Z4349 u48 48),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z4349 u48 48),(R Z4349 u48 48)⟩⟩⟩,⟨⟨⟨Z175,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z175,Z175⟩,⟨Z1245,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u79 79) u90 90),Z1245,Z1245⟩,⟨Z2101,(zp true [26,38,62] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨Z3491,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z389,(zp true [7,26,62] [] 0 0 (by decide)),Z389,Z389⟩,⟨Z1433,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk113.1.1.2.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u48 48),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3719,(zp false [18,20,30] [] 0 0 (by decide)),Z3719,Z3719⟩⟩,⟨⟨Z970,(zp true [11,19,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u16 Z1631 16),(zp true [21,31,37] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2797,(zp false [3,6,39] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z4062,(zp false [23,27,33] [] 0 0 (by decide)),Z4062,Z4062⟩⟩,⟨⟨Z1098,(zp true [11,31,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1886,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u87 87),Z1886,Z1886⟩,⟨Z3052,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z3052,Z3052⟩,⟨(R Z4412 u87 87),(R (zp false [30,51,63] [] 0 0 (by decide)) u128 128),(R Z4412 u87 87),(R Z4412 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1157,(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),Z1157,Z1157⟩,⟨Z2021,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨Z3236,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z3236,Z3236⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,19,41] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1318,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u79 79) u93 93),Z1318,Z1318⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3564,(zp false [17,20,23] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨Z565,(R (zp true [7,35,47] [] 0 0 (by decide)) u48 48),Z565,Z565⟩,⟨Z1477,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u93 93),Z1477,Z1477⟩,⟨bk113.2.1.1.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3829,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3829,Z3829⟩⟩,⟨⟨Z1002,(zp true [11,21,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1731,(zp true [21,38,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2847,(zp false [3,20,23] [] 0 0 (by decide)),Z2847,Z2847⟩,⟨(R Z4208 u79 79),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R Z4208 u79 79),(R Z4208 u79 79)⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),Z88,Z88⟩,⟨Z1203,(R (zp true [14,19,55] [] 0 0 (by decide)) u79 79),Z1203,Z1203⟩,⟨Z2059,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z2059,Z2059⟩,⟨Z3337,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(zp true [7,21,62] [] 0 0 (by decide)),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨Z1397,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),Z1397,Z1397⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3617,(zp false [17,24,30] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨(R u16 Z794 16),(zp true [7,41,55] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1576,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1576,Z1576⟩,⟨Z2662,(zp true [38,41,59] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3882,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3882,Z3882⟩⟩,⟨⟨Z1023,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1023,Z1023⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u118 Z2870 118),(zp false [3,24,51] [] 0 0 (by decide)),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z4266,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z4266,Z4266⟩⟩⟩,⟨⟨⟨Z158,(zp true [7,11,35] [] 0 0 (by decide)),Z158,Z158⟩,⟨Z1221,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u79 79) u87 87) u90 90),Z1221,Z1221⟩,⟨Z2089,(zp true [26,35,41] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z3434,(zp false [6,20,30] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1421,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u79 79),Z1421,Z1421⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(zp true [31,37,62] [] 0 0 (by decide)),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3680,(zp false [17,30,39] [] 0 0 (by decide)),Z3680,Z3680⟩⟩,⟨⟨Z907,(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),Z907,Z907⟩,⟨Z1592,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1592,Z1592⟩,⟨bk113.2.2.1.2.2.1,(zp true [55,59,62] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z4018,(zp false [20,33,51] [] 0 0 (by decide)),Z4018,Z4018⟩⟩,⟨⟨Z1040,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1040,Z1040⟩,⟨Z1866,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87),Z1866,Z1866⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,⟨Z4358,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z4358,Z4358⟩⟩⟩,⟨⟨⟨Z179,(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),Z179,Z179⟩,⟨(R Z1249 u87 87),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u79 79) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2177 u10 10),(zp true [26,41,62] [] 0 0 (by decide)),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z3498,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1447,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z1447,Z1447⟩,⟨bk113.1.2.1.1.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3733,(zp false [18,23,27] [] 0 0 (by decide)),Z3733,Z3733⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,19,41] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1637 16),(zp true [21,31,55] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2813,(zp false [3,17,23] [] 0 0 (by decide)),Z2813,Z2813⟩,⟨(R Z4080 u93 93),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z4080 u93 93),(R Z4080 u93 93)⟩⟩,⟨⟨Z1106,(zp true [11,35,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z3075 u58 58),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z3075 u58 58),(R Z3075 u58 58)⟩,⟨(R (R Z4426 u90 90) u93 93),(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),(R (R Z4426 u90 90) u93 93),(R (R Z4426 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [31,38] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1161,(R (zp true [11,47,55] [] 0 0 (by decide)) u48 48),Z1161,Z1161⟩,⟨Z2041,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z2041,Z2041⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z270,(zp true [7,19,62] [] 0 0 (by decide)),Z270,Z270⟩,⟨Z1360,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z1360,Z1360⟩,⟨Z2242,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93),Z2242,Z2242⟩,⟨Z3575,(zp false [17,20,30] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨(R u74 Z593 74),(zp true [7,37,38] [] 0 0 (by decide)),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1492 u13 13),(zp true [19,31,55] [] 0 0 (by decide)),(R Z1492 u13 13),(R Z1492 u13 13)⟩,⟨Z2626,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z2626,Z2626⟩,⟨Z3858,(zp false [18,30,51] [] 0 0 (by decide)),Z3858,Z3858⟩⟩,⟨⟨Z1006,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z1006,Z1006⟩,⟨Z1770,(zp true [21,41,59] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2857,(zp false [3,20,39] [] 0 0 (by decide)),Z2857,Z2857⟩,⟨(R Z4220 u79 79),(zp false [24,30,33] [] 0 0 (by decide)),(R Z4220 u79 79),(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [47,59] [16] 1 0 (by decide)) u48 48),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1207,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),Z1207,Z1207⟩,⟨Z2068,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u90 90),Z2068,Z2068⟩,⟨Z3353,(zp false [6,17,20] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨Z1409,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),Z1409,Z1409⟩,⟨bk45.1.2.2.2.2.2,(zp true [31,35,37] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3635,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,47,59] [] 0 0 (by decide)) u48 48),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1580,(zp true [19,41,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨Z2672,(R (zp true [38,47,62] [] 0 0 (by decide)) u48 48),Z2672,Z2672⟩,⟨Z3886,(zp false [20,27,33] [] 0 0 (by decide)),Z3886,Z3886⟩⟩,⟨⟨Z1027,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1027,Z1027⟩,⟨Z1840,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1840,Z1840⟩,⟨(R u118 Z2878 118),(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z4300,(R (zp false [27,33,63] [] 0 0 (by decide)) u128 128),Z4300,Z4300⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),Z162,Z162⟩,⟨Z1226,(R (R (zp true [14,22,35] [] 0 0 (by decide)) u79 79) u87 87),Z1226,Z1226⟩,⟨Z2093,(zp true [26,35,62] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z3460,(zp false [6,23,30] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1425,(zp true [19,21,35] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk49.1.1.1.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3686,(zp false [17,39,51] [] 0 0 (by decide)),Z3686,Z3686⟩⟩,⟨⟨(R (R Z931 u90 90) u114 114),(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,⟨(R Z4030 u48 48),(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),(R Z4030 u48 48),(R Z4030 u48 48)⟩⟩,⟨⟨Z1063,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1063,Z1063⟩,⟨Z1876,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,⟨(R (R Z4378 u87 87) u93 93),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),(R (R Z4378 u87 87) u93 93),(R (R Z4378 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨Z184,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z184,Z184⟩,⟨Z1253,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),Z1253,Z1253⟩,⟨(R u122 (R u74 Z2201 74) 122),(zp true [26,55,59] [] 0 0 (by decide)),(R u122 (R u74 Z2201 74) 122),(R u122 (R u74 Z2201 74) 122)⟩,⟨Z3506,(zp false [6,33,51] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1457,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1457,Z1457⟩,⟨bk49.1.2.1.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3763,(zp false [18,23,51] [] 0 0 (by decide)),Z3763,Z3763⟩⟩,⟨⟨Z990,(zp true [11,19,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u16 Z1642 16),(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2821,(zp false [3,17,33] [] 0 0 (by decide)),Z2821,Z2821⟩,⟨(R Z4102 u48 48),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z4102 u48 48),(R Z4102 u48 48)⟩⟩,⟨⟨(R u118 Z1125 118),(zp true [11,35,62] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1956,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u90 90),Z1956,Z1956⟩,⟨(R u122 Z3082 122),(R (R (zp false [5,17,63] [] 0 0 (by decide)) u70 70) u128 128),(R u122 Z3082 122),(R u122 Z3082 122)⟩,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zp true [31,55] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1165,(zp true [11,55,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z2047 u111 111),(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3271,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z300,(zp true [7,21,31] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1385,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u79 79),Z1385,Z1385⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3591,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u74 Z606 74),(zp true [7,37,59] [] 0 0 (by decide)),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1530,(zp true [19,35,41] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨Z2647,(R (zp true [37,47,55] [] 0 0 (by decide)) u48 48),Z2647,Z2647⟩,⟨Z3862,(zp false [20,23,24] [] 0 0 (by decide)),Z3862,Z3862⟩⟩,⟨⟨Z1015,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z1015,Z1015⟩,⟨(R Z1780 u114 114),(R (zp true [21,47,62] [] 0 0 (by decide)) u48 48),(R Z1780 u114 114),(R Z1780 u114 114)⟩,⟨(R Z2861 u54 54),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨(R (R Z4234 u48 48) u79 79),(zp false [24,33,51] [] 0 0 (by decide)),(R (R Z4234 u48 48) u79 79),(R (R Z4234 u48 48) u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1211,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1211,Z1211⟩,⟨Z2080,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z2080,Z2080⟩,⟨Z3373,(R (zp false [6,17,63] [] 0 0 (by decide)) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z356,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z356,Z356⟩,⟨Z1413,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z1413,Z1413⟩,⟨bk45.1.2.2.1.2.1,(zp true [31,35,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3653,(zp false [17,27,54] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,59,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1584,(R (zp true [19,47,62] [] 0 0 (by decide)) u48 48),Z1584,Z1584⟩,⟨(R Z2676 u114 114),(R (zp true [41,47,59] [] 0 0 (by decide)) u48 48),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨(R Z3982 u79 79),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3982 u79 79),(R Z3982 u79 79)⟩⟩,⟨⟨Z1031,(zp true [11,26,41] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1849,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1849,Z1849⟩,⟨(R Z2891 u128 128),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,⟨Z4324,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z4324,Z4324⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [7,14,19] [] 0 0 (by decide)) u79 79),Z167,Z167⟩,⟨Z1241,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z1241,Z1241⟩,⟨Z2097,(zp true [26,37,62] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z3465,(zp false [6,27,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z372,(zp true [7,26,41] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1429,(zp true [19,21,55] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨(R u49 Z2505 49),(zp true [31,41,59] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3712,(zp false [18,20,23] [] 0 0 (by decide)),Z3712,Z3712⟩⟩,⟨⟨Z941,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z941,Z941⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(zp true [21,26,59] [] 0 0 (by decide)),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u70 70) u128 128),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z4038,(zp false [23,24,39] [] 0 0 (by decide)),Z4038,Z4038⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(zp true [11,31,38] [] 0 0 (by decide)),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z1881,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87),Z1881,Z1881⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,⟨(R (R Z4402 u48 48) u87 87),(zp false [30,33,39] [] 0 0 (by decide)),(R (R Z4402 u48 48) u87 87),(R (R Z4402 u48 48) u87 87)⟩⟩⟩,⟨⟨⟨Z188,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z188,Z188⟩,⟨Z1267,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1267,Z1267⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3524,(zp false [17,18,23] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z512,(zp true [7,31,41] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1461 u90 90),(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3795,(R (zp false [18,24,63] [] 0 0 (by decide)) u128 128),Z3795,Z3795⟩⟩,⟨⟨Z994,(zp true [11,21,31] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1647,(zp true [21,37,38] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨(R Z2835 u87 87),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4190 u79 79),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),(R Z4190 u79 79),(R Z4190 u79 79)⟩⟩,⟨⟨Z1149,(zp true [11,37,55] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R Z1969 u54 54),(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u90 90) u93 93),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z3098,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z3098,Z3098⟩,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1154,(zp true [11,38,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2017,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z2017,Z2017⟩,⟨Z3232,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z3232,Z3232⟩⟩,⟨⟨Z193,(zp true [7,19,35] [] 0 0 (by decide)),Z193,Z193⟩,⟨Z1308,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),Z1308,Z1308⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3547,(zp false [17,18,39] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,35,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1468,(zp true [19,26,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u48 48),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3826,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3826,Z3826⟩⟩,⟨⟨Z999,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,37,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2840,(zp false [3,18,39] [] 0 0 (by decide)),Z2840,Z2840⟩,⟨(R (R Z4202 u79 79) u90 90),(zp false [24,27,51] [] 0 0 (by decide)),(R (R Z4202 u79 79) u90 90),(R (R Z4202 u79 79) u90 90)⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.1.2.2 74),(R (zp true [37,47] [16] 1 0 (by decide)) u48 48),(R u74 bk65.1.2.2.1.2.2 74),(R u74 bk65.1.2.2.1.2.2 74)⟩,⟨Z1173,(R (zp true [14,19,26] [] 0 0 (by decide)) u79 79),Z1173,Z1173⟩,⟨Z2053,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z2053,Z2053⟩,⟨Z3320,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z321,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),Z321,Z321⟩,⟨Z1393,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u79 79),Z1393,Z1393⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3614,(zp false [17,23,51] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,38,59] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1573,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1573,Z1573⟩,⟨Z2653,(zp true [37,59,62] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3875,(zp false [20,23,51] [] 0 0 (by decide)),Z3875,Z3875⟩⟩,⟨⟨Z1020,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1020,Z1020⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2866 u54 54),(zp false [3,24,27] [] 0 0 (by decide)),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨(R Z4252 u79 79),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R Z4252 u79 79),(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1218,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1218,Z1218⟩,⟨Z2085,(R (zp true [26,31,47] [] 0 0 (by decide)) u48 48),Z2085,Z2085⟩,⟨Z3388,(zp false [6,20,23] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1418,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1418,Z1418⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [31,37,47] [] 0 0 (by decide)) u48 48),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3672,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩,⟨⟨Z898,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z898,Z898⟩,⟨Z1589,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk49.2.2.1.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u48 48),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨(R Z4006 u93 93),(zp false [20,30,39] [] 0 0 (by decide)),(R Z4006 u93 93),(R Z4006 u93 93)⟩⟩,⟨⟨Z1037,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1037,Z1037⟩,⟨Z1859,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1859,Z1859⟩,⟨(R u126 (R u122 Z2984 122) 126),(zp false [3,30,51] [] 0 0 (by decide)),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩,⟨(R Z4350 u48 48),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z4350 u48 48),(R Z4350 u48 48)⟩⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z176,Z176⟩,⟨Z1246,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),Z1246,Z1246⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3493,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z398,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z398,Z398⟩,⟨Z1444,(R (zp true [19,22,35] [] 0 0 (by decide)) u87 87),Z1444,Z1444⟩,⟨bk113.1.2.1.1.1,(zp true [31,55,59] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3721,(zp false [18,20,39] [] 0 0 (by decide)),Z3721,Z3721⟩⟩,⟨⟨Z971,(zp true [11,19,35] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R u16 Z1633 16),(zp true [21,31,38] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2807,(zp false [3,6,51] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z4064,(zp false [23,27,51] [] 0 0 (by decide)),Z4064,Z4064⟩⟩,⟨⟨Z1100,(zp true [11,31,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1887,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87),Z1887,Z1887⟩,⟨Z3070,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z3070,Z3070⟩,⟨(R Z4420 u87 87),(R (zp false [30,54,63] [] 0 0 (by decide)) u128 128),(R Z4420 u87 87),(R Z4420 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1158,(zp true [11,41,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2022,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z2022,Z2022⟩,⟨Z3237,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u70 70) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z263,(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),Z263,Z263⟩,⟨(R Z1328 u10 10),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3570,(zp false [17,20,24] [] 0 0 (by decide)),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,35,55] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1487 u13 13),(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),(R Z1487 u13 13),(R Z1487 u13 13)⟩,⟨bk113.2.1.1.1.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3830,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3830,Z3830⟩⟩,⟨⟨Z1003,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1003,Z1003⟩,⟨Z1742,(zp true [21,38,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2848,(zp false [3,20,27] [] 0 0 (by decide)),Z2848,Z2848⟩,⟨(R (R Z4210 u79 79) u93 93),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),(R (R Z4210 u79 79) u93 93),(R (R Z4210 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1204,(R (zp true [14,19,59] [] 0 0 (by decide)) u79 79),Z1204,Z1204⟩,⟨Z2061,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2061,Z2061⟩,⟨Z3339,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u70 70) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1403,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z1403,Z1403⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3619,(zp false [17,24,51] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z830,(zp true [7,41,59] [] 0 0 (by decide)),Z830,Z830⟩,⟨Z1577,(zp true [19,38,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨Z2663,(zp true [38,41,62] [] 0 0 (by decide)),Z2663,Z2663⟩,⟨Z3883,(zp false [20,24,30] [] 0 0 (by decide)),Z3883,Z3883⟩⟩,⟨⟨Z1024,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z1024,Z1024⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2872,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩,⟨(R Z4270 u93 93),(zp false [27,30,39] [] 0 0 (by decide)),(R Z4270 u93 93),(R Z4270 u93 93)⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,11,37] [] 0 0 (by decide)),Z159,Z159⟩,⟨Z1222,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),Z1222,Z1222⟩,⟨Z2090,(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),Z2090,Z2090⟩,⟨Z3436,(zp false [6,20,51] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z365,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z365,Z365⟩,⟨Z1422,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1422,Z1422⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(zp true [31,38,41] [] 0 0 (by decide)),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3682,(zp false [17,30,51] [] 0 0 (by decide)),Z3682,Z3682⟩⟩,⟨⟨Z908,(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),Z908,Z908⟩,⟨Z1594,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1594,Z1594⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (zp false [51,63] [40] 0 0 (by decide)) u128 128),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,⟨Z4020,(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),Z4020,Z4020⟩⟩,⟨⟨Z1041,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1041,Z1041⟩,⟨Z1869,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1869,Z1869⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,⟨(R (R Z4370 u87 87) u90 90),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),(R (R Z4370 u87 87) u90 90),(R (R Z4370 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨Z180,(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),Z180,Z180⟩,⟨(R Z1250 u87 87),(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u79 79) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R (R Z2178 u10 10) u58 58),(R (zp true [26,47,55] [] 0 0 (by decide)) u48 48),(R (R Z2178 u10 10) u58 58),(R (R Z2178 u10 10) u58 58)⟩,⟨Z3500,(zp false [6,30,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1448,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1448,Z1448⟩,⟨bk113.1.2.1.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3735,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩,⟨⟨Z986,(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),Z986,Z986⟩,⟨(R u16 Z1639 16),(zp true [21,31,59] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2815,(zp false [3,17,27] [] 0 0 (by decide)),Z2815,Z2815⟩,⟨Z4084,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z4084,Z4084⟩⟩,⟨⟨Z1107,(R (zp true [11,35,47] [] 0 0 (by decide)) u48 48),Z1107,Z1107⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R Z3076 u58 58),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R Z3076 u58 58),(R Z3076 u58 58)⟩,⟨(R (R Z4450 u48 48) u90 90),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),(R (R Z4450 u48 48) u90 90),(R (R Z4450 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1162,(R (zp true [11,47,59] [] 0 0 (by decide)) u48 48),Z1162,Z1162⟩,⟨(R (R Z2043 u101 101) u111 111),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1362,(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3578,(zp false [17,20,39] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨(R u74 Z594 74),(zp true [7,37,41] [] 0 0 (by decide)),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1520,(zp true [19,31,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨Z2628,(zp true [37,41,55] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3859,(zp false [18,39,51] [] 0 0 (by decide)),Z3859,Z3859⟩⟩,⟨⟨Z1007,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1007,Z1007⟩,⟨Z1775,(zp true [21,41,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨Z2858,(zp false [3,20,54] [] 0 0 (by decide)),Z2858,Z2858⟩,⟨(R Z4224 u79 79),(zp false [24,30,39] [] 0 0 (by decide)),(R Z4224 u79 79),(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u48 48),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1208,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1208,Z1208⟩,⟨Z2076,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z2076,Z2076⟩,⟨Z3357,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z353,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z353,Z353⟩,⟨Z1410,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),Z1410,Z1410⟩,⟨bk45.1.2.2.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3639,(zp false [17,27,30] [] 0 0 (by decide)),Z3639,Z3639⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,47,62] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1581,(zp true [19,41,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨Z2673,(zp true [38,55,59] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3889,(zp false [20,27,51] [] 0 0 (by decide)),Z3889,Z3889⟩⟩,⟨⟨Z1028,(zp true [11,26,31] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1841,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1841,Z1841⟩,⟨(R u118 Z2879 118),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨(R Z4314 u87 87),(zp false [27,39,51] [] 0 0 (by decide)),(R Z4314 u87 87),(R Z4314 u87 87)⟩⟩⟩,⟨⟨⟨Z164,(zp true [7,11,55] [] 0 0 (by decide)),Z164,Z164⟩,⟨Z1227,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u79 79) u87 87),Z1227,Z1227⟩,⟨Z2094,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z2094,Z2094⟩,⟨Z3462,(zp false [6,23,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z369,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z369,Z369⟩,⟨Z1426,(zp true [19,21,37] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk49.1.1.1.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3688,(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),Z3688,Z3688⟩⟩,⟨⟨(R Z932 u114 114),(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u90 90),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,⟨(R Z4032 u48 48),(zp false [23,24,27] [] 0 0 (by decide)),(R Z4032 u48 48),(R Z4032 u48 48)⟩⟩,⟨⟨Z1065,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1065,Z1065⟩,⟨Z1877,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,⟨(R Z4388 u87 87),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z4388 u87 87),(R Z4388 u87 87)⟩⟩⟩,⟨⟨⟨Z185,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z185,Z185⟩,⟨Z1254,(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),Z1254,Z1254⟩,⟨bk43.1.2.2.2.2.2,(zp true [26,55,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3512,(zp false [6,39,51] [] 0 0 (by decide)),Z3512,Z3512⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(zp true [7,31,35] [] 0 0 (by decide)),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1458,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u90 90),Z1458,Z1458⟩,⟨bk49.1.2.1.2.1,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3765,(zp false [18,24,27] [] 0 0 (by decide)),Z3765,Z3765⟩⟩,⟨⟨Z991,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨Z1643,(zp true [21,35,55] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨Z2827,(zp false [3,17,39] [] 0 0 (by decide)),Z2827,Z2827⟩,⟨(R Z4104 u48 48),(zp false [23,30,33] [] 0 0 (by decide)),(R Z4104 u48 48),(R Z4104 u48 48)⟩⟩,⟨⟨(R u118 Z1128 118),(zp true [11,37,38] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1964 u54 54),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u122 Z3092 122),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R u122 Z3092 122),(R u122 Z3092 122)⟩,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [31,59] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1166,(zp true [11,59,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R (R Z2048 u101 101) u111 111),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3273,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z3273,Z3273⟩⟩,⟨⟨Z308,(zp true [7,21,35] [] 0 0 (by decide)),Z308,Z308⟩,⟨Z1387,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z1387,Z1387⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3598,(zp false [17,23,27] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨(R u74 Z607 74),(zp true [7,37,62] [] 0 0 (by decide)),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1540 u14 14),(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2648,(R (zp true [37,47,59] [] 0 0 (by decide)) u48 48),Z2648,Z2648⟩,⟨Z3863,(zp false [20,23,27] [] 0 0 (by decide)),Z3863,Z3863⟩⟩,⟨⟨Z1016,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1016,Z1016⟩,⟨(R Z1781 u114 114),(zp true [21,55,59] [] 0 0 (by decide)),(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R Z2862 u54 54),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨(R (R Z4236 u48 48) u79 79),(R (zp false [24,39,63] [] 0 0 (by decide)) u128 128),(R (R Z4236 u48 48) u79 79),(R (R Z4236 u48 48) u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,11,19] [] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1212,(R (zp true [14,21,37] [] 0 0 (by decide)) u79 79),Z1212,Z1212⟩,⟨Z2081,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z2081,Z2081⟩,⟨Z3375,(zp false [6,18,20] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z357,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z357,Z357⟩,⟨Z1414,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z1414,Z1414⟩,⟨bk45.1.2.1.2.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3654,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),Z3654,Z3654⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,14,19] [] 0 0 (by decide)) u79 79),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1585,(zp true [19,55,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R Z2677 u114 114),(R (zp true [41,47,62] [] 0 0 (by decide)) u48 48),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨(R Z3984 u79 79),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3984 u79 79),(R Z3984 u79 79)⟩⟩,⟨⟨Z1032,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z1032,Z1032⟩,⟨Z1850,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨(R u122 bk113.2.2.2.1.2.2 122),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u122 bk113.2.2.2.1.2.2 122),(R u122 bk113.2.2.2.1.2.2 122)⟩,⟨(R Z4326 u93 93),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R Z4326 u93 93),(R Z4326 u93 93)⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [7,14,21] [] 0 0 (by decide)) u79 79),Z172,Z172⟩,⟨Z1242,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u87 87),Z1242,Z1242⟩,⟨Z2098,(R (zp true [26,38,47] [] 0 0 (by decide)) u48 48),Z2098,Z2098⟩,⟨Z3467,(zp false [6,27,51] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z376,(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),Z376,Z376⟩,⟨Z1430,(zp true [19,21,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk113.1.1.2.1.2.2,(zp true [31,41,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3715,(zp false [18,20,24] [] 0 0 (by decide)),Z3715,Z3715⟩⟩,⟨⟨Z943,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z943,Z943⟩,⟨Z1625,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u93 93),Z1625,Z1625⟩,⟨Z2787,(zp false [3,6,20] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z4040,(R (zp false [23,24,63] [] 0 0 (by decide)) u128 128),Z4040,Z4040⟩⟩,⟨⟨Z1095,(zp true [11,31,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1882,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,⟨(R (R Z4404 u48 48) u87 87),(zp false [30,33,51] [] 0 0 (by decide)),(R (R Z4404 u48 48) u87 87),(R (R Z4404 u48 48) u87 87)⟩⟩⟩,⟨⟨⟨Z189,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z189,Z189⟩,⟨Z1276,(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),Z1276,Z1276⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3540,(zp false [17,18,24] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u48 48),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1462 u90 90),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨bk49.2.1.1.2.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3799,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3799,Z3799⟩⟩,⟨⟨Z995,(zp true [11,21,35] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1656,(zp true [21,37,41] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R Z2836 u87 87),(zp false [3,18,24] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R Z4192 u79 79),(zp false [23,39,51] [] 0 0 (by decide)),(R Z4192 u79 79),(R Z4192 u79 79)⟩⟩,⟨⟨Z1150,(zp true [11,37,59] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u118 Z1981 118),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z3103 u128 128),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(zp true [26,55] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1155,(zp true [11,38,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2018,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨Z3234,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z3234,Z3234⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,19,37] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1309,(R (R (zp true [14,28,38] [] 0 0 (by decide)) u79 79) u93 93),Z1309,Z1309⟩,⟨bk107.2.1.1.1.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3550,(zp false [17,18,51] [] 0 0 (by decide)),Z3550,Z3550⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,35,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1471,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨bk113.2.1.2.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3827,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3827,Z3827⟩⟩,⟨⟨Z1000,(zp true [11,21,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2845,(zp false [3,18,51] [] 0 0 (by decide)),Z2845,Z2845⟩,⟨(R (R Z4204 u79 79) u90 90),(zp false [24,27,54] [] 0 0 (by decide)),(R (R Z4204 u79 79) u90 90),(R (R Z4204 u79 79) u90 90)⟩⟩⟩,⟨⟨⟨(R u74 bk65.1.2.2.2.1.1 74),(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),(R u74 bk65.1.2.2.2.1.1 74),(R u74 bk65.1.2.2.2.1.1 74)⟩,⟨Z1201,(R (zp true [14,19,35] [] 0 0 (by decide)) u79 79),Z1201,Z1201⟩,⟨Z2055,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u90 90),Z2055,Z2055⟩,⟨Z3322,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z323,(zp true [7,21,55] [] 0 0 (by decide)),Z323,Z323⟩,⟨Z1394,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z1394,Z1394⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3615,(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z783 16),(zp true [7,38,62] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1574,(zp true [19,37,55] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2654,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),Z2654,Z2654⟩,⟨Z3880,(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),Z3880,Z3880⟩⟩,⟨⟨Z1021,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u118 Z2867 118),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z4256,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z4256,Z4256⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z139,Z139⟩,⟨Z1219,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1219,Z1219⟩,⟨Z2086,(zp true [26,31,55] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z3395,(zp false [6,20,27] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1419,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u79 79),Z1419,Z1419⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [31,37,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3675,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩,⟨⟨Z901,(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),Z901,Z901⟩,⟨Z1590,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp true [47,55,62] [] 0 0 (by decide)) u48 48),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩,⟨Z4010,(zp false [20,30,54] [] 0 0 (by decide)),Z4010,Z4010⟩⟩,⟨⟨Z1038,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1038,Z1038⟩,⟨Z1862,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨(R u122 (R (R Z2996 u90 90) u114 114) 122),(zp false [3,30,54] [] 0 0 (by decide)),(R u122 (R (R Z2996 u90 90) u114 114) 122),(R u122 (R (R Z2996 u90 90) u114 114) 122)⟩,⟨(R Z4352 u48 48),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z4352 u48 48),(R Z4352 u48 48)⟩⟩⟩,⟨⟨⟨Z177,(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),Z177,Z177⟩,⟨Z1247,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u79 79) u90 90),Z1247,Z1247⟩,⟨Z2155,(zp true [26,41,55] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3495,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1445,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1445,Z1445⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,55,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3722,(R (zp false [18,20,63] [] 0 0 (by decide)) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,19,37] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1634,(zp true [21,31,41] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨Z2809,(zp false [3,17,18] [] 0 0 (by decide)),Z2809,Z2809⟩,⟨(R Z4068 u87 87),(R (zp false [23,27,63] [] 0 0 (by decide)) u128 128),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩,⟨⟨Z1101,(zp true [11,35,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1888,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87),Z1888,Z1888⟩,⟨(R Z3073 u58 58),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z3073 u58 58),(R Z3073 u58 58)⟩,⟨(R Z4422 u90 90),(zp false [33,39,51] [] 0 0 (by decide)),(R Z4422 u90 90),(R Z4422 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(zp true [31,35] [32] 0 1 (by decide)),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1159,(zp true [11,41,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2028,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z2028,Z2028⟩,⟨Z3255,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z3255,Z3255⟩⟩,⟨⟨(R Z268 u14 14),(zp true [7,19,55] [] 0 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1330 u10 10) u58 58),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3572,(zp false [17,20,27] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z584 16),(zp true [7,35,59] [] 0 0 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1489 u13 13),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3831,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3831,Z3831⟩⟩,⟨⟨Z1004,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z1004,Z1004⟩,⟨Z1754,(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),Z1754,Z1754⟩,⟨Z2849,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2849,Z2849⟩,⟨(R (R Z4212 u79 79) u93 93),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R (R Z4212 u79 79) u93 93),(R (R Z4212 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [47,55] [16] 1 0 (by decide)) u48 48),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1205,(R (zp true [14,19,62] [] 0 0 (by decide)) u79 79),Z1205,Z1205⟩,⟨Z2062,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u90 90),Z2062,Z2062⟩,⟨Z3351,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u70 70) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z349 u69 69) u87 87),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨Z1407,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u79 79),Z1407,Z1407⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3620,(zp false [17,24,54] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,41,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1578,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1578,Z1578⟩,⟨Z2664,(R (zp true [38,47,55] [] 0 0 (by decide)) u48 48),Z2664,Z2664⟩,⟨Z3884,(zp false [20,24,51] [] 0 0 (by decide)),Z3884,Z3884⟩⟩,⟨⟨Z1025,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1025,Z1025⟩,⟨Z1833,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨Z2873,(zp false [3,27,39] [] 0 0 (by decide)),Z2873,Z2873⟩,⟨(R Z4294 u48 48),(R (zp false [27,30,63] [] 0 0 (by decide)) u128 128),(R Z4294 u48 48),(R Z4294 u48 48)⟩⟩⟩,⟨⟨⟨Z160,(zp true [7,11,38] [] 0 0 (by decide)),Z160,Z160⟩,⟨Z1223,(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87) u93 93),Z1223,Z1223⟩,⟨Z2091,(zp true [26,35,55] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z3437,(zp false [6,23,27] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z366,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z366,Z366⟩,⟨Z1423,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1423,Z1423⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (zp true [31,38,47] [] 0 0 (by decide)) u48 48),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3683,(zp false [17,30,54] [] 0 0 (by decide)),Z3683,Z3683⟩⟩,⟨⟨Z921,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Z921,Z921⟩,⟨Z1605,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1605,Z1605⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,⟨Z4026,(zp false [20,39,51] [] 0 0 (by decide)),Z4026,Z4026⟩⟩,⟨⟨Z1044,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93),Z1044,Z1044⟩,⟨Z1870,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1870,Z1870⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,⟨(R (R Z4372 u87 87) u90 90),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R (R Z4372 u87 87) u90 90),(R (R Z4372 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨Z182,(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),Z182,Z182⟩,⟨(R Z1251 u87 87),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R (R Z2179 u10 10) u58 58),(R (zp true [26,47,59] [] 0 0 (by decide)) u48 48),(R (R Z2179 u10 10) u58 58),(R (R Z2179 u10 10) u58 58)⟩,⟨Z3501,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1449,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1449,Z1449⟩,⟨bk113.1.1.1.1.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3739,(zp false [18,23,30] [] 0 0 (by decide)),Z3739,Z3739⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,19,55] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1640,(zp true [21,35,37] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨Z2818,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩,⟨Z4090,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z4090,Z4090⟩⟩,⟨⟨Z1109,(zp true [11,35,55] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1943,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨Z3077,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z3077,Z3077⟩,⟨(R (R Z4452 u48 48) u90 90),(R (zp false [51,54,63] [] 0 0 (by decide)) u128 128),(R (R Z4452 u48 48) u90 90),(R (R Z4452 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u48 48),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1163,(R (zp true [11,47,62] [] 0 0 (by decide)) u48 48),Z1163,Z1163⟩,⟨(R (R Z2044 u101 101) u111 111),(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),Z1371,Z1371⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3579,(zp false [17,20,51] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z599,(R (zp true [7,37,47] [] 0 0 (by decide)) u48 48),Z599,Z599⟩,⟨Z1521,(zp true [19,35,37] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨Z2645,(zp true [37,41,59] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3860,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),Z3860,Z3860⟩⟩,⟨⟨Z1008,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87),Z1008,Z1008⟩,⟨(R Z1778 u114 114),(R (zp true [21,47,55] [] 0 0 (by decide)) u48 48),(R Z1778 u114 114),(R Z1778 u114 114)⟩,⟨Z2859,(zp false [3,23,24] [] 0 0 (by decide)),Z2859,Z2859⟩,⟨(R Z4228 u79 79),(zp false [24,30,51] [] 0 0 (by decide)),(R Z4228 u79 79),(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [47,62] [16] 1 0 (by decide)) u48 48),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1209,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u79 79) u93 93),Z1209,Z1209⟩,⟨Z2077,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z2077,Z2077⟩,⟨Z3359,(zp false [6,17,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z354,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z354,Z354⟩,⟨Z1411,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u79 79),Z1411,Z1411⟩,⟨bk45.2.1.1.1.1,(zp true [31,35,41] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3641,(zp false [17,27,39] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,55,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1582,(R (zp true [19,47,55] [] 0 0 (by decide)) u48 48),Z1582,Z1582⟩,⟨Z2674,(zp true [38,59,62] [] 0 0 (by decide)),Z2674,Z2674⟩,⟨Z3974,(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),Z3974,Z3974⟩⟩,⟨⟨Z1029,(zp true [11,26,35] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1844,(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93),Z1844,Z1844⟩,⟨(R u118 Z2882 118),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨(R Z4318 u90 90),(R (zp false [27,39,63] [] 0 0 (by decide)) u128 128),(R Z4318 u90 90),(R Z4318 u90 90)⟩⟩⟩,⟨⟨⟨Z165,(zp true [7,11,59] [] 0 0 (by decide)),Z165,Z165⟩,⟨Z1238,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u79 79) u87 87),Z1238,Z1238⟩,⟨Z2095,(zp true [26,37,55] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z3463,(zp false [6,24,30] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,26,31] [] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1427,(zp true [19,21,41] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u48 48),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3707,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R (R Z933 u90 90) u114 114),(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(zp true [21,26,37] [] 0 0 (by decide)),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u118 Z2776 118),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4034,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z4034,Z4034⟩⟩,⟨⟨Z1067,(zp true [11,31,35] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1879,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87),Z1879,Z1879⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,⟨(R Z4392 u87 87),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z4392 u87 87),(R Z4392 u87 87)⟩⟩⟩,⟨⟨⟨Z186,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z186,Z186⟩,⟨Z1255,(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),Z1255,Z1255⟩,⟨bk43.1.2.2.2.1.2,(zp true [26,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3517,(R (zp false [6,51,63] [] 0 0 (by decide)) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(zp true [7,31,37] [] 0 0 (by decide)),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1459,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1459,Z1459⟩,⟨bk49.1.2.1.1.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3773,(zp false [18,24,30] [] 0 0 (by decide)),Z3773,Z3773⟩⟩,⟨⟨Z992,(zp true [11,21,26] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u16 Z1644 16),(zp true [21,35,59] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2830,(zp false [3,17,51] [] 0 0 (by decide)),Z2830,Z2830⟩,⟨Z4108,(zp false [23,30,39] [] 0 0 (by decide)),Z4108,Z4108⟩⟩,⟨⟨(R u118 Z1134 118),(zp true [11,37,41] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1965,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u90 90) u93 93),Z1965,Z1965⟩,⟨(R u122 Z3093 122),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R u122 Z3093 122),(R u122 Z3093 122)⟩,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u74 bk65.1.2.1.2.2.1 74),(zp true [31,62] [32] 0 1 (by decide)),(R u74 bk65.1.2.1.2.2.1 74),(R u74 bk65.1.2.1.2.2.1 74)⟩,⟨Z1167,(R (zp true [14,19,21] [] 0 0 (by decide)) u79 79),Z1167,Z1167⟩,⟨Z2049,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨Z3282,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u128 128),Z3282,Z3282⟩⟩,⟨⟨Z309,(zp true [7,21,37] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1388,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z1388,Z1388⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3602,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R Z616 u80 80),(zp true [7,38,41] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1542 u14 14) u62 62),(zp true [19,35,55] [] 0 0 (by decide)),(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨Z2649,(R (zp true [37,47,62] [] 0 0 (by decide)) u48 48),Z2649,Z2649⟩,⟨Z3864,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3864,Z3864⟩⟩,⟨⟨Z1017,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1017,Z1017⟩,⟨(R Z1782 u114 114),(zp true [21,55,62] [] 0 0 (by decide)),(R Z1782 u114 114),(R Z1782 u114 114)⟩,⟨(R Z2863 u54 54),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2863 u54 54),(R Z2863 u54 54)⟩,⟨(R Z4240 u79 79),(R (zp false [24,51,63] [] 0 0 (by decide)) u128 128),(R Z4240 u79 79),(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1213,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1213,Z1213⟩,⟨Z2082,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93),Z2082,Z2082⟩,⟨Z3378,(zp false [6,18,24] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1415,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u79 79),Z1415,Z1415⟩,⟨(R u45 (R Z2312 u13 13) 45),(zp true [31,35,62] [] 0 0 (by decide)),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3656,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩,⟨⟨Z883,(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),Z883,Z883⟩,⟨Z1586,(zp true [19,55,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R Z2678 u114 114),(zp true [41,55,59] [] 0 0 (by decide)),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨(R Z3996 u87 87),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩,⟨⟨Z1033,(zp true [11,26,55] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1853,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨(R u122 bk113.2.2.2.1.2.1 122),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u122 bk113.2.2.2.1.2.1 122),(R u122 bk113.2.2.2.1.2.1 122)⟩,⟨(R Z4328 u93 93),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R Z4328 u93 93),(R Z4328 u93 93)⟩⟩⟩,⟨⟨⟨Z173,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u79 79) u87 87),Z173,Z173⟩,⟨Z1243,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),Z1243,Z1243⟩,⟨Z2099,(zp true [26,38,55] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z3488,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z385,(zp true [7,26,55] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1431,(zp true [19,21,62] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk113.1.1.2.2.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u48 48),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3716,(zp false [18,20,27] [] 0 0 (by decide)),Z3716,Z3716⟩⟩,⟨⟨Z959,(zp true [11,19,26] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u16 Z1628 16),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2795,(zp false [3,6,23] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨(R Z4054 u79 79),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z4054 u79 79),(R Z4054 u79 79)⟩⟩,⟨⟨Z1096,(R (zp true [11,31,47] [] 0 0 (by decide)) u48 48),Z1096,Z1096⟩,⟨Z1884,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,⟨(R Z4406 u87 87),(zp false [30,39,51] [] 0 0 (by decide)),(R Z4406 u87 87),(R Z4406 u87 87)⟩⟩⟩,⟨⟨⟨Z190,(zp true [7,19,26] [] 0 0 (by decide)),Z190,Z190⟩,⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3543,(zp false [17,18,27] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,31,55] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1463 u90 90),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨bk49.2.1.1.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3800,(zp false [18,27,39] [] 0 0 (by decide)),Z3800,Z3800⟩⟩,⟨⟨Z996,(zp true [11,21,37] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R Z2837 u87 87),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R Z4194 u79 79),(R (zp false [23,51,63] [] 0 0 (by decide)) u128 128),(R Z4194 u79 79),(R Z4194 u79 79)⟩⟩,⟨⟨Z1151,(zp true [11,37,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u93 93),(R (R (R Z1991 u70 70) u101 101) u110 110),(R (R (R Z1991 u70 70) u101 101) u110 110)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩,(zp true [26,59] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
