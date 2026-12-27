import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s24018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 61027123585063) (lf 1080959575597252654) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085556937) (lf 7010564478907416199204) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913457)) (node (node (lf 2885804043) (lf 10939269174) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950764785684) (lf 950352988990685192) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007691) (lf 8781496949281563050026) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 12684845205) (lf 116559910174766) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866527) (lf 6936642379230459625480) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 9445795918614033694780) (lf 1990819) (lf 1990819)) (lf 17249067249)) (node (node (lf 1450121) (lf 16107143280) (lf 1450121) (lf 1450121)) (node (lf 5302231115) (lf 7674584206371291693076) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3547567))) (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (node (lf 105015105904783) (lf 139646433460276) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135043605) (lf 8707718976887310499876) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363565)) (node (node (lf 1171471) (lf 123156242071648) (lf 1171471) (lf 1171471)) (node (lf 138001528627387) (lf 950367284521107492) (lf 138001528627387) (lf 138001528627387)) (node (lf 9224371956932425629850) (lf 9445534703238575964208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8389615675)) (node (node (lf 999903581552427150) (lf 524342) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 6936741458422261956616) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3293455)) (node (node (lf 6862972516324592599178) (lf 109955995140120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 9002803822876323872788) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 1008918473160097856) (lf 62126769446957) (lf 62126769446957)) (node (lf 974871) (lf 9003083054849314373668) (lf 974871) (lf 974871)) (lf 141303419117745)) (node (node (lf 927837191354310790) (lf 15033171992) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9224227823600260169882) (lf 950373881993625642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1040479) (lf 8560136024794692288562) (lf 1040479) (lf 1040479)) (lf 114852675792889672121417788)) (node (node (lf 10773348927599370608674) (lf 12483264570) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 7674701293364533772296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911047) (lf 3326247)) (node (node (lf 11068532865974057410602) (lf 8264916051025648255006) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 100949364644900102929465414) (lf 9445777882225291624468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110621361578709332567834670) (lf 3195235))) (node (node (node (lf 11208302727) (lf 139648916504600) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 9371954905720602493000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288981) (lf 8781713119864653971494) (lf 6510288981) (lf 6510288981)) (lf 68727329415253)) (node (node (lf 3691241495) (lf 95669054717996) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244527) (lf 1044957721713770556) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 9445588753031174275132) (lf 876647) (lf 876647)) (lf 9445881521099734106334)) (node (node (lf 11879637157) (lf 113263388508236) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 8707628892800135020558) (lf 57729259970569) (lf 57729259970569)) (lf 1908965) (lf 3375413)) (node (node (lf 1433647) (lf 837764097012875308) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 7231889378995314442276) (lf 44535523156041) (lf 44535523156041)) (lf 140203773452495) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 105015240155307) (lf 8855446057362144362542) (lf 105015240155307) (lf 105015240155307)) (node (lf 1008921229322191048) (lf 9445534696641506197540) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129722695761)) (node (node (lf 1400971) (lf 1144016570873266234) (lf 1400971) (lf 1400971)) (node (lf 11437260579116744491030) (lf 1004406080526581774) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 9002866885365735079978) (lf 1810643) (lf 1810643)) (lf 17249001705)) (node (node (lf 14832607381) (lf 139649654702126) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044446) (lf 6272631650169745866760) (lf 139650796044446) (lf 139650796044446)) (node (lf 7852597349) (lf 8707908145663846449220) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 1044931881714614408) (lf 1080950779503951896) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772262603) (lf 6272640663966070390804) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3342661))) (node (node (node (lf 1597587) (lf 13087653934) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 123153624596534) (lf 131404458746023) (lf 131404458746023)) (node (lf 134705007206597) (lf 7674728330355460833316) (lf 134705007206597) (lf 134705007206597)) (lf 132507192074449)) (node (node (lf 9961593105864873598982) (lf 131954482577520) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103916399583387) (lf 1098994318561935396) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 8560136023695180660784) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 6510092319) (lf 14227767350) (lf 6510092319) (lf 6510092319)) (node (lf 46734412161093) (lf 7674638242969750470664) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3293473)) (node (node (lf 8633913991695749628042) (lf 8322023448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480331) (lf 7674647256766074994708) (lf 15906480331) (lf 15906480331)) (lf 1080994218402152620) (lf 3408215))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667154990) (lf 1008922871206674496) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1777863) (lf 6936768496512700645414) (lf 1777863) (lf 1777863)) (lf 9445818464107209818288)) (node (node (lf 12013707411) (lf 94568603549726) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 1098994318964588586) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826975) (lf 9445579740334361378866) (lf 1826975) (lf 1826975)) (lf 70927023726655)) (node (node (lf 11611185285) (lf 13825065024) (lf 11611185285) (lf 11611185285)) (node (lf 6912860231) (lf 8781587002582412951560) (lf 6912860231) (lf 6912860231)) (lf 9076870068535266164902) (lf 3309867)) (node (node (lf 11611234469) (lf 8265096195010743402526) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967755) (lf 6272640672762163413028) (lf 131405666967755) (lf 131405666967755)) (lf 110621361574202983892762670) (lf 3178857))) (node (node (node (lf 13355835527) (lf 94568939749420) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 9371954907919625748556) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288921) (lf 8560081977201117233194) (lf 6510288921) (lf 6510288921)) (lf 68727329169461)) (node (node (lf 10330573011789929414664) (lf 11543248940) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 1062972120223285308) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 8781532987974186729532) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054)) (node (node (lf 1450151) (lf 139651667968076) (lf 1450151) (lf 1450151)) (node (lf 128107132035269) (lf 7231970431693979353102) (lf 128107132035269) (lf 128107132035269)) (lf 1908937) (lf 3359031)) (node (node (lf 34637904994343) (lf 8855446056262632734764) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 8781415881189735350308) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017710) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 1080966172666970164) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898653896) (lf 8560136017098110894116) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129722499121)) (node (node (lf 13624270987) (lf 131954482479168) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1153044110086504468) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 9003056036550084984874) (lf 1827019) (lf 1827019)) (lf 2007273)) (node (node (lf 2080595983) (lf 13422362676) (lf 2080595983) (lf 2080595983)) (node (lf 70922862583857) (lf 7231862342004387381256) (lf 70922862583857) (lf 70922862583857)) (node (lf 7315693605) (lf 9445831973799331790956) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 90068884532267570048622626) (lf 94566321848344) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 9445480644649884631060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605) (lf 3490125))) (node (node (node (lf 2483101701) (lf 548918) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 1008908577555349562) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 8560226089090658467876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507191877809)) (node (node (lf 96217938911367) (lf 426008) (lf 96217938911367) (lf 96217938911367)) (node (lf 138001528610987) (lf 1004406082137194534) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 9445579739234849751088) (lf 15101305045) (lf 15101305045)) (lf 1144052310303654074)) (node (node (lf 319523) (lf 17046683702) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 7010609499510527197192) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3260709)) (node (node (lf 59926672416811) (lf 1144024264971190296) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832771277) (lf 9445534687845413175316) (lf 14832771277) (lf 14832771277)) (lf 1080994217999302828) (lf 3391835))) (node (node (node (lf 1006706695) (lf 16107724912) (lf 1006706695) (lf 1006706695)) (node (lf 16174686381) (lf 1080987063388209216) (lf 16174686381) (lf 16174686381)) (node (lf 1728663) (lf 7010609516003201613862) (lf 1728663) (lf 1728663)) (lf 7852679219)) (node (node (lf 1220629) (lf 10603724830) (lf 1220629) (lf 1220629)) (node (lf 35738221977645) (lf 846773493344731184) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345441489) (lf 9002947954557074407474) (lf 141302345441489) (lf 141302345441489)) (lf 115457138711701987074490430)) (node (node (lf 10846928735012479320070) (lf 1015872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843527) (lf 6567707501054132387854) (lf 15503843527) (lf 15503843527)) (lf 1621357445551800392) (lf 3457327)) (node (node (lf 11879686309) (lf 94562295382060) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717199) (lf 7231871364596804927524) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735783) (lf 3342697))) (node (node (node (lf 1188963496369373188) (lf 95668451377198) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64325524299827) (lf 9371954912317672259668) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777877) (lf 6936777505910978658346) (lf 1777877) (lf 1777877)) (lf 16443547861)) (node (node (lf 1269899) (lf 116559775957036) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 1153024867290570812) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 8707800054874742849596) (lf 1876131) (lf 1876131)) (lf 70927023841345)) (node (node (lf 1908903) (lf 139651802185806) (lf 1908903) (lf 1908903)) (node (lf 128107132035209) (lf 8781496933888400261134) (lf 128107132035209) (lf 128107132035209)) (lf 7449960491) (lf 3391803)) (node (node (lf 61027123601455) (lf 1144008871808827436) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192781) (lf 7010555471708161441828) (lf 62128917192781) (lf 62128917192781)) (lf 9372022478413690945710) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 1335320) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 8322023476) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 9445579732637779984420) (lf 1728707) (lf 1728707)) (lf 70926083956785)) (node (node (lf 1417349) (lf 139651063988288) (lf 1417349) (lf 1417349)) (node (lf 94905178124558541550665770) (lf 1004399484933111844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 9445831937515448074282) (lf 1728667) (lf 1728667)) (lf 1908953)) (node (node (lf 105014031999119) (lf 16107044916) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601584) (lf 9002749773083725561864) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 15906709733) (lf 3326217)) (node (node (lf 129205167038635) (lf 4295393304) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 8781415872393642328084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016824881924623630630956) (lf 3457359))) (node (node (node (lf 4630814725) (lf 1335360) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1144016568390221882) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 9445777891021384646692) (lf 729111) (lf 729111)) (lf 141303419347121)) (node (node (lf 783713206178758790) (lf 13422362648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9224227824150620029098) (lf 950362886877184042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810645) (lf 8781713125362212110384) (lf 1810645) (lf 1810645)) (lf 68727329366077)) (node (node (lf 1368227) (lf 113262180548666) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 8707709954294892953608) (lf 117111747289221) (lf 117111747289221)) (lf 7986798631) (lf 3211559)) (node (node (lf 33538393350181) (lf 1008922871206674456) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611405) (lf 9002857866071852417044) (lf 15906611405) (lf 15906611405)) (lf 62129856700463) (lf 3473761))) (node (node (node (lf 2617368583) (lf 17046986878) (lf 2617368583) (lf 2617368583)) (node (lf 63225610018867) (lf 1144046255204073536) (lf 63225610018867) (lf 63225610018867)) (node (lf 2023623) (lf 8707709970787567370278) (lf 2023623) (lf 2023623)) (lf 16577880243)) (node (node (lf 14295408773) (lf 123155906297886) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 1071972721602969648) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909264) (lf 7231979464182001549372) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304358953199)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8707601871202370748430) (lf 40136939708425) (lf 40136939708425)) (lf 15638257865) (lf 3326257)) (node (node (lf 130304812884133) (lf 94566321913900) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 9445480653445977653284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 1188989885655097348) (lf 123158389325876) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 33538661720085) (lf 1144037459111149664) (lf 33538661720085) (lf 33538661720085)) (node (lf 761931) (lf 7231970447087142141994) (lf 761931) (lf 761931)) (lf 2023667)) (node (node (lf 12550660251) (lf 139649520484396) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856891438) (lf 6936615357632695353352) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990891) (lf 8781695117560772362300) (lf 1990891) (lf 1990891)) (lf 70926889525345)) (node (node (lf 15637815461) (lf 139652204838996) (lf 15637815461) (lf 15637815461)) (node (lf 8560262138234951729288) (lf 6493992585651732906004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3408193)) (node (node (lf 61026049810471) (lf 837765192497971246) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595533) (lf 8781442902787499622436) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946257) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 61026049777679) (lf 95665833639982) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178579145) (lf 7674647265562168016932) (lf 132505178579145) (lf 132505178579145)) (lf 70926084202545)) (node (node (lf 5033287691) (lf 123158389325878) (lf 5033287691) (lf 5033287691)) (node (lf 34638307680295) (lf 950362884595482632) (lf 34638307680295) (lf 34638307680295)) (node (lf 614427) (lf 9002857878166480322602) (lf 614427) (lf 614427)) (lf 17249001717)) (node (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 140200551768223) (lf 7674512142180183867400) (lf 140200551768223) (lf 140200551768223)) (node (lf 8929278100447367282850) (lf 9445804925813288452156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249067233)) (node (node (lf 1908913) (lf 139654083887216) (lf 1908913) (lf 1908913)) (node (lf 5167996939) (lf 8707601874500905631764) (lf 5167996939) (lf 5167996939)) (lf 16846250155) (lf 3195205))) (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (node (lf 131404458746027) (lf 123151745286198) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632900) (lf 8781505953182282924068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107217)) (node (node (lf 43433863667727) (lf 123158389555296) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399648939) (lf 1044951123033391140) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 7010609521500759752752) (lf 1810525) (lf 1810525)) (lf 8523833459)) (node (node (lf 8191210140077751713934) (lf 13422362678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 7674611221371986198536) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3178773)) (node (node (lf 8633913991695816810658) (lf 112155286831128) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027432139) (lf 9445525680646158417940) (lf 14027432139) (lf 14027432139)) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 1220741) (lf 13825065027) (lf 1220741) (lf 1220741)) (node (lf 1369129474381430828) (lf 1080976068271767616) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103367511432038938879508502) (lf 9445831934216913190948) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9445818464107210014928)) (node (node (lf 7600842271574514024582) (lf 16107044888) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1548349) (lf 1044951123436044330) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8707709977384637136946) (lf 1843423) (lf 1843423)) (lf 114852565098911132447113276)) (node (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 7674728314962298044424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 3162411)) (node (node (lf 97318390292645) (lf 774706005648179230) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 9003074038853966594068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110620845065368920025317422) (lf 3228003))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 102266595197074) (lf 1144024264971616328) (lf 102266595197074) (lf 102266595197074)) (node (lf 5973385289) (lf 9445831935316424818726) (lf 5973385289) (lf 5973385289)) (lf 68727329415221)) (node (node (lf 10671546515) (lf 11543150636) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 1062952873400885308) (lf 69823350956091) (lf 69823350956091)) (node (lf 942183) (lf 7674728343549600366652) (lf 942183) (lf 942183)) (lf 9445881521099733975230)) (node (node (lf 1368229) (lf 123158993305676) (lf 1368229) (lf 1368229)) (node (lf 57729796874249) (lf 6936768483318561112078) (lf 57729796874249) (lf 57729796874249)) (lf 16175145161) (lf 3424565)) (node (node (lf 26941189349415) (lf 8265042159511796252716) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 7674611236765148987428) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452463) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 1008901982364893230) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360118984) (lf 7010609514903689986084) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129722695729)) (node (node (lf 1663115) (lf 123156241842240) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 950349691261059092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 7674728333653995716650) (lf 1810635) (lf 1810635)) (lf 2105591)) (node (node (lf 1810621) (lf 442420) (lf 1810621) (lf 1810621)) (node (lf 139650795946142) (lf 6567779555349635563528) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047258181) (lf 9445831951809099235396) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 1400875) (lf 86869740339224) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 6567788569145960087572) (lf 13758980235) (lf 13758980235)) (lf 68727060930667) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 1335348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1144037459110920246) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 8560172045895129923620) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074417)) (node (node (lf 96217938911371) (lf 10603446296) (lf 96217938911371) (lf 96217938911371)) (node (lf 138001394393259) (lf 1153037514090479652) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820749) (lf 8707709976285125509168) (lf 6241820749) (lf 6241820749)) (lf 17114816699)) (node (node (lf 6510092313) (lf 15033172022) (lf 6510092313) (lf 6510092313)) (node (lf 97926681079912863791333380) (lf 7231925392399170682888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3178789)) (node (node (lf 1417261) (lf 139646432968728) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 8560090972305744085012) (lf 121510062301381) (lf 121510062301381)) (lf 8855504637150434525356) (lf 3424599))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667154988) (lf 1080980466318344256) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1777815) (lf 8707655927592038826022) (lf 1777815) (lf 1777815)) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 10603626526) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 1153037514493132842) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 9002866889763781591090) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747998)) (node (node (lf 15369347237) (lf 14227767360) (lf 15369347237) (lf 15369347237)) (node (lf 13893181639) (lf 9002947931467330224136) (lf 13893181639) (lf 13893181639)) (lf 1621357445551800420) (lf 3326251)) (node (node (lf 130303739125925) (lf 1008893186271871006) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300559) (lf 6567788577942053109796) (lf 114912858300559) (lf 114912858300559)) (lf 140203907735787) (lf 3211625))) (node (node (node (lf 11208417415) (lf 107213927448620) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 1080976069077368908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973286937) (lf 8707655929791062081578) (lf 5973286937) (lf 5973286937)) (lf 13724936101522781798452)) (node (node (lf 3959676955) (lf 109962706092076) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 1071972722408276028) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925349) (lf 9002893916859104002108) (lf 1925349) (lf 1925349)) (lf 2105473)) (node (node (lf 11879637129) (lf 123159127523406) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 7674692289463813898254) (lf 114912455598217) (lf 114912455598217)) (lf 1925227) (lf 3424567)) (node (node (lf 26941189316623) (lf 1008900882853265452) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 9445498667844487168036) (lf 62128917192783) (lf 62128917192783)) (lf 8855513644349823500462) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 109955995140148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 8707709969688055742500) (lf 1728595) (lf 1728595)) (lf 70926084153425)) (node (node (lf 13624500363) (lf 10939760704) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 950352990869733412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 8781713122063677227050) (lf 1826971) (lf 1826971)) (lf 2007257)) (node (node (lf 4228112399) (lf 13690830900) (lf 4228112399) (lf 4228112399)) (node (lf 8657575999) (lf 7674584199774221926408) (lf 8657575999) (lf 8657575999)) (lf 7852564549) (lf 3178761)) (node (node (lf 90068884478223274941366282) (lf 837765192095219736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7010528441314304147476) (lf 1679437) (lf 1679437)) (lf 62129722466349) (lf 3359055))) (node (node (node (lf 4630585349) (lf 1597494) (lf 4630585349) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 1080966172667019322) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002017000365523092) (lf 8781587017975575740452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507057856721)) (node (node (lf 113810124955783) (lf 442392) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816351084699) (lf 950356289807319082) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 8707718983484380266544) (lf 15101305037) (lf 15101305037)) (lf 70926889607277)) (node (node (lf 352291) (lf 12482773050) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 7231970428395444469768) (lf 125908377215173) (lf 125908377215173)) (lf 7986815079) (lf 3309861)) (node (node (lf 33538124898341) (lf 1080976068271767576) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906513101) (lf 7231970434992514236436) (lf 15906513101) (lf 15906513101)) (lf 1957999) (lf 3318163))) (node (node (node (lf 1543577607) (lf 1335420) (lf 1543577607) (lf 1543577607)) (node (lf 131953275027628) (lf 123153624596544) (lf 131953275027628) (lf 131953275027628)) (node (lf 1827015) (lf 7231970444888118886438) (lf 1827015) (lf 1827015)) (lf 111830139851395719213236274)) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311925) (lf 1004406082808283184) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191888) (lf 9003074055346641010738) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304358985975)) (node (node (lf 10847144912193109418018) (lf 17046683712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893165191) (lf 6936642382528994508814) (lf 13893165191) (lf 13893165191)) (lf 1621357445551784008) (lf 3178801)) (node (node (lf 12685025453) (lf 900814488306352172) (lf 12685025453) (lf 12685025453)) (node (lf 131405532684431) (lf 7674593222366639472676) (lf 131405532684431) (lf 131405532684431)) (lf 132507192058063) (lf 3178861))) (node (node (node (lf 1188989884648439812) (lf 107214061666350) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 29140480991253) (lf 1144030862041382996) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 7231925411090868355114) (lf 15101272265) (lf 15101272265)) (lf 134706416615636)) (node (node (lf 1532059) (lf 123156845821996) (lf 1532059) (lf 1532059)) (node (lf 69823216705591) (lf 1153044112770859068) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 8781587031169715273788) (lf 1925351) (lf 1925351)) (lf 70927023743073)) (node (node (lf 15637733513) (lf 123159530176596) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443769540) (lf 9445579720543152078862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7181262891) (lf 3277119)) (node (node (lf 61026184060943) (lf 837765192095268910) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 7674638258362913259556) (lf 62128917192777) (lf 62128917192777)) (lf 1974385) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 548888) (lf 1204359) (lf 1204359)) (node (lf 105015105904807) (lf 1008916274136809524) (lf 105015105904807) (lf 105015105904807)) (node (lf 1990867) (lf 7231979450987862016036) (lf 1990867) (lf 1990867)) (lf 111225898279995991999184976)) (node (node (lf 1679493) (lf 1008922877850550356) (lf 1679493) (lf 1679493)) (node (lf 94905178124558541550665754) (lf 950357388916310052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 6936777509209513541680) (lf 2056395) (lf 2056395)) (lf 1153056760913527000)) (node (node (lf 999886538786652302) (lf 1015860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 9445471630853560107016) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3162383)) (node (node (lf 102816082649227) (lf 123151745204248) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124497688531386436) (lf 9445498659048394145812) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 110016382146554406048989228) (lf 3490127))) (node (node (node (lf 1122437) (lf 548928) (lf 1122437) (lf 1122437)) (node (lf 35737416622125) (lf 1008916274136809536) (lf 35737416622125) (lf 35737416622125)) (node (lf 778263) (lf 8781713118765142343716) (lf 778263) (lf 778263)) (lf 132507057660081)) (node (node (lf 927828394254614662) (lf 13690830872) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9224227824150620029082) (lf 1004406082405629994) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810637) (lf 9445795912016963928112) (lf 1810637) (lf 1810637)) (lf 114852675792889672658419804)) (node (node (lf 1400995) (lf 116560715481146) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 8781496930589865377800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6912794663) (lf 3227943)) (node (node (lf 59926672416805) (lf 123153624596504) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 9445579723841686962196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438324303) (lf 3490145))) (node (node (node (lf 4765048839) (lf 17046683715) (lf 4765048839) (lf 4765048839)) (node (lf 63225878454323) (lf 139646433460288) (lf 63225878454323) (lf 63225878454323)) (node (lf 1630359) (lf 8781496947082539794470) (lf 1630359) (lf 1630359)) (lf 16846315699)) (node (node (lf 116558232961156) (lf 131951999451166) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685099180) (lf 1153037514895786032) (lf 12685099180) (lf 12685099180)) (node (lf 843877) (lf 8560145037491505184828) (lf 843877) (lf 843877)) (lf 141304358953151)) (node (node (lf 11745419399) (lf 131954818023496) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874309) (lf 6936723447322287325198) (lf 57729796874309) (lf 57729796874309)) (lf 1908967) (lf 3162419)) (node (node (lf 15906218149) (lf 1008900880973873196) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 6494019616045590200356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191861423) (lf 3342701))) (node (node (node (lf 13490004103) (lf 131952334995508) (lf 13490004103) (lf 13490004103)) (node (lf 64325524299813) (lf 1144046255204171888) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007709) (lf 7674692304856976687146) (lf 1007709) (lf 1007709)) (lf 2089207)) (node (node (lf 12550627475) (lf 11677384750) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608856825886) (lf 7674485120582419595272) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1925315) (lf 9445777904215524180028) (lf 1925315) (lf 1925315)) (lf 70926889525313)) (node (node (lf 1351817) (lf 131956428636256) (lf 1351817) (lf 1351817)) (node (lf 8560262142083443769480) (lf 6567779561946705330196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3473729)) (node (node (lf 34637770743823) (lf 8264979110216524578862) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573321) (lf 9002803831672416895012) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946225) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 91277957943850287122169870) (lf 1144009971319963694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 8707664933691781955620) (lf 132506252353741) (lf 132506252353741)) (lf 62129856716849)) (node (node (lf 1171595) (lf 139648916504630) (lf 1171595) (lf 1171595)) (node (lf 34638307581975) (lf 1004406080123928584) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007643) (lf 9445579735936314867754) (lf 1007643) (lf 1007643)) (lf 16577896681)) (node (node (lf 1548437) (lf 131953073193006) (lf 1548437) (lf 1548437)) (node (lf 105015844126878) (lf 9002677715489687502856) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 9445831947411052724284) (lf 1876069) (lf 1876069)) (lf 17248952545)) (node (node (lf 15637815433) (lf 17046683772) (lf 15637815433) (lf 15637815433)) (node (lf 7181295691) (lf 9002749779680795328532) (lf 7181295691) (lf 7181295691)) (lf 15772246187) (lf 3227973))) (node (node (node (lf 1597579) (lf 11544059948) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 8322023478) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 9002866882067200196644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107185)) (node (node (lf 9961448981879698046982) (lf 1144037463741677664) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916399648923) (lf 1062965521542905892) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 7231970450385677025328) (lf 6510321749) (lf 6510321749)) (lf 8523833403)) (node (node (lf 4362330137) (lf 13690830902) (lf 4362330137) (lf 4362330137)) (node (lf 1663171) (lf 9002776794681489833992) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3277077)) (node (node (lf 8633859947400709554314) (lf 116553870213144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 6936777493816350752788) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309) (lf 3539285))) (node (node (node (lf 1351813) (lf 13826023502) (lf 1351813) (lf 1351813)) (node (lf 11216124835161333678124) (lf 112158508154944) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1777875) (lf 6936741474914936373286) (lf 1777875) (lf 1777875)) (lf 9445818464107210014896)) (node (node (lf 3422724115) (lf 1015832) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 1062965521945559082) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 8781496953679609561138) (lf 1827023) (lf 1827023)) (lf 114852675792886373586534460)) (node (node (lf 10773348927598900822020) (lf 13422362688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 8560226073697495678984) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3195179)) (node (node (lf 11879686315) (lf 954849988058808350) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929465358) (lf 9445795896623801139220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110621361578709332567638062) (lf 3309923))) (node (node (node (lf 10134610055) (lf 1008900885470511148) (lf 10134610055) (lf 10134610055)) (node (lf 133053390676130) (lf 8855446073854818779212) (lf 133053390676130) (lf 133053390676130)) (node (lf 5973385241) (lf 6936768498711723900970) (lf 5973385241) (lf 5973385241)) (lf 64329148440629)) (node (node (lf 10671546503) (lf 11543167020) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211759) (lf 1062965523153518652) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 8560172059089269456956) (lf 942187) (lf 942187)) (lf 9445881521099197104318)) (node (node (lf 11208532105) (lf 131955086458956) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 8781451897892126474254) (lf 114912455614661) (lf 114912455614661)) (lf 1974505) (lf 3506485)) (node (node (lf 26941189349391) (lf 8265060173910305767468) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 8560054952304818077732) (lf 62127843434573) (lf 62127843434573)) (lf 140203773255855) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 131403519221931) (lf 9371954891426951331886) (lf 131403519221931) (lf 131403519221931)) (node (lf 1080987069898670284) (lf 7231970443788607258660) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 70926084186193)) (node (node (lf 10403045515) (lf 123158389325888) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544503578646) (lf 950352989795991572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 8560172049193664806954) (lf 2056413) (lf 2056413)) (lf 2023657)) (node (node (lf 120958896783508) (lf 12482723892) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356260913) (lf 6936714436824497684488) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258149) (lf 8781713142954398154832) (lf 7047258149) (lf 7047258149)) (lf 3252619)) (node (node (lf 32438747504683) (lf 94561490010136) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772278987) (lf 6936723450620822208532) (lf 15772278987) (lf 15772278987)) (lf 59930564993069) (lf 3391821))) (node (node (node (lf 1089541) (lf 548916) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 139646433460278) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406084) (lf 8781532974780047196196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419363537)) (node (node (lf 113810124955787) (lf 11543085080) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015911276715) (lf 1153044111160246308) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 8781496952580097933360) (lf 8389369941) (lf 8389369941)) (lf 16846315707)) (node (node (lf 158336117375006) (lf 16107044918) (lf 158336117375006) (lf 158336117375006)) (node (lf 97926681115941660810297348) (lf 7674647250169005228040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9003074085041038983332) (lf 3195173)) (node (node (lf 26941055131685) (lf 1008916274136809496) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 8707664924895688933396) (lf 130306155323589) (lf 130306155323589)) (lf 1080994218401956012) (lf 3473751))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 116556554731584) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 6936777503711955402790) (lf 1728711) (lf 1728711)) (lf 9445818463007429755056)) (node (node (lf 12013756563) (lf 10603642910) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 846773492539424816) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 9445588747533616136242) (lf 8657838161) (lf 8657838161)) (lf 115457138711704186634616894)) (node (node (lf 1026915284114751620) (lf 15033172032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 9445669789237164769288) (lf 15503794375) (lf 15503794375)) (lf 13282160193960349040712) (lf 3457325)) (node (node (lf 12684992683) (lf 783720896652492844) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967695) (lf 6936723459416915230756) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831) (lf 3228009))) (node (node (node (lf 13356032135) (lf 95668450885678) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 1144026463994871884) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272277) (lf 8781442906086034505770) (lf 15101272277) (lf 15101272277)) (lf 13724936101521842143284)) (node (node (lf 1302683) (lf 112161729380396) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 1153024867290472508) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 9445615774628938547260) (lf 1990885) (lf 1990885)) (lf 70927023841393)) (node (node (lf 15637815463) (lf 131955220676686) (lf 15637815463) (lf 15637815463)) (node (lf 128106595131529) (lf 8560136005003482988558) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3522871)) (node (node (lf 61026184060967) (lf 9371954890327439704108) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 6567833613938326896676) (lf 53331750395977) (lf 53331750395977)) (lf 9372026984762365821102) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 116553870213172) (lf 105015240155279) (lf 105015240155279)) (node (lf 696403) (lf 8781496945983028166692) (lf 696403) (lf 696403)) (lf 70926084153393)) (node (node (lf 1417355) (lf 13087244352) (lf 1417355) (lf 1417355)) (node (lf 34638576115755) (lf 1004396186398179364) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 9445795908718429044778) (lf 1728715) (lf 1728715)) (lf 2105577)) (node (node (lf 87421577519247) (lf 14227767348) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575921) (lf 8560027915313891016712) (lf 4362575921) (lf 4362575921)) (lf 7852564517) (lf 3227913)) (node (node (lf 102816082665643) (lf 1008901980485435416) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 7231889370199221420052) (lf 59928820162629) (lf 59928820162629)) (lf 68726792233005) (lf 3408207))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 927843786141843514) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 729159) (lf 9002947946860493013028) (lf 729159) (lf 729159)) (lf 132507057856689)) (node (node (lf 113811198697607) (lf 12482723864) (lf 113811198697607) (lf 113811198697607)) (node (lf 138001260109995) (lf 1004399485335765034) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843421) (lf 8707908134668730171440) (lf 1843421) (lf 1843421)) (lf 70926889558125)) (node (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 7674692286165279014920) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3326245)) (node (node (lf 59926403964965) (lf 112158508154904) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738501) (lf 8560136008302017871892) (lf 14832738501) (lf 14832738501)) (lf 69826572574799) (lf 3375457))) (node (node (node (lf 2617319431) (lf 1015875) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1144037459110920256) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 7674692302657953431590) (lf 2023647) (lf 2023647)) (lf 16846332147)) (node (node (lf 10182981059645083369476) (lf 112160789856286) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311917) (lf 1062965522348212272) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714764496) (lf 9445795913116475555890) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 141304358985967)) (node (node (lf 10847144907794593103878) (lf 112163608428616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 6272631653468280750094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175145191) (lf 3211569)) (node (node (lf 15906250925) (lf 1008900880973856812) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092566125297862) (lf 8560036937906308562980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058031) (lf 3195245))) (node (node (node (lf 9740205143286557491204) (lf 10939269172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412517) (lf 1080987064193646688) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843417) (lf 9445534699940041080874) (lf 1843417) (lf 1843417)) (lf 8523800691)) (node (node (lf 10671579283) (lf 131952938975276) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672815) (lf 1153055659186454644) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 9445669817824467091516) (lf 1990887) (lf 1990887)) (lf 70927023743041)) (node (node (lf 1450149) (lf 131955623329876) (lf 1450149) (lf 1450149)) (node (lf 7969930299079227113608) (lf 8781713106670514438158) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3350935)) (node (node (lf 34637770743847) (lf 1080959575597154350) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858317001) (lf 8560081973902582349860) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946281) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 1597464) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 109959484866612) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 7674701308757696561188) (lf 1728659) (lf 1728659)) (lf 111225898279995991998988336)) (node (node (lf 1679533) (lf 1080987066810892384) (lf 1679533) (lf 1679533)) (node (lf 105016045559987) (lf 950362886474530852) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663131) (lf 7010564485504485965872) (lf 1663131) (lf 1663131)) (lf 2056315)) (node (node (lf 999903581552459926) (lf 17046683700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 6936723444023752441864) (lf 581699) (lf 581699)) (lf 15638241477) (lf 3211535)) (node (node (lf 129205167055019) (lf 102258876825624) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285802504266) (lf 6567833605142233874452) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 110016824868412175078228012) (lf 3391829))) (node (node (node (lf 10000343173) (lf 1597504) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 109959484866624) (lf 62125695688749) (lf 62125695688749)) (node (lf 974919) (lf 9003074047650059616292) (lf 974919) (lf 974919)) (lf 141303419314385)) (node (node (lf 927837190347636870) (lf 13825064984) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9224227824150619963546) (lf 950363986388828202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 9445831940813982957616) (lf 794719) (lf 794719)) (lf 114852675792889672658419772)) (node (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 9002857859474782650376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3260711)) (node (node (lf 59927477755949) (lf 1144037459110920216) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 9002866873271107174420) (lf 1695823) (lf 1695823)) (lf 69826438094895) (lf 3514795))) (node (node (node (lf 9597689991) (lf 17047249022) (lf 9597689991) (lf 9597689991)) (node (lf 92484965266054652776169490) (lf 8855355999663247949896) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023575) (lf 9002857875967457067046) (lf 2023575) (lf 2023575)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 10604216350) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1153037515030003762) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 8707718990081450033212) (lf 876645) (lf 876645)) (lf 141304358887615)) (node (node (lf 15503581351) (lf 13422788680) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 8707610878401625505806) (lf 44535120437257) (lf 44535120437257)) (lf 16175145189) (lf 3195187)) (node (node (lf 15906349229) (lf 94566321930284) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092016033906830) (lf 6936741473815424745508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773485263) (lf 3162479))) (node (node (node (lf 13490004101) (lf 139648916504628) (lf 13490004101) (lf 13490004101)) (node (lf 64325524299797) (lf 116009886015530) (lf 64325524299797) (lf 64325524299797)) (node (lf 761883) (lf 8560136020396645777450) (lf 761883) (lf 761883)) (lf 2023655)) (node (node (lf 12550627467) (lf 11677466670) (lf 12550627467) (lf 12550627467)) (node (lf 105015911243935) (lf 6051198663690790535176) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925283) (lf 8781713131959281877052) (lf 1925283) (lf 1925283)) (lf 70926889394241)) (node (node (lf 1908901) (lf 15033401440) (lf 1908901) (lf 1908901)) (node (lf 8560262142083443753096) (lf 6936714443421567451156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3506497)) (node (node (lf 61026049810447) (lf 837765196524503086) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178595529) (lf 9445525689442251440164) (lf 132505178595529) (lf 132505178595529)) (lf 70926084202601) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 97318524510375) (lf 927837189072076846) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353737) (lf 9002812838871671652388) (lf 132506252353737) (lf 132506252353737)) (lf 70926084186217)) (node (node (lf 1269899) (lf 102265520652346) (lf 1269899) (lf 1269899)) (node (lf 65425170161703) (lf 950352989393338382) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608356753915930) (lf 7674701312056231444522) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023669)) (node (node (lf 1810581) (lf 11677958190) (lf 1810581) (lf 1810581)) (node (lf 139650796044462) (lf 9445399573259522048008) (lf 139650796044462) (lf 139650796044462)) (node (lf 7315726437) (lf 8707800055974254477374) (lf 7315726437) (lf 7315726437)) (lf 141304291786976)) (node (node (lf 1908873) (lf 954849988058529816) (lf 1908873) (lf 1908873)) (node (lf 13893214411) (lf 9445471637450629873684) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610) (lf 3293509))) (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (node (lf 105015105872015) (lf 139646432968758) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 9445588739837034741796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363561)) (node (node (lf 9961593105863866925062) (lf 131952335093872) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138001394393267) (lf 1062972118612672548) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321741) (lf 7674692308155511570480) (lf 6510321741) (lf 6510321741)) (lf 17114816755)) (node (node (lf 6509813785) (lf 13825065014) (lf 6509813785) (lf 6509813785)) (node (lf 1613893) (lf 6936768480020026228744) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3424537)) (node (node (lf 8633913990596238000266) (lf 123151745286168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980293) (lf 7010564470111323176980) (lf 13758980293) (lf 13758980293)) (lf 1080994218402152652) (lf 3359063))) (node (node (node (lf 1613957) (lf 15033720928) (lf 1613957) (lf 1613957)) (node (lf 1369155862660497452) (lf 1144026463994478656) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1827033) (lf 9002776811174164250662) (lf 1827033) (lf 1827033)) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 17046683672) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026797) (lf 1071972721200316458) (lf 35738222026797) (lf 35738222026797)) (node (lf 2089183) (lf 9002857882564526833714) (lf 2089183) (lf 2089183)) (lf 2089087)) (node (node (lf 88255274414894044026257412) (lf 13690830912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 8707800026287440527368) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 3244331)) (node (node (lf 103915460059301) (lf 86869740617758) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 9445831925420820168724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 110621361578709332299202606) (lf 3342691))) (node (node (node (lf 11208351879) (lf 1008913530458210348) (lf 11208351879) (lf 11208351879)) (node (lf 133052920774802) (lf 1008918475039309900) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 7674638261661448142890) (lf 6510288969) (lf 6510288969)) (lf 68727329300565)) (node (node (lf 1677893641) (lf 102266124582956) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211743) (lf 1062952873400983612) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 8707746011679214305340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881518900173848766)) (node (node (lf 15637733541) (lf 13691224140) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614601) (lf 7010609502809062080526) (lf 114912455614601) (lf 114912455614601)) (lf 16175145161) (lf 3522869)) (node (node (lf 61026184060971) (lf 8265096202707324796972) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 8707628904894762926116) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 1080959576402952238) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080987069898670280) (lf 7674692301558441803812) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 70926084186161)) (node (node (lf 11476787339) (lf 131952334995520) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 1153037513016737812) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 8781587021274110623786) (lf 1810587) (lf 1810587)) (lf 2105589)) (node (node (lf 1302559) (lf 524340) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 7010501413119470108680) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 9445831971600308535400) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 90067113590792198824411146) (lf 1008900880973791256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893197963) (lf 9002758786880050085908) (lf 13893197963) (lf 13893197963)) (lf 68727060930637) (lf 3457357))) (node (node (node (lf 1409359877) (lf 1335350) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 954865381221597242) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117540287063797563540) (lf 9445615761434799013924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419363505)) (node (node (lf 113811198697611) (lf 11677319192) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015911211163) (lf 950352991003951142) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 9002857881465015205936) (lf 8389369933) (lf 8389369933)) (lf 16846250171)) (node (node (lf 303139) (lf 1015862) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 9445534681248343408648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1892455) (lf 3227941)) (node (node (lf 33538393350187) (lf 109959484866584) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027432133) (lf 9002812830075578630164) (lf 14027432133) (lf 14027432133)) (lf 1067481769849749676) (lf 3490135))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 1144030862041055296) (lf 16174686383) (lf 16174686383)) (node (lf 2023635) (lf 9002812839971183280166) (lf 2023635) (lf 2023635)) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 102265185058846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 950362887279837232) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537232) (lf 8781532982476628590642) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 115457138711704186097745982)) (node (node (lf 1368103) (lf 16107044928) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 9445831918823750402056) (lf 13490512007) (lf 13490512007)) (lf 1621353597059760200) (lf 3506477)) (node (node (lf 15906218155) (lf 837764092583641132) (lf 15906218155) (lf 15906218155)) (node (lf 113813078204559) (lf 7010510435711887654948) (lf 113813078204559) (lf 113813078204559)) (lf 132507192090799) (lf 3309929))) (node (node (node (lf 1122313) (lf 1008901984982138926) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 1008922873085821012) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564368585) (lf 9445525692740786323498) (lf 14564368585) (lf 14564368585)) (lf 16443662549)) (node (node (lf 1269907) (lf 113261241024556) (lf 1269907) (lf 1269907)) (node (lf 34638576148527) (lf 1153037515701092412) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876163) (lf 8560226102284798001212) (lf 1876163) (lf 1876163)) (lf 70927023841377)) (node (node (lf 1368201) (lf 13825441870) (lf 1368201) (lf 1368201)) (node (lf 128107668971721) (lf 8707709957593427836942) (lf 128107668971721) (lf 128107668971721)) (lf 7315742763) (lf 3359035)) (node (node (lf 34637904994319) (lf 1080958476891324460) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 6936768495413189017636) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762097385646) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 131948912050228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1745107) (lf 9002857874867945439268) (lf 1745107) (lf 1745107)) (lf 62129454063665)) (node (node (lf 1679499) (lf 139648916504640) (lf 1679499) (lf 1679499)) (node (lf 94902964506261946789871642) (lf 950356289404665892) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056403) (lf 9003083058147849257002) (lf 2056403) (lf 2056403)) (lf 2105561)) (node (node (lf 105014032031887) (lf 15033172020) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575985) (lf 8781388844198808289288) (lf 8657575985) (lf 8657575985)) (lf 6778560549) (lf 3293449)) (node (node (lf 102815948431499) (lf 1144009971319816216) (lf 102815948431499) (lf 102815948431499)) (node (lf 59929625468997) (lf 8560054943508725055508) (lf 59929625468997) (lf 59929625468997)) (lf 110016824881924623630630988) (lf 3440975))) (node (node (node (lf 4630683653) (lf 524323) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1080966173472718906) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 974937) (lf 8781695104366632828964) (lf 974937) (lf 974937)) (lf 141303419347153)) (node (node (lf 113811198828687) (lf 524312) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010609527555859234970) (lf 950357389318963242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832804045) (lf 8781695110963702595632) (lf 14832804045) (lf 14832804045)) (lf 70926889492541)) (node (node (lf 1351843) (lf 112162668904506) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 8560136001704948105224) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3162407)) (node (node (lf 59927477723179) (lf 1144027563506122776) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906480325) (lf 8707709960891962720276) (lf 15906480325) (lf 15906480325)) (lf 69826572574767) (lf 3408225))) (node (node (node (lf 4764803079) (lf 1597564) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 131949717749824) (lf 32439284441139) (lf 32439284441139)) (node (lf 1826967) (lf 8560136018197622521894) (lf 1826967) (lf 1826967)) (lf 16443662515)) (node (node (lf 14295408787) (lf 116558836432926) (lf 14295408787) (lf 14295408787)) (node (lf 68723570810925) (lf 1062972119417978928) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564942040) (lf 9445831941913494585394) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304358985919)) (node (node (lf 10847144912192639614982) (lf 113263120072776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 6936714440123032567822) (lf 1646665) (lf 1646665)) (lf 16175145191) (lf 3244337)) (node (node (lf 12684992677) (lf 1080958476085526572) (lf 12684992677) (lf 12684992677)) (node (lf 8191291231262545068174) (lf 9002758795676143108132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735759) (lf 3244397))) (node (node (node (lf 1188989885655097350) (lf 123156241842228) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 64324987412501) (lf 9372026976508780085344) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777865) (lf 7010609518202224869418) (lf 1777865) (lf 1777865)) (lf 8523800631)) (node (node (lf 10671579275) (lf 11543740460) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672799) (lf 1153055659991761012) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 8707908141265799938108) (lf 1892547) (lf 1892547)) (lf 70927023611969)) (node (node (lf 11879620745) (lf 14228095060) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 6125057704176870785044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3375425)) (node (node (lf 25841409253391) (lf 837765192095285294) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573325) (lf 8707655926492527198244) (lf 123709085573325) (lf 123709085573325)) (lf 70926084202605) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 123153624596532) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8560145024297365651492) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 112161729888388) (lf 1080987068958376032) (lf 112161729888388) (lf 112161729888388)) (node (lf 105016045559979) (lf 1004406082002976804) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 9002812845468741419056) (lf 2056347) (lf 2056347)) (lf 8523849851)) (node (node (lf 999903581552459918) (lf 12482723894) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 7674593206973476683784) (lf 614467) (lf 614467)) (lf 15638241445) (lf 3244303)) (node (node (lf 129205167022219) (lf 1008908577555300376) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249124504285802504260) (lf 6936768486617095995412) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507057873069) (lf 3424597))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446959) (lf 1144024264971190336) (lf 62126769446959) (lf 62126769446959)) (node (lf 581655) (lf 9445795905419894161444) (lf 581655) (lf 581655)) (lf 132506789224625)) (node (node (lf 927837191354310794) (lf 14227767320) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9224218816401005428890) (lf 950367284923760682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778319) (lf 7010609522600271380530) (lf 778319) (lf 778319)) (lf 114852675792889672658288700)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9445579717244617195528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 3309863)) (node (node (lf 59927477723173) (lf 131949717749784) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 9002947938064399990804) (lf 61028331806735) (lf 61028331806735)) (lf 110621361578709332567834702) (lf 3162467))) (node (node (node (lf 10134560903) (lf 10939170840) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406334308386) (lf 1008916276016054344) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002143725928598) (lf 9445579733737291612198) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2007157)) (node (node (lf 3691192343) (lf 139648580960286) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244535) (lf 1153044112099770418) (lf 35738356244535) (lf 35738356244535)) (node (lf 942181) (lf 9002866895261339729980) (lf 942181) (lf 942181)) (lf 140204578824383)) (node (node (lf 1035923583015338118) (lf 139651399532616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 6936741461720796839950) (lf 48933166948361) (lf 48933166948361)) (lf 15638241481) (lf 3227955)) (node (node (lf 8707709976289488486564) (lf 8264979109117012951084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 7010528450110397169700) (lf 1712209) (lf 1712209)) (lf 140203773485231) (lf 3211631))) (node (node (node (lf 109960357789828) (lf 102265520603190) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 950349690455752712) (lf 64324987297813) (lf 64324987297813)) (node (lf 680011) (lf 8707709972986590625834) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 1269909) (lf 109962840309806) (lf 1269909) (lf 1269909)) (node (lf 140200551866543) (lf 6272559592575707807752) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990851) (lf 9003074060844199149628) (lf 1990851) (lf 1990851)) (lf 70926084087873)) (node (node (lf 15637717129) (lf 139653010145376) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 7010501419716539875348) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3522881)) (node (node (lf 34637770711055) (lf 1008901980485582894) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353743) (lf 6936777502612443775012) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913489) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p24018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce0e58b470c16141c2a5425982c62c7c0be8b450a6a1d7438587391aca1d6c3848d55001605d459489f3139a0a7c0e58b35168e182c12c4d65826207840a98155050601645a0822115f535560058175165204dc0d58d8309d6147c2928529168a2d1c5a581b1037a2c8c59a8089034a069c0f082911aaa0a7c5968b41026a19440b18b1f0a6a0a0c6b24d938a6218042a54d878b0612826c1c1ab1add35e66c7824886870c841db83429a931fdc3ad47f186420d0a3edc7e30fe1096e3ea81c78ff21d52005c7db1ae62d2c0058d491659002e0be8b450a12058c58f85350fb6071c0058175026e096c12b8277160601240a685250a562d1c5a1831b1af22c8c69c856f02a6139c39c87f90f8135e668b81c7001635b614881370112069a6a4c7db038e002c14881371a911f6e0e3800b026e1f6c5968d7d05220994131865701922d2c13e8b028fb7072459181c700161f1e1498d7c8f872c8c0ba816302fa2c7c69c8b450a6a054c6bc81928e1f1c3c3ed46b78fee1cda0e3c1311b0d002e3e18b2d1b26002c0e381cb166a09c45a5817d02ea1ada12cc7531b3d002e6c98d6d02fa2d140b18b1f0a6a365c3e18b2d1646360c6c082590e8a1c2c39c8155001636845a385070f8d36860ed8d93808a364a6c2cd850e6d364e3e18b2d026e05342948b4b04e209dc59a810516053626386873a8f8f36242b7874b09ce1c3c3e34d6d82ea2ca409b81ab1ada364c5914d6d835605f45a28163163e14d46cb87c3165a05d45948137011235b45a48045029a13ac28285250a5614a40d38b4716862d2c0de856d0636194459a84e7053e1f045a0870b05061ce40a94d6d811206ac0b18b1f1b2e1f0c59681370b020694112822315f62d0402c828302a21cdc38487c91ada05f45a28163163e14d40ba8b290a0a14945a38d9d8c16152a6cbc7c3165a05d46cb81631a71365e0f08175165204dc6cb8b4102c605f458f81ed03d62d2457d8581011e06a40d2829f166a09c45a581cb0d6f2cd45a28b29168e182c18a8b47166a1a3c5a6864d0d6e295a2a0c32300d20f4c2a083549b2f05d459481e91b0f058c58f47c3826e361c58180490f8605342768d149aab06c40de8d55164536262b781908f87361c58180c9009205d45948137035636245918d9702c605f458f8d39168a360429a8d150e861d143a384f509f213fc32786570d5a1c24385870d16961d4c39c87c30a120554060800b009e2bec273802b0ae215bc07e8b49168e076459a82bd045a36746cfc315048936762f986150bd21b745a64d9b8b4e36662bb8579094136060d58d809b2f361c58180c9026e098a084c1090941360e59181ab02ea360a6c4cd871606032409b826303962d1c0e38b35035603240248175165204dc156819716820c346c484ff0056013c0b1817d163e2d140f485350c1605541228d8f8e6e1fdc3a94d89826e34526c3c1751652361c5918d890356071c0e58b35168e09f45a5816302fa2c7c5a285350a0e182c6c782ad168207a418682450eae365638687cd0a95363e32b813704c9362609b8d8909d613b42948b4b04fa2cd415182690042069a6c4c137029a00440098d8904d213e40d34d8985462cd413e8d891695361e0ba8b29026e361c6c78d93836236465a38d67808a359a6c7cd8702fa2d140c5817502c634e45948d6f0a4a2d1c2b7860b032236363a187091b171d4c1234d89826e14a432b814d0026099a6c3c18b02ea2ca40d5816302fa2c7c69c8b450a6a076c5a3856f0a0e182c0c887431b0b1c243e4854a9b07058c0be8b1f1a722d1429a81530e721c2c3a28d81832235fe2b781db168d35f60eb8b349af70d5c2a84d798e7235de3fc874484bb031412e4d75826e00440a64d738a5235ba6b8c137029935be09b8d6d808a05326a5c1371a9535ae190804d0a560cfa6b4c7f70e85359e292814c9acb054c12f8d638e721fe43ae4d6188de357e25c84308f0b1fcc3c24d5d8cae09a26adc209034135663eb872f8fe61cba6abc5850126069a6aac2a31669354e2bd85ae9aa31c343e184e69a9f07ac0f68afb1692023c6a6c5810349352e14e8d4984c6099400984ed0299351e298854a9a8b12c423684d48b6307742d6c5ad09d616c2060c13300b207dc0aa40bf817e00640604d419a8a35041f783e112d935166a0895b07ca255a6a1c13d01de03cc1344d4192c225941f489549a7f015429a815481e3111c22280f11a7b024c2504d3b8122128269ccb1f1652078c5914d37803e003c29383409633130c20b846d08bd2c1626184750e0a135a57ecafd160a09cc58c4afd84ee09d457e4d3589860fdc1c383d69a6703b408d4d2d898a34b2698c583034934be15f86af8d5e1ab4281437d81ee00aa1bbc37d08920dda215c3210856149c1a1479d826e14ac0a6479b8afe15f4250471181de03c401545538ffe1e722a8c55309b61542241c7ff0f6d10fe1c783dc887712142418441087e10ec36685b510260f04388879a9a5b0d2c1ed4d2b8d561b922f7c581035117b62f784f30bd90ae60d081a501e6160c2c284a0856f0ae424f82b69a5314c42b885c29a4f038c07a81229a4b08ac0af4d2381f20472690c2df1a3f095c1464d1d84ae0b141404d1b8bfe17e467b4d1981da0472043c0870116128268bc4fd09d601240a64d158192099a689c12f0285) (q (ReplayFast.packedGroup 6 0x376e3d188049bb3101c26c44018966100426a4b4996920c626ebc6790d35202640584c110121b326eac6a509820bcc33b86cc884b10542124dd387020e726e8c4c309ad36ae1a58daa8f471ef43d1479390161e4a6b3c13b1acd10b620b842c8fd71fb43f545558cfa155434d435588be1a6c2b183549a4713246914dcf87fa34b23a8c8110fda1d426e6c7fd0ef1372e1c384a09b930d9c22f4dc7859a1afa6e2c3cd017d358620b8d608ee31ffc3b84dc3882a0ca42114dc18d3e356a6dfc03b013d1da640587688bbf177c6de47a790161e9c2214dbd8cfe1a042814d5f882e357a3bfc7810efd36ee40887998fda1e626dcc45906f136de26483011a4536d623383f3099d36ce20d84a09b6302ac0154d4d898611d46a649cf882e273a6d7c27b18111dae3fa876a8e4f1fd43934dad8cfa19e42814b49969220226d5c5d707a936a635486a70a05369e0fe8cac9b4b131c35583010dd110c620b8430885b0cc42164da38a3216a26d0c41708591eee3de87ba9b3f131c18185d90dcd365e1a7845e969b15745a64d918bbe178c2814d818a3619ca6bfc257197d35f62e585d10a0535b625a810c8edb1e043b64d678af606926b2c80b1011358e260867705d21b326adc4c10cee0bdc3664d5588fa1afa666c2ef1999353e33b82e9168d353625a84d69a970d2c1bd47fd8ffe1ff23cfc79f0d7e1fd44004d4584ae0a025a3c4c10d3e1bc45a386cd1a731ff43ff880c8907120c3fe4b4d8cf6131c2aa85030d52172c3704b4b882e19c43cd85029693202c3bb4b478de21a7c35f4b45898635120a1c03902852d0e23784b9085d2d06044821f1a992cb603987378e6e1fdc3894b298a12152a014c7cd0cae00a428142938cfa0a4a134c4f909fa03341344b1f89b613742e04b03835616a239dc73b0d921fcc3f085c0885715ec044842a838f071c39649f58a7e27d257dc1dd0a4216ba508c0891ab51c2609e870893eb019c0af49f38172019422f49d78192098e09e826293a302040fb8192939f12c421847c3811e1f0a4e6c089013d1f3609e865704cd1f1e09e865b04cd1e1e3d987868f87082c0d2475f8a32169a3aec6b70e551d6e27684f90b5d1d161d483b909411d0e1d384a089bf17d426f4723869e00aa386c31b08420cb2385c13d09e613e40af801b04d51c2600c802102be13d413544df8ada1662215c1cf034d0c36237845e8527151c22f41e9809610aa004c1630011076604280b8829b1d5c07dc7f30f9900362ba85a8801703f407d802a801305d45948009166a0c546aa81e916462c7c0ba8d3902fa2d1429a800d0eba1c243a98b29048a182c5a381db02fa2d140ba8b291aaa07a45918b1f1a7214d4006875d0e121d4c12286011692182c5a385750a4a17cc2d440099aaa002c0eb89d10012352c0ba8b29061e2d02006c9d703d235fc5914009963e2cb40f48b23026605d469c817d168a14d400687450e161ce40a982831682030457d87430e121d4c6aa8b29029a00241168b490c02091418a8d7c801307a40ba8d39164604cc58f817d168a14d4596800d0e8a1c2c39c81550012001c3a3870d0ebe1d0c38487c900162ca40ec8b350526098426f865116961a3c2a58615169905360f481751a72355400589cd163e07a4591813302ea34e40be8b450a6a00343a2870b0e72054c1418b4101822bec3a187090ea63554594822d16921804123400d963e05f45a2853503d205d469c8b230266355400581370f8e273c1498295061a2cd45a0875b0e6e1c2439189d70326000c0068045020a0534581852b0a5203543e18b4293af07a459181370ade36423adcb1f02fa2d1429a81e902ea34e459181331aaa0554060800715f6064c116875a939f04cc0c8818f09ca001c00681551ac609823e3c1e9164604cc3e38d808f8710845a5475d82661cdc3a18155000e064a12fc7471b1203020ecc17d168a07a40ba8d39163e2c8c0998d5500162ca40ec8b4704be15bc30587c313ea0a0c3268b410dba0b64183475b8ae22d22186cd550016273212ec21d00ce0694279815e83e307c412241e9839207a212cc7370fee1d4c12141e984b216046b681e884b305f45a2817516522d2430081e90522355400581370392275c32385250af6053400881a683d3058c58f81e904ba09640e5825e84bb07a40be8b4502ea2ca45a48601001609740e581950c8e284212ec17d168a05d459481e9169218046aa800b026e275c6b3864683d307a4596817d168a058c58f8535026235540058175165216043ad8afb00b207ac0aa87370e121d4c12e8223168207244e782a3166a0c3412285f30c162d1c29285a88eb7160409b808f044a07240d2425f82ea2ca40be8b45168e182c0b18b1f00162d2432381ed13e907a60b18b1f02fa2d1429a81e90e121cdc6b2825d839209666aa800b02ea2ca409b8d4f139907a60b18b1f03d20a0c5a0817d168a35540058175165204dc12c8045011205342758525034a2d1c111860b0c8e275a12cc7c902c62c7c0be8b450a6a05d44f98b2883d307a40b18b1f0262002c09b825f04ba19445818b4b009214a40e4814c83d305f45a28163163e14d4098817516521d74385873904b22d040f4828302a509660b18b1f02fa2d1429a875d0e161ce46b2875b0e121f240ba8b29026e09640f581ed15f62d240478581034a) (ReplayFast.packedGroup 6 0x3acc68c80ed023e03640728db09d7f05742a44ebd86960f341bd42938526057a1c7c45b01ca0f5c1c7802a9d7711bc1bd4eb98086011c2174eb78a3206221bec0f50242047c072837c9d6b36f43734eb38972346407a80ed0896039408f842f010a011c0154e71808a39c235fc6a10d7d3ac604280bc9d5f36a42efc6e30bbe1b92756c3fd0bae192a755c54d1d531ecc39a4ea781da12ec0864ea581ea00aa751c0f9023d3a86225845b06f103d607a80e302393a7e33b828c9d3b09c41464e9b8bc20caa3fcc0f50ff13a66076810c9d2f15340398e958e2e1f3a749c3cd08193a461c083c49d1f126c3724d2581ca3492746c03b1c193a2e350858f0d813a26077839109411d96077810c884712ac19484228503109c3b282809d0f16543604e858eca3512741c1ad037606e463f4e81836606d46554de5801e379273fc0491cfb14a46b84e7b8022008406d404b80961fc273cc4a5084d39de3c6839c9ceb12ac1ce87a1084d39ce12b892a826704cc0d681429ccf06cc0dc8c6e9b5f399c7398daf199139ce13882751831399e6218e671a09202640484bc9ce314940ed8d709cdf0ca42124e6d857634ac15b4e6b810207940c74e69839e359a733c26d19ad39960ca82bc833306642814e638086036a3b6c76d10291d963d187649a8b0b346a24e61893e37a25a1c34b07fa0dea19ac33501b22d0a72fc70f0b3539762ec86e6901320243da4e5b802201fa6fac4631be939662db86d084bb023c12e4e57816e0f7272ac5690821394e2c0821f0349394604481a49c9f0c942504e4d8bb22c4a725c5d707a9371e3348dc69c9314f46d44e4788ba048a722cda90dc1390e2ba85029b8f1a846e34e418d560aea2f0c7890e6917762f085dd0a0538fe291833e81ef03dc056811a9c7b12d46e84e3b8076385a211c4230f420e7a71cc791102538de35586e89c6b0d2c1ea465d8cf21972719c047067938c60238527068138be05580b10055098603382609c5b12ec388810c9c5719ec3704e298cee2d32713c5610a05389629587f0890312041ce4e2386961032710c45907b9387e20b84a1085e011c1d38e029c3b011c19f4e1b8982037c33b87af10261b2a70cc3c11b761b2a70bc085013d37e61fe8df89c2b12b40698669084d384e020807e9c2311bc33883331b41383e2b487f49c1b017403f4e0b8602382635586e29c0f203c06f87aa9be703cc3558df29b2f01946cb46cf8b6e1b3a702c4810d95380e043809e9c03140c1c685cd07a937fe3e087ca9bfb00f403f4dfb8076027c00c807e87a31e6c1e883909bf30d2c1eb43c3868e0f0a6fbc4750e0a13626fac329084a0e643d0c78f0f4137ce37083c9094136ae6dd86ce9a4b038c0154b4d8d3e1b325a5c527067d28461c383d493a311d425a84d49017344c0e3824a8fff143468947f981c6033a3fbc79b0bd51fd628e833e8fe7159c1bb47ef87020f023f6c04b067d1f962db82f50da11f8e1a583728fbb018c22f47d5866e36823e8c5210a461a6c22c83728f8b19bc5a542b982760ae23dec701169900a609e80288f3b01143ce478187fa36aa0a1c5170285097609d825c89bf141c26f44cf838a284225fc13113a10546098815084c304e46924135826a09820aac13102a90566098815882a704c40a941938266064a0c7c133031d0646099819086570c6c195432d86360cb2197c31b065d05060978140828f04bc0a343c3897e0f0a213c415084d108e20a8422897b12f426746cd89821b32367c4c10d9d1b2e26086ca878f12fc1e343c1897e0f021e2c4bf0789051609781448ecf1e043b347af8f7a1eba38ac7f30e291eb63fc87ac8f071fe43c1472d8ff21cb23e0c7f90fa91e3e3f6878e8e9b1fb43a647ab8fea1eaa3b1c7f50ec5194e3ff8652890f1ffc243478d8ffe1e323b7c80b0edd1dd63ba87e48f671dd43e847898eea1e22394c7b30e511c863d987208e2f1ecc38b47738fc61dca392c7e30e49139e3fb84e68f7f1fdc3ee471b8fee1c6a329c7ef0ca5139e3df84e68f631f1427347ad8f82139a243c7b1090d110e3d684428f571eac22147af8f5e110a3d4c7a90885055e09881569b6b12f46da4df1855a068c27c81a1004209aa6aec6570196099a216c46f096e10b2368c4c10da12d0e20b8b4293eb04e44fa47c382761f0a5a0c13b168134ce2648d329a6304f46ae4d2b827634c2589c4c71a5510fe262843e8bdf04ec2f7433b86420cea1a0c3210681197620d865c819f1074067415f8272057a0d0c13b0341135626184d489a7130c2694433882e10ca217c417085d0e461928390867b0c8419e433f86420cfa1ebc4c507ad136626184d8835304ec0d441a38276068a0d3c13b034d069609d81a487b313141ec43d5898a0f521edc4c507b50f7626283dc8dd3131c37446e1898e1b82372c4c70dc900260048b1284d704f41354267827a099a132c13d04c9345609e8d1482431324090411b8992046a08ec4c902391b8e26386e28dcf131c373440188e61002215c13b0855355e09d8d569a4f13246934def896a135e261847309ad37b63758d4c9bd7130c23a84d6824713240914d19899234626f4c48d0219379e1a6845e9bcb006c06d4de38ac61a6a6f0c0f905fa047e264811e9bbf13141a5845e8803130c2004dd9898611dc3828dd89bbb20143c8c7bd0f21))) (q (ReplayFast.packedGroup 6 0xcac7e8c7830f953e8e1c383f51c693b8e7718fa29b67140c3578db2886b129c21a46818d021b8a779c0f31de53f3e0188511028911e623c83c09f9b1dd43a04d6193b235827e5c13d02760ada7e4c5230a4236827e3c6e30dc217641824fc589e616a27ddc2d71f751e7e256879e9f8701740154d3586a634d27e0c97712ba0ca44b34fbf920e08fc4c04fbd875e38ca202c4b3080a13527ddc5910d793ee603380b89f370e647cd86ba9f6f22bc11f88c29bfb37946fe433186620dda7dac23f06313ece1fb84d4866f0cdc7a44fb1813a0b6a7d7c7750e693eb6250879b07213eae1208aba9f530b640864fa783922732743c1ab1c051d4625782d51d0d08163a882049f4b16141c84fa38d5e12827d0c58f1f3f164c47b4e4d85fe39324e7c46d139d1c8e19187229f3b11b475c8f8c9f370c9c32f8f488f3f034c3cf4f99847a23f27cbc1ad18313d962578f649f0b13a47c24f4789fe13ec1928f46809713a40254f95801e027a7c9c0851f23017405c4f8f955a2a441398ade9c4b01347124f8d88da273c5a584848feb03fc25040af8bca02ba1cfc09303510e6e1cd8479073d0da61b487f49f170fec1c84f89879612827c3c5230af2169a7c2c4f30b4d3e0e1a7807b06f13e060e289cc9eff149c02387f09efb07542d64f7b888e12827bcc4c71aae022425086a9034d10ce290852308653dde5a780e7178d10d61c083e30b7a10d43684f7587c63b327b9c5251ae1065e0cb82bc9ee3321463781b917d53dbe25c84a09edb05dc60c4f6b898a0d2c1864f69832a08c27b3c18d19093d963508f648b3f167c2814ed79dae19127b2c2cf1d0d031e0768d19023e02140634e2386f2388c1bb4f638d3e202269ec4c70d5634f415e4f6187da256a6e6c3191b9a1af2366c00f002202e2240c7e70fd235943c686cd08f711ec24049d981ae036401542c7858a0b2416389d89cc7398c0864f5f97ee3a046354b6185fe1aac07982d91cc92d665b78b5903662d82744c021083a3a227aec94b1c2a243a7adcca5195e10845cf437586f60dd428e87f09eb3245c09488ca9eaf0fc41f2896a80f320343b8829a80ef01dc0008078887f16d43688dbb1d2102be057843e9eab0bf4691467f8cfe099a1fdc47307f613527a9c5b507ca1872737c4ab1cdd031e07280c700553bae455812911813a2e2578e8a87a3122c1e847d18a321f423f2c6770fc93a060d68e809c4f129471342998d3e0a62035c06b1dd531a62c08c689c2b119470a4781898e1e020a1c12f0285133e09d84ce8cb3196427c84f50bd6196c374448588da1212340c6810cfe36a46be86e4861b105c1864f51882e12e47a7c4a107a302441e84f4d81f2046a7a5c2c91d151e7e334879f084d3b0e2388ec29c730f9471c4f4988da12c46d04f478d6212827a2c09d0b510abe15784a09e873b6c0ef4f41994a2da40f28c789c970c941918e4a9e7f11c479ec4b9085d3cee238842e9e730a741354f33847a31aa798c7011c553bde77385a70aee1b82713c46109791f8e1fe87e2890b12c421742998de2358a14bc299090a0a5a362c55b1c4d1af635e847b0d892aee2c8861c956b023c2c08ef695330d041dd4a9595322ad455d81b915292ad60d78f3295332b4c54c81b315692b5e0078019013d2a9e7988aa7037206fc56b4aa7953206f45534343808e148c1a148738baa173c281487190e221cc2814f3794a6271c09389a89cd302247344ef3827a04ec15f4d3f80b23bca098c1311a7d3cd6754854a9e6706b454f4f3195d22b4c0dd8a9e9e5f05c43234f2d81120682328c125138104d632881349e5727ac37b89f09e531efc3e44f278e661c5c0384f258e2e1cca53dca7b0dee29d2791c3bf12d93c86030805d04653c7e2b78192940f16d45034f1d8ada166a506c6fd0de22832502c9ff0dde281278dc75d0f513c6628a86510cd5030e10e80c29e2f01547844f158eaa091a53cc6ff0dea1bec53c4f1380aa055a788c4c5099202141454f0f8ae2064a786c6011e1714c42a647a980b2080c78446538ca61ea2784c53702a93c1e04280ba9e0b18b42f64f03811e17ba780c1551dff1534220c7b30e810a2e02e80ba81871314264808f00ce030a144c28b08820a2277ec08f043a069277dc0311a253be66ac859a9deb016477a4ef7844a069277ac5351de707ac1238d8f02a93bc626d84e10b353bbe03987890e313bb6093812913493bae22e86e10dc63ba62a1822902bd3b9e2ba85a69dcb174c1a883d49dc712dc1c383f90b420cdc1dd442388c6108a770c5190a421a6a1f3c46707ce12f276fc467095212f276ec0671d8910d640888130f321eec1e0843509793b6e04481a886db010428e836d067d31a610681a497eb1fac3dc4be597ca31f460881ad19512f965fa81af03722f925facbf5036631a276cc5811ca13b5e2eb84090c9930861ab832a97e32fc476b8c21037a302a76bc1b9037633725f8cbf1196606fc65148cf927a22d409388ce9dab09d45e34ed38b02068a130c54304c13b46258846d1ba13b3e46183f111750dce1b9818706e92d0e2b38b429d9b129c25e4ecb894e0fc425e40ad816602b40154ec988123b1e32683cd0c890126024804d085d3b160af86810a861ba2761c4b91b4139de73b87b69c730e042da839d1c721b2a760c2650cb619643714db181ea) (q (ReplayFast.packedGroup 6 0x112c23889e701a619a470a81250f4a27043b38db71a8a277a328c8e910ca0c0432848658cbe23a44ea82d313b6219443382db13be095c62689e718e3034c7428e14989b0784338866f1afa09947158cc5034631c40fc81e7189a05a464d49ed9e561bf437889ec932323a437589910dfa35344c749f1825627524e1c8e10dd623a482c8991138627c437b8d4d13d5270e4e188e8a0b31bac37e86f11a9a27b44c783030ca1270e18181251385415e28c861f0b514156028836100e63a542a85053853a0992060c1f700b2030405287210e7d023608b808d017302e405f4a019402282437e8a0e86d30ebc1b450518a3a3872827c5310a9a1f2435b81f902611d0e02387431c0541363df85c29dff1f3c2a7470d8a6a0d84019850f1ffe04c42c98efe806f00dc386504b8a3e35ba780c53500b23c02824c36b00fd04d60628134a08f1f2c3e78ff30e2e01d2822c5351915410e0208e3ea0831bf44b1503f88b21a6a81ec5af09f219ca81dcfd10aa140e62c88dcca06f08447dc45e18a2e0cb42f08142a06b00ec03f50339a4a117a1e2c3c51c4d331e33d8701198e1a6a7d8cfb11d4d40c633d8e08a05f1b1434d502d9d521542747c67b1c1538867478e209fb715a47ed502b8cf61c0c705457f893e046a1c8c57f0721407e23b8dde9fe319542504fdb88ee0dea7e2c50b1fe13ece07c86ab06020af27d4c5370ae207e480f4d8598fa315c0fb8b6c991736140aa4b2399160d845914f899a0632140fc8c5e9ecb0c0c05b86e90936127c1ee845b02453c6e4a686ef12a53c4e206842d081d3b3600e802301793a0620d826a9a3703cc7d44bff812202f24fbc08d01da02ea4bcc4e91f890a5614a81f5050627da4bbc79b07920e424bac64104a525ce08b8f889297252c68d8cef0bea33c24a5ccf319f2182467e493b92763a0c7408c6492772fbc60981b117b9065e015800b032d24a62e68e34805f00bc284836108420cb47e8854e922b00c478989018eba344a478c1ed0b851fbe3c98d650fde10f621e86ca818f010c06348bf89663eca3b8c8bf1295119e23383ed1eca120e2418ecc8d9f006c731407984ae01e46ea42978d3e1b3a144c80d101e20543b8876b0efe0a5c4808288917f22fc4b948d7896a2c1245fc8f111ae049445f490183c60c62478c92908ea25d44bb88f105a62452478ca4f12f20ba44bb86f11c5220543bf880f0ed619dc5ff893b117e037c146831904aa08fc120890111e20bf40ca82d9056d2ffe5ff897692eb25d43828e3c97ff293c4bc86f117fd331e3de86a71e612ffe49482df17fe25e433b8e29101e1dac45f80df198d2ffe527897397fe25ca1e2c3c50f69391e1698318998f348448a42bb85fa0aea603cd01183206d46424bff825622fa5dcce470dd12ebe35582da84bf097c25f46e78cf61b9a52ac6dd045a17b2528cfdb14a229543768a52974b14741a04b85872a0d741954b7d8dfa27a25bdcf1b028909f629b8d3e84f309f413c8ba504f609b45d7427d96f609f460b827717fd09f6137827d180d2dee5bd8b7d04e22e125d2c279174a09d45dc427984fe09e41398cc6a05317ec78e5027899a2532812c5f91e392ece812803500722eca812cb7d006e3032811c51504fe00d40a24f2580663c9403950218a1a05123a5c7410e96407e0aa8007032539163788fe49b7b175c6de8e44a03b0174758443f87ca10fa464c8ad024a232280dcf59121d4066474812b11e5388e8078e23082139ce49e8e73122d3bae77588b6a02f405c80c8b8704de302280cc27904da2ec280bcc19177609cc6645015967e0d846764017804a005c04f50138046005404f50118a4e3872807c47708ea1042806c38d07b9006e00d80210179402e30b836312b540262da83c49e4b3c940a15007811e06a2802c8050f76389a0d0c08f0341400e32b8264a003141c29a83630c1215327ffc50b02623ff619587830e713fce28b872d0f063fcc0a24edd9e9e391a762cec51dba03940914ffb8b06069a727c4c901da393a7fccfe315b90f163c98d650789136623a84d881730f541ec835301713fde79d86729cb301640f58154823f03b408f428f8cee0a3a0d1c5830345381620b841b0ce50f1e1758e58878b0f1c1e2843d1c093fd635586e09fe7034c1964ff186c20caa0c7c081031d3fbe0e58f729f0f0194034845f08e237927a5c26304ca006c27a815e94e711d43818dd08b0b16140d24a4f88ea1c0c71e4a4d94061be450045598abe15646d44a3f947e1bdc37e8a72947f29343778a4e947b28f437786fd147d1f5633884710fa939e637d8f4a87a312741e847d188ee1f42737c4611cf10e961d28f868e17118c737439f8b0a0e7a384c21b055a1c2438581a886ab15541aa4e1f8972387a6f9c4c51be50e3e071838e9e9712bc7a54e219c421b9a531c6570ce528f651e86f714c53fb62ec8f309fd70fac7d5466785ae199a7f4c6691f753f9e29086729fcb1a7c3604fe3883a106c1334fe18e0219ec2b2869a9fbf1a2c7eec69708bd3f6e7ed8a5b0df229627edc6f30dde295a3d8c6ef1351199e2c886c08cc3198433387b09c9f10647274fd989521b027ebcfd71289320e67f8c83036232ba7ebc3f3129d3b8e1c383d89b97105c262838707f23b94771442f898a372a19cc339085d3f56051896e9ddf3bbc1954fd38a9a) (ReplayFast.packedGroup 6 0x2b0c4f183150a2a2afc2718075075a2ae42c986399e6a26ba13dc135135a1a5456186390e0e16b41c9827b157e0eb609a89e3062a145450a87870f9e153c1b083ac942b26441d6c181150109ee4d681350c7216b47e289e3062a145424b844f0a460eb42d48ac10aea2b1c37485ff0a961f2c396814504f609d455c8f39156d278e29a8169155d26be8118fa0935b0c5422781350cbe11140c1869a93430d8475d431595923d1c56483151f2a2ae4348813513c60414702868f0a4e2b2c0c08abf15862a34226844515020de40738361135e268437e89ac93c71224222868f1ba10c5618a8ac880eb2afc01c8ac3026a23a422684451a2606040b4873315020de4557871706c201544f1812b00e904d6559813515923d1c56281bb062b0b1c3478aca826b2acc7f981bb158a0c5409a827f1f4104d620b8343157e3f1428a8315083605143958d49020a0b6c5468291084204d450a8ab7061e414c55e4ff395660c5428a841b083a099c16d8ab7052209d40a0872b1a9204d47d04315957206e418a88e89fab1a545654e438836106428c8e429f8b105c01c8343157d3f0e1ab836106c62afc7de8ac09f5701440394fa59de2152a79cc41b083a3ce27d0c10515193e7601d8419083a02147e14f95837e06cc5624f7b888a3dea7b7c5370f523d967e685c29ea71ea439f8721014d3aae298803106c63aac6894f478a42381279ec4e909d617a2795c4171edd370e2318dc29e3325541f88958879f131422683cf09413c0e0a18d3119cd0abe15882ae9c83089c7a54dff920608fc4bd4cb786b6393a65accb5196e181c65c4cb58bee17f465a4df781f23902336cfd5120d19ae1ff8df68b3b20f4428823f1051144e1b0832c89cb18d47be44e3807209ec81087350f661c3c39887db0a2606fc35c866b0cda1394271859d0652153a084c085079a019c08444df8a0e14c426f8dff0a993b063188e929d7700cc7ff4e9b806a3fca727c0391c9d178601c85e0970b143c5c24e8584ea3c621e3c6f5078d39fe28b8e7e854b06c4152413584ee04d2494c57520ad0e361c6892887a312541e8409381263e922c2c0930b091f5625b87d49c97392c14d435585360d5269ec6fb1f5503f607e8d3c9beb12ac6fa4dc7895a371a258c4b11f3939fe01c832e83e30c440f84e6f897612e43f84e4f8a2e3a6c0a14e3f808e0d0c1db8ebb1c7d34c62888d12854b07940408f1e819b0a940668d309c9309cc13b8c42867312dc19c4e3989921284228811c9c130f8c4b64e0189f213ac3394c619d9e23025dcc13b00220094047837c96eb144477d4b5d96ea31840f98b5c96eb07b40f58b7490f3089478142978df60bac14b48458bca3d92369c3030bca02dc7108f650da62ee241ac4191e8d208e6d2845d1b6d0a6e41a829b104520d641e81251039209e25682d310f10a6e44a884b107a11d414d8845106a20cc42b902b10ba209c46b8850904f0a6440887eb0df616d47008841096a027426a882707be3eaa700c58f095e1bec33b869f1c71367e44a884a9aab19ec3808ff4913311dc1bc48959aaa20f2365c5b50cee1b2a431c863112a1bbc44c4c678cf61c047054be398f6319c0dc8be29aab04ac40e489b990a32c40d88d009107121473f8f48821308ac05e41018202042214dc83d0536207243cc6691a9d218e37b885c853704ac14d8ded10950a6e14d84fb824a208a202c47508090a6e14d84ff052213ec3588e4f096a04ac425429b824a0a6c0958a4f10c50eee190832509760eea3b7c67b11050a6e527829b0ede1a840958e0110f1220e3808d9e8edf293c3b7429b9136353414d888291370a6c38188838256226a14dc29b06421a3c761429b898e11c470480d108e20c8419284191c7a03b476184b90942197c34e829b0edf04ac451429b853604ac441429b859204ac16f88791a8a095c3b087630ede20046aa829a9c130c8479e4e0188ca0b4c3cf4dcb81e60c226acc56d0a2216646ac8efa8b8f15ec77e45c58b8a13842e3459f8b46167a01bc50906c200da6bfc4a9200a371a68fc0851f2a3ac2638c6691cdd313673681a509f2099a32cc65904cd2df61f585b507891db617986770eda375221ac2f5086927c66f080b711dd27be25083a31c0527b63cd85f08edb1db406f8d1e93d701f423b8b4293cf11c46af49e18432094a4efc3e50b1e1a7c72285b50fde1fea239c47311d5135e05b8de088e7277c23984b509aa0f7c1fd84d7080223a416388f711da3e8447784af0e0623e434f85b50fde1f9c3fd8f53062a39124efcdd911e901260248e7c93bb116433c8e0093b7082c0d049d591da0fb447549c386e210423b4c7691a4127066ac8142932300cc7e2498f8cd231c24c6c67b0dce3924371486b98922d8c0fb8c6490d3125c7154867883a105c24c8e6290cb00f406d4767896e372a328c2df1afd0b1e6f688e90ca20b1c4f8898c8ca319444f586ff13dd194637d8b7c858f1bac3b386510cf6382476082db11d21b9c2ec88e110ce0b1c37e82d3131e276c43289e705ca19a466f42c793ba278417282c71afd219e3b386510dd61b9c2ec88e10cf61b8c3538e0911d211c47f0867110ce1bf443588691af9219e4c7886513d51d9e4f688e88ca323a44c88ded0ca204ac4f5465191d2270c6f689ed13221bac37d86fd13d227544ed86511fc2)))) (q (q (ReplayFast.packedGroup 6 0x356c406880f0ffa1dac35d8e9d0d8111fe70c847f1c351fbe2da869f095e163c1c087ef0f161fec7cd4a078b6e281a226c2ab0552024c25043cf80d2113425083cf17fd327e00a801d08ee01fa5fbc26704f1288609e813704f126ae37b86fd14411ec64d587b1134d2f8e51f8a48955304146af41af97c606bc0d98bf6835f06bc6074a9b84fe327a545ca8b153609dc5544de38062370e02a85351d2d3686284862c9b3b2d5c5f781e517b9363664081f316bd2fce019905489b7136c26e85c2835f2f8c0d78bf297ef31ec0d68ca697cf3dc45f38f9719612f9e73381af17f92f6e191832507aa0a6a49dc93b1b1a2f6c0d781bd17cd2f6e5fb81b717b5363649d8e83037e3d7a6bec089034d3526224903e999b2ad42ed858507ad12ae2558dc290e7176c14d8872991707ac6224c6f98de06ec64a4ba597d62b145fe4acb807e3dca564ce2f06f92b1e1f78329073501260248da0958b06b40d88c3e95873fec2504ac1836239c45e247c79da2036a15ec2b70f8e0af255fc67b0dc52af624d86df07b912de25b84711b412ae623a84d4956f12a437c86669567113c76e4aaf88ee19ec3808de29527113c3cd8dac951b3d243f689ce8d7b163c37d86bc950f3bac543812b024a2362543c94d024e2342540c3011bed29f6112805d079a293252ac5f51e39293604780bc942b18ac318837a8e6f01c439b8f16941f29a43788a669417131c26285ec9413381434d49ff808e39ba4e9c9d313fe282437d8a0a93c711c422f49d3949a1bf437f8a0e935b0a6c2f58eaf0bcd21ee0d881e51b1a0a92241c6f9090521960ef893b058d0cde7a483370666102a3edc6a70d52364475a47d98a6a097a392c6a70d5235f475a448387e2120c745467188e21c94338869a8e63095c66647258a3a146c6d046b985be338231cc5070ada152c79485c08c5b016429a81eb1915186e0b48ca28a7b119414044e384c2317a24bc1f703fa316a20cc5251d6d104e20e8e80875b2d2471443418c8e1c1a18ac21d034104fe0f6813e84f707cc123426f879a18b452a413f8a6e054a03ac1e71e1d00de03a8a9302f601d4549817d006d02be3c387d90f9e3bc42a64037958602bc5598a8100ea2a4c09f804503ae09ec73881051ae239f43ce8163158a2a342828ac9157e2abc30580370a6a09667e8854c828f134c0f68258827f126424b841b083a04fc13382be827f106c20e826b156e2ae403a8a93082e011409f826f01b62a3209fc13f00ea2a4c55c817d150202bc5598075152639c456281bd158609ec0a389d30296381450e86b91591051e20b844d088a0de41bd83af1c4904fe03a817b152502be03a8175152501d620b841d015e01d44328a8c826b18dc2d340c58a6a396203ac075159200d409f8ac30a1a02bc09a87350f6606040b78ab3155e14d47a38d9d158901d603a81ab006a04fc561850d04fe051c05780c5157e0c545578181027e2b0c29a80af00821cd43d9872b0d6e105c5598e59150e0eb41a0835706d6035430b8ac0875b13c47ce431588321074057804102720184015809500e9035628685350a99031603a81ab006a04fc561850d04fe051c39887250836107421080d5018a099c55b413f830e02be0578315156502be5408031026a1cac39a86b70f6602bc560813f158e134c5578171158614341b18f0c827f2a040578ac1006204d439a87b3027e0eb45614375849604ac03b413f950202bc5608031026a1ccc38b84170a7a04fc7218139002a2abc02a807306ae0d745d28abe827f2a040578ac1006204d4399878700ea105c2268445158a2e1455f851d008e0d0404e8374815f2a0401881350e5a1d5439987170e621f6c39586b707be04fc13d8ac30c7202bc543805100e211ac2718ac300ea06ac53e84131cb207ac29d853902a2090c12380df0f4e1f9c30d8ac50c1e3f5230dcac30a7a16cc2c48e430c361a4409e86fb15923a1455b40af950204fc13d8ac30c7218a41ab80af079a103a31cca81027e09ec31c8ac2827f2a0401881350e661c5c7d58a87015e04fc561887b135a26be3148e92935b2b0c54086398c722b1a43dc075035626b209fc031026a1ccc38b8fab150e1cd43d9850d1e1a2b1c08489ae815f2a04018813f062a2acc09a87330e6a1c5c3d980af10f62b0c286827b1f562a1c0c481091e1a2b1a4d7caaf00aa01ca4d6c393075e393c55f487b90f60154271487b956602bc01881350e661c5c39887db00e218e4563853d0c5226b4721813d0d2a1a4455b8acb159209d474288750df621ea4d6c075027e077c0738fa08c7300c409a872b0d6e134c271c171155d134e0f68f16815f00c409a87350f6612242228ac109a602bc1d6c61706c6154218aca81030605a45618aaf00aa00c409a87330e2e09ec039413580ea06ac68985150a1a2b243488ac2815f1a54561407580ea00c401a8a81015e2a3203ac9ad062a04d434a8ac300ea094c0c0816903c22a0455781310e721cb481082751fc62ada03ac075135a04d424484450c82135213dc4171f8502be20b841d10c901d64d68315026a1a5456189e304f62b1403a8ac10c120eb447b86b9015d0eb64d681350d2a2b0c13d807515822b1430489e3062a3e54057cab90a2a18e203ac075135a04d422686410e0e011c1d78253013e02bc206407584f62b1409a89ad0d2a) (q (ReplayFast.packedGroup 6 0x14c43e487cb1cae139c3df872d0f06014c02b85bf1f9e408c19686750d4609cc230865289df022463484ef19da011c7c044ef8b56340c68085f907be0e5452e81830c85133e60c8511167e00c426584cf19ea2dd427787330e6a0da438b87b319f61e9c1ab85331a063b047d58b728f4f33d426584110be618c46a38d028a6717d478544ef99da33d42658b3f0a22050c39a87b30a3a10441ab85e11c4e1ed42308aed15e213bc67d8f2500a6014402b8b730f4e3b042998d030bea1532277cf2500aa13ba28ec5f30c7e18c467d8d0306c23c2a267cc191b5e33b41ef8b3f00622dd439987171bb2147467d83630c12133a6ecc047167e38743f8835708de01cc027805100aa2dcc62f816d0422352c7584daf98322cfc1ae8d8b872a393a693cd27048e1d5c3a980fb1ad2064c26e84e10a99349e0f18b4782ca317a53cc1ab0f3929d63118e9293d305fc76343f387e60fc47b049df835616b21f9c96507e625524b5c5231c3916ae1b1835d19f64144676453b8b5615ec5f344ef82da317a035cd4d00d50fbe0bb81791e71055e1278fcb09de29e40ca8f690d5a1754439859f12d501ae29d8a8700d6055c4a6824f19620bf41f74157929a14ec543806b18ce159467d85f313d2240c0ab8cb113be23ca0abc23902d206040ba8c5f167e306429a80550a1a152c3e486b702ae0b9418c87771aca25fc14c897c93d30944658891712060c3c2718ce112c624ac4bf897d190a19dc2578b47055a197c0e48dae8a7701ac5438f0f03563d2429d894d1bfe32c40c08175030605a459f8c1919f6317c5c2850d0a6a1cd43d9854f06ae0d8c53a453b81e60bf405b81951a4e0af202dc53b00b60552367c0c518bd0fbe1878ce087c30fbc4bd406b80d617cc4f480ed07c238f426c84b51bb2112c23683ff021a346469980850086383404f8b3f03561b3c0f0822d042a089c6818cb118be134c369c6b71b150f861f086d29ebf06ac04f4a1580ba00ec75883fd1c1925ae0a581de87c327a4035876f13d201ac4a683e119620c3c6708a151206138c642887912d528565b98d33120603940f981eb1a063ba462f496b9bbe3cc21f0c3e11206230449e8251203206847b343e19a66047c481844b08b6117450a8f5f081233d44b1896b07c225627afc5d7157a1b8250acb7302d2060462f8a150406340a79cd01519f501ae6a6806a9bbf160c803406b9e9201ac4f443ef87de258a035c06b0da50fbe1f78f188da73ce4460406b80d625ea267c183030205d40b48cfb167e306462f850d1df63aa406a406b81da1b4c035896319ea0fbc4a68f191bfe0d2c65881811fb501ae33d841115de403c6ef80ed0da6240c035811f1d261b9a035c11908220d2c0768b7302362af40358c5f03d607dc65884cf19093d264bd840d19ea3d5c4b14f39927a25fc495876d122d028e46888fd01462522794c70b0ee1138e0f181e503ce138a134c26909413c763348d049e1f16b42438d0094eb104467a4a67949e2a1a532c4af1fc927a66a68a8693cb077c7a18795873e361a243c48714ea3e7c533448794ca27a42c789e4887b160c35843e5870216d41f284c1090e1e54406843d078129962c8859514c92e4634f879e937f078c5c849b585ea38a24d9c9b5137e16544d949b58b22164c4da4e059c0a16442c98a449c0b295c2ca8a4288ff16d470243e987d211ae235867708fd1fbe1f287ee88ff16d41a3847e942f285c3348a4a89c7340c2718b729e0332841398bfc94ef15c402a853703f229560aa8fcd0b81277e11d890292ef08fc1e382eb1691081611f83c70b6e0812240c5b70901137e2fa84de91e312bc4ef46a58a6e23c203cc6a500f1125624a897690cf141c52a45138a16144a244c48910cd294653b8a5089df0c8c27747698d561da25c2c0310ffd12460198b8486d3011c1b4438d87fa0e321e8c49107a13bae2e885cb0bae0a6c28142ef812a16b2144c2ef05113b7637f8fea9caf00d482349df8de2277a4eec67d13b925ce262897280f30bcc03c4977891625da060c081018129c62868f00811b1274046479f88ca1e7a1bdc72306f529be1df82031edd13be27784ff1cad1f6e19183251abd177e3ed85de947f29c451f86f114dd3aee10f85f09d6f006c6934eb58dfe1bf44c0433188060cc2757c4171f92366a538ca3f14e13a7676d886494d73a7437f86fd14d53a7653286fb14cd3a5e1eb829a9c37163c70d43318ac60cc2742cd990b513a0e33e86790b3d395e43983251cae0a6a740c2eb05d223ea73ec93105ca2422733c5511d2a01da732c5630fc5390e2258da788ba1a6a515c56308ee1f8a514ca29145534d64c28a2d8dfa25fa514c6f10dee28a2515ca2d0dfa28aa3f2c2eb0dea08fc5a487e4816b02d469a4a7b85320a5c47d4a7981f20bf47324a7794f229ec37e86f114ed2b26181884501ea0a6c56448458606211405b845d024136465b18da718c934761808b128ed30c0407c82c08ec30e8c1d884a08873179414d8d90886f36a4715428184ae34741408761087210dc3b44e1b87e2187207bc0f7016600aa70cc3011d4538161f28e908903120430e47258cf63b8477b44358cee10d2340c7250d01068e0d18e2a9bef06d465d4d5f87ba0a6a559c6ab01f213241808e0b15662c4a5ffc093055d1b060798db28d771a7c33b80e105ee) (ReplayFast.packedGroup 6 0x14c09981d500ea00ec04f819319f602147c08c85029a0bbc3128f7c85df33d45b98d030bfe0efc2b881fd1ede05ac62f41938c6a0bba0a6c13300ea00ec1a741339ce201d40c98cf5007604cc4e6809f17ce021404589d511da0f8c1f888ef1bf223d2099c075032633d460c8cb1007606ac0e78095190a053467d861702660d5c1c18ced06420d0c2918e6f0a76147462f453b83c6139228ec13900c21c444ec810c89cb143429a80d50f921f2c35b872d02aa138e0008d12870732c427183828267185c8218ced06b640b4099414d839e32140d5836d19da0534681861f07e60d5c1b68ced1c9e0fc40b9838303c6317a1c1c13306ef1cb478a414d82661cac35b8d691f5205320c9cc19196200ec2658193139a32141bb8d030c4616b20c9c4cb07be16240d581cf190a0ddc68186231d2610445b9835706d607940408ced02661784727872b094a389c6b487b703261e342b9839c86ef0ddc67d850d07060d5c1b58f0d19da1f2c39681328707079c1bb8cfb0c02102482183bd19da34a47d7813286ef18cc4e140759ce201d21a7c1d50c760bbc04f407598320e0c67d850d069e33d459f807503aa2bbc57984e506ee011c2918e6f1c0615dc2d744e586c6132c1f98f190c4a340c298854d0f9e1c5c03b812b12890e0e2728074869f01d431d8f7c869b2fd476540759ce201d20f7c0330a163eac74a8f0c80eb2cfc6588c1900622bbc57981ef19ea01d467d861706c614346e18c5f02720e0c1bb8321008e0d0c2918e3f09720d341a5834f0e22366428185af012a1c8c6b086551d110e0e67d8cb1167e33d41b183f312aa192c1f189570bb639a447f84e3190901d665880750a32159c7738cf50ace14645778af31a0618141ba8e35091612746cd40758a3232c467a8c1907e641442d5861f19da340c03a81ab1aa62f9a03ac5171df63c94475872b000e073c6b48075190907be59f8cb1183200c426581ef19f614341c183570a3a2e140a281ab17ce273400980431776405c81187cd1a09147628680310e661cd438b87b31f563c345b98a751a050e0e60c850d167e32c401884110c46340c4b58ced202a3c343e487cb0f9e1adc396871702863eac0d58be716e6171c2698c5e83df306465885190c6607bc0d5853a83df0da46768517099618cc208835707be00c42c48efb0bc2393c3958733094a389c35b8d690e2e1edc7d5878d16e60e7453a83831a0601d42698c8518be0874734405380a606040f744ef8e6a1ecc29941ef80a601ac0f78d011962132c2778cf50c2200ec7d38c85113615bc28e835702fe33ec28384e7168d147626584ef19ea0fcc0bf864c89df32c401d8d011f4e321444d851d06ae0dc42778cfb16e6182c0408d268a3b00ec7d38c8519623404208840913d22dcc0bf82a519f61d1c6c481650d9d07be6808cb11832014c03581ef0a3a340460c8cb1037607bc1ab8cf51b1633b41b6864d0996173463045ef8a86087c0af45cd996233d430885bf8256253a28ec35703760dac1b88ced19f6050c305902c83df07bc67a851d0c9a0fca28ec56507e507be6fd84cb08221024680803b196230641de81ef0c8a17341e485db065a2bbc57981df1e861474676833d097201fc157805f02430484543451d96e633ec6808cb1183206ec0a1872b0d6e03140b78c5e83df17cc0dd836d0c5233b468181430ada1cac3df86a5029b05cc62f405380a6053459f8d0102f233ec0e880451f02027c64280850ade2dcc0f7816118be07dc386846f8f3a33b20f7c1610fb2317a0a6c05300d601140a681ab139a226a0b3c1ab209505366588b3f1a02132c0b38cfb0c16053467a864d03de0ddc712846f1a960dd67048964829b340467d85071962182c1ba835709de2dcc77a887b18be321404481c91ca6340c786814d04f513be6808cfb0a0e32c43058045010a027c0e48c850ade139c62f81091a061914786853103ce10343e483bd2099139e0f185350a9a1ecc3a54375996234041ba832d9d9210420b3cb3f1a02059c67a856903df35ac2d58ced072a25520b3ccb1008a2cfc265836919da00cc0f7835702ce2dcc7d587131ad20a94196416789962cfc0f7835706d233b401989af1a06059c267c055165a134a0f7c1ef06eb2dcc02284110be621ec196cfa7190907be2088409135e17cc1de8d030ada015c0b3c16718bd015e2698fcd0d49014e59f8d0100d630640298cb103762dd439a87b300ae0d5c2b48cfb0c16154202bcb3f1a0230640358053196206ec5ba872d0eaa1cd43d987330e2e144401884cb00ae0cb467d860b03de40547d58f0d01aa2dcc681810918bd07be6808c19196206ec5ba872d0eaa1cac6b4804703de32140ef82a51c2e2dca0f7c047067a12e40448cb11a0233ec3058aef15e6104420486451d8e0f242ed85ef16e60abc67081ef048d0cb60358c19196234040dd8b750e661c5c396875500ae32c40dd8b750e561adc03584cb082218a468184d302e2317a02bccb11a0233d430885ab06e9014e6808c19099e06d46428089035631a46818511167e014c1ab8f810086011c5dd8ced030633ec75085330f96395c396805100aa3f3c5b98c5f202e40dc1058df11a31014e680808918d2340c2b68511006204bc2658aed15e213bc67a8f810822102402180470be618fc1de8bbb19da33ec18d851d06c2))) (q (ReplayFast.packedGroup 6 0xfc01881711892316462d85fb0a220c5c40541938c1e180c67e41859a9a29420bccb6303762dba0bbcc49037631620b5cb6916c62dc45b78517205105866248bcd18b2316c5ad8b75038e09ea0a8cd590d6a1a4465741338286071c0f840af995632b4657856d0d6a1662029cb750e5a1d5418b824a807f00fc057813300a605dc59f8393076e05e46768cfb02c20fbc285899118be1e1c29a8efe826700fc0998181167d04ce60c80af00a6054462f813319ea01540188393076e33b428b835d1ddd05460b4803e826704cc057c0af007e014c680819319f6054460c82ef02a230640e8839302c2317c0b5818519e905ae0a68c8507260ebc67689a103ee05ac5b94185a0021f2c3c1899108dd05ae10c863104a505460a68c850ade0e4c0da8185167e05ac62f8535029a32140da856f0a0e097c5b9821900ba3ac41e68cf50c1205442cd41858a0e0e4c5c287330e6a1e1c38789910b3633b430483af19e905361068581054902be01f80531a0602bc0a68177030a33ec2988b3f07260ecc1db8cf519da40542ff850b038709644c84185807e05e40a6cd03029a33ec2988c190a1a02bc029839307660edc67a8ced0bfe00e41ad8fd2829b30640578d03007e014c1c9816d18be05347c483b3076e33d467681850a2e00e402a835d1ffa3c220a6c03f015e18d40a6857b1b45053605781d5007d02be681803f00a634040e180af029a32140da8f6c829b05dc0d58d0115de2bcc60c8511011212ec15c81e10416081c5b98c5f00b2053467d85f52089053660c84bb035602245778af30572081c62f820b16e6078402c85110ada0e4c7848739029a33b417383af0bf233d20a6c7830a6e04bc18d80391cfe1eb41a78b7a815f070c0d58d031a0200fc0298393167e053412d8c8502f233ec28385f5015e05e467d83af02c233d462f838386c6413a12dcd010ada00fc029839302c2317c12d8cfb0a0e17d405782e795de2bcc173414d838606ac6818d010ada00fc029839315de2bcc60c8511036a32140a68c5f032633ec2fa80af05cf0ebc1738cf514de2dca1a7c41f0cca193c6c08d0485cf082c04482e6829b34040e18c19036a321404485110356340c01f805307262bbc5798207029a33ec17380af967e02bc67642e7876a0ae20e1cd01007e064c67d82e703860bbe0bb8b3e83870b9c68180530726219c3eb878501f61f4c35b803f15de2bcc4c88ced05de317c80081310f5233d40f08f8904022dcc1d083ab0386338415781a085df058401f42e79a06014c1c988670fae1cbc60c8b85167e03ec3e986b70bea0b9c62f80d50f52050c1ab8b7319da017470942e798322e1459f816b007d0a960e28e5084b705e401f4185830a2cfa0c9c183007d05360b6803f832600fa035c7c90f961adc3c1815500020caa01fc03f04b633d40358cb100a630641528cfb0c2e0b9c0d58be716822ad41db8e6918be2dcc67681e106b629c203ac1ab125100fe12d8cf500d601d40298bdb007e06ac56581ab1a0632c41c98aef15e630645f383b719da00e428b814d19f60d6c1958fd11e1905361dc83a908560abc2bd813b1cd200ec28c8173046a01740058db30aae368a01fc25b19ea32c4681860500d601d402982e7029a33ec01f8c850ae20edc676816506b6142c2738c5e807f0b9c0358075007e3fba173c25b19ea01ac029839318320a9467d83b7196e33b2152c18700e9096e099806b80d6064e0bd8074829b05fc03a406b983232c40358cfb029a340467a861103761444029839304b6317c29a81910326340c5b982a5190a15bc0f18e5f0e950a9604e8ab484b73064658806b029a19346808cf50c2201d40dd806104b617bc0ef88f484b732c467d8cf50c2206ec28880530726340c812853102a336543eb406b9a0232c40a68cf50c22014c60c81bb0a220e4c0a88c5f0322340c0c98b7300d632142b781e30b361f4c3eb8d690e5e3c7c0018d3080d701ac55a41938c2207ac69f824704b63bc20c8c1bb0a2240940f687d30fae1adc3978f09000234c20a8c17300e905366808cb1183206ec288807500a60e4c1d78ced0072061c67d860b1a621cd438787b31f49020e81d899080eb020c738807482670ecc02940839a0201d459f80830356226c0a68cf502663b645a081e118be412c67d813108824002099cd030f3a04ca0a6cb3f00a60e4c1d78ced0266340c76c8b4103c2317c4d0904b19f504ce676850f167e014c1c9904b19f602be80a80a993223f4429940839a0232c40418cf50c2201ac47a864d209601d2041cd0100ea2cfc658805307260ebc676850f00d6412c67d860b202a02bc4c84075967e014c03a8c1900620e4c1d983b719ea33b428b835d1c9e0cac0d58be70f121c647d5807316e601542e38c5e80eb014c1c98cb11a02306428881bb167e00c469887350e1e40a4681872d0eaa01d467a86110b36091c2b781e1190a027476c407580a60e4c6588d01183214440dd8b3f006234c439a870f2052340c39687550e661e1c395871b1ad21adc5768af107be0ebc676832b06be0d64035807516e601441528c8516823b6462f81e1044639640a8824319c214e414282e708860294054879901060f0203acc19196206ec59f80311a621cac6b486b7156a04246428c5f0ade01540f1819111c20544474822d0d7101ae04e805380d6) (q (ReplayFast.packedGroup 6 0x314c0998c50862b2ccc054c3711c1901de29b81ed027e09146a785c080af15943224053807e01dc029864901520e4c5f78cab195a329c2fc856d00ae06ac5678ad310ca022418a832f069f12ec15c432f995615b4432821d0882312218accab195a329c2fc8070815301dc01f80a905f70964070c09d058d02a602980a9181e304c2b68a9d007e219403b8193013a0b1c2378aa7011212ec15c8171179a29bc2208b568153014c01f80770c92064c04e82c7037633c45728865154e022425d82b903c201c412e822118b22fc426983111af101c60bc8ee31e45014e03b8393075e014c5f78cab195a3294288807119520d84054407180a600fc03b83a3076232b41c98bef195615b42fb805700e22d8c1d78ca506361444018812f01c2312429b87a916f61ce43c187ad065e193c332841f1b0232ba070c03f00ee0e8c1d8805307262fbc6558cad0ada17dc02b807105f203820b0c21b055e3cb2070c53f07262fbc6558cad0ada17dc02b81ab159e2b4c432808901360ae410d8bf10d92058407042f98646357a0b0c4eb0a36069c6578b130d6a2612070c2b902760dbc250815b0e2101c60d58cab0bee15b45678ad310ca02240b580e11891015e2888ef916e9014e03b803f07620e8c1d7839300a601c4163805704b205846088c0d03de2d5a0b0c1bb02f233dc0f78ce680e30ec41d183af072606ac0b08cf9182a33a41b08e4e80a700fc0c9807707620e8c1d7839300a60b1c12c805700e2304c6068b570ada143c0f982f9179a14dc26982498e721d0435b87c10eea1d4c2cb85c10de2092217ccb5703e6304c1d78c0d0a1e0ec41c9803f182615b454e82c7154e2194044813b0572086c5f886c9062209243a987550f7e1f042e28597077a1ad414d8c170a36177c4a94071807e0b1c0dd817903e601c462c834f09a501c601f83af058e06ec67383b1072600fc28b81f300a20b1c0dd8ae500622a9c432808902760ae410d8bf10d920c4412487570ea61cbc3c287150f7e051419780710b8a034c1de8bb70536031c08988d080af0b1c12c8aa703260f7c432808900ae2a74609816b0ada2f34070c4410571015e1638259154e064c4328089006206ec5728ae715c6339c28b816b18b2134c02b87390f060cac1ac835f0572134c39e877303da02841638089044211045f8856b070a16ec18881a707860a443cb82fb05f2038414387aa82d70c5477e81c701f2361a029c03f00ee0e4c1d783a3076205840d5819300a505860d5819310ca02240b58a9f153a304c606856d0a1e166c3e9870f0d6e1d64269827b03e22f345ab8161181505ae0d5819310ca02240188f030e561cd439686b70e1e1d54269827b03e205ac0a88ae515d2316466e8161838e0874157811713c90546288902880ef00fc0a8816100ed11be4a5825908de304c6088c0f0ada141c29883631e1a1f2435b87bf09a605dc12e8b5703e60efc2e1446f806206ec6788cf706c614347868dc30f9e05dc38b8fab04ba05e203bc2c70c8a219403b8bef195a32ac2888ca9139a010c0238b9f194a0d8429987cb1d3626ca03bc2c70c8a096403b8c13062e381203bc2c710ca06ec03b8cf683df0d840f740778a1a06ec4e68043008e2edc67383611e1a1f2c3e78e9b0e2e01da177c3630a1a2e147548f0c838f08747dc4161807e05440d5816117de32ac6568ca9196a14446ac8b750d6a1cd465787b30a660d5c1b090111949014e67e80531829058601f81510c8a064c18b894e82a300fc4328089038e19240b08151058e2a9c1778ca719562b3c65685f90ada29bc5b18441057212d4266848685df00fc0e3816102a20b1c02a819304b2134c39f871709ce06ec2b682ef181e29bc1de846f16ad139e6788c13006201cc248c35706ba4144673446f807e0b1c432856d0882347a0a8c1ab08de329c5f78cab195a17e40a8446f80aa064c2218cfd19e630540188b750e661e1c38b849100e633a41ab90508887134c0f686d282c305840b88c4884970e546524161807e092c01f81930356110c0b881608887110c0b88c5a888700fc0e3864910ca06ac0c98bdb02760b9c5e68c5918aa00c42888d590d6a202c4b28c5d0de20e5428d89830d0a314c70e85590dc10b9e10e89f484b333f40dd8c14838f071c02a803f10ca022412c82c7154e0b9c5f78cab159e32b401885f70ada14dc2218b630f52080c7b7873f0e820ef438b8775012617043648ca300e2039c5cf80ff020e0abc561444385ce32ac656856d0bee2b3c1638aa710ca02244e6856508823cb415c86cd1a3a12d452844418a6e07841108f170e762fc21f7c5371eca3c5a1b7c13b0d5e3fea173c19305ce053c1b78b6f16ba33f41a787a88757330c1398bb686df0b1c0dd8c1509a607b41a7c6b70ea60c5c12442e790ca02244e6800f0086015c1de82e70ace0dbc71e840c80af0b1c43282ef19fa134c0f680570e8215ac3ba81a50b8a08843648bf085df06ec60a856d00ad0b9e20489f71ad909661b481ab04b22fbc6558cad00623c0c28885f70e6a1c3c34880ae84b306ac173860f03560964173ccfd1826134c018875d1e0509660d58259181a3054287856d0a6e134c0f6825f8e721d0435b87c10eea1d4c12dc5990b821bc412242598356014a0e3c03f038e092e163817102ef05dc5e641c7838e05c45e641c78356) (ReplayFast.packedGroup 6 0x412403f8ca506ae13bc0a1404b86d205cc652835f189100162888393075e166c4e08ca48007014c0008b2700ba00ec6558cad17de14448248ca502861cd43d98e0d06ae0dc42998ca88003014c01f8865032601dc5ed86490002000c002825900e22a74607804b1dc63c8c5ab4071800a096401f886500a601dc324800100062f6c0c981bb15ca33c4038804b954e06ac01d80890276017425d834f0e2208845f886c9062229645898f78800b00fc0708000800702a40704001807e014c43280010356097a000c0770c9200fc0c9805310ca00046098b0d007630542b68c0f00062d5c1df8a6f12da2f34696806100fd000e0b78bcd032214dc1228904800300fc03b86490326000c025800119fa33cc5b88965072a33a41b68cf91dea05bc62d4001807e01dc001804b032605bc0008c5904fa2dba000c4e30ada1444099800506da0e5c12d8d310002091c3ab87531b121efc78485c3077e2d6a002c56d018a00146298a6f16d104ce28884e318aa2dac29b805904b6050c671836d0265012e324819310ca022402e804b19fa33cc0b78c5b02a233a41b68cf91d1a0d5c27281e11f2202f471a848b065e0e7a0a8c39512c9012e01d886517b619240c9816f00960db40c8815119ee31641e184e4832307b462a84d9099a25ea0a8c5110ada0db41cb805d011204ec12d8d31000200d409989050442054405d83bd0b861f843df8d890ea63c240f88c5082a302dc0638d41171a2ed41ab84e4826733bc8228c548097012c6738c59028607b41bb404b818a001462981ed0266088448240058a22050c1ca831518a9000e03b803f0326014c59a8b391676001457c81f3077e091c3ab87530e5e1c6c69880010006029a002c053007e064c03b8b3516722cec0028b1d058e2f6c43282e7166e05045998089038e019c09d8099005603d410e806702761c243fc815f13b2012a0a0c35b1b150016288856d025e14dc0f6819104b60e5469881411666000400280351e122c0439c81e90f821eb459e86630b3101de01f807705f600fc03b83af0726064c0298865011205440d58aa708de2a746098b0d181a143c1a781e10a3609240b9821b182214765f885310d9218e2124cb5703c215b45e6853704921ea228dc86501122a9c0d58a9d069e078460983b1074608840b58bf1179a1b240c385370c723042273c6b30ca511be55381ab07620e8c1d7819310ca02240dd8ae51672339c01d80390a2e0d3c237816f02f305e455381ab011205dc11a8b7b055e3fec0d389ef09d613e407f8d431fee09e2237c86501122a9c0d581bb15ca00ec1d78ce707620e8c1c9816b02ee061c67b80d507870d5c70640d58a2e00e41958fd101a9054601f80e100ed03160a887d30fae1adc39781431a62314c00080c383da3c2203bc03f0326014c03b8c1504b22cec01d80c316e20f0c3228cf909ce316c06285350e721cb423744e780c2412467481430e6a1ecc6bd807e87870da40b98ce918b6050c0f58376818700fc02980771676219401d8259058e2bac60a81930186316c706835706e20dac67c8ce908820352061c057018501de01f805310ca01dc12fc2c7139a00ec054cb0d03762ce203bc03f0326014c03b8c13161a02a45ab81871822141c0b7862d179902a603b8c130ada014c5868a9d153e06ac01f819310ca02a40618bcd0a6e07b41e182458442302c36481f1048a1702054c05300ee02a458642458eea1d6203bc1ab007e064c0298077048a191412f839709ce2dbc69f8c5889cf138c1cb851104b611ba271c1ed03e62d6a237c14308de138c1b58e331da21042271cb691a7e314a237cb1d166e3bd457c43978a6214dc62b425f90ca06ac122825f02de2ce212fc0990356022409d851104be078410d83970286138c2378061209111be2378b3089c73364237c311129d0e5e396825b0eaa14c40f88cda84bf14440d5825f028634c401a890503e62be45b48b5300c20dac19089d91c65097e39a87b304be07cc6c98b6c84bf096c298816f166d09161b48171048a097c5b78ce706bf1ea43ae814284bf07b429b83690a22096c0a18d3f16d109166298b5b028607cc3968755062e091203bc1ab007e064c029886502760d7c03b8ae91672097c1cb8c5903da0f0c1108cdd0d9207c43ab87530e5e36243df8f09163e138a1e1c05d01123e4405e83cb078612d4500439780ba2ba40d58865011208740e38173017a33dc1e5850d078612d40838411176e0d5c1b580351e1a3aa4781425f80a62ce4054c1870c8901de01f88650276014c1af80990356064c2b6851100ae030c03b81e1044204cc19380a90a6e096c698800104be3c22099c511026501de432819302760d7c0618511013206ac03b84b5020e10441ab839708de07b4500446f98ae02a478684419d52050a1cbc51106d20dc45d98b1d1e060c5629b81ed04b501de432819302760d7c061808900ee06247c88f1100ba02f41e583c28153314c58e836b1c1901de288856d013206ac1b4831502861cac39a872d0d6e1efc387875502a216641cb86b500ee02a458e40c38112030c10e81c700ce02f41e583c3091a12d452886e10a8a057a1e1c0ed0276279408682af0b3a031a1afcf9d15050cbe5598184826704cc29b825b028634c466c800103e2363c784425b8ada1cac39a872d0f7e1c3c3aa825a8267))))) (q (q (q (ReplayFast.packedGroup 6 0x6d463c40a398f606d46074053979a06d4622402986c229c2001cd4d0003000c01f8029000232a40518caa8003000c029803f000200a46558a510bca15a42078ca70c1a0922001c053007e000401485650bb6193465481e1000632ac07d8409019e078a07dc09d075e0b1c652816302f6096c62440bf964e2fcc5b14053807e0004014800300a632ac0be80be80a7159401f80010052000c0bb8c65008a03ec2eb829b0c9a2b3c569819100a612ec04e8d6f032613b435586df02c609946518c49052a326a084ca3d14bd03ee0a9800302ee32ac65485070c9a17cc5678ad30322014c25d83f9013a03ec0b1803480a705dc6558ca90a0e19342f98acf15a6014c23b83fd02c600d46e28eb107a2072468f80ed1b2e12340a58a9280a732ac65485070c9a17cc1968d6b16c6329401a816517e62c9a01acb63189221ac12c4003800629440018865006a087c624822516c6016411181e119562fbc28880890b02064481885e30bca069c4d6809d081a329c3068d41208a157c654400390ca00d410f8c49044a2d8c02c81e119562fbc28881910be6411465485db053617641128223011216043148563194e014c04d8003013a069a001cb63011203cc091800280a70314828824a806b2194655803500a602fe65480a38c0e0922029ced9013a02642b48e0f08223294653860d129e0e54535403590ca3b6404e818517de2b3c56980350bae19ec7479031017e024c12282af16c6326c08380a3173e09cc7ac403590ca3b6404e8099030a32ac062827d0c9a03cc5698ed9013a022424a8ca90be602640d58bef0a222b3c0298c49031214d453e854b16c61f2c02c872d208a344c0ff803519462e7c08382ae80a717cc288810900a605bc6fc8b27170a1cd438787b30aa2152c1b084e1194a16645a5825e84fb15743148563194e0cfc125425f8d6a32ba12dc70d164d096602c9044848b21941568184832304dc09d8864830b21942c08e9c828319a43b84029800200fc0148185097637ac1228a510bca09240a081910ad2103a122c09d058e09241208f98830b00fc0148185149e0914124c97b1d6a253a122c60f0c32050472a8cf083e3254c3768950830b00fc01481848323183c30c8cf08283183c30a8cf68053000401f80290322101425d809d0136159432682c70bb23b6449d81410cf6131c6b9869b0896064c24f86df023a2a1a0c9c9ef01da2a1a0c8c40502e503ee6e2819301da27b2025c0fb06522f8a014c001032200fc01485650c9900a62eb829b0cf617442e585d9098e18a41228137008a05dc0f88477155e14a46b98da9012a00a41c8804b039205e47e342458b9617644328edb1d1e07c42038a8683e318a446b8ed683cf36b4281869b08363fc20f1c4770f3a35cc34d817b1b71033e04a84770bb60a6c2e785d5008a04dc0a588731b5a1a6c0bd8655005219bc7bf8ea106f23e0c22987230e223a2408380ce8393371475880ed1f063cac71241c7899240ca0c9c4e91add064646b8173007d05e66928d3282a7218c45288a30de2054a0bbc1c91db1048e692812282e70c5c0b5cf1b12a105867518a8682a7218c44640bf817e382c43c415182a22d7c0f18b5a82a30794645414595f20794590414195ca06c401b4057979a2d5c6088da1182d014e2c085431d75000601f800100a6015c6a68cab195a17dc5288e2b01c21a9c35486ab0d8e04dc3628ca90a6218e40f0817b02c62c9c6248a77040631946ef8b6281c3224445486fd113d031607080c4825f14dc52a405380a6000401f812f097637ac25d8193008a02746b982c71ae21f545288e2b10d2127c3558f7919060c5c50b8a568267253c4c186f1130104be02980010c8a147c04e8d6e81f728f451d40e1941e1bf437b8a6c818b291452386ef148101de62e8c5308422e32029c05302f60002029c053000200fc0228fa700ee0014119819302fa19144824077808a021404f814b02fa01dc0838deb0c8a04dc52884c70cf612247c380af0642388c5ed40af9c561a9c33d8da913b2152433980a988921a6a03bc17d0c8a35345288e611c5501c66b48fa880b72814501405382c60002025c0f31a5d00166c681e703ca2dc2001cca302260c4c4684001807e014c0008cab195a2c9c2b685f70006012c653800516c629bc0b78176800b06ac0028cab195a17dc5f785110ada2b3c569886501120d3c0f08221043a2fc462486c90a6e17043f080fb030e152c654404b835600141c9803b195632b42fb8bef0a222b3c569886501120ebc1d183b1069e32940f08039009605e40b981610a3a32a2025cbef00720c6c0f081ab195617dc288856d025e2b3c5698acd15a22194044816b044231245f885370d9217043f087df0e5e36243c28d510f82051402d8153065639fc2cb8283050a0a1c231866509cd001601d89cd10c9000e000803f00a62c9c16380030c92329c04e8cab195a17dc2b68bef000a2d8c5378c49009605cc654404b995632b42fb85110a620504652804b0f962ca42998caf06ae4042025ccab195a17dc288872d0f8234c4057803503d22e7a002c5f70a220544652836d1d1a32a41ab84df0a661ad43e58caf0e5a07a46988035173d000e01f805300022c9c01d8cab195a17dc2b68bef000a000c5b1804b0c8a32a403880611892080c7b784e5077a0d5c20540718a22) (q (ReplayFast.packedGroup 6 0x383475680ba815f2944057808d00b6014c2b2864b142a0622057c08d04660214118800102a615943258189076600ec7908f11209201fc04f847707fa0d9c24480bb0232117c7418687004e3b0c06d8a2110be21d40958876811b02bc046800103aa094a07dc7111b3102be07d82150dce02ba054c0a90a9103ee11b80af06062a1a057ca51011b000431d8bdb0c6a093c12880fb010a0a1426388690dce19ec798808d091a126c08680431f0e027c75885a11dca02bc00181f9099a211a142c0010c76093c02d81f9099a409c4bf82078de225f207dc0010c762f6c31a824f01f6081c3738d551e6209f4182857f1e6109f633d844b08b63b842a480031b51096e54e8acf035a00da122c0530466274a0fdc6fb12f906164a686f912a100160028d9082a32fbc5938ca51e4a32941b08ca8828b0514593412f823a1b32084c1ed1af2134a070c0311e4e2dd2067c05f0fb9014e0a8886a807f19ec71582170dc5005e12d81fa8007140427e887110da1bf44374001800205d414a803f002e027416383930006000412980cf03c2014c528818502120164070825b050a04bc13e82450a6a17f430383af02aa304c67e8ce70e7200e42f287831842103a142c561050e13fc192843905f10386001803f14a2078400081fb01c20a1c142418584a627840c242878ab615844c68217086d005e1438016862717f43038cfc802f005c14ac1690001083e109820f01471b9c5284017800600fc0008017014610442068253098a0d2c04a8099038a15a48078a510cf61a6c0c08e230642149c7bf8a091cde19bc6f9829504b6071c17d85dd060a388214aca51098a07ec50082fb0bba03ea051c03f0006028c14a41f998aa31ec0fc8cf285f7071c4f9425b84b61bec37f88a084b7222c37c88928147060c0004017802e000c0008411081a0d2c01f8a510bca1b9c71582151579005e000803f0006033c0f0824d2026005c16380530146096c17d827d050b0a1409742fb800600fc528855b0ad215846a085e5086d096e02a805904b638ec0844295849209f613e8cf10c0e33ba13ec60d0c2633da0fdc8a7113a1bf444740cf829a0714044820914a21b945898ffa8053019c5264003800205a40008175007e000c04e82c7000209f40a6862b0c62033c127818108ee028c2f98fdb00522d0c0348eb0819f00040b4800102ea0004127800304fa18c41dd814d0c5600fc04e82c70be6028c14a84c70bae19ec5438e0b030202741638a87025e025c04d839303f600a406783630a823b3405e801b04c634940bb8d371bca09e450e8a130dfa286a14ac00104fa053401f8003013a0b1c315812f0c62028c127809703220d8c0c081fa84fb00040b4827c81070d84041427d84fa0a1e0ba800084fb00040c0827c850b0914822427d8002093c00185650c860ebc1d1803f013a0b1c04b84bb072617cc0fd80cf1e5a34ac0798f7b012e02740d284eb03860d3c12cc4c9150d070e2278a08819f04bc02980cf048a14d41b081c284972b2454341fd8ede2a1a0fdca8515060d3c12d41f7982a06d464040cf819e339a025c1fb0495000e0fe80028053014c0978245021207dc12c4003807e000c025802884bf41044a3404b84a2093c56b804b0a86057a025c62b029a0944163812f048a18c4051824f0be6014c02585d71a3e042402c9045030207da122c5070a1a304a097c12f19ed012e128814d0c62093c31585f30302016c16380a303ee021468f809f07a6010c0238fdb009507de02981091b0a09140fb850d16420d8c6f141fb83f62d6c0fa8b5e83f707fc0fd8c4484b72c3459c81b51641092e5b38c5103ee31da122cbdd179a07dc5ab40a3814633c210fca3f17c500a60fe8028840f03ec02d41fd82ea000a0e0c531038107261ee8408834735540d140298006093c0144185842a1b9a029c05318b104be60881b518f9012e79f804a8213078c5b74029807e000c2b281c9058e00a4084818503021b1c2f98169040e03ec0f1805303fa016426e8507025e33e2103ccfd18fe2ce453b8c5883fb03ec0f1805300b2411467c8b3714ee31f20c2c05b02d203ea084c5650c862b5c16380851a3e076404f83fd01da010c01d80471e7e012c6f48e2a809703140c28cf71672339c1b0804b147a04243788a60830b033c2ca818483c72d5c0da8b5e8393094400141c18a1a3cd45c2419382f22a1a0c8ca3d12b104860908185831604220bbc41713c50486090816b0de225fa090c6fd02d5016e02d8a0d120d00a601f80290005024e1ee8899081100a62b286431f02011c01d8043038a02242f9817703c2082c1048207030a024c67b8c131672339c5b7802918b1024e06282c70be616342ca81210916024c79d8dcf018a10241de810903162da46748f6f18a5062e0258329147d04860c584091d4204820c5c3dd08b604820c2ce4d1ff61b920bbc5650c863e04023803b0086071400b82c70112062c09d83df04720a9427584f3086e03140bb8ae515d233f467b81c1176e2ce467382b90a621d3c3a6802f09461e4440180e708f61b0c4624177854a13cc275813b038a005c7c08043086e031479680f309f20224695858500260b1c2ca82671cda0c2c2648f2b0ce609e450c89ab143d0596266890281f703ec62d8c4503fa2d6a07dc0fb092e07e45b840fb9902080c5af40cf981a) (ReplayFast.packedGroup 6 0x1ff473c415b82b60b8c0b282990cee1db403c880f0ed6348421d88bc82cb02740aec92711e224920adc69f123e22d449c846b11e224d4200893682af1bac486890b053220343fe8e8b013a244a0a9c77112462494334858f084505463fe8a64828b1c1437580fb923224fc461876d125902fe07d80bf131103ee09288c281ab1c1403680d513021c0c16c88f7048212d437582c315720f7c4c2892f0fca0ba448383191bc21ddc05080b7201225ba06ac8c50e061bac4c28941125e1db448d40bf824a236a05dc0ed0d560c044118e3907a2047a057c4c10cee381c14c40a38ee224744a186a10f3d023608284b080db237409288c4809f342461581b51919000e1f889468003000c0b48000800b004c0218bf68003000c0b7808d0aca01b4001800500ce04e4000816304c2057c32584e909e613dc2a38545010a07641d98eb1099216bc1fe81ab12d6013c20b847101320bea027c5650be6055c02787711f820ca412f409382420312046c06d00060014033800102be13a4279854514a23d1477b406d800605bc001815d000a089c115821d00021b9c0b88163015e0214036864b07660234163809f008e010c79f8093032211dc1bc8459006a40f434d408d8dce00041d980c502a60014042800300ce04e40d58e830b3e0a1c10f834302ae0ca40c883fd1d4202ea036c003000a08ac11380a2800b000c0b7800480a713a40b2404f92b2251437e895c800b000c0b4808d000239a4027800503f1013e00185430002023473480bd0be6187c31181f900a605147388d9d02be013c0368fdb1c7e3d041b080bf128a08ec792405380a632a2046c08d049e0614046409382a22f941b080d4811b000c0b7800302ba056c0c58139000202f40e0864b0766024c000864b0766000c09c87db0be602340b98ad3159e32a405f8ca50a46011c73780fb0b5d024e3ed8fed086e126c2918035012502360018139000206ac2d181db0b3e3a0c04c828702e61fc404641c1817a000c2ec822902d605cc5148ca305d234d20c9c37512f505460a88b26831705c40014185841e000a0b2c4f30b5d055e6748c0d19ca07045994151964206b458640d5981a08dc652408d96c62c9c028815080af00cc289405396da079463e4035889211647704003806a023405e85d70bb2000c80e80570001000e000808d017a189401a85d91cd2014c10a862300060b1c0d785d902c9000e10a808d000202f430f8625031200ec01a85d91cd2014c3118e4b0ba2168c001819280af187c31280568197046422f40bd8492061475a81fa8177346405d40778196098a02bce71031100d6528800100ae076c01a8001011a01dc02b818b00ba00042d283d102a6168c311861f0c4a15d40428f931e2200ec05e80ed00fe3b9423b87e3068627fc7a881e70a021ac468d81e902e604f45f78ca7193632bc266827510ed015e01a8001011a188c30f8625156a015c56582c70be62f940d780850076027c0b98393076e31245f78ca506b6035203bc03503860174046800100ee16942d185db053608b430f8575010a3c4401d828b13ee055c03f84771d4a14043588f510ce6369c68c41c3800201dc046818b8c3e18940ed818880ef02342ed85d5006a089411680010c3e18942ba805715960174163829b00022a5412d8085007627dc04f85a107520ee43a2807f08ee079c2808fcb0d61015e0008e7100020234312861f031100d60008e7100020234312803500b639a40294035800200d40e7808d006a17cc000861f0c46072c0f080770baa15d402b85a1027610ac1d483b90d81015e000808d0c46187c31285f30aea03142d785230a421f440c88ec303163294629805719c900d604685db0002188c30f86250be615d401a85a30b4a0a5401183910a0200740c4803b045e078403b8c9f00fe070c1228a8705fa1ac42508e6f0236116c1b942958002023431181cb006a189430f81890076064a143c4710cde1a6a0c9c095032501de5588a9f15c22a2402c850d208900d6000808d0c4a176c311861f031215d416380350b5e0edc1dc80770a02007412d8a950076327c03f837308b611641aa8ff701fe0a1608d8a8680ef000404686250c460b1c01a825b152a06bc30f8be5045e17544398001011a15d42d783b907520edc03b8745048b03b46e5407780020234312861f0c46072c0c485f30aea127c32a81e7096e11dc10f81911bfa0d6c03b8f5b00af2da46d08cea806b000404686230c4a06bc30f8be50be6141429185210fa200d40c8805706b608de0d68c7883970c8c1928e96811b072c000808d0cf63fd421541cb94a2036c122864b011a000411b81cb0a4a15ec1d985ae848b00040468237039614941278d751acd08de06d8001048a08dc1d9864a84fb006472d4245811a00040e7808d046e036c1188188846f0004046857b049e0a92119c2af046908c60448dbe81b7159452840af815e036a10ace710001036e65685fd195102be301861519f102360008e71015e38ac35380010aee036c0468245002e08541d98bdb0d8a062401d8e0d013a1f442d442158cf61c9477b84771d1a106206dc0af011a00042b28f310c9606241d9803b01b608547068ead2039085624d867b10d2131c00080530fb609f410a84771b91085603f840900c60f720fcc8fd12061bf448340db807608cc3b78f21010a))) (q (ReplayFast.packedGroup 6 0x662056c29b01590dbe14d836e838f0a6c0e34179853605e2091c29b024503de14d80f6885f0a6c6d6442d85361a02211c29b0b3d106e14d89dc88330a6c69244138536331a206c29b1b79101e14d8db287e70a6c3b340c78536031a1f6c29b13b10f8614d8eb286fb0a6c1be43d3853636c21e7c29b1c590f0e14d87c487770a6c3de43b985361c421d6c29b0d5d0e7e14d8d2e872f0a6c281402b853600aa032c78d158d002e14d845708a201940058d3b00550e3e2908a6287073f5c4a64377812e026c0c2437595b606b45554185853606121b8cea31c7204546914269882609a21b2c4bb00a50bce07a829d0ff10bae46782cb2035064e0c98f5705d60fac4b142eb9eae2582171cd0d191e06d46194271983a341c0da8c8684db0a6c00a902e827b19ec1834015802a20e209ac1ad170d027e04e82c6804f08fc1758b49052d005600a812b1031005600a884680471aac7794015949e20e409a8847027a216400a881f024a206200ac82b105e009c00a835f0f8e0b8c076868f004e00543e38b450c821bac25a8677047204dc01184f11d861a2c1d7809f0fda0dc412683fb06ca1a747828b191ac6037440788150ed61dfc146831904e209b41698c41140e229a171c02701da12d40468e62827b211c046813b027a0b7415b82e310fa225c44481fb11090b8e09d813d108e023416e82b705c6221c179888085c704ec09e808d05ba0adc17482e310fd04d609a884686e7392476a8b86826b04ec09b808d03be12d423a813486e312d426184fd004613c47958f8b151904d627e84f109aa37441d9813483bf077c49d82c686db0254163435f896a023474c434d96c20b1a16cc2d9058d0c8e1a681e885372254191829b0cd6212a191c81d1b3e12d453988511b3e12d423a829b098a0d7c0768e3d106a22fc26a86eb07be135c414859d107a217442b88331d020c8c420435f89f620f21aacbed17f609dc5bc42c791d20b1c09588ac858f23a416388f705a6238a163c8f3096a0234163810d01da2322163c8c906aa0d7c47088f305d612d447b82c7160a23d414b823f16910d7e0218355104a0d7c1b3c0f503e2047a1afc2fd115a0b1c47288e30eda239a1aac8f9149e23ca18ac315062d0d2e16983ac866b12a47b1430d866a1c8c1864347968a0ebc242433f811a028a19bcc07066e30fc0db8bea866f06cc0df8c94833304ec0cc432f839a3942196c1b716a90cae04785851a561282024c79d00910c961f983e083531e540d4429588ee0a52191c58f0cee1202190c4a50ee1097e275814b04bd0c5e12b82cd19910c163508304862b275c3b28262860b0b343cf42fb800233244eb8bba85f303446a2419780023322012c2cd1e3900460128019002200840cb42c58c9a0ebc29641979f96065a15ec3ed1dbd0a5633e8de6850f3adc32c4281989a0af213ec6ef144d028e18080a284bf168c7a1425b885a22e2051c82301463eca124c5ff070501060209048840b0bac10242458dea25da10dc44f0435072e0e5838e846f1bcc5be4029843a00a2115c679050d0896162828084371114504421588a60f3a107c6ed0fdd07ee162865083f30cdc78941f1816e0a6c71741e98df2386a000c6eb0001079e1f6894483cb2314095895083471c0476981a2839f11c434d41c38b223cca0e0c4bb085e1fda0c5c12b1315056e0468a8682671bb40ad40d5826603540f8408d811a353206ac1330dea1bec4c2405f8dea1db200fc4ad0ee1007603f805f00c62c62007c00f003e40d2007d03504fa003c00e805d02f10236381868f011a1bac08289cf058603520c2cd251a3105ce25686690a79059610d821d023d03564a980d512a1055e3b6890e828b34e47f240d58d3e243c3b8879f116d028e55a8ea2811b02340a28703123902360b2809d02ca0b64381814501aa1bac161808d0146231a046c16505b212d406a870315720f7c0ab81450dd60b0c04683fb0d1e3b0c1938969095e163c4b8894307023a2c6ee839882cb12d40b280d50e062ae41ef847502ae051437582db030a22fc0b9877111f219a414d8fbb100a200c3d187eb1c2a34f443089b70b72265c04b809b1a4a3d520b9c16508ea1bac06a814502ae1c0c0c288bf05360b0c0c588f9048216446e682dd10b205ca0c5c4b51572197c1d78ec2830b0b0c0c2896903160d5c23987711fd220143d18e15118d062e3b886690316376c35e418b8cd2385425589b0830b12d455c83df058602341ab83fb08e616444b484af030a1af440287911ba625c20c2c65f020a273a0b9cdb11cf905963818145118e057609288de82af051438287031305054e25a83f7157105160a282d901aa1c1437582c302ae057448c88e30482054c485415d896a2ae41ef84750d3e1bac0b9815d115a239423987e508d627c4470415d8d3e09042c88153030a249c0ae85b508022aec49187e702ca1fa20c2c8bf124a29943fd8d6509ae29ea0b9c92d104e054c428884d11ea1dc411d890505fa36c20b2c7930ffa0d1c23c866682b7163c5324157828a0b0c38280d505b202fc37588c9048205440a9c29905d22d220a8c8b3024a23320a2c4b501aa2ae41ef814505b611d437582c302ae056c45f82c302a2054c14c876d101a059445d4153896a0fec046815282a3247c49b82990b1e0544406415b896a2ae41ef815a82cb) (q (ReplayFast.packedGroup 6 0x334829811c87072ff45d1827f19790dee28d8ff9155609d457a437395be2ab413a8af686e33c045d1435b9afe26a2160c37318120b0466b435186a2309413b8c0086a309fc1398cca85c72e9c5bf8275177909c61388c35180609dc5c0427184e233441398bbe858309fc5d841f5811a07d4529427184ea09fc5d442098a3602344a6851f127a2304495897f0de21db20fac51b011a28c44d38a23131e29220f3c1f102f104860f3894c8007020c0018382810725341f8894e800704840418fa30006290a041c083129d04864bd8a411f46020a065c8c10a3e0c1449e4083929a0fac4a4404f811a14f446c40098012056a01bc20b0412047a004c009011a00dc4bd85bf118500de0e98009002a02342c8803706ee079424340378012074c12682fd01ed00260e9800901ed00be5eb8b7704ee2f2a004c24f0206042c264801503a602340048d33023e112c228845b08ba0b7418082a108de021c0e3809b005e03142ca802c805f146c01785950ee200dc1ad8389134500de28d808d0586013c5c88a68805f0234016c1e512f900260e98085005e3d7c022803b008e093c25b84e70206042c0c18009005a057c27484f51fed00b617987cd017617cc264808d1e7e1a3c34986871cca00b401b82150a0e0b0408c845f0a862aac0908aa0806f023415082ab006e020c60d8c2f17a207d402d40838126309c58d8c3917b207d4386403797d6024c5f0402d8a3602340da802d055600dc1398b9b01262e5201bcc73012631d2016c4c9042a141c1608037019500260e9824f005e12dc1de80851ebe011401d8047005a042c27382f30be6040c0c1851b0b1214b41a882150a0e0dec138837105820f441e5826709ea057c00481b501060b8c13f8c970836311a171cb9908362e22041cb2504fe2bfa004c42101062c5c58a8b1100120e5428040838ade162425881f507de30b41718083186d12c65ea8bd317a2020e1ca808288432fa45848bc9083715b410083ee86a3005415083ad1a32174c1a8845d02d21522138c2f30a36162410a837b06e20b041e883cb04ce09c427a815f0836309460f8bdf161e2f3c61185090491106e0da8b9304fe32221bdc0150a36162414e837b084200da1bdc11909923d3c4b9864308363f72017c08505e6093c081810b0992060c00a81d30a360ddc04d830105420a7414f8119015a085480e802f14f20ebc2558445082e00dc1bd8e31084306d4545402f849e040c08581d30a3602340ba802e8713231c41388b286b7146c04682c302561dc40b58b9112a5013e04689bb134e14e44cd402f81360e4c2f98f3f1132150c25084b107123f7c2f985890c8617c427484f50a5e19cc027835b036a310c61c8547170e00bc617435b98ea39245cd404f8b12087c0c88545036a013c591836306b62bf4595404f809e2e5c2108c908a8b151c2a28c3106ba013a2a3cafd1615151604183631851150e01b81b515462a840418a7e8a7f261c09589c88a7b043c0ad453b8bb2104a29cc51b011a26544de823b05321bc440a877f1c8d14ce2388aa88a4f1bec81c45238cf638da28fc08d12f9146e186808d122d0c3628d830c80d3036420b83ed02f201a40e3401b8cf600541f0830101ee006a28ec1f1027910c617e8366861b2664095890e803712e423884c91e7610c404f809906da2d2c0bc84191ed6006c186413d88ba04f468c433981b20ce228dc12b1161144e2c081a48a231494581450f9966312c0fa8c6a8a1716040ca450789020a7c1b845038aca191a280c50b06b614c47e944ff8a160d846e144fd9746328413b8cbc89f7106418644f7901e1dac22c44f380d200aa0d5c1ab1af910ee0d5843a853706ac14d436583560d92051c1ab014500360d5800c865706ac3ad42c783560caa0ccc199058d0cfe0d5833e809306ac024425f84be0b1a008c011058d014e0d5805289e306ac70b41a38356068a140c1ab050113be0d5897889cf06ac56b4231835608c2243c1ab090d0d3e0d5834e86df06ac1b744e383563a1226fc1ab199913760d58882899b06ac6b944c58356276a211c423058d12de0d58d1e896306ac4f744ab83561d0a251c1ab13c1127e0d58bae892f06ac4ba449583563fea0d0c1ab034112060d5858488f706ac4e6447983563b62239c1ab156911be0d58e1e84bb06ac12e446b83561f0a18cc1ab16810b6e0d58d56857306ac69542538356345a0edc1db058d05260a482c684a306ac6b841dd83ba0b1a0ebc1d7058d07360e682c683a3074416341d383a60b1a0eac1d5058d026604c82c6838b0714163424d8356094a0f5c251058d069e0d585ae834b06ac0d34195835606920a5c14b058d03ee0d582b881ef06ac16d40bf849a0b1a04ec195058d02564bd8ded12f603ec07984b5130621344a7808d1186246449682e90cee037c05f8ab9021a031c4c083df008611ac17e82d3169a1dc4482880f1022205406b876b0f321dfc147831903da07ac11d82c7012a02740bc841912ca03dc748896c88d703444618465095a105414c80df015e203440783450aa61c9c21280e9064e01bc1ac895b0ad2226207dc0fb1305118e01d80431672039c5db445985d23a7a22bc2652006375a229c6eb1d1e2942224c2cb05ae28da038c6b700e110ee044834f15ad10e60008d00886f041c3fa429b968205c432241998536) (ReplayFast.packedGroup 6 0xc0c45e83d307d61dc471387b90fd6037445a834d0a4616cc76e40dd87d6231445b86fd1afe22c2055c04b149e231a025c8b71166231414c88110fd6012c02488c111ae230c25a8153117a16d455c809f07be34f2025c8b1118a012446088d7118622ec16981330ff6359414c88b2804b23144578025118e081c45b80491182235c25a88c31f6e16dc14b88110fd6012c45d858f07321872025c8b7118a0094463804f0092230446b88c31f6e22bc2db809f05aa09342c88cad0a8a32aa012c67b14ce22bc46288b1116e00948158c671b4a23044618fb70b66012c3b8866908c20c8c45d88b305a60b94293809e80972314533802520562304254867b1b4a16cc45b8c671f6e230c22986ab01da22c426388af1032105c2388f2b11660b94723877b0efa1fac3dd81e91b6a22ec45c833903820e2c20c8294804b22bc45b88b505c2299c07688b1118a0b4c40c8025011a03dc0ee88c109521bf402588c31f6e391c3bc877d0ffa1eec35f8dc71cf236d432f877104b622ea025c67b098e1c042b281eb0c9a19141ef85d11afe1dc425c83c3039d009602588b5116222cc12b88b7118a0b4c53380250156235c3808196815722c446288b704ae1a8445782e105a6230c7db86fb1c8e326c664877903061b7438187fd1982331446085f51fb1009646288b511620b4c80189d706be279c46080010ee200946bf87011d4e3b3a025c8b3115e22dc45a82e111622314169804b03f6400c4eb8cdf13ce0502025c8c5115e22dc45882d3116a22cc0258a67083622bc45b82e11162095c462808d11821bf439887011f6e074c64e404b85c208ec07b818d194631dc12684c5009501e623881790a3a01a2024c04905a60c32024c30d0d3e081c4598299101a1ff47ec8589102a1dfc40987bb0952353c32f82e9025222ac07684c91032013c36384871c8e12243b88239097211c44f38ec31d72035c02488bb0ea20af41b688b902f2106403482951c2207c433c813d033234541cf404981da12e423884c9013e025c3ea8049095601a4217858303bd00ae02e802a809f013c03c8921025622ca03cc079015603e426480150a360b0c10380dd116e0b644a88b910ee211c4104831b07c1082610388b70a360b0c03c804f12a22e443b882d90d3e037c07c801501a203640758e29136a0b74093c36711f903ae2548469101a203c40987fd0e4e1eec7ec8ab701d216544a7806f128e0fcc198894907ce251206ec04f0a360b0c363812b118a121c2548d4f04121dc2055c53d009e234409588aa80f3013c28d82c3040e0c7405580eb00f2049c45940ab815622cc027812b124102c604f892481570c7428d82070eda22ac18e82071baa203c3b5880d0ffa0b0c28d807908fa095c3b680150d8e22dc462848708b20a2435f877101ba22bc32f8d33016202ac1f689e6863b22d4027812b1265082632f8532809f013c3b8808d12fa146c4a688271255013e104808d12fa1a7c10380150a360c744a6804f12560ba414c880d102a1ff43bf84710ea2391c4b1823b067210c4481431d81ee082218dc2a108dd082636382d90411081e18d831d0dee081a18ec6c702d60c6e36388d701a90bae175800085db0bb441d812b10350bb640b831b109212d423a84e3109e0bb4410835f1c7a031c5398ab910aa1bac16e885b07be1a7c18e884307ee20fc2c7839b0f163594714883085db2154271884f109220ec25a86fb0a12216c34f82ed063e210c18e839987be2ae218fc849096a2ae4284885b09c6213c41d884906360c7c1ef83f7107e12bc2c783990f1e200c72282d310590c7618e831f0b6a36ac1e04509949e2122271c8d7109112ce26a8a86867f0db4015427995562ab425041af97ce06bc3098be4847b068c1358278836709e40d1400d8b220784126823d001a32e42db81b3017a32ec4118706801b07841268591047a03e400681b3017a32ec38383010d56070c762850e83872ee428541b3811a32ac16a833f12a500362c881e1049a08f436386ed19761c1c0468cab05aa11e44a7859101f202340f0824d047a3ecc4a985b7038600340ef85091971003604684c313be12cc00685251e7a06ca006c4e3001a2b620e1c1e1038631b42a2cf3d001908f611d823d129d06ce65681b317f1150e16b8541859625021c3cd1908b603b425d838714221b5471c437d81ea02b41be45398cda2372284cf3d1b05141e6918bb908310cb624a84a083c72d640f181bf065a2d621dbcc9319fa06cc61d4021818e0d7a009c02100263d7a12fc3b71fed068e18688d7122d012e00a835503c2097c0d182d50c36012a280c70b0f422b1a27fc10d008611ea054c67d0151009e378802686471be419143358dde0cd212fc1eb04bd0016022800489633b6c0ef4033806613fa0ddc65b037510f609c84b08383282c0e041bd83560b6c2758a9883770ad421e41b983722a5c55281bd153906e60dd81b9037e2b520ddcae503762b3a273c3ed1f1912c604280670055121e45988c7104e231222fc0f705560402210c3611ccd106e03b8d1886531dc44a28329128d0fc64fc8993025627ea1f7c541038d032e28d808d019509f6512827d14450d56380842c86a30d541a88b9d04ea2e821a8c27315350b8e1a882e2872b30e45e0827f1a1d0e265f58b9b04fe3262133d05301ea099a066cd5d0cae)))) (q (q (ReplayFast.packedGroup 6 0x10da05acf7b096500760a4803b011208c409d818500ba04840308235033a000c55381b9150e101405a8177011200ec09d8185150e0174030823500f61b6400e8de482ef179c23a867d019d052601d8089046204ec0c28a87022a3792099c401150d04666558cf70c0233f208acb45075e1372071c06703b10376355849481770b6c13481aa8123023479b853d0121000e001815a80ef146c04680770a7a07dc33480918316272a03bcf370cd207dc7768a4880171b7431787068007000c099800301ba0092001c701011a1c1c0018e191a6603dc00a809906da1062001c08d000604640058707093e0054042803d81320612005c0030232045422d8451011a1c1c33d80150d2a1ba405d82d9001613241e6840f1d2612ec7d884a101220e840c2803d1131002e04687070006046400580bb05b201dc22884c9002a038c042841881c70234383867b0dd2146c04d83d1020205243478270817719ec374801508e6038c05d837c81c703dc3b48015050e2b2405dc09b0175002e001811901c6116c225808d0e0e19ec00a81770dd207040c981bf097603dc04d800a83830f7c00a8695011a0e1c1be832500fa3af20dfc451099207020bbc3df011a1c1c24d86d5093e0f5404f8192800704140bb8209011a1c1c6db851b0dd6346436e81f51f620c8400181bf08d2083c25e87b70aa61ff410a81e50a360b0c70a8e8b145d08563b88e151489083e5198a57060a292a0bbc08d0e0e03b433d84c9097205dc68c86d706060852104c08d0e0e1bac055851f011a25ec6db820f1a320b7418187710a3602341618e15060a1e9410483f0841f02344bd851b1372267c6e388070efe02341618d1905ba0c0c7da899484131dfc7da41fd8ec210220fdc1fb03fa334c1398bc283fb09fc13a8bac83f730f45c18277180907de29f89c4839726fc5cd41c18206042c1b6809f1f59032e0128771003604ac06541bf8a3602344ce89a506b6269a0cbc1a3123105963fc812309e6071a0abc4a104f209fc54740dd82560372096c01b0a35049e261825882430174030822f0a2608d208fc165150d044622a8ee08013041400440eb84820032041c1370276077a032c3b313bd007e487801b801a293c543800d003624cc180883918ce0704283837d06ce0a1c3b4401b924200944a8894d0952003441c8291131e0b343b884b9003e0704125801b124225444a68025131e1dc41668471001a19ec23488391fc2279c4a78069090600640df8946803712e416682910cbe1a3c35f83151002006c3b182f8803f11c4006867b10721bac05e80010ce23f8407b81dd0aca19bc0f58eeb0c8900360cb8953010603ac46881fd096a251c582800d129e24844a88771003e163c33b82f70d3e370420a880d00ca25141fd894907ca044421f40eb8106009423a895101d61dc400688bf03ed03ae0cb89531242020c1af8839018e0b744a88e29101a154c3c688130d3e12d423a84d507be009406f86770996043c096872911ae253c06884c1106e0bb420a841f08ca12b43d78425084e03ac4a483e90692251433084010b160e141ce894681d70fec45f832881072a1c490819712a600940e0811f01060bf40ab40838382047c4a98921024e253401284690cee20e407581cb023202b40598951083a254c0e08127129a00942348677026620e41048335101a154c0fd8947010604841c68a2b203e10bc1998f5c83f720e475381bf01a207ec3b841cb907234cc0e583df066a2542075c8fd129a24840cb895310722524075843502f2025c4a3411f9072047c1b3837d01d5049e41c82dd05ea049a104c9530d3e065c41c8d5b136a38a446888fd05ba07041b341fb98e2243a0fbc405129e254c34f8197129210040fd8944801b12d4582894f128e25442c784af12a61a7c23a84c3032e20e4107890f004a2524490876d0d7624cc46880f906be07dc7578eb901ae23f4056800d06da05e20fec401128a10144a7819712a611d445f895112921a7c01281fb87d224820fbc921032e254c6f084d70142252423f8dbb0d9507a6125824c82af055c49940eb814223f44a48921129a20e40998953032e10d44a38377013e3a9c1838085203a009447e82f50b7a19dc36888130f76203c3b5880d0aa603444a68435128e12ec07684c9107211a406f81e90ee2105c07d890f051a095415f869d12a20b5c07541e9894a08dc1e283e7084a253c1ef8945064e1fca0e0c1c10136251a0e0c025150e24844a883930382253423481e903ee02ee0858099017603da0fbc0ed129a043424580990146165449986a1059e00047ec848308ce20144a789450f761e047ba894883d307044a6846901b2243c3b88e15131e154c49987b71d1e319c3758ecb129d07064a6809b128e129c0cb8469013225442ca8921038225241f183811cee3dd20e0c9530d3e253404d8947094e065c234867703d2070440441e985ba0bd408f80b711f9070604189eb0241002e35583011b6e002c08f41bf812e0fb20ccc04509e1054e1db8153036e06fc5f44197840e254a0c6c54303450126095804882a707dc1db414199aa09dc5e2413d98ea2e6c13b8c988267013c4a94129809e14f446f40dd811a013c4bf40ab82560092025c4b10b0215d40ef40258096231c01280ab03fa231445b80ab11821bf402588c7004a20644618a87108a) (q (ReplayFast.packedGroup 6 0x3cc00a80030a36034402580191c0200dc266801b071e3f9c2908afb02160ea47c784f5080d00de00c82d9099a012c00c8e0101a203cc001851b006e0e3c7f38f4715f63e3c32a8744806f006406880030a3602340048c3f150e09cc17987cd19a9006606882d90006146c00c815b006e09fc029801b001230fa029c0170006146c6c184ed04ce021c09e403785b2000c01b80091a210066085804b01a20b6407980150006146c73883430582016c15380e700320ea42bc832b0b62014c1cb82670be6146403b83950842342a025c0d113ce034400a8091053a012a048cf3f05b2133425c841701e6000c28d8f8f0956005404682a107c22a1a043c0030a360b040ba8e710006146c27e80370362026a00cc0030a360064250815715e901ee20c8f4c80b7003c001851b16362c1c13f8b4e806f005c0018c991a2206c465e401b802e000c5d2803718dd003e007808d003600be0668a868037023412c817b0076041400a851b024e2a1c3fc810b005605e41b68087009e009400d849f005d00ae01d80850055003e02d80030a3604140bd82c1011a2a1c133807b001d016e0bd803b020a0604001851b0582040c00b838907060dd401b81ad155a03dc153874502163a1a01bc01700062e945628df6805f04ac4bf4017802e073200cc0030a362bdc13c827f1521005e07b8019002e00bc0468037150d00be24080f705560aa405e8f2b1c020cba00bc017003203da00bc10501ee00bc02d84cd053e0a8c00a80030a360234700810b065e005c0ad8f8f024e0ddc26b844c805f016c00a808d01ee380414f8091005e2bea048c00301ee0a7c04686910c8a11cc0b0405b820a005407b829f00970f840ad40198096000c151851b0032033a025c2d902ce000c0ad8e4305520a7c08e402f86ee2a1a00cc0db011a0a7c00190310252005c16c82a30556197400a851b1a920064080805b005e142c0e18581085e0e5c34d81cf01e239ec25d836505c607ec06282e50b2a012a017c29f05b2005415182ab0cba023400b80031a9200640808481043640c4094851b0222067c2bd864502d200bc22e845508be0d3c0fd80c51a461654048402f811a0a7c001903100b60b6424082a30a361a6c0e7844708ee117c1a782e3005e0cec04982830402333a088c003002a10bc1cb81950d3602a4078816906ca0a6a080c19d02010066046829f000640c400b82ab05520a8c28d81490032093c08286450c96279c17183510b42087c188810b0f620504069869b0222113c250844d06fe0ff409b81908033052427584e9011a0a7c001903102520b6415582a90546146c240805b032a0064047815f02ca39ec0e784551e550596171802f050607fc1008b648293141427584e90006352414f808d002e0b648188149049e18c426f85f082930a7c16c84730632023400b85f3000640c409482a30a3604144f382e306a200bc10f831105061ec40698bab0c5a2d420a0c19b0a36023414f80032062279c10f82a306a20b8c18887b101a6005c15582a908ee3dec0c8837f026e176c1c885a1058904de001808d0c8a192c2c485a107be37d4062410190e610bc75f839681b7036c16c82ab0546000c28d837b05820dcc09b8481020104de15582a30006067432e86990d1a09b206dc29f0006023481880da80fb005404682d9013204141b68a8702f2061421e8e410ff101ee16c8477020a15a409b8015011a050403e807b150e1fe419f41418006146c08282d908ee15a409b822b05821a1c7c78127002a02340e98103013e0db404c8f7f03122a1c20c816502f23e0c113829281970b64065851a82772cbc1398b06826f000c22b4129945209f2093c0030a362b745558273151d04861868916822b0ebc023847a819f041416040bd8992131c094402f805e02f413f8273189d02f65c782751715026e00181410a3501d602789848097296c17b89c6806b023405e401794a21bac00b8015206203dc527809906da061454340178dd61b9c01a801700ea19ec72e9031013607ac025409b957e1a9c5278137085a0eec2948aaf013e074476b4075949e000437580352062063201aca4f0179005e04d81db01360754527809b019e005c3758abf09361b9c2be80750132169c3af87251f0a403c01a87d1049617ac1eb8e0d04c20622067c09b0dd62afc35386e7002a033a04dc6eb2062293c55f849f000206343758abf0dce15f452785110135033e2e884228137277c03ac6eb14a22afc04f849f00021bac528903108560ecc373801700ea026c06781e9035d033e2248196803b00ec11884bb0006007408680f3022a124c24c813b079e10ac7538a8708020d1c0de84d1019e1b6c18441158076022411884bb021a03cc2498499069e04ec1e78181024102d616d832c803b060401d808901fe08c409d8003003a02d409381150372018c110817902ee2a1a08ac17f0006007405a803b01fe08c40a48401022a379403f41778976022409983a315710526118813b029211447ce8284829312ec044834f044604cc16d83a305fe0d02099c2af065902d607f823109760ea41d9842b1cd20ab415882bb0169007601d8089046204ec001818502920074099807e82930224734819504a6018e55381b9069d007602e806300c202241188003024208d40ce801d07520ecc31083d709de179c26380dd0912) (ReplayFast.packedGroup 6 0x1f2c3c1800518fe09240174005800633dc5728ae9011e082c23584c5049a120427584f9000a02e407c82c70ce6107c214805719cd005e001806f19e200742d9823903be005c00c8cf70c8e402c0c4821d0052120471a40198006005c00e823903be006412e8c588033000c00b801d047202140ef8c1319e218140188ae515d2133c084835d007e339c1da80fb0442006200bc0030472077c6098cf10c0a00741778cf705ce005a00ec00318262dbc01a8cab03be07cc00e8b390062014467883bf0c0a014c13d87570ea61cbc3df84db1df5014e0018cab19e218145b780890b662b94574805318b2133c537836306ba15ac67b8ce7034a065401f83b5074e08ca029c003195633c43028b6f077e16cc02983d91dc6122c24e84fe80a73cbc4b6405180062dbc01a8cab003a2ce4609803100a2077c04485b315ca2ba40128053022a339c28b81ef19ee016c62c80c3099e2dec39c83570f0601840218f5f00c6041c07f83a3026608d2030c00319ce2edc06987711cfe12141c984390c7a104202dc003006a32ac5b7801d1672077c08a8ce703de05c467b4053800632ac02885b3009e1cac39686b70eaa030c13d8c5902e20462027c003170a050c67b836919cd0076001803519562dbc02785f300a6018462c85371a7e000c01d81df01123d7c202801d0871014e0018053009e00ec01a81df1956304c0c38cf700fe000c286835708060dac78682310882339a029c0350b66140c027c003007600d46558b6f0b66013c67883bf0c0a25b469683db06a601fa027c16f000600ec01a81df011232ac5b78c130b662b945748c5900b2030c29b87390e5a013c7af811500c612ec1d18ce7046a00e428b8133055e2dec07f80ef04c60eaa027c0031956050c6738369023234fa01ac003006a060459c40358006304c5b78053009e000c01885b3030605a467b803518b2143424b89010f51013e001803100a216cc0f0824f017e060c0b48cf7006a3164098873f0e2e01cc1ab836119ce04541d78c7f081602041de804e80a716cc0018d01087213646f78ed11f7a339c0c1816919ee31641898032809f01641018f528097022406e8436808b0ef42f3403f8006124201bc05503da1cda01ac00319e233dc4a583630a1a370c017c16918b1006e0b78c5880330c3c66e401788863162009c0030145003e29a806b0a990026001810c800b159400188d70012077c04480050c8e11cc23c85131bc22a1a004c0090e021bac46b81a3047200b4006800f009204ac463400f925625fc174834a8013000c46b81a3000a1594321814d00310016001800911ae068c00a86410c62093c2b2800f0d361554209844f08aa00141d784bb012e0e8c1fc852d01f610bc19b81530b0e00041d682d7059627f451c85bd14690016001869b0cf2068c00288d71c8635241278f5f1f0213c4045833703c60f7400082d71a6614e2007c565001219046a4863108ea11dc0078097010a022c0e4400f8aca11c423b8fbd0a5a11d4223844500121904127800f0006123c07680f301f60bac19b400f800611dc23a8447088a00240d185650c82390c6a48631049e005c3b08f5f0026102402181b300360a94007812f2019006e001847500330cdc00082d105ae254200bc00308ea00240d18641049e0ae419b800105ae15040048641002a18c42b283ad02d202a2004c0030aca077c55381b9022a14b4004847508ee005c34b8644802f022428984790baa03cc2ed836f03f9002600181df011206e455380830012010c07f81071ebe1d8458280b50562031c54340098006077c04481150aca14b455380830366005c0098231001e0d540dd800901e6235c0c482810006047c0ef4017800606cc0ef808903722a9c041834f09760e8c29d81bb09420acc004400f855a09ac27c81a48013000c04481a509f206cc05d823d0762004a003c003073e0adc07c830a80070234003800314a2006c0074003801239c4001800f83ae0022001c00f0012059c2668003011a040c0cc8019150d003e0048003001e059c322864d011a0fe40828a87012e00246c184ed09d613a402280150006099c0bc87f903e2005c2f8400f82ea002600780088033390c08d400f8036003a00bce8f01ed003e00c801505b2026404f836d021604140ad817900fa005c00785650ff200ac0c44019803207ac00dc003011a03dc7478a868033000c0e9849f007e093200bc035000d003e26380150006099413184ed09ea13e432d840d1d110026003808d02d6013c5168074800f041400c81d70032074c0078003000e2c6c5c380e70049001e00b801b0032002400340178032006c00380030a36023401783708013006404c836d001e0054001851b011a2a1c06681790ff2079c21e813b011a005c001802501ce04b409581cb1205001e0ee8009001e005c001851b19322d3c62182c11a223ddc5ba80e10e56001c02a8d6918c63c7c0f08f4a8037197c00480f7020a279c065401981ee0026082800900320b6407980170006146c5cd8a8f15222e1c0da8bc50216366400d81a70e8a0a9c356825f0581006e001801905b2005c5cd8009170e042c0da8bc50a3613b42908433178e0b0413380768013006c00c8003020a39c40048bc48037041400d801905b2005c0018b9b15822e8a00dc01905b2005c0018105173604d45d1401985b2))) (q (ReplayFast.packedGroup 6 0x9540038771082a12b423284751a9a02bc02280e9084a0d141ac836d00de0c9c01383790d12005401581c6800f0d7c02184b511ae2ae4264802d082e3b4423680d7002a00d4010809f06da05e403481e700f202b433e868317fe07e4003400d92fe12d446b8ab907be260c0168d4d006a01043b8800d05a62472020c35f096a235c4c1809f12d2163c068802508ca140401383fb12e20e0473a8669123900fe01686f10dfa035446b897e801b12e407684c9005a235c55c846d1306003401f4029927a0c1448b4023805200b4490891f105e0b24012812b1256235c25a8021125a293c49883071572003449288f10b1e249c0028041004500a649080ab105e2484016892b11ae12d401480491572035404a893111f60f7c11f85b7052e20443f5861d1a7a163c058402d808e00b4497404780da2542016c853009601344838047130a19dc1038951005a235c25a835f157226047df804307be0f1c2db8245101a20442a987990fd61874027809f012e06dc03d80a10409013e1af80d10086235c4c084b50096011c4c2885312ce164c1b6807b014211fc4b783fb0166009c2738f28809b0124016404b804a24bc4a8802d11ae260402389851282017c48d404985fa0082023c02512a2293c095897c807f3abc01f896880530c04010400b860200a407c83ef0015009e0138047128a04ac45c4047949e2562013c02712bd01064ef84bb00ca2ae201fc58f0009009e02084b508ea374401f86c71572132c4ae8945002a00940928095006a027c205891111a60b4c011802711fd00d62c882d5006a0012022c59105aa00da006c09f0766003201fc95d128a235c01f4041928a257401fc04912b100ee14c80df09ed00e604c833e806f051414c40358c6e019200dc0f30035008e1b680b7013205e2001c003004500ce00183168063000c17d401180060042000c003000100be0018a808057000c244402980063f2a00ec00301f9006e001839e8033000c662401780063302007c003197d00362c8800480170c0409140058016235c001800b149e001466e800d01aa005a002c00f0016293c18480030016293c00684cb012a12d40028cfd15ca2ba414880f30f3600640f08217045a08a41118cab16de316463f82411cd6016404087470e9236243908e59014e14bc02240198016003c527830a801f000c0058a4f001a132c04a802508ea12d40028cfd15ca2ba40878e3d01da2ae4231879b001e33741378b6f1a6603947748c59003217b42f48307079214bc15780c118fd0066001800519fa085c0418cab02f209041b64017801e3402005c003000a33f421c801f001e3374005822918b208b45b7821719561b74383868f0be6189c67f8da119ed002e001800519fa10e400f800f19ba1b74005808319561c1c347868b0d2e33fc1858017120624240248906802f08ec0d1802d0cd21dc44f3836d00d1002e001800519fa10e400f800f00163372007c003000a33f41878cab0c5e003c1268183030205a40ba8cf716723164609853500aa00c43ff850d0e56245435b82e502a9003e001830f1956001467e81e10432084c1068b6f18b231fc08980590102003c052871f0e3a36246bb84bf031e138416f8158801f000c0028cfd0c5e128c5b7824d041a31fc1098c59018214d400c40058006005c59c800f195600142d9817d02c633dc08c8c5903da134c01986b719ce1d4c026852b04a2091a00bc17b0009003e0ba80058006005c0ef8005003a2b94574800f005e00ac62c801b013210f200dc0290796038c07a87090036041c3fc402b800600bc007801d006a2ce40158f92806b000c00b8cab000a304c269875d009d00ae0018017001e00bc00e8083195600d466e81ed0a6e077c0028c1315ca2ba402e802b203a0ef41e5801b0082041c67387f902860ab43959007060e1efc2b586c70b9100d600182dd061e051c59c802b01ea3e4a017c003001e005c0ef8cab010600740f0821d0442027462c8cdd061e051c59c802b01ea000c655830f04862344499875705e2362409f400f8006007400b808503be32ac041800518262b94574800f19ce00e4017821d0442316466e830f006a2ce401b810901ce118c5db8f5f0746012c075403580ba00ac118803b01ea3c1c1fa8e0c805f000c609801d000a003c6738039010a077c6558ae515d2068415c843b03b203e43b0825d09e208c462c8463006e2ce200dc08f022e0abc0d440178006005c0c08b39000a0074609801b009e0714395873518fe1ecc0388c590272019c0b68cf70a1a14c40f5854f000602141ab836119ce0ebc023833d09ce104200dc003049a125c21c840507fe12da00bc003182607840c08b39003a084462c8f170e721cb4002804f001e1d043d98537002d00660c18cf6802f000c673818319ee14341b0854e801f0ebc02384f0800b000c0028b390302000c0028b390036000c00e8cf1000a2ce42d98cab0c0a077c0c38c1319ee1434041802b0076021402e8ae515d207b4706835709ca3d7c1dc834f07263e8c25d80b50442003c1458ce7018e1fe415a84aa800b000c6098005002e000c67885b319ee252c2868eaa802f000c00280171956304c0b68c590032071463f4019800601c43958efb0a2a1a4467f40058006005c65581830006005c6558c1319e200742d98cf71296143429883630a9a) (q (ReplayFast.packedGroup 3 0xd7c49e82c90002245c01280290ee2279c801868f0065000e0038009000e00bc06480d10602000c0108523004a0954055802d122e3f8c33f82d3001605cc3b8400b805e03240018301099212e406c8471003a13ec005400981da002424683010006004c008803c800f02ac01f802301da1324016800d05d20a6440788150ed61dfc0038847002a105c25c8009004a048406c80d7018e037c01d8e47051e09547398239029e0bf423889031bfe08ec2b2809f06da00e403481790166017433e8bff0312052c00d40158ee2209c0904007804600b40068299101e1c9c4068553007e235c1af8095004a010c06880df0076) (ReplayFast.packedGroup 2 0x7c0168001004a049454388d711b61bec0a889d11a9a293c01a815d013e2354257858f006e0b4c4654001803e001c527802d0046001c05580030002034407684c9127a0b2416f80090ee239cc4eb8031001e1b5c36e868f0d2a3cac79880191d86005c1d2897b0bea0012004c0d1095a245c33482248003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24018 : (runProg 6 (evenMask 217) (s24018,get4 s24018 0) p24018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h92 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1166,(R Z5547 u96 96),Z1166,Z1166⟩,⟨Z2086,Z7436,Z2086,Z2086⟩,Z2847⟩,⟨⟨(R u1 Z206 1),(R (R Z4474 u91 91) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1330 u28 28),Z5978,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2309 45),Z7602,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z703 78),(R (R Z4820 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1614,Z6755,Z1614,Z1614⟩,⟨(R u113 Z2519 113),Z7793,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (R (R Z4899 u8 8) u72 72) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u45 Z1892 45),Z7196,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3983 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1188,(R (R Z5652 u90 90) u126 126),Z1188,Z1188⟩,⟨Z2175,Z7464,Z2175,Z2175⟩,Z2868⟩,⟨⟨Z300,(R Z4702 u126 126),Z300,Z300⟩,⟨Z1496,Z6322,Z1496,Z1496⟩,⟨(R u109 Z2328 109),Z7642,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z775 u80 80),(R (R (R (R Z4839 u8 8) u72 72) u91 91) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6809,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2553 113),Z3388⟩,⟨⟨Z1089,(R (R Z5012 u76 76) u96 96),Z1089,Z1089⟩,⟨Z1970,Z7236,Z1970,Z1970⟩,Z2772,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4020 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,(R Z5763 u96 96),Z1216,Z1216⟩,⟨(R u43 Z2224 43),Z7486,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2886⟩,⟨⟨(R Z351 u72 72),(R (R (R Z4746 u8 8) u72 72) u76 76),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1518,Z6426,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7700,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3182⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4857 u8 8) u72 72) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1781,Z6857,Z1781,Z1781⟩,(R u113 Z2613 113),Z3506⟩,⟨⟨(R Z1119 u6 6),Z5217,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2017,Z7286,Z2017,Z2017⟩,Z2809,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4118 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1279,Z5810,Z1279,Z1279⟩,⟨(R u43 Z2243 43),Z7561,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2952⟩,⟨⟨(R u43 Z531 43),(R (R Z4799 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1574,Z6584,Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z7775,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3258⟩,⟨⟨(R u84 Z1016 84),(R (R Z4876 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1853,Z7103,Z1853,Z1853⟩,(R u124 (R u84 Z2669 84) 124),Z3563⟩,⟨⟨Z1148,(R Z5462 u126 126),Z1148,Z1148⟩,⟨Z2050,Z7416,Z2050,Z2050⟩,Z2830,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1176,Z5577,Z1176,Z1176⟩,⟨(R Z2097 u72 72),Z7443,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2852⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4550,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1381 u28 28),Z6136,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),Z7610,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z716 78),(R (R Z4825 u8 8) u72 72),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1621 u91 91) u96 96),Z6780,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2524 49),Z7823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u84 Z1038 84),(R Z4933 u76 76),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1924 109),Z7202,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R (R Z5700 u91 91) u126 126),Z1192,Z1192⟩,⟨Z2198,Z7468,Z2198,Z2198⟩,Z2872⟩,⟨⟨(R Z325 u8 8),(R Z4716 u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z7655,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4843 u8 8) u72 72) u91 91),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1742,Z6823,Z1742,Z1742⟩,(R u113 Z2557 113),Z3473⟩,⟨⟨Z1094,(R (R (R Z5019 u76 76) u96 96) u126 126),Z1094,Z1094⟩,⟨(R u70 Z1979 70),Z7242,(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R Z2782 u126 126),Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4031 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5774 u96 96),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u107 Z2228 107),Z7503,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2890⟩,⟨⟨(R u65 Z440 65),(R (R Z4769 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1523,Z6442,Z1523,Z1523⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7704,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3220⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4861 u8 8) u72 72) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u43 Z1801 43),Z6871,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2626,Z3524⟩,⟨⟨(R u70 Z1127 70),Z5298,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2025,Z7398,Z2025,Z2025⟩,Z2813,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1305 u90 90),Z5831,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2249 43),Z7573,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2965⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4803 u8 8) u72 72) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1579,Z6588,Z1579,Z1579⟩,⟨(R u113 Z2506 113),Z7779,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R (R Z4882 u8 8) u72 72),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1875,Z7138,Z1875,Z1875⟩,(R u124 (R u84 Z2674 84) 124),Z3572⟩,⟨⟨Z1153,Z5499,Z1153,Z1153⟩,⟨Z2055,Z7420,Z2055,Z2055⟩,Z2835,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1180,(R Z5604 u90 90),Z1180,Z1180⟩,⟨(R Z2101 u72 72),Z7456,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2856⟩,⟨⟨(R u65 Z233 65),(R Z4576 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z6232,Z1466,Z1466⟩,⟨(R u109 Z2319 109),Z7625,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u16 Z726 16),(R (R (R Z4829 u8 8) u72 72) u90 90),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1634,Z6786,Z1634,Z1634⟩,⟨(R u49 Z2529 49),Z7851,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩,⟨⟨Z1064,(R (R Z4964 u76 76) u126 126),Z1064,Z1064⟩,⟨Z1939,Z7214,Z1939,Z1939⟩,Z2749,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4003 u8 8) u72 72) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,(R Z5712 u96 96),Z1196,Z1196⟩,⟨Z2204,Z7474,Z2204,Z2204⟩,Z2876⟩,⟨⟨Z343,(R (R (R (R Z4738 u8 8) u72 72) u76 76) u90 90),Z343,Z343⟩,⟨Z1507,Z6368,Z1507,Z1507⟩,⟨(R u109 Z2356 109),Z7659,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4848 u8 8) u72 72) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z6848,Z1768,Z1768⟩,(R u49 Z2576 49),Z3493⟩,⟨⟨Z1099,(R Z5028 u76 76),Z1099,Z1099⟩,⟨(R u70 Z1984 70),Z7247,(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R Z2786 u126 126),Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4036 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1240 84),(R Z5779 u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2234 107),Z7531,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z459,(R (R (R Z4774 u8 8) u72 72) u96 96),Z459,Z459⟩,⟨Z1530,Z6459,Z1530,Z1530⟩,⟨Z2478,Z7721,Z2478,Z2478⟩,Z3236⟩,⟨⟨(R Z957 u20 20),(R (R (R (R Z4866 u8 8) u72 72) u96 96) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1827 107),Z7042,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2653 u20 20) u60 60),Z3540⟩,⟨⟨(R u70 Z1133 70),(R (R Z5433 u90 90) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2038,Z7404,Z2038,Z2038⟩,Z2818,Z3800⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4414 u126 126),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1314,Z5856,Z1314,Z1314⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7579,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4807 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,Z6599,Z1584,Z1584⟩,⟨(R u113 Z2510 113),Z7783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3268⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z4888 u8 8) u72 72),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1882,Z7142,Z1882,Z1882⟩,(R u49 Z2694 49),Z3591⟩,⟨⟨Z1157,(R Z5508 u126 126),Z1157,Z1157⟩,⟨Z2063,Z7426,Z2063,Z2063⟩,Z2839,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3974 u8 8) u72 72) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1184,Z1184⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7460,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2860⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4588 u96 96),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1488,Z6304,Z1488,Z1488⟩,⟨(R u109 Z2324 109),Z7632,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z767,(R (R (R Z4834 u8 8) u72 72) u90 90),Z767,Z767⟩,⟨(R Z1647 u28 28),Z6791,(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u113 Z2549 113),Z3359⟩,⟨⟨Z1077,(R (R (R Z4981 u76 76) u90 90) u96 96),Z1077,Z1077⟩,⟨Z1964,Z7224,Z1964,Z1964⟩,Z2756,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4010 u8 8) u72 72) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,(R Z5752 u126 126),Z1201,Z1201⟩,⟨(R u43 Z2214 43),Z7482,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2881⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4742 u8 8) u72 72) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1514,Z6414,Z1514,Z1514⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7682,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3176⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4852 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,Z6852,Z1775,Z1775⟩,(R u49 Z2590 49),Z3500⟩,⟨⟨Z1106,(R Z5042 u76 76),Z1106,Z1106⟩,⟨(R u70 Z1989 70),Z7263,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2797,Z3761⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4046 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1258,(R Z5785 u96 96),Z1258,Z1258⟩,⟨(R u107 Z2238 107),Z7535,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z503 78),(R (R Z4779 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1553 78),Z6482,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2486 u80 80),Z7769,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3242⟩,⟨⟨Z962,(R (R Z4871 u8 8) u72 72),Z962,Z962⟩,⟨Z1841,Z7078,Z1841,Z1841⟩,(R u124 Z2662 124),Z3551⟩,⟨⟨Z1139,(R (R Z5441 u90 90) u126 126),Z1139,Z1139⟩,⟨Z2046,Z7410,Z2046,Z2046⟩,Z2822,Z3816⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4452 u90 90),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1324,(R Z5868 u126 126),Z1324,Z1324⟩,⟨(R u45 Z2299 45),Z7598,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u109 Z660 109),(R (R Z4812 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1594,Z6739,Z1594,Z1594⟩,⟨(R u113 Z2515 113),Z7788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3278⟩,⟨⟨(R u84 Z1028 84),(R (R Z4893 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1887,Z7190,Z1887,Z1887⟩,(R u113 Z2713 113),Z3615⟩,⟨⟨Z1161,(R Z5532 u96 96),Z1161,Z1161⟩,⟨Z2078,Z7431,Z2078,Z2078⟩,Z2843,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1167,(R (R Z5549 u96 96) u126 126),Z1167,Z1167⟩,⟨Z2087,Z7438,Z2087,Z2087⟩,Z2849⟩,⟨⟨(R u1 Z207 1),(R Z4496 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1371,Z5994,Z1371,Z1371⟩,⟨(R u45 Z2310 45),Z7603,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4821 u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1618,Z6758,Z1618,Z1618⟩,⟨(R u113 Z2521 113),Z7795,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R Z4900 u8 8) u72 72),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u45 Z1899 45),Z7198,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2725 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3984 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1189,(R (R Z5667 u91 91) u96 96),Z1189,Z1189⟩,⟨Z2176,Z7465,Z2176,Z2176⟩,Z2869⟩,⟨⟨Z320,(R Z4704 u126 126),Z320,Z320⟩,⟨Z1497,Z6330,Z1497,Z1497⟩,⟨Z2329,Z7652,Z2329,Z2329⟩,(R u45 Z3117 45)⟩,⟨⟨Z776,(R (R (R Z4840 u8 8) u72 72) u91 91),Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6812,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2554 113),Z3412⟩,⟨⟨Z1090,(R (R Z5013 u76 76) u96 96),Z1090,Z1090⟩,⟨(R u70 Z1973 70),Z7237,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2773,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4023 u8 8) u72 72),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5764 u96 96),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u43 Z2225 43),Z7488,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2887⟩,⟨⟨Z352,(R (R (R Z4747 u8 8) u72 72) u76 76),Z352,Z352⟩,⟨Z1519,Z6430,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7701,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3183⟩,⟨⟨(R Z906 u20 20),(R (R Z4858 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1782,Z6863,Z1782,Z1782⟩,(R u113 Z2614 113),Z3517⟩,⟨⟨Z1122,(R Z5220 u126 126),Z1122,Z1122⟩,⟨Z2018,Z7288,Z2018,Z2018⟩,Z2810,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5816 u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u43 Z2244 43),Z7566,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2953⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4800 u8 8) u72 72) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z6585,Z1576,Z1576⟩,⟨(R u49 Z2496 49),Z7776,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3260⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R Z4878 u8 8) u72 72),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1856,Z7109,Z1856,Z1856⟩,(R u124 Z2671 124),Z3566⟩,⟨⟨Z1149,Z5476,Z1149,Z1149⟩,⟨Z2051,Z7417,Z2051,Z2051⟩,Z2831,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,(R Z5579 u126 126),Z1177,Z1177⟩,⟨(R Z2098 u72 72),Z7453,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2853⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4570 u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1382 u28 28),Z6174,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),Z7612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (R (R Z4826 u8 8) u72 72) u90 90) u91 91),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R (R Z1623 u91 91) u96 96),Z6782,(R (R Z1623 u91 91) u96 96),(R (R Z1623 u91 91) u96 96)⟩,⟨(R u49 Z2525 49),Z7832,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3320⟩,⟨⟨Z1042,(R (R Z4935 u76 76) u126 126),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z7204,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2736,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3998 u8 8) u72 72) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R Z5701 u91 91),Z1193,Z1193⟩,⟨Z2201,Z7469,Z2201,Z2201⟩,Z2873⟩,⟨⟨Z340,(R (R (R Z4734 u8 8) u72 72) u76 76),Z340,Z340⟩,⟨Z1501,Z6346,Z1501,Z1501⟩,⟨(R u45 Z2334 45),Z7656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4844 u8 8) u72 72) u91 91),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1754,Z6832,Z1754,Z1754⟩,(R u113 Z2558 113),Z3488⟩,⟨⟨Z1095,(R (R Z5020 u76 76) u96 96),Z1095,Z1095⟩,⟨Z1980,Z7243,Z1980,Z1980⟩,Z2783,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5775 u96 96),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u107 Z2230 107),Z7508,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2891⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4771 u8 8) u72 72) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1524,Z6446,Z1524,Z1524⟩,⟨Z2435,Z7710,Z2435,Z2435⟩,Z3232⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4862 u8 8) u72 72) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1815 107),Z6872,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2650 u20 20) u60 60),Z3525⟩,⟨⟨Z1128,(R Z5305 u126 126),Z1128,Z1128⟩,⟨Z2026,Z7400,Z2026,Z2026⟩,Z2815,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4364 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1306 u91 91),(R Z5833 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2251 43),Z7574,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u45 Z634 45),(R (R Z4804 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,Z6590,Z1581,Z1581⟩,⟨(R u113 Z2507 113),Z7780,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3264⟩,⟨⟨(R u84 Z1021 84),(R (R Z4884 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1876,Z7139,Z1876,Z1876⟩,Z2681,Z3575⟩,⟨⟨Z1154,(R Z5501 u126 126),Z1154,Z1154⟩,⟨Z2057,Z7422,Z2057,Z2057⟩,Z2836,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R (R Z5608 u90 90) u96 96),Z1181,Z1181⟩,⟨Z2102,Z7457,Z2102,Z2102⟩,Z2857⟩,⟨⟨(R u65 Z239 65),(R (R Z4582 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6298,Z1471,Z1471⟩,⟨(R u109 Z2321 109),Z7627,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4830 u8 8) u72 72) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1635 16),Z6787,(R u16 Z1635 16),(R u16 Z1635 16)⟩,(R u49 Z2530 49),Z3351⟩,⟨⟨Z1065,(R Z4968 u76 76),Z1065,Z1065⟩,⟨Z1943,Z7219,Z1943,Z1943⟩,Z2750,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4004 u8 8) u72 72) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5713 u96 96),Z1197,Z1197⟩,⟨Z2206,Z7476,Z2206,Z2206⟩,Z2878⟩,⟨⟨Z344,(R (R (R (R Z4739 u8 8) u72 72) u76 76) u91 91),Z344,Z344⟩,⟨Z1509,Z6402,Z1509,Z1509⟩,⟨(R u109 Z2357 109),Z7663,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3160⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z6849,Z1771,Z1771⟩,(R u49 Z2577 49),Z3495⟩,⟨⟨Z1100,(R Z5032 u76 76),Z1100,Z1100⟩,⟨(R u70 Z1985 70),Z7258,(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2787,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z5781 u96 96) u126 126),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u107 Z2235 107),Z7532,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2916⟩,⟨⟨Z475,(R (R Z4775 u8 8) u72 72),Z475,Z475⟩,⟨Z1532,Z6460,Z1532,Z1532⟩,⟨Z2482,Z7728,Z2482,Z2482⟩,Z3238⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4867 u8 8) u72 72) u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1828 107),Z7044,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2654 u20 20) u60 60),Z3545⟩,⟨⟨(R u70 Z1135 70),(R Z5434 u90 90),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2041,Z7405,Z2041,Z2041⟩,Z2819,Z3810⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4416 u126 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1315,(R Z5862 u126 126),Z1315,Z1315⟩,⟨(R u107 Z2273 107),Z7581,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4808 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1585,Z6600,Z1585,Z1585⟩,⟨(R u113 Z2511 113),Z7784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3272⟩,⟨⟨(R u84 Z1025 84),(R (R Z4889 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1884,Z7144,Z1884,Z1884⟩,(R u49 Z2700 49),Z3610⟩,⟨⟨Z1158,(R Z5510 u90 90),Z1158,Z1158⟩,⟨Z2066,Z7428,Z2066,Z2066⟩,Z2840,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3975 u8 8) u72 72) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1185,(R Z5620 u90 90),Z1185,Z1185⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7461,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2861⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4676,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1489,Z6306,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z7634,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6792,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2550 113),Z3382⟩,⟨⟨Z1082,(R (R Z4997 u76 76) u91 91),Z1082,Z1082⟩,⟨(R Z1966 u6 6),Z7226,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2757,Z3686⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z4011 u8 8) u72 72) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1203,(R Z5756 u96 96),Z1203,Z1203⟩,⟨(R u43 Z2221 43),Z7483,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2882⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4743 u8 8) u72 72) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1515,Z6416,Z1515,Z1515⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7684,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3179⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4853 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z6853,Z1778,Z1778⟩,(R u49 Z2591 49),Z3501⟩,⟨⟨Z1108,(R (R Z5049 u76 76) u126 126),Z1108,Z1108⟩,⟨Z1990,Z7264,Z1990,Z1990⟩,Z2801,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4047 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1261,(R (R Z5788 u96 96) u126 126),Z1261,Z1261⟩,⟨(R u107 Z2239 107),Z7536,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4780 u8 8) u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6490,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2490 49),Z7771,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3244⟩,⟨⟨(R u84 Z968 84),(R (R Z4872 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1849,Z7086,Z1849,Z1849⟩,(R u124 (R u84 Z2663 84) 124),Z3553⟩,⟨⟨(R u70 Z1140 70),(R Z5449 u91 91),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2047,Z7411,Z2047,Z2047⟩,Z2823,Z3817⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4454 u90 90),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1325,(R Z5871 u126 126),Z1325,Z1325⟩,⟨(R u45 Z2300 45),Z7599,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4814 u8 8) u72 72) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1596,Z6742,Z1596,Z1596⟩,⟨(R u113 Z2516 113),Z7790,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3279⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R (R Z4894 u8 8) u72 72),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1888,Z7191,Z1888,Z1888⟩,(R u113 Z2714 113),Z3617⟩,⟨⟨Z1162,Z5537,Z1162,Z1162⟩,⟨Z2080,Z7432,Z2080,Z2080⟩,Z2844,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1172,(R Z5550 u96 96),Z1172,Z1172⟩,⟨Z2089,Z7440,Z2089,Z2089⟩,Z2850⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4510 u91 91),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1377,Z5996,Z1377,Z1377⟩,⟨(R u45 Z2311 45),Z7604,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4822 u8 8) u72 72),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1619 u91 91) u96 96),Z6762,(R (R Z1619 u91 91) u96 96),(R (R Z1619 u91 91) u96 96)⟩,⟨Z2522,Z7796,Z2522,Z2522⟩,(R u124 Z3307 124)⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z4903 u8 8) u72 72) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1904 45),Z7200,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2726 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3990 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,(R (R (R Z5670 u91 91) u96 96) u126 126),Z1190,Z1190⟩,⟨Z2177,Z7466,Z2177,Z2177⟩,Z2870⟩,⟨⟨(R Z321 u8 8),Z4708,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1498,Z6334,Z1498,Z1498⟩,⟨(R u45 Z2330 45),Z7653,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4841 u8 8) u72 72) u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6816,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2555 113),Z3417⟩,⟨⟨Z1091,(R (R Z5015 u76 76) u96 96),Z1091,Z1091⟩,⟨Z1975,Z7239,Z1975,Z1975⟩,Z2776,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4024 u8 8) u72 72),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1223 u20 20),(R (R Z5766 u96 96) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u107 Z2226 107),Z7492,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2888⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z4749 u8 8) u72 72) u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1520,Z6434,Z1520,Z1520⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7702,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3184⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4859 u8 8) u72 72) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1784,Z6869,Z1784,Z1784⟩,(R u113 Z2616 113),Z3519⟩,⟨⟨(R u70 Z1124 70),(R Z5271 u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2020,Z7289,Z2020,Z2020⟩,Z2811,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4350,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1302 u90 90) u91 91),Z5828,(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u43 Z2246 43),Z7569,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2956⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4801 u8 8) u72 72) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1577,Z6586,Z1577,Z1577⟩,⟨(R u49 Z2499 49),Z7777,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3261⟩,⟨⟨(R u84 Z1018 84),(R (R Z4879 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1864,Z7125,Z1864,Z1864⟩,(R u124 (R u84 Z2672 84) 124),Z3569⟩,⟨⟨Z1151,Z5483,Z1151,Z1151⟩,⟨Z2052,Z7418,Z2052,Z2052⟩,Z2833,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1178,Z5580,Z1178,Z1178⟩,⟨(R Z2099 u72 72),Z7454,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2854⟩,⟨⟨(R u65 Z231 65),(R Z4572 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1383 u28 28),Z6182,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),Z7613,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4827 u8 8) u72 72) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1627,Z6784,Z1627,Z1627⟩,⟨(R u49 Z2526 49),Z7837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3322⟩,⟨⟨Z1044,(R (R Z4953 u76 76) u90 90),Z1044,Z1044⟩,⟨(R u109 Z1930 109),Z7206,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2744,Z3672⟩⟩,⟨⟨⟨Z35,(R (R (R Z3999 u8 8) u72 72) u90 90),Z35,Z35⟩,⟨Z1194,(R (R Z5707 u91 91) u126 126),Z1194,Z1194⟩,⟨Z2202,Z7471,Z2202,Z2202⟩,Z2874⟩,⟨⟨Z341,(R (R (R Z4736 u8 8) u72 72) u76 76),Z341,Z341⟩,⟨Z1503,Z6348,Z1503,Z1503⟩,⟨(R u45 Z2335 45),Z7657,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R (R Z4845 u8 8) u72 72) u91 91),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1755,Z6833,Z1755,Z1755⟩,Z2574,Z3489⟩,⟨⟨Z1096,(R Z5024 u76 76),Z1096,Z1096⟩,⟨Z1981,Z7244,Z1981,Z1981⟩,(R Z2784 u126 126),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4034 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1228 84),(R (R Z5777 u96 96) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u107 Z2232 107),Z7513,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2892⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4772 u8 8) u72 72) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1526,Z6457,Z1526,Z1526⟩,⟨(R u16 Z2455 16),Z7711,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3234⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4863 u8 8) u72 72) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1818 107),Z6873,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2651 u20 20),Z3531⟩,⟨⟨(R u70 Z1129 70),(R Z5418 u90 90),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2032,Z7402,Z2032,Z2032⟩,Z2816,Z3795⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4382 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1312,(R Z5837 u126 126),Z1312,Z1312⟩,⟨(R u107 Z2269 107),Z7575,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4805 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1582,Z6597,Z1582,Z1582⟩,⟨(R u113 Z2508 113),Z7781,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3266⟩,⟨⟨(R u84 Z1022 84),(R (R Z4885 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1879,Z7140,Z1879,Z1879⟩,(R u49 Z2682 49),Z3579⟩,⟨⟨Z1155,Z5502,Z1155,Z1155⟩,⟨Z2060,Z7423,Z2060,Z2060⟩,Z2837,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z5611 u90 90) u96 96),Z1182,Z1182⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7458,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2858⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4584 u96 96) u126 126),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1477,Z6300,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z7629,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z761,(R (R (R Z4832 u8 8) u72 72) u90 90),Z761,Z761⟩,⟨(R u16 Z1639 16),Z6788,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u49 Z2531 49),Z3353⟩,⟨⟨Z1070,(R Z4974 u76 76),Z1070,Z1070⟩,⟨Z1955,Z7220,Z1955,Z1955⟩,Z2754,Z3682⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4008 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R Z5736 u126 126),Z1199,Z1199⟩,⟨(R u43 Z2212 43),Z7477,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2879⟩,⟨⟨Z345,(R (R (R Z4740 u8 8) u72 72) u76 76),Z345,Z345⟩,⟨Z1510,Z6404,Z1510,Z1510⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7678,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3169⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4850 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z6850,Z1772,Z1772⟩,(R u49 Z2579 49),Z3496⟩,⟨⟨Z1102,(R (R Z5034 u76 76) u126 126),Z1102,Z1102⟩,⟨(R u70 Z1987 70),Z7260,(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2795,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5782 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2236 107),Z7533,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z484 u14 14),(R (R Z4776 u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1534,Z6478,Z1534,Z1534⟩,⟨(R Z2483 u80 80),Z7729,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3239⟩,⟨⟨(R Z959 u20 20),(R (R Z4868 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z7069,Z1833,Z1833⟩,(R u124 Z2659 124),Z3546⟩,⟨⟨(R u70 Z1137 70),(R Z5438 u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2043,Z7406,Z2043,Z2043⟩,Z2820,Z3811⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4430 u90 90) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1316,(R Z5864 u126 126),Z1316,Z1316⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7587,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z657 109),(R (R Z4809 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1590,Z6710,Z1590,Z1590⟩,⟨(R u113 Z2512 113),Z7786,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3273⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z4890 u8 8) u72 72),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1885,Z7167,Z1885,Z1885⟩,(R u113 Z2708 113),Z3613⟩,⟨⟨Z1159,(R Z5517 u90 90),Z1159,Z1159⟩,⟨Z2076,Z7429,Z2076,Z2076⟩,Z2841,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3976 u8 8) u72 72) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,(R (R Z5623 u90 90) u126 126),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7462,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2864⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4694,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1493,Z6314,Z1493,Z1493⟩,⟨(R u109 Z2326 109),Z7635,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3105⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4837 u8 8) u72 72) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6797,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2551 113),Z3384⟩,⟨⟨Z1083,(R (R Z5002 u76 76) u96 96),Z1083,Z1083⟩,⟨(R Z1967 u6 6),Z7227,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2759,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4012 u8 8) u72 72) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,(R (R Z5759 u96 96) u126 126),Z1205,Z1205⟩,⟨(R u43 Z2222 43),Z7484,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2883⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4744 u8 8) u72 72) u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1516,Z6418,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7687,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3180⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4854 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z6854,Z1779,Z1779⟩,(R u113 Z2602 113),Z3503⟩,⟨⟨Z1110,(R Z5050 u76 76),Z1110,Z1110⟩,⟨Z1996,Z7270,Z1996,Z1996⟩,Z2807,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4048 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1275,Z5792,Z1275,Z1275⟩,⟨(R u107 Z2240 107),Z7537,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2942⟩,⟨⟨Z512,(R (R (R Z4782 u8 8) u72 72) u126 126),Z512,Z512⟩,⟨Z1572,Z6530,Z1572,Z1572⟩,⟨(R u49 Z2491 49),Z7772,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3246⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4874 u8 8) u72 72) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1850,Z7091,Z1850,Z1850⟩,(R u124 Z2665 124),Z3555⟩,⟨⟨(R u70 Z1141 70),(R (R Z5452 u91 91) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2048,Z7414,Z2048,Z2048⟩,Z2827,Z3818⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4466 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1326,Z5903,Z1326,Z1326⟩,⟨(R u45 Z2301 45),Z7600,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4816 u8 8) u72 72) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1612,Z6749,Z1612,Z1612⟩,⟨(R u113 Z2517 113),Z7791,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3280⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R (R Z4896 u8 8) u72 72) u126 126),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1889,Z7193,Z1889,Z1889⟩,(R u113 Z2718 113),Z3618⟩,⟨⟨Z1164,(R Z5540 u126 126),Z1164,Z1164⟩,⟨Z2081,Z7433,Z2081,Z2081⟩,Z2845,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1175,(R Z5570 u126 126),Z1175,Z1175⟩,⟨Z2092,Z7442,Z2092,Z2092⟩,Z2851⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4514 u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1378,Z6118,Z1378,Z1378⟩,⟨(R u45 Z2312 45),Z7606,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1620 u91 91) u96 96),Z6763,(R (R Z1620 u91 91) u96 96),(R (R Z1620 u91 91) u96 96)⟩,⟨(R u49 Z2523 49),Z7804,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R Z4931 u76 76),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u109 Z1918 109),Z7201,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1191,(R (R Z5671 u91 91) u96 96),Z1191,Z1191⟩,⟨Z2178,Z7467,Z2178,Z2178⟩,Z2871⟩,⟨⟨(R Z323 u8 8),(R Z4714 u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1499,Z6336,Z1499,Z1499⟩,⟨(R u45 Z2331 45),Z7654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4842 u8 8) u72 72) u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1731,Z6820,Z1731,Z1731⟩,(R u113 Z2556 113),Z3434⟩,⟨⟨Z1093,(R (R Z5016 u76 76) u96 96),Z1093,Z1093⟩,⟨(R u70 Z1976 70),Z7240,(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R Z2781 u126 126),Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4030 u8 8) u72 72),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5767 u96 96),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u107 Z2227 107),Z7499,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2889⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4750 u8 8) u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1521,Z6438,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7703,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3211⟩,⟨⟨Z908,(R (R (R Z4860 u8 8) u72 72) u96 96),Z908,Z908⟩,⟨(R u43 Z1789 43),Z6870,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),Z3521⟩,⟨⟨Z1126,(R (R Z5275 u96 96) u126 126),Z1126,Z1126⟩,⟨Z2021,Z7292,Z2021,Z2021⟩,Z2812,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5830 u126 126),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2247 43),Z7572,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2963⟩,⟨⟨(R u16 Z576 16),(R (R Z4802 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1578,Z6587,Z1578,Z1578⟩,⟨(R u49 Z2505 49),Z7778,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3262⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4881 u8 8) u72 72) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1870,Z7137,Z1870,Z1870⟩,(R u84 Z2673 84),Z3570⟩,⟨⟨Z1152,Z5494,Z1152,Z1152⟩,⟨Z2054,Z7419,Z2054,Z2054⟩,Z2834,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1179,(R Z5582 u126 126),Z1179,Z1179⟩,⟨(R Z2100 u72 72),Z7455,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2855⟩,⟨⟨(R u65 Z232 65),(R Z4574 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u28 28),Z6230,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),Z7620,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨Z724,(R (R (R (R Z4828 u8 8) u72 72) u90 90) u96 96),Z724,Z724⟩,⟨(R u16 Z1633 16),Z6785,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2528 49),Z7848,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩,⟨⟨Z1063,(R Z4961 u76 76),Z1063,Z1063⟩,⟨(R u109 Z1931 109),Z7213,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4002 u8 8) u72 72) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,(R Z5711 u96 96),Z1195,Z1195⟩,⟨Z2203,Z7473,Z2203,Z2203⟩,Z2875⟩,⟨⟨Z342,(R (R (R Z4737 u8 8) u72 72) u76 76),Z342,Z342⟩,⟨Z1506,Z6350,Z1506,Z1506⟩,⟨(R u45 Z2337 45),Z7658,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4847 u8 8) u72 72) u91 91) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z6838,Z1756,Z1756⟩,Z2575,Z3491⟩,⟨⟨Z1097,(R (R Z5027 u76 76) u126 126),Z1097,Z1097⟩,⟨(R u70 Z1982 70),Z7246,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R Z2785 u126 126),Z3722⟩⟩,⟨⟨⟨Z88,(R (R Z4035 u8 8) u72 72),Z88,Z88⟩,⟨(R u84 Z1234 84),(R Z5778 u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u107 Z2233 107),Z7520,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2893⟩,⟨⟨Z455,(R (R Z4773 u8 8) u72 72),Z455,Z455⟩,⟨Z1528,Z6458,Z1528,Z1528⟩,⟨Z2456,Z7715,Z2456,Z2456⟩,Z3235⟩,⟨⟨Z936,(R (R (R Z4864 u8 8) u72 72) u96 96),Z936,Z936⟩,⟨(R u107 Z1819 107),Z6883,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2652 u20 20) u60 60),Z3533⟩,⟨⟨(R u70 Z1131 70),(R Z5432 u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2035,Z7403,Z2035,Z2035⟩,Z2817,Z3799⟩⟩,⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨Z1313,(R Z5855 u126 126),Z1313,Z1313⟩,⟨(R u107 Z2270 107),Z7577,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4806 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1583,Z6598,Z1583,Z1583⟩,⟨(R u113 Z2509 113),Z7782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3267⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R (R (R Z4887 u8 8) u72 72) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1880,Z7141,Z1880,Z1880⟩,(R u49 Z2688 49),Z3589⟩,⟨⟨Z1156,(R Z5504 u126 126),Z1156,Z1156⟩,⟨Z2061,Z7425,Z2061,Z2061⟩,Z2838,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3895 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R (R Z5613 u90 90) u96 96),Z1183,Z1183⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7459,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2859⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4586 u96 96),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1487,Z6302,Z1487,Z1487⟩,⟨(R u109 Z2323 109),Z7630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z764,(R (R (R Z4833 u8 8) u72 72) u90 90),Z764,Z764⟩,⟨(R u16 Z1645 16),Z6790,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u49 Z2532 49),Z3357⟩,⟨⟨Z1076,(R Z4978 u76 76),Z1076,Z1076⟩,⟨Z1960,Z7222,Z1960,Z1960⟩,Z2755,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4009 u8 8) u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R Z5748 u126 126),Z1200,Z1200⟩,⟨(R u43 Z2213 43),Z7480,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2880⟩,⟨⟨Z346,(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96),Z346,Z346⟩,⟨Z1513,Z6406,Z1513,Z1513⟩,⟨(R u109 Z2360 109),Z7679,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3173⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4851 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,Z6851,Z1774,Z1774⟩,(R u49 Z2588 49),Z3498⟩,⟨⟨Z1104,(R Z5041 u76 76),Z1104,Z1104⟩,⟨(R u70 Z1988 70),Z7261,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2796,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1255,(R (R Z5784 u96 96) u126 126),Z1255,Z1255⟩,⟨(R u107 Z2237 107),Z7534,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z492 78),(R (R Z4778 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1537,Z6480,Z1537,Z1537⟩,⟨(R Z2484 u80 80),Z7732,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3241⟩,⟨⟨(R Z960 u20 20),(R (R Z4869 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z7073,Z1837,Z1837⟩,(R u84 Z2661 84),Z3547⟩,⟨⟨(R u70 Z1138 70),(R Z5439 u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2044,Z7409,Z2044,Z2044⟩,Z2821,Z3813⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4450 u90 90),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1317,Z5865,Z1317,Z1317⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7597,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4811 u8 8) u72 72) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1591,Z6712,Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3274⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4892 u8 8) u72 72) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1886,Z7188,Z1886,Z1886⟩,(R u113 Z2712 113),Z3614⟩,⟨⟨Z1160,(R Z5521 u91 91),Z1160,Z1160⟩,⟨Z2077,Z7430,Z2077,Z2077⟩,Z2842,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3982 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R (R Z5645 u90 90) u126 126),Z1187,Z1187⟩,⟨Z2155,Z7463,Z2155,Z2155⟩,Z2867⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4696,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1494,Z6316,Z1494,Z1494⟩,⟨(R u109 Z2327 109),Z7641,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4838 u8 8) u72 72) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6800,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2552 113),Z3385⟩,⟨⟨Z1088,(R Z5007 u76 76),Z1088,Z1088⟩,⟨(R Z1969 u6 6),Z7229,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2764,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4019 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,(R Z5760 u96 96),Z1210,Z1210⟩,⟨(R u43 Z2223 43),Z7485,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2885⟩,⟨⟨(R Z350 u72 72),(R (R (R Z4745 u8 8) u72 72) u76 76),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1517,Z6422,Z1517,Z1517⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7697,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3181⟩,⟨⟨Z883,(R (R Z4855 u8 8) u72 72),Z883,Z883⟩,⟨Z1780,Z6855,Z1780,Z1780⟩,(R u113 Z2605 113),Z3505⟩,⟨⟨Z1113,(R (R Z5052 u76 76) u126 126),Z1113,Z1113⟩,⟨Z2006,Z7281,Z2006,Z2006⟩,Z2808,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4070 u76 76) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1276,(R Z5809 u126 126),Z1276,Z1276⟩,⟨(R u107 Z2241 107),Z7538,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2946⟩,⟨⟨(R u43 Z522 43),(R (R Z4783 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1573,Z6532,Z1573,Z1573⟩,⟨(R u49 Z2492 49),Z7774,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3252⟩,⟨⟨(R Z988 u91 91),(R (R Z4875 u8 8) u72 72),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1852,Z7098,Z1852,Z1852⟩,(R u124 Z2668 124),Z3557⟩,⟨⟨Z1143,Z5459,Z1143,Z1143⟩,⟨Z2049,Z7415,Z2049,Z2049⟩,Z2828,Z3820⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4470 u91 91),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,Z5970,Z1327,Z1327⟩,⟨(R u45 Z2306 45),Z7601,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4817 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1613,Z6751,Z1613,Z1613⟩,⟨(R u113 Z2518 113),Z7792,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3284⟩,⟨⟨(R u84 Z1031 84),(R (R Z4897 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1890,Z7194,Z1890,Z1890⟩,(R u113 Z2719 113),Z3619⟩,⟨⟨Z1165,(R Z5546 u96 96),Z1165,Z1165⟩,⟨Z2083,Z7435,Z2083,Z2083⟩,Z2846,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24018 ok24018)
