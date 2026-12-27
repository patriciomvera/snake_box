import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365750) (lf 9002893894868871446548) (lf 57349)) (node (lf 57727112241189) (lf 9664053264) (lf 8707718990081450033212) (lf 57727112241189)) (node (lf 34638307647519) (lf 116560447045686) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101272217) (lf 7010402333927667777544) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261111943) (lf 3522841) (lf 127555966140476) (lf 110512261111943)) (node (lf 59926672416781) (lf 8264961083723387158552) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 113263120072776) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 765690004797243404) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3359067) (lf 1153024869706203172) (lf 26939175837705)) (node (lf 132503030833297) (lf 9371783745845017919518) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 116009482878988) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506789388457) (lf 1062946276330831884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269907) (lf 918841537910636588) (lf 8560172049193664806954) (lf 1269907)) (node (lf 8120623145) (lf 837764096744439852) (lf 8120623145) (lf 8120623145)) (node (lf 8265082710607389065360) (lf 1004399485335765034) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946257) (lf 7231916388498450808846) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 104464611000356) (lf 1597579)) (node (lf 7046766601) (lf 9371846788543219826704) (lf 1153052359107919932) (lf 7046766601)) (node (lf 1144019871287689398) (lf 112162668904506) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056413) (lf 114358336749576) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793767399556) (lf 3162411) (lf 134154378182736) (lf 7379454317793767399556)) (node (lf 846773498580123812) (lf 109961363914776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 1098959680723648524) (lf 7315726437) (lf 7315726437))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 8781695104366632828964) (lf 82814444134824463330082835)) (node (lf 837769598262853778) (lf 918821193455861790) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297862) (lf 140751649488910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 1044939574134423564) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302559) (lf 900825489529700416) (lf 7231970450385677025328) (lf 1302559)) (node (lf 34638576115755) (lf 1144008871808794668) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632852) (lf 1062965522482430002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 8560226076996030562318) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074183301) (lf 141304358772929) (lf 17181229094) (lf 11074183301)) (node (lf 1044931881915941000) (lf 9664659472) (lf 1153035866970128452) (lf 1044931881915941000)) (node (lf 1153027620231151792) (lf 7822338327135587500096) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6241820749) (lf 6936741458422261956616) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 6567806592340562624548) (lf 81000834017446539126980612)) (node (lf 34637770743823) (lf 123155503644696) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 1144027563506466894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 747687700647411724) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3252619) (lf 1153025969352065062) (lf 117108257235077)) (node (lf 499733) (lf 94569274638376) (lf 499733) (lf 499733)) (node (lf 53331750395977) (lf 14966718512) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 1071986461069115404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1351843) (lf 123158389522528) (lf 1153035865627951152) (lf 1351843)) (node (lf 9224227824150620029098) (lf 1144019866924613678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974871) (lf 1062965523690389572) (lf 974871) (lf 974871)) (node (lf 9445818464107210014928) (lf 104463537258516) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 7305658333200028598407) (lf 3227913) (lf 114361021104176) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7084306412609045069848) (lf 8781713156148537688168) (lf 1417261)) (node (lf 117111747322053) (lf 8855446067257749012544) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 8560136001704948105224) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124972175) (lf 3457357) (lf 8707655926492527198244) (lf 113810124972175)) (node (lf 35737416605713) (lf 94568603549726) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551661581) (lf 17046683768) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 792726996127137804) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 878307490117713936) (lf 6936777505910978658346) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 109962437656616) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595529) (lf 1004399484933111844) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 130851414065166) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88859811120685952419553314) (lf 6346391609265000529936) (lf 1153025970157371442) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 983086) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002143725928598) (lf 738665108095467528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 6494019607249497178132) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833403) (lf 9003056024455457079316) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 7379562399781945344016) (lf 8560172059089269456956) (lf 2751782921)) (node (lf 96114251527134608856891438) (lf 131953610063926) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1007709) (lf 8781289765007005958152) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325701) (lf 3473695) (lf 114361960628286) (lf 92919001325701)) (node (lf 59927477723149) (lf 837753101628162072) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486430125394151096454) (lf 1080973869785677896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 936826793187459084) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605750796) (lf 3408225) (lf 1153025969217847332) (lf 10035389090457605750796)) (node (lf 132504104607889) (lf 7822284265248361283614) (lf 132504104607889) (lf 132504104607889)) (node (lf 100949364644900102929465414) (lf 116010288283660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461608) (lf 1044932977064558604) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671579275) (lf 112163272884270) (lf 1153035865225297962) (lf 10671579275)) (node (lf 991297) (lf 109962706092076) (lf 991297) (lf 991297)) (node (lf 8855446076609772716176) (lf 1004400585250062384) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856716849) (lf 8781442890692871716878) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1089541) (lf 141304358953199) (lf 129753378816036) (lf 1089541)) (node (lf 97318121824393) (lf 918813496874467344) (lf 8707746012778725933118) (lf 97318121824393)) (node (lf 1144019321196298398) (lf 123157785346106) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415))) (node (node (lf 2885804043) (lf 3309867) (lf 134155988795496) (lf 2885804043)) (node (lf 1062952877763674276) (lf 8265060162915189489688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 139651667968076) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 11408850956) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013723795) (lf 3244397) (lf 1153051257985663012) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8855364983772758523934) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 950356288330924052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 936856480001851404) (lf 16846250155) (lf 16846250155))) (node (node (lf 10551960982613777367054) (lf 1080969474624847936) (lf 1153024870511509552) (lf 10551960982613777367054)) (node (lf 105016045559979) (lf 100063611633710) (lf 105016045559979) (lf 105016045559979)) (node (lf 134705007206549) (lf 140751649783858) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363505) (lf 8707908115977032499214) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1006706695) (lf 141304291655872) (lf 104465013653546) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 711652307095502872) (lf 1153051260133146692) (lf 90067113590792198824411146)) (node (lf 140750441906352) (lf 112163071557696) (lf 140750441906352) (lf 140750441906352)) (node (lf 14832804045) (lf 1153014972222357512) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3547567) (lf 7674611236765148987428) (lf 1171471)) (node (lf 61027123585063) (lf 1143997876692516888) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 846766893925957644) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080579607) (lf 3187075) (lf 1153049059096592422) (lf 2080579607)) (node (lf 958485) (lf 11274666024) (lf 958485) (lf 958485)) (node (lf 53331750395921) (lf 14966833214) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152652) (lf 140753863868428) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1351717) (lf 16107462768) (lf 1153049059767681072) (lf 1351717)) (node (lf 9224227823600260169882) (lf 954876376337989678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777863) (lf 140751650029648) (lf 1777863) (lf 1777863)) (node (lf 9445818464106941382832) (lf 129752305074196) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 134152230699056) (lf 40133852274697)) (node (lf 59926672416811) (lf 7527046284777389129752) (lf 1153052362060709992) (lf 59926672416811)) (node (lf 125907571875973) (lf 131954281152576) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457315920) (lf 8560145008904202862600) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7600770206283894702214) (lf 3440975) (lf 6936777502612443775012) (lf 7600770206283894702214)) (node (lf 62126769446953) (lf 864777994169073694) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114897932) (lf 950349690455752712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 936842186350477324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330573011789929414664) (lf 13087408144) (lf 1153019372550635562) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 112161460944936) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595473) (lf 950363985986175012) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 8560027918612425900046) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 127005875314855) (lf 86871082516496) (lf 8781587025672157134898) (lf 127005875314855)) (node (lf 35738356211759) (lf 102266795671606) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901717) (lf 855758700151930888) (lf 8120901717) (lf 8120901717)) (node (lf 134706416615636) (lf 1153014973027663892) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1335429) (lf 16846315707) (lf 1153051256911921172) (lf 1335429)) (node (lf 26940786647049) (lf 864770301345923088) (lf 8560226102284798001212) (lf 26940786647049)) (node (lf 106115691372703) (lf 7600923351756606799930) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007699) (lf 90169080578056) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 3195173) (lf 114362363281476) (lf 110511187435657)) (node (lf 130304007577771) (lf 7600923333064909127704) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 140747017928716) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3514795) (lf 8781532974780047196196) (lf 114910844559503)) (node (lf 1080969475564863632) (lf 105563719991326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 100949364644899552838074382) (lf 122608163454988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992018976014504) (lf 855787287454646284) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12684845205) (lf 139651063988270) (lf 9003074050948594499626) (lf 12684845205)) (node (lf 4362412057) (lf 9371864818334892130348) (lf 4362412057) (lf 4362412057)) (node (lf 1745107) (lf 1004417077924724784) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 7674692289463813898254) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 93469628776486) (lf 1409392645)) (node (lf 128104984289445) (lf 927820696129224720) (lf 8707908142365311565886) (lf 128104984289445)) (node (lf 4362592305) (lf 139650460008506) (lf 4362592305) (lf 4362592305)) (node (lf 1728667) (lf 6936714436824497684488) (lf 1728667) (lf 1728667))) (node (node (lf 11476885643) (lf 3178801) (lf 17181802604) (lf 11476885643)) (node (lf 26941189349391) (lf 9371864807339775852568) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668971721) (lf 9371900865823608832078) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 12751192076) (lf 15906709733) (lf 15906709733))) (node (node (lf 1677893651) (lf 3285391) (lf 1153014974235623462) (lf 1677893651)) (node (lf 958515) (lf 8265096195010743402526) (lf 958515) (lf 958515)) (node (lf 62127843434573) (lf 140751649538068) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 1044949469739221004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 999886538786652302) (lf 918844286085726280) (lf 8560172052492199690288) (lf 999886538786652302)) (node (lf 103916399583387) (lf 12482723886) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002018649834406036) (lf 1044951124644003900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 9003074035555431710734) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 129753781469226) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 7379409281792660979736) (lf 8781695128555888640080) (lf 90068884532267569981440010)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 8560081958509419560968) (lf 778319) (lf 778319))) (node (node (lf 43433863667727) (lf 3342661) (lf 9002776810074652622884) (lf 43433863667727)) (node (lf 1450033) (lf 7527028273677414498334) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 1080987063925211232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 1062939679260966924) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671562903) (lf 3383707) (lf 6567833617236861780010) (lf 10671562903)) (node (lf 7852040213) (lf 7379535391378320605224) (lf 7852040213) (lf 7852040213)) (node (lf 62127843385361) (lf 15839420524) (lf 62127843385361) (lf 62127843385361)) (node (lf 1067481769849749676) (lf 91268994875406) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 125905692598437) (lf 1597560) (lf 1153052358302613552) (lf 125905692598437)) (node (lf 4094124077) (lf 1080980466318344238) (lf 4094124077) (lf 4094124077)) (node (lf 2023635) (lf 1099008065611399276) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 6493992585651732906004) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 107764085456946) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 918817891967942680) (lf 1153055660864077932) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 7600977402648716738632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 1153035862943596552) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927828394254614662) (lf 3211601) (lf 9002812838871671652388) (lf 927828394254614662)) (node (lf 91882494649641645491191848) (lf 10603577374) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510062301381) (lf 950362884595482632) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 1098971775351734284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 972861642219094152) (lf 10940039198) (lf 8560136020396645777450) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 123156577386536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 132506252353741) (lf 1062972118612672548) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 6936723447322287325198) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1035927981128999074) (lf 92368640737296) (lf 1153049059901898802) (lf 1035927981128999074)) (node (lf 69823350956079) (lf 8855301946572114755638) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510288921) (lf 1071931485486940168) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 1153018271562596372) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 93469494558756) (lf 1335431)) (node (lf 57727112224777) (lf 8265042144118633463824) (lf 1153049060572987452) (lf 57727112224777)) (node (lf 140200551866551) (lf 8855337977568157040698) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608356753915930) (lf 97865662087176) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379382255801213173892) (lf 3162407) (lf 17181474884) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 9371810764144247308312) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 792714901499052044) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248256136) (lf 3342691) (lf 8781587017975575740452) (lf 936845489248256136)) (node (lf 63225610002451) (lf 8265042151815214858270) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405666967695) (lf 129756532932620) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 1062952873400696844) (lf 7449960491) (lf 7449960491))) (node (node (lf 120958896783508) (lf 13087719478) (lf 8560090987698906873904) (lf 120958896783508)) (node (lf 34638710399027) (lf 123156845821996) (lf 34638710399027) (lf 34638710399027)) (node (lf 1744981) (lf 140752455073840) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8781505941087655018510) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630814725) (lf 9445881518900173848766) (lf 127554489745446) (lf 4630814725)) (node (lf 1044931881915957412) (lf 1008885489422041104) (lf 1153051259730493502) (lf 1044931881915957412)) (node (lf 141300197744829) (lf 8855337980866691924032) (lf 141300197744829) (lf 141300197744829)) (node (lf 9224371956932425629850) (lf 6494001586253917896712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42332338626565) (lf 3506485) (lf 6494001601647080685604) (lf 42332338626565)) (node (lf 61026184060943) (lf 8265096191712208519192) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 9371954909019137376334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 15838576652) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3441009) (lf 8560090982201348735014) (lf 117108257235091)) (node (lf 3422855189) (lf 1080950780041494558) (lf 3422855189) (lf 3422855189)) (node (lf 44535523123217) (lf 14161330214) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148748914294828) (lf 1062977062656868364) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8560226095687728234544) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 954868679756480558) (lf 138001528610987) (lf 138001528610987)) (node (lf 729111) (lf 1098994320306765886) (lf 729111) (lf 729111)) (node (lf 141303419314385) (lf 93468420816916) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 97868346441776) (lf 11208351879)) (node (lf 1053944578930204834) (lf 8855148807692109463576) (lf 1153051260938453072) (lf 1053944578930204834)) (node (lf 46734143692805) (lf 8265096213702441074752) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827023) (lf 1153019370268934152) (lf 1827023) (lf 1827023))) (node (node (lf 87420906365067) (lf 3424585) (lf 7010555471708161441828) (lf 87420906365067)) (node (lf 35737416622121) (lf 92369580261406) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 139653010145376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 846767993437601804) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282159251) (lf 3506559) (lf 8560081977201117233194) (lf 12282159251)) (node (lf 3691405351) (lf 8265006128515753967656) (lf 3691405351) (lf 3691405351)) (node (lf 123709085573325) (lf 2097363) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574767) (lf 107761669537806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1026913085091496068) (lf 7084234350616960499728) (lf 8781496953679609561138) (lf 1026913085091496068)) (node (lf 12685107373) (lf 15033172014) (lf 12685107373) (lf 12685107373)) (node (lf 1826967) (lf 140753864745076) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 8707601874500905631764) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 84122371432583) (lf 3522833) (lf 17181327410) (lf 84122371432583)) (node (lf 26941055082509) (lf 10200924184) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 918844283200045128) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 1153052355618258952) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 3490133) (lf 8560136017098110894116) (lf 44531361898509)) (node (lf 97318390276241) (lf 100066161770526) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707854109071898132676) (lf 140752454746120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 855780690384781324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118757524668552) (lf 1080971124227833896) (lf 7674701312056231444522) (lf 118757524668552)) (node (lf 450585) (lf 11543101484) (lf 450585) (lf 450585)) (node (lf 123709085524113) (lf 140752454975524) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788341966) (lf 7674611224670521081870) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1384489) (lf 94567664025616) (lf 1153052358436831282) (lf 1384489)) (node (lf 69823216705591) (lf 7527172402059630149686) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272277) (lf 6124958618387998687240) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 1153019371074240532) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 8121131113) (lf 1153029266679037972) (lf 90117)) (node (lf 3288670247) (lf 819734305072136208) (lf 9002866895261339729980) (lf 3288670247)) (node (lf 69823216672815) (lf 1008906380142968886) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564270233) (lf 7674485120582419595272) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3359007) (lf 129754989428796) (lf 84122371432581)) (node (lf 33538124849165) (lf 8855256894083166552088) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503843527) (lf 116561655005256) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 792711602964119564) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3391835) (lf 7674701308757696561188) (lf 44531361882121)) (node (lf 106114751733905) (lf 7379562407478526738462) (lf 106114751733905) (lf 106114751733905)) (node (lf 1062970472298815684) (lf 122606552645644) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 128108474212521) (lf 1071953475719790604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269899) (lf 11544059948) (lf 1153029268155433002) (lf 1269899)) (node (lf 8120623129) (lf 102266124582956) (lf 8120623129) (lf 8120623129)) (node (lf 8855378520966094717072) (lf 1004406082405629994) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946225) (lf 7674638246268285353998) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1335443) (lf 141304358985975) (lf 107763145932836) (lf 1335443)) (node (lf 97318121824421) (lf 7600977371862391160848) (lf 1153055657642852412) (lf 97318121824421)) (node (lf 9371810785588751548574) (lf 113262180548666) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810587) (lf 127552476479496) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3195179) (lf 17181573200) (lf 1138699)) (node (lf 8707709976289488486564) (lf 9371846792941266337816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 1080976068808933452) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 140747420631052) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3342697) (lf 1153049058962374692) (lf 10134659219)) (node (lf 1089973376620322978) (lf 112160789856286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191291231262545068174) (lf 140752454795278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 1062953972912341004) (lf 16846282987) (lf 16846282987))) (node (node (lf 10551960965571011592206) (lf 900827140743299136) (lf 7674692308155511570480) (lf 10551960965571011592206)) (node (lf 67623924949035) (lf 139649520484396) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311307415701) (lf 1062972119552196658) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 8707800029585975410702) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 96768432144426) (lf 13221666949)) (node (lf 1400875) (lf 1143993478646005776) (lf 8781695121958818873412) (lf 1400875)) (node (lf 140750441922748) (lf 8265060184905422045248) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101305045) (lf 7231889363602151653384) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797121270329483274) (lf 3375425) (lf 6936741473815424745508) (lf 9887797121270329483274)) (node (lf 61027123585067) (lf 1080947481506611224) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 765702099425329164) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408773) (lf 3408249) (lf 8707745999584586399782) (lf 14295408773)) (node (lf 958525) (lf 927833887449923624) (lf 958525) (lf 958525)) (node (lf 62127843418185) (lf 14966734898) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 1099008059235991564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1368227) (lf 15033720928) (lf 8707908134668730171440) (lf 1368227)) (node (lf 9224227824150620029082) (lf 918844280247222318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038938879508502) (lf 1098994320709419076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014896) (lf 107762072190996) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1122313) (lf 3293449) (lf 127555160834096) (lf 1122313)) (node (lf 26941055131685) (lf 756688308335345688) (lf 9003074085033454960744) (lf 26941055131685)) (node (lf 125907840344261) (lf 1008911877701107776) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1153024867827154952) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955787) (lf 3490125) (lf 8781442902787499622436) (lf 113810124955787)) (node (lf 62126769446957) (lf 9371720695450234617886) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947140) (lf 116007603634184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 801734195516096524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253401) (lf 900827137522073616) (lf 8560090984400371990570) (lf 1253401)) (node (lf 100617327796375) (lf 9371846801737359360040) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912858284177) (lf 950357388916310052) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 134149948997646) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88859811084653856798556166) (lf 7084261372214724771856) (lf 8560172053591711318066) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 139646433427502) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777753) (lf 765686706262343688) (lf 1777753) (lf 1777753)) (node (lf 16443654372) (lf 6567806583544469602324) (lf 16443654372) (lf 16443654372))))) (node (node (node (node (lf 1106053) (lf 17114816755) (lf 1153049057888632852) (lf 1106053)) (node (lf 7046766631) (lf 7600923328666862616592) (lf 8781532987974186729532) (lf 7046766631)) (node (lf 106115691405495) (lf 12214796342) (lf 106115691405495) (lf 106115691405495)) (node (lf 761883) (lf 81372987424776) (lf 761883) (lf 761883))) (node (node (lf 110511187370117) (lf 3490079) (lf 129755123646526) (lf 110511187370117)) (node (lf 90673421238059478307602444) (lf 102264782405656) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1044913185854963724) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750792) (lf 3440993) (lf 7674728330355460833316) (lf 10035389090457605750792)) (node (lf 864788446778294416) (lf 8265006123018195828766) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100948774286038799349235726) (lf 122607358050316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 1062947375842476044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12550660251) (lf 131954482479150) (lf 8707908131370195288106) (lf 12550660251)) (node (lf 335897) (lf 7600977387255553949740) (lf 335897) (lf 335897)) (node (lf 696403) (lf 950362887279837232) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 8781451897892126474254) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 872488965) (lf 141304358953151) (lf 130852890460196) (lf 872488965)) (node (lf 128104984289447) (lf 112159850332176) (lf 1153029269497610302) (lf 128104984289447)) (node (lf 1581121) (lf 1080966173204283450) (lf 1581121) (lf 1581121)) (node (lf 1826971) (lf 17180983304) (lf 1826971) (lf 1826971))) (node (node (lf 10403045515) (lf 3326251) (lf 17181769832) (lf 10403045515)) (node (lf 1062952877965025444) (lf 8855355973274968883224) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455598217) (lf 8265096221399022469198) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 11811553292) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013756563) (lf 3309933) (lf 9003083054849314373668) (lf 12013756563)) (node (lf 499763) (lf 927828392710619166) (lf 499763) (lf 499763)) (node (lf 1712209) (lf 950367283447365652) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1044942872669356044) (lf 15772246187) (lf 15772246187))) (node (node (lf 86441664369572064459407374) (lf 105564055994432) (lf 9002866888664269963312) (lf 86441664369572064459407374)) (node (lf 103916399648939) (lf 12214255662) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704470204565) (lf 140752455090226) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 8781695092272004923406) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617319431) (lf 1157564758318907584) (lf 107763548586026) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 6715326495137909162008) (lf 1153052359644790852) (lf 90068884532267570048622626)) (node (lf 565315) (lf 9371864829330008408128) (lf 565315) (lf 565315)) (node (lf 1810645) (lf 6936768480020026228744) (lf 1810645) (lf 1810645))) (node (node (lf 25840603766799) (lf 3178821) (lf 8560054952304818077732) (lf 25840603766799)) (node (lf 61026049777679) (lf 139648178307096) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 9372026969911710318676) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 855774093314916364) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691192343) (lf 3219847) (lf 1153051258119880742) (lf 3691192343)) (node (lf 4093943829) (lf 7084369471799921393704) (lf 4093943829) (lf 4093943829)) (node (lf 62127843418129) (lf 14161576004) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152620) (lf 8707529813608332689422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3020234789) (lf 16107724912) (lf 8781713125362212110384) (lf 3020234789)) (node (lf 1548349) (lf 1008919572671741998) (lf 1548349) (lf 1548349)) (node (lf 2023641) (lf 140752455336016) (lf 2023641) (lf 2023641)) (node (lf 9445818463007429755056) (lf 130851816718356) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 17181311024) (lf 40134926016521)) (node (lf 33538124898341) (lf 94568200896536) (lf 1153055660595642472) (lf 33538124898341)) (node (lf 117111747289221) (lf 12885884992) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474257) (lf 1153025967338799112) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 927820697673220230) (lf 3457359) (lf 7674647265562168016932) (lf 927820697673220230)) (node (lf 62125695639569) (lf 918821190502826014) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912724082885) (lf 1004392885984198664) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 1044928579017981964) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84122774184073) (lf 10939990040) (lf 7010609518202224869418) (lf 84122774184073)) (node (lf 855784546461073558) (lf 9371864816135868874792) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709085556937) (lf 1004407181514620964) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 8707601871202370748430) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 127004935774343) (lf 7084306408210998558736) (lf 1153035865762168882) (lf 127004935774343)) (node (lf 35738356211743) (lf 9371783759039157452854) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973385241) (lf 882780298318807048) (lf 5973385241) (lf 5973385241)) (node (lf 16443539668) (lf 6567833605142233874452) (lf 16443539668) (lf 16443539668))))) (node (node (node (node (lf 1597573) (lf 16846250171) (lf 1153052356423565332) (lf 1597573)) (node (lf 57727649128485) (lf 105562780467216) (lf 8707800054874742849596) (lf 57727649128485)) (node (lf 140200686117047) (lf 8855301948771138011194) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007691) (lf 91268592222216) (lf 1007691) (lf 1007691))) (node (node (lf 110512261177481) (lf 3227941) (lf 127556503011396) (lf 110512261177481)) (node (lf 103915460059301) (lf 8265006119719660945432) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874249) (lf 8265069198701746569292) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 9932275724) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 3539297) (lf 1153029267752779812) (lf 114910844559497)) (node (lf 1080969475564830864) (lf 9371810767442782191646) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912858300559) (lf 116011630624780) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 882808885621522444) (lf 1925227) (lf 1925227))) (node (node (lf 14832607381) (lf 837769597188259894) (lf 1153051258388316202) (lf 14832607381)) (node (lf 8120705049) (lf 927836089292013612) (lf 8120705049) (lf 8120705049)) (node (lf 1728707) (lf 1044957720908464176) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 8560136005003482988558) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 2483134469) (lf 9445881521099734106334) (lf 96768163708966) (lf 2483134469)) (node (lf 128104447385737) (lf 113259361976336) (lf 9003056047545201262654) (lf 128104447385737)) (node (lf 4362575921) (lf 7527172407557188288576) (lf 4362575921) (lf 4362575921)) (node (lf 2056395) (lf 7231862342004387381256) (lf 2056395) (lf 2056395))) (node (node (lf 13624500363) (lf 3211569) (lf 134156391448686) (lf 13624500363)) (node (lf 61026184060971) (lf 8265069170114444247064) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311039013001) (lf 8855446074954330406990) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 13153894412) (lf 16443580645) (lf 16443580645))) (node (node (lf 46730922074131) (lf 3342703) (lf 8560081975002093977638) (lf 46730922074131)) (node (lf 4094058533) (lf 116558836432926) (lf 4094058533) (lf 4094058533)) (node (lf 44535523155985) (lf 140752454844436) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144620) (lf 1062963868517138444) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 999903581552459926) (lf 1080973874818842696) (lf 8707746005082144538672) (lf 999903581552459926)) (node (lf 138001394393259) (lf 1144016568389681198) (lf 138001394393259) (lf 138001394393259)) (node (lf 9003002017000365523092) (lf 1044957721713770556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 1153051256509267982) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 130853293113386) (lf 11208302727)) (node (lf 102815948431499) (lf 7526983234382605828120) (lf 9003056057440805912656) (lf 102815948431499)) (node (lf 1663171) (lf 927847084408291392) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 8707655911099364409352) (lf 1040479) (lf 1040479))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 1153014974101405732) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 7600815249972386922526) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1071946878649925644) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268893319) (lf 3408255) (lf 6936768498711723900970) (lf 10268893319)) (node (lf 11363716799950563344404) (lf 102265856147496) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 62128917192721) (lf 15973638254) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994217999302828) (lf 96766553096206) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 774711505958748292) (lf 17046986878) (lf 1153055656837546032) (lf 774711505958748292)) (node (lf 4362575917) (lf 14227767342) (lf 4362575917) (lf 4362575917)) (node (lf 1728663) (lf 140753327775852) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 6567779561946705330196) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 79791760605869319544422404) (lf 3293455) (lf 114361155321906) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 927825091356901400) (lf 1153055660998295662) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942040) (lf 1153049057083326472) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1187857) (lf 3375445) (lf 1153019372147982372) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1144001175226794014) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130306155323589) (lf 1004406080123928584) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 140748897206284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118757524684948) (lf 13087522846) (lf 8707709972986590625834) (lf 118757524684948)) (node (lf 1107989974220062870) (lf 131952670539816) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709085556881) (lf 1098994318561935396) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374758) (lf 8560036925811680657422) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1035920284480454790) (lf 9371702673355143708688) (lf 9003074055346641010738) (lf 1035920284480454790)) (node (lf 69823350956063) (lf 864791192066850870) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 140746615259144) (lf 8120901705) (lf 8120901705)) (node (lf 7986896951) (lf 6936777493816350752788) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 96768029491236) (lf 1597575)) (node (lf 3288670217) (lf 8855337954478412857360) (lf 8781713131959281877052) (lf 3288670217)) (node (lf 140200551866527) (lf 900822188109135930) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 103363220307976) (lf 1827037) (lf 1827037))) (node (node (lf 7379454313395251101828) (lf 3211559) (lf 127557308317776) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 7527172385566955733016) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 116561923440716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 801722100888010764) (lf 1990819) (lf 1990819))) (node (node (lf 114361021636750) (lf 3178857) (lf 9002947946860493013028) (lf 114361021636750)) (node (lf 102816619585683) (lf 8855337962174994251806) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 134154579509260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 1071960072789655564) (lf 16040960235) (lf 16040960235))) (node (node (lf 14765490330) (lf 1008913531397734458) (lf 8707664940288851722288) (lf 14765490330)) (node (lf 34638710399019) (lf 1080958476622889004) (lf 34638710399019) (lf 34638710399019)) (node (lf 64327135043605) (lf 1004407182454145074) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1153025967741452302) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 129753513033766) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 123154966773776) (lf 1153052359242137662) (lf 8560081976655523119240)) (node (lf 141300197744817) (lf 900825486644019264) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3391803) (lf 8560036937906308562980) (lf 42334217707533)) (node (lf 34637770743847) (lf 954846691940007960) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 1080977168320561230) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 15972810764) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295408787) (lf 3457393) (lf 1153019372282200102) (lf 14295408787)) (node (lf 7852154917) (lf 131951999451166) (lf 7852154917) (lf 7852154917)) (node (lf 62128917192783) (lf 14161362986) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 1071984262045827084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 303139) (lf 13826023502) (lf 8707800048277673082928) (lf 303139)) (node (lf 102816351084699) (lf 1080969471201902638) (lf 102816351084699) (lf 102816351084699)) (node (lf 778263) (lf 1099000917376532542) (lf 778263) (lf 778263)) (node (lf 141303419314353) (lf 96766955749396) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 103365904662576) (lf 13355835527)) (node (lf 1053936882281627786) (lf 711652312061558808) (lf 9003083079038570184784) (lf 1053936882281627786)) (node (lf 97926681079912863791333380) (lf 954868682172563520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 7010609499510527197192) (lf 2089183) (lf 2089183))) (node (node (lf 113809185431691) (lf 3457353) (lf 7231916400593078714404) (lf 113809185431691)) (node (lf 35737416622097) (lf 7600833264370896437278) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388872717) (lf 16107110512) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1044926379994693644) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671546503) (lf 3539327) (lf 8707655929791062081578) (lf 10671546503)) (node (lf 4228309031) (lf 864783495485456424) (lf 4228309031) (lf 4228309031)) (node (lf 132505178595533) (lf 2097375) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856700463) (lf 114358739402766) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1026915284114751620) (lf 7526956208386795044880) (lf 9002857882564526833714) (lf 1026915284114751620)) (node (lf 12953559213) (lf 1144037459110920238) (lf 12953559213) (lf 12953559213)) (node (lf 2023623) (lf 639585914816921608) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157)))) (node (node (node (lf 92918464454791) (lf 3358995) (lf 104466221613116) (lf 92918464454791)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 1153055654153191432) (lf 876645) (lf 876645))) (node (node (lf 26939175854089) (lf 3539285) (lf 8707709969688055742500) (lf 26939175854089)) (node (lf 132503030833321) (lf 9371765731446508404766) (lf 132503030833321) (lf 132503030833321)) (node (lf 990906280989769924) (lf 116008409006092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789404841) (lf 882802288551657484) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269787) (lf 92369916461096) (lf 8707718980185845383210) (lf 1269787)) (node (lf 991287) (lf 6863008545114027376684) (lf 991287) (lf 991287)) (node (lf 132505178546321) (lf 1004399485067329574) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144045712696983758) (lf 8560054940210190172174) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26940786663461) (lf 864770297587679248) (lf 1153055656971763762) (lf 26940786663461)) (node (lf 34638576082975) (lf 109963377180726) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564368585) (lf 6272532570977943535624) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 7010609506107596963860) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90119) (lf 13872496543863466164312) (lf 9002947938064399990804) (lf 90119)) (node (lf 26940786663433) (lf 100065222246416) (lf 1153025970828460092) (lf 26940786663433)) (node (lf 69823216672799) (lf 123157516910646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008925627771322520) (lf 8559928836122088685576) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92918464454789) (lf 3408159) (lf 134153036005436) (lf 92918464454789)) (node (lf 59927477723173) (lf 819738703118647320) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165191) (lf 8855446071655795523656) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 846754799297871884) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 3318163) (lf 8560145024297365651492) (lf 44533509398541)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695823) (lf 116009617113100) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 1098975073886666764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1532059) (lf 13087637548) (lf 8560226092389193351210) (lf 1532059)) (node (lf 532521) (lf 105564659515436) (lf 532521) (lf 532521)) (node (lf 8855446076609906966672) (lf 140752455024682) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 8560081961807954444302) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 114360215797796) (lf 1597587)) (node (lf 92919941079177) (lf 8265060158517142978576) (lf 7674728344649111994430) (lf 92919941079177)) (node (lf 1144019871287689374) (lf 116560715481146) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827027) (lf 129751499767816) (lf 1827027) (lf 1827027))) (node (node (lf 1006739467) (lf 3244331) (lf 129757942218856) (lf 1006739467)) (node (lf 1062946280693907620) (lf 7600977376260437671960) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 11006148620) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403094675) (lf 3178861) (lf 8781713118765142343716) (lf 10403094675)) (node (lf 1089971177395601554) (lf 7822347315643144585246) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092566125297806) (lf 950349691261059092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1098982770468175884) (lf 16040943819) (lf 16040943819))) (node (node (lf 10551960982613777399830) (lf 918839888039215168) (lf 8560136023695180660784) (lf 10551960982613777399830)) (node (lf 94905178124558541550665754) (lf 837769590141796398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704738771093) (lf 1098994319501459506) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 8781587005880947834894) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221798021) (lf 141304291786976) (lf 97867943788586) (lf 13221798021)) (node (lf 32438747504683) (lf 139647641436176) (lf 1153049061109858372) (lf 32438747504683)) (node (lf 1153027620231151792) (lf 8855355995265201438784) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305037) (lf 7674611221371986198536) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887797121270128132100) (lf 3506497) (lf 7010528450110397169700) (lf 9887797121270128132100)) (node (lf 61026049810447) (lf 131951596797976) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1008922872817385556) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 792723697592205324) (lf 1892455) (lf 1892455))) (node (node (lf 954846693886673028) (lf 3424633) (lf 1153029267886997542) (lf 954846693886673028)) (node (lf 303125) (lf 1008898681950552104) (lf 303125) (lf 303125)) (node (lf 44535388905489) (lf 14966816828) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 140753326931980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1400995) (lf 15033983072) (lf 8781695110963702595632) (lf 1400995)) (node (lf 9224227824150619963546) (lf 13422362670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777875) (lf 140751649931332) (lf 1777875) (lf 1777875)) (node (lf 8892402629997261095088) (lf 114359142055956) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 13745036271623) (lf 3326217) (lf 129754184122416) (lf 13745036271623)) (node (lf 33538393350187) (lf 92369177608216) (lf 1153051262549065832) (lf 33538393350187)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 7231979435594699227144) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 113810124955783) (lf 3359055) (lf 9002803831672416895012) (lf 113810124955783)) (node (lf 62125695672337) (lf 819741997224280094) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344237589254090412032012) (lf 950340894362599432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 846770192460890124) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1677910025) (lf 1008913528579162128) (lf 8707664936990316838954) (lf 1677910025)) (node (lf 135801968418983) (lf 8855355982071061905448) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353743) (lf 1004400584444756004) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 17181032462) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 1153029268692303922) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 17046683694) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288981) (lf 792708304429219848) (lf 6510288981) (lf 6510288981)) (node (lf 16443654356) (lf 8707628896098669903892) (lf 16443654356) (lf 16443654356))))) (node (node (node (node (lf 1138821) (lf 17114816747) (lf 8781713109969049321492) (lf 1138821)) (node (lf 57727112241161) (lf 8265006115321614434320) (lf 9002893916859104002108) (lf 57727112241161)) (node (lf 106115691405471) (lf 1144014369366933558) (lf 106115691405471) (lf 106115691405471)) (node (lf 778267) (lf 6272559592575707807752) (lf 778267) (lf 778267))) (node (node (lf 110512261111941) (lf 3522847) (lf 134153170223166) (lf 110512261111941)) (node (lf 97318390292645) (lf 7379562404179991855128) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 13422755912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 1062927584632881164) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3473761) (lf 8560172045895129923620) (lf 97316511015049)) (node (lf 1080969475564863656) (lf 8855301933377975222302) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100949364644900102929465358) (lf 116010422517772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1049465172316979368) (lf 1098976173398310924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12550627475) (lf 1335342) (lf 9003056036550084984874) (lf 12550627475)) (node (lf 991273) (lf 8855355984270085161004) (lf 991273) (lf 991273)) (node (lf 942163) (lf 1004406082808283184) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 1153019370671587342) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483101701) (lf 141304358887615) (lf 134151425392676) (lf 2483101701)) (node (lf 128104447402121) (lf 8265069165716397735952) (lf 8560226103384309628990) (lf 128104447402121)) (node (lf 4362592317) (lf 131953878499386) (lf 4362592317) (lf 4362592317)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3391789) (lf 130857722298476) (lf 11476787339)) (node (lf 26941189349415) (lf 918817894920978456) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906181) (lf 8855392031758801862734) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 11945787404) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 1153052357497307172) (lf 7748434236364146507923)) (node (lf 417829) (lf 113260301500446) (lf 417829) (lf 417829)) (node (lf 44535523156041) (lf 1044951121959649300) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 1062957271447273484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 105014032031887) (lf 12886237248) (lf 1153025970023153712) (lf 105014032031887)) (node (lf 103916399648923) (lf 1144014369366392878) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002018649834406084) (lf 950367286131720252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 1153049057485979662) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617368583) (lf 1157564758318907584) (lf 114360618450986) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 6862900447727854010392) (lf 1153055658179723332) (lf 90068884478223274941366282)) (node (lf 581699) (lf 7822347334334842257472) (lf 581699) (lf 581699)) (node (lf 1810637) (lf 7231916385199915925512) (lf 1810637) (lf 1810637))) (node (node (lf 43432789811215) (lf 3195205) (lf 8707628904894762926116) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 756691601904173086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197963) (lf 14228062292) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 936838887815544844) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691241495) (lf 3416479) (lf 1153052357631524902) (lf 3691241495)) (node (lf 7852236837) (lf 819747499211669544) (lf 7852236837) (lf 7852236837)) (node (lf 62128917192777) (lf 14161674320) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1153002877996924942) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88255274378863047984037892) (lf 1144046259834699888) (lf 9003074054247129382960) (lf 88255274378863047984037892)) (node (lf 4362575931) (lf 113257751363630) (lf 4362575931) (lf 4362575931)) (node (lf 1777815) (lf 140753059340392) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 134150351650836) (lf 1990771) (lf 1990771)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 103366038880306) (lf 40134926082057)) (node (lf 24741897609229) (lf 864774695634190360) (lf 9003083094431732973676) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 1144019866925072448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345441489) (lf 8707745983091911983112) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 927828394321764490) (lf 3490127) (lf 8707664933691781955620) (lf 927828394321764490)) (node (lf 62126769446929) (lf 1008893184392413214) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323595) (lf 1004399483054063624) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751488355205487820872) (lf 1062942977795899404) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 119307280490633) (lf 13087473688) (lf 7231970447087142141994) (lf 119307280490633)) (node (lf 1107989974220161190) (lf 113260972589096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 132505178579145) (lf 1044957720103157796) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 8781388847497343172622) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 127005875298439) (lf 7527028265980833103888) (lf 8781695112063214223410) (lf 127005875298439)) (node (lf 69823350956087) (lf 7527136373262611120182) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 936823494652559368) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 8707655917696434176020) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138823) (lf 1144052310303654074) (lf 1153055654958497812) (lf 1138823)) (node (lf 2751766537) (lf 7527172381168909221904) (lf 1153035866433257532) (lf 2751766537)) (node (lf 140200686117023) (lf 105565599039546) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 93467615510536) (lf 614427) (lf 614427))) (node (node (lf 110512261243017) (lf 3309861) (lf 129755526299716) (lf 110512261243017)) (node (lf 130303739125925) (lf 864774699392434200) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 8855365009061525962828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 738671705165299724) (lf 1925315) (lf 1925315))) (node (node (lf 96766755192968) (lf 3162467) (lf 8560226089090658467876) (lf 96766755192968)) (node (lf 1466419) (lf 7527172388865490616350) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 116012436029452) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 936852081955274764) (lf 7449976939) (lf 7449976939))) (node (node (lf 12617728148) (lf 1008913531129298998) (lf 1153055656434892842) (lf 12617728148)) (node (lf 8120508441) (lf 113261241024556) (lf 8120508441) (lf 8120508441)) (node (lf 1990867) (lf 1098994319367241776) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 8781496933888400261134) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 4630618117) (lf 9445881521099733975230) (lf 103365233573926) (lf 4630618117)) (node (lf 128104984289417) (lf 116557896908816) (lf 1153049060707205182) (lf 128104984289417)) (node (lf 1441187619047702576) (lf 7600959383852160712768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131))) (node (node (lf 909820593553129611) (lf 3244337) (lf 17181818990) (lf 909820593553129611)) (node (lf 26941189316623) (lf 927825094175735832) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 1008919574282502222) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 13959299084) (lf 15638241477) (lf 15638241477))) (node (node (lf 5704458261) (lf 3375473) (lf 1153018272770555942) (lf 5704458261)) (node (lf 4094058517) (lf 1008893186003435550) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412361) (lf 14161313828) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 1071971067906097164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 999903581552459918) (lf 109964249989192) (lf 9002893910262034235440) (lf 999903581552459918)) (node (lf 105015911276715) (lf 918839882200645678) (lf 105015911276715) (lf 105015911276715)) (node (lf 729159) (lf 1062965523153518652) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 1153055654555844622) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13355786375) (lf 3326211) (lf 134151828045866) (lf 13355786375)) (node (lf 129205167038635) (lf 7600770210677578252312) (lf 1153049061915164752) (lf 129205167038635)) (node (lf 1613893) (lf 113262583201856) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 9002803816279254106120) (lf 778271) (lf 778271))) (node (node (lf 81605370651179753903570950) (lf 3375433) (lf 6567833613938326896676) (lf 81605370651179753903570950)) (node (lf 26941189365777) (lf 8264898036627138740254) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551710789) (lf 15033368672) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1098968476816801804) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282175639) (lf 3441023) (lf 7010555475006696325162) (lf 12282175639)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 16376291444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 103363622961166) (lf 1957999) (lf 1957999))) (node (node (lf 1026915284316102818) (lf 17047249022) (lf 7010609522600271380530) (lf 1026915284316102818)) (node (lf 106115557187757) (lf 1144030862041055278) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827015) (lf 140753462091886) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 6936714443421567451156) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 129754318340146) (lf 79791760605869320014209030)) (node (lf 59926403964941) (lf 1008889885857529880) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942032) (lf 9003074032256896827400) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9346855575561) (lf 3391829) (lf 7010609514903689986084) (lf 9346855575561)) (node (lf 91882494649641645356941328) (lf 6863008537417445982238) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 130306960662733) (lf 1098994316682887176) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751488355205487591464) (lf 801737494051029004) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 972861642219094152) (lf 819747502097350696) (lf 8781496949281563050026) (lf 972861642219094152)) (node (lf 532535) (lf 11275272232) (lf 532535) (lf 532535)) (node (lf 132505178579089) (lf 1099000915631702052) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 8781397854696597929998) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 8486322021408760414342) (lf 7527046280379342618640) (lf 1153051258925187122) (lf 8486322021408760414342)) (node (lf 34638576148527) (lf 105565330604086) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973286937) (lf 78074452492296) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 8707664924895688933396) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 97867541135396) (lf 1204363)) (node (lf 7046832169) (lf 900799098364952592) (lf 9003074060844199149628) (lf 7046832169)) (node (lf 140200551833759) (lf 109963645616186) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810643) (lf 104462731952136) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3227943) (lf 129756331606096) (lf 7379454317793297612932)) (node (lf 130304812916909) (lf 7822320290746845429784) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 8855446073854818779212) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 936830091722391564) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114361021636744) (lf 3211625) (lf 1153035864822644772) (lf 114361021636744)) (node (lf 133603213631667) (lf 109961766567966) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 17181597708) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 140750105313292) (lf 16846266603) (lf 16846266603))) (node (node (lf 120958896783508) (lf 12483584058) (lf 9002812845468741419056) (lf 120958896783508)) (node (lf 33539064487979) (lf 131952938975276) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974726248130400632900) (lf 950367285460631602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 7674728318260832927758) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11074084997) (lf 141304358904033) (lf 130853024677926) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1080943083460100112) (lf 1153055657777070142) (lf 1044928033423917192)) (node (lf 141300197728433) (lf 109964048269376) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510321749) (lf 8707610875103090622472) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887652990688889487364) (lf 3244351) (lf 1153012775078117412) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 116558433779736) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 131955220676686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 16375513100) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268876933) (lf 3482023) (lf 7231970444888118886438) (lf 10268876933)) (node (lf 7852154901) (lf 10604183582) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412305) (lf 14966669354) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 1099005860212703244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 319523) (lf 14228414548) (lf 8781587024572645507120) (lf 319523)) (node (lf 138001260109995) (lf 105561169854510) (lf 138001260109995) (lf 138001260109995)) (node (lf 974919) (lf 950373883738456132) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 97866467393556) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208417415) (lf 3178761) (lf 104465416306736) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 86871619387416) (lf 1153052360450097232) (lf 8633913990596238000266)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 7231970428395444469768) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365063) (lf 3375437) (lf 7674638258362913259556) (lf 87420906365063)) (node (lf 62126769446959) (lf 8855211861385427648542) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 1144046255204139120) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1062940778772611084) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282224791) (lf 774708755769425936) (lf 9002803834970951778346) (lf 12282224791)) (node (lf 34638307680295) (lf 105564391079976) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858316945) (lf 1004393987374891044) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 127552879132686) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1368103) (lf 684626316250775568) (lf 1153024870645727282) (lf 1368103)) (node (lf 105565801365676) (lf 131949449314350) (lf 105565801365676) (lf 105565801365676)) (node (lf 1630359) (lf 666607512983797768) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 1153011674492731412) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 92919001325703) (lf 3375385) (lf 107764756545596) (lf 92919001325703)) (node (lf 33538393350157) (lf 7379517368183718068248) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893181639) (lf 9371864833728054919240) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 9529573388) (lf 876647) (lf 876647))) (node (node (lf 44531361898505) (lf 3424599) (lf 8781496945983028166692) (lf 44531361898505)) (node (lf 106114751766673) (lf 7084387480700872769566) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 1728524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 128108608430249) (lf 936845484885409804) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3959676955) (lf 107213658980392) (lf 1153025969620500522) (lf 3959676955)) (node (lf 8120705079) (lf 100067101294636) (lf 8120705079) (lf 8120705079)) (node (lf 132506252353681) (lf 950362886608748582) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 8781415869095107444750) (lf 1974385) (lf 1974385))) (node (node (lf 2751782949) (lf 1008885487811018768) (lf 7231979464182001549372) (lf 2751782949)) (node (lf 69823216705583) (lf 112162400469046) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564368537) (lf 6493893499862860808200) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 9002857866071852417044) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 548871) (lf 2056315) (lf 1153035863748902932) (lf 548871)) (node (lf 57727649128487) (lf 102264245534736) (lf 7674728343549600366652) (lf 57727649128487)) (node (lf 69823216607263) (lf 1080963974181027894) (lf 69823216607263) (lf 69823216607263)) (node (lf 761931) (lf 8707502788712033533960) (lf 761931) (lf 761931))) (node (node (lf 110510650499205) (lf 3440927) (lf 17181409340) (lf 110510650499205)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 123158724870216) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 855761998686830604) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 3375457) (lf 8707718976887310499876) (lf 44533509398537)) (node (lf 132503030800529) (lf 7600923336363444011038) (lf 132503030800529) (lf 132503030800529)) (node (lf 61028331806735) (lf 122606955347980) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 140749299908620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671579283) (lf 102265520603182) (lf 8707800044979138199594) (lf 10671579283)) (node (lf 532505) (lf 7527172396562072010796) (lf 532505) (lf 532505)) (node (lf 8855446076609906933904) (lf 950357389721616432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 8707655914397899292686) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 7158066364012550996100) (lf 141304358985919) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 8855355968876922372112) (lf 8560172060188781084734) (lf 128104447402149)) (node (lf 1144019871287656606) (lf 1008908579166224442) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827019) (lf 130851011411976) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3260715) (lf 130857453863016) (lf 2885787659)) (node (lf 1062952877965025450) (lf 7822338305145354944536) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119311039013061) (lf 13691191372) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 11140382732) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3195245) (lf 9003074047650059616292) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8265069173412979130398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125265038) (lf 950350790772703252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 140750239547404) (lf 16040943787) (lf 16040943787))) (node (node (lf 10551960982613777399822) (lf 954868685058244672) (lf 8707709976285125509168) (lf 10551960982613777399822)) (node (lf 105016045559987) (lf 864791188308672558) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510330671253) (lf 1099000916571226162) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363537) (lf 1153035863346249742) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1105927) (lf 141304291786944) (lf 103365502009386) (lf 1105927)) (node (lf 25841543503883) (lf 6346391613663047041048) (lf 8781713136357328388164) (lf 25841543503883)) (node (lf 140750441922736) (lf 918839885153534016) (lf 140750441922736) (lf 140750441922736)) (node (lf 1843421) (lf 8560054936911655288840) (lf 1843421) (lf 1843421))) (node (node (lf 9887797121270329483268) (lf 3522881) (lf 7231889378995314442276) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 10201530392) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 801730896981164044) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3449251) (lf 1153035864956862502) (lf 1237015)) (node (lf 958501) (lf 92367030173736) (lf 958501) (lf 958501)) (node (lf 62128917192781) (lf 14161526846) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 140753461166092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 9003056039848619868208) (lf 1466531)) (node (lf 9224218816401005428890) (lf 13690830894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827033) (lf 1062965524495695952) (lf 1827033) (lf 1827033)) (node (lf 9445818464107209818288) (lf 127553281785876) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 22541666230281) (lf 3178765) (lf 130853695766576) (lf 22541666230281)) (node (lf 26941055131661) (lf 9371702677753190219800) (lf 9003083092232709718120) (lf 26941055131661)) (node (lf 117111478853765) (lf 1080969471739166784) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 7674701293364533772296) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 711647915559436422) (lf 3408207) (lf 1153018272636338212) (lf 711647915559436422)) (node (lf 35737416572945) (lf 837756396002197534) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827885064449117683724) (lf 14161084424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642281) (lf 855777391849848844) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1677893641) (lf 1080971122617221136) (lf 9002812842170206535722) (lf 1677893641)) (node (lf 105015642742935) (lf 918826691014000680) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573265) (lf 950362886474530852) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735783) (lf 6493992582353198022670) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100616656707719) (lf 711647914015047696) (lf 8560226096787239862322) (lf 100616656707719)) (node (lf 69823350956091) (lf 7084387493895012302902) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 846751500762972168) (lf 5973385289) (lf 5973385289)) (node (lf 134706416615636) (lf 9002776801278559600660) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 9003074038853966594068) (lf 1204357)) (node (lf 3288670245) (lf 8855301925681393827856) (lf 1153029269363392572) (lf 3288670245)) (node (lf 140200686117051) (lf 139650191573046) (lf 140200686117051) (lf 140200686117051)) (node (lf 680011) (lf 1153002877594271752) (lf 680011) (lf 680011))) (node (node (lf 92919001391241) (lf 3178789) (lf 17181425726) (lf 92919001391241)) (node (lf 103915728511147) (lf 7527136356769936703512) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120437257) (lf 1144024264971583560) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 1071934784021839884) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3490145) (lf 8707745998485074772004) (lf 114908697059465)) (node (lf 1080961228892078224) (lf 864777997927317534) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929432590) (lf 116011093688332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992019110232232) (lf 140749434142732) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12550627467) (lf 1597486) (lf 1153049059365027882) (lf 12550627467)) (node (lf 991257) (lf 112161729380396) (lf 991257) (lf 991257)) (node (lf 679955) (lf 950373882396278832) (lf 679955) (lf 679955)) (node (lf 62129722499121) (lf 7231970431693979353102) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4630585349) (lf 140204578824383) (lf 17181212708) (lf 4630585349)) (node (lf 97318121808009) (lf 8855364976076177129488) (lf 1153035866567475262) (lf 97318121808009)) (node (lf 35738356260913) (lf 12483231802) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403))) (node (node (lf 13624270987) (lf 3522863) (lf 134156257230956) (lf 13624270987)) (node (lf 34637904994347) (lf 112160387203096) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595131529) (lf 116562057658446) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 12616957964) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3162479) (lf 1153055656032239652) (lf 1220629)) (node (lf 417813) (lf 9371873817837565493278) (lf 417813) (lf 417813)) (node (lf 53331750412365) (lf 1062965520469164052) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 140750642249740) (lf 1941613) (lf 1941613))) (node (node (lf 105014031999119) (lf 13087801408) (lf 7674728336952530599984) (lf 105014031999119)) (node (lf 138001394393267) (lf 864793387331960878) (lf 138001394393267) (lf 138001394393267)) (node (lf 8117540287063797563540) (lf 1004410481660166204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 8781713106670514438158) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 9597689991) (lf 141303352131776) (lf 127554758180906) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 7084261376612771282968) (lf 8707908152260916215888) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 8265069192104676802624) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 7674638242969750470664) (lf 794719) (lf 794719))) (node (node (lf 43433863553039) (lf 3227973) (lf 8781415881189735350308) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 7084306415907579953182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 1044925280483049484) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268893331) (lf 3359103) (lf 1153055656166457382) (lf 10268893331)) (node (lf 7852236821) (lf 100066832859176) (lf 7852236821) (lf 7852236821)) (node (lf 53331750363153) (lf 15570985064) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218401956012) (lf 90169483231246) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95119098552453) (lf 1335416) (lf 1153051258790969392) (lf 95119098552453)) (node (lf 35738222026797) (lf 13825065006) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728711) (lf 140753059438696) (lf 1728711) (lf 1728711)) (node (lf 16577896691) (lf 17181081620) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 104465550524466) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 900803493190025240) (lf 1153052362329145452) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 139650862661696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 8560226073697495678984) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 927828394321764486) (lf 3539279) (lf 8781451909986754379812) (lf 927828394321764486)) (node (lf 91880723694654925561987088) (lf 86869472034846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886871749) (lf 950357387037261832) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487820840) (lf 1071950177184858124) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 84122707067016) (lf 1144021517937393688) (lf 7674692304856976687146) (lf 84122707067016)) (node (lf 1107989974220161174) (lf 116559507521576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 114912724066449) (lf 1062965521542905892) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452495) (lf 1153011674090078222) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819747502366670982) (lf 8264898028930557345808) (lf 9003056040948131495986) (lf 819747502366670982)) (node (lf 35738356146207) (lf 7822284278442500816950) (lf 35738356146207) (lf 35738356146207)) (node (lf 8120967257) (lf 1062924286097981448) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 9002803822876323872788) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 91270471270436) (lf 1204359)) (node (lf 7046766629) (lf 7600959357463881646096) (lf 8707908141265799938108) (lf 7046766629)) (node (lf 105015911309471) (lf 9371810782835944980538) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007643) (lf 96766150443016) (lf 1007643) (lf 1007643))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 134153572876356) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 105563317338136) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135164195684672269221896) (lf 113263388508236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 765693303332175884) (lf 1925283) (lf 1925283))) (node (node (lf 114358941237384) (lf 3228003) (lf 8707800041680603316260) (lf 114358941237384)) (node (lf 3959873587) (lf 7600959365160463040542) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 127557509644300) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 1044938474622779404) (lf 7315742763) (lf 7315742763))) (node (node (lf 14765211796) (lf 12215148598) (lf 7231925414389403238448) (lf 14765211796)) (node (lf 1531963) (lf 116559775957036) (lf 1531963) (lf 1531963)) (node (lf 1728659) (lf 140751649767472) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 4630683653) (lf 9445881521099197104318) (lf 114360350015526) (lf 4630683653)) (node (lf 792726454291169416) (lf 8855446040869469945872) (lf 9003074061943710777406) (lf 792726454291169416)) (node (lf 106115691421873) (lf 8265042170506912530496) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056347) (lf 1153011673687425032) (lf 2056347) (lf 2056347))) (node (node (lf 42332338626571) (lf 3326257) (lf 17181868148) (lf 42332338626571)) (node (lf 61026184060967) (lf 113259898847256) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 123159127523406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 15570108428) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876947) (lf 3408241) (lf 6936777503711955402790) (lf 10268876947)) (node (lf 7852236851) (lf 123155906297886) (lf 7852236851) (lf 7852236851)) (node (lf 62127843434569) (lf 14966620196) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429720636300764741676) (lf 140751447654412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 999903581552427150) (lf 13423370312) (lf 1153029268558086192) (lf 999903581552427150)) (node (lf 105015911211163) (lf 927847081589604398) (lf 105015911211163) (lf 105015911211163)) (node (lf 974937) (lf 1098994320172548156) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 90169885884436) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 17181261866) (lf 10134610055)) (node (lf 837764100167843978) (lf 8264852997332330070040) (lf 8781713142954398154832) (lf 837764100167843978)) (node (lf 46734412161093) (lf 9371873836529263165504) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 1153018270757289992) (lf 1843423) (lf 1843423))) (node (node (lf 81605370723237347941498886) (lf 3408201) (lf 6936768495413189017636) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 756691606870229022) (lf 62125695688749) (lf 62125695688749)) (node (lf 42336231399437) (lf 1144037459111116896) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 140748494503948) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546515) (lf 3473791) (lf 7674638261661448142890) (lf 10671546515)) (node (lf 4228309043) (lf 7527136365566029725736) (lf 4228309043) (lf 4228309043)) (node (lf 114912858317001) (lf 2097235) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 104463134605326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8412490009117514285188) (lf 5829855753602429288464) (lf 8707709977384637136946) (lf 8412490009117514285188)) (node (lf 12953559227) (lf 123153356161070) (lf 12953559227) (lf 12953559227)) (node (lf 2023647) (lf 140753864646772) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 7674584206371291693076) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 79791760605869320014209028) (lf 3457297) (lf 134152364916786) (lf 79791760605869320014209028)) (node (lf 33538393350181) (lf 83570937151512) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909264) (lf 1153051256106614792) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 26939175854093) (lf 3473749) (lf 7674692301558441803812) (lf 26939175854093)) (node (lf 106114751766697) (lf 7084369466302363254814) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306960629957) (lf 140751649439752) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205353373736) (lf 846773490995822604) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 118757524684936) (lf 900827139132686376) (lf 1153024870108856362) (lf 118757524684936)) (node (lf 450601) (lf 139649252048936) (lf 450601) (lf 450601)) (node (lf 132506252353737) (lf 140751649669156) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 6936741461720796839950) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1035927981061849222) (lf 774698308798349328) (lf 9003083062545895768114) (lf 1035927981061849222)) (node (lf 34638576148511) (lf 9371810780636921724982) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120901657) (lf 6051171642093026263048) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 9002812830075578630164) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335435) (lf 14093884494345342271550) (lf 103365099356196) (lf 1335435)) (node (lf 57727649128457) (lf 109960827043856) (lf 1153051259596275772) (lf 57727649128457)) (node (lf 864796144299327646) (lf 7822338323837052616762) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810635) (lf 107761266884616) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399558) (lf 3326247) (lf 130855843250256) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 900803496411463704) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1008918474770874444) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 1062930883167813644) (lf 1876069) (lf 1876069))) (node (node (lf 3422724115) (lf 3228009) (lf 8707908128071660404772) (lf 3422724115)) (node (lf 133603213598867) (lf 7600977379558972555294) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532684431) (lf 17181696012) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 936853181466918924) (lf 15906726091) (lf 15906726091))) (node (node (lf 14765490324) (lf 13087752250) (lf 1153019372953288752) (lf 14765490324)) (node (lf 67624059232299) (lf 11543707692) (lf 67624059232299) (lf 67624059232299)) (node (lf 102762089264516544363790356) (lf 1044951123972915250) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 8707745986390446866446) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221568645) (lf 141304358904001) (lf 134151559610406) (lf 13221568645)) (node (lf 1044931881915957384) (lf 131951059927056) (lf 8560226106682844512324) (lf 1044931881915957384)) (node (lf 106115624304816) (lf 7600977398250670227520) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510321741) (lf 1153012773199069192) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797105876965343236) (lf 3277119) (lf 6494019616045590200356) (lf 9887797105876965343236)) (node (lf 61026049810471) (lf 1008889887468552216) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 13825409102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 2097164) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295441557) (lf 3506545) (lf 1153024869840420902) (lf 14295441557)) (node (lf 499749) (lf 139648580960286) (lf 499749) (lf 499749)) (node (lf 62127843434513) (lf 14161412144) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307900154029) (lf 140753058463756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 352291) (lf 14228676692) (lf 9002947953457562779696) (lf 352291)) (node (lf 7010609527555859234970) (lf 12885426222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 581655) (lf 1044951125180874820) (lf 581655) (lf 581655)) (node (lf 141303419117745) (lf 103364025614356) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 107763951239216) (lf 13356032135)) (node (lf 1053944578863022218) (lf 9371657641756916432920) (lf 1153055658985029712) (lf 1053944578863022218)) (node (lf 97926681115943859833552900) (lf 9371900858127027437632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 7674692286165279014920) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431687) (lf 3391821) (lf 8560081973902582349860) (lf 113809185431687)) (node (lf 62125695688721) (lf 774706005379743774) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132458639373) (lf 139654083887216) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 140748628738060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159239) (lf 107212047761424) (lf 1153018273038991402) (lf 12282159239)) (node (lf 105015642841255) (lf 7527172394363048755240) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573321) (lf 950356289404665892) (lf 123709085573321) (lf 123709085573321)) (node (lf 110621361578709332567834670) (lf 129751902421006) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88858040197222780681601030) (lf 83572547584016) (lf 8707718984583891894322) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 16107044910) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 9126903816) (lf 2023575) (lf 2023575)) (node (lf 8121131093) (lf 1153012774004375572) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 114361826410556) (lf 110511187370119)) (node (lf 59927477755949) (lf 7527091320773662916632) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503794375) (lf 8855365006862502707272) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 738668406630367244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3473751) (lf 9002857874867945439268) (lf 44533509398543)) (node (lf 132504104607917) (lf 102265185058846) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062970472298815690) (lf 1826828) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132506789388489) (lf 1044931877552914444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1302683) (lf 13087604776) (lf 7674728333653995716650) (lf 1302683)) (node (lf 3691323417) (lf 7527109346167288709164) (lf 3691323417) (lf 3691323417)) (node (lf 8855446076609906966728) (lf 950367284655325222) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946281) (lf 6936768483318561112078) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 22542605918217) (lf 79172890640400) (lf 8560145037491505184828) (lf 22542605918217)) (node (lf 69823216705567) (lf 113261912113206) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272265) (lf 6936615357632695353352) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 1153025968144105492) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p35000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25444888883121e06943058664a7cf1dac29053e58cb6105441a863703654f06327817d0cc6241c4a8814907f64f029f1c65b082a4a0a9e1d3c311054f8628c8774a7bf2034405869ca777165440587d89117222c9dd8434a7bb196c407841b10754f6e07085228b6316442d845ad88c216b29ecc64d0aba131427d53d7a0ce410c15f9032a7ab23149cb81a6a7a71ac43a553d1886641729e7c5910b594f36488890ea797049c19040a18902178204fc09f001602829e4c5b90cc94f1e3b187670d394f163ac881ca73b194c9ce53c392a2241a9e0c88303494efe32e8411277b05740d9539d8cca241c4a88883129e4e72960c15b258106260c480d903614eee48888c4a773241c9dbc951129d4ed60c5865d25160f0c0ab815d06494ece4839284a7630d040b453af8ca61fd4202881aa75b105c0ae928aa75717c433253a9827a04dc01353a782ba4a0a9d2c6570c8e19ca9d1c47d097d4e8624d88f591ea235e4a688d6a73f162c2f285a125524a129cec1a50b82206a9cdc15102e54e663668832a72f2444445539582aa1ff41b747538cae1d4a9c9c1890365073601c81cca72317ec32585aea71f192423085ae913301c444c894910b94e3636e86db0bc14e2e3938772a713203c9c3c7fd10694e16349869702560c9a9c1c6970d16014c0f953438d7e4d0a9c0c6b10e114dfe14b83dca67f1b4c99f537d8d721d42498c6d90ee522fe0588638914f22fc49888a6a6f71c8412c53798d261d2a496c1c712594dde38d82a8a6eb1c6416280a904994dce369822b26594dc602b85e0a6df02a415e824ca6db071c1af81f0a6d705149b4c64b03354d9e056825aa6cb112c270845ea6c722844475361838e1f4c192535f838e1f5c192535d81e602f29adc1c70d0a0c929acc7170e6d4d5e367869ca6971dfc9a553558902009a9a9c0a701894d460e3801706494d3e0e3868b0d2607dc00b8328a69b071c00a801d03ee1a34194534b8e2a1cca9a4c77d0e914d1e3599314a68b17ec2f053438b561faa95ac0432569247e4a0891ea6831c6c3a5418d831e0634013533f80b207da99ec43305e121a64a5886890a32144004533b8d7a1d2a99cc7290c7124a64a08928a4f3112c355859b08bd22060e0927889ef13dc277863890b7216c44053378c6613fa0ecc1c10d6e076299ac6bd266707040ec533180b6178223ac44f08e94cbe02f85e0a65b01640f9532b8d8207560e081d4a65300d405384e125ee1cd2971c1c125c524b609392ec90af215c49653279292226244ec1c1008a1b0c0ec485390a6227248cc67f10ae2462992c45100b6147c36b848884971c5c12553238e3a1c7c31c5321832618e298fc2f1263b22644a488b0a6371a7401381ed0d3a009c3ff931982be0dca98bc01d04a60c9a0edc1c10d821f4c0ed800f06494c563e987e2a627029c1338248a623226c451c94b11454bf611181c12622075c340868325f94c46005800d03e61a2c12d530f8e42096a986c7b50e954c2e0e0800d03b54c260e081daa60f228443352dd83824b72982c44f008a1b0c2385303889e01143618472a603070435b81d49143252445052ff8e421d3297ec1f3002a096a281c5cd06e513f6281861f09f94bee956819ca5f31cdc97bc0c5125724ac436c90510d94bd62fd92f38c9616c2978c86b25df250446752ed8fa60c9a975c0a704ea03120e9c1c103a54ba60e080450d86075a973c9291127250444952e58e5602cc12e52e38d821f4c193800f03b54b8643380c4922f214c48b867ea5bf1c9c12d52dd874e0c84191800f0d0a076a3a9c6430bf219c23a7c74f0d061d4a96dc29d0e954b5e0df804d057a078a96ac87518ff254444140ef8c6a13ea076c0ed002a03ba50bca1725ae4b542a1852d145d285e63f92d5143614c450b4c7fa5b631dc2998c7ea5b7152c29f8c70a5b3071c0c08185064d4b5e2a885450a723252968d2d124d54b565118a270a6e2852969c04b0d92078a968d2710efe49ca967c5c70b8a4b360c192cb816618e2964c5c70b8a02ac0578638a58f02b4390825ea58b0c0408d48db927a236a961c6570bfe15e433852c181ba4a82388c7b90e1f1c44340870ea57f195c2c885f90bc14af610381fb1c694aee0a28196a54305fc0d844ad8cb24a8224fc4ad093e178295cc7270ee94ade40988110d3913060c48026897713042e484baa56b113c2d586bf08e94ace0e086c303b54abe06592ae8e471c943918638a563180c0ba52af9492033c52a52ad8302060c01352ab8c0605da954c9090def253447a46f58dee19e437a52a7831202d2272c4c309c94a96266852891db07040e1823c9047196c2f088230c71216642c88ec8b7717042dd881aa547195c2af92a188fa149a94fc80f106d4a7632b856b0c8a19ba94dce1306b2386294cc80f0fae0c9a94bce39041639423bcc72704bd1dde3bc868b0eed4a563fe8424a527206c948c88b12222562947c25704b6061439481798e5618e20b7c1790b9a05ba478c3b1016209721e0c8cd129623c21dfc3c10c6e0efa3b0c6c70e321d82946c6b30e0d4a2e0c581b2a513025425e5287889615342a3845aa50b193c2f2863d0cc94a0e0bf81b2a5034a041c3837917e54a0654a8375150949fe0a681a4a4fb193c2a985f10cd149ee34b868324f301040ed5277824e0c9293ac1bb0399) (ReplayFast.packedGroup 6 0x242433154478c82115ca23859e90b3216449f54758c8e5052a39c157004d51c635f8470a8df131429047eb8eb6143a3f2c7eb0d0a1f92a36c6470ce151ae30a850aa8d31a9493a54678cc6242437b9364a89b1c8c3ba53e98d6a11c298cc1e726314e7e9cf8804a7831b9424d52b3808a4aca9cfc5bd09294dee63f89070cd14dbe2618508a6cb1f7c2d0534b808611c298bc4ed0c714c4e3ab8508a5b7225443680c6a5a700ec01f85aea57b057c947c0550bc12546321866e929b056401348dd89c6142447288dc92971944a26464f8c9e4fa2441c64f110525260e2928e928f17c49e049458c7a4e7a47cc56111f1073635781cc92831a849a5493d838a4dea499c1bd26dd24be3539364924f1c7496d4923840a4af248ac01f262d241610692d2920706fc989424b837e092a0d3c655034d077e0de81de8cd3193c33441e3837a078a0f0c1bd03c109360df824c849306fc124424f837e093a128c1bf04a1116e225845a88bb112c22e445f8896117a285c6510a1516862c585a08b3b162c2ce46678c9e199a40dc653103506ae32a81aa834719540d141a98caa06a240ec6531039206632988189043194c41045118ca21442287c6510a1d142632885088a1b1944286486192822182466c94b119922464a588909203252c49348e1927a238243bc93d10ed21564a3885491ff251c4a2487b929a21ea456c94d115918664a886188243254409048c1918224ca47ec8c11245234646088d088f7241423d4873920a21ca431c90510c519fe4a4867e90a3252442848d3929224ba438c94910e119fe48a867e8c33240430c487b920618622e1c8ff0b85215647e85c288f7234c23d412190f60482004c855001151963f79429901205f4a1454638d9207960de81e48cc3193c3305461829a069632a81a48cc7193c331545f803a0c9a2d6c5fb0c9216b2a2ec17f27df05440d9481f8ca6207a488c65b12214f2e32b93eea72719749c95391838e4f2a93cc591272100de01b9278a67f070c99f5375837e4dd29b3c1c526cd4cb60e1932ca583197496052a18cba4a82963c1c5258d4bb60e392eca8b71b6495c529f8cb64a7a952c65925494a660e392988ef307143bc446d889e11b2239c44f08e51f662ca87d891e30714478412d8b2e04b20ebc1c103ad07d60e181f483ef070c0fb4257838a095a33ac6570ce919ce32b86728ce3195c338466f8cae19ba0f9c1c303e507c60e181f083df070c0f745b38b2216ca2d7c5910b5d134622984d088df113c2374471889e11c2291c6590a4519de32b867689131144244425f838a097a12cc1c504b109760e2825c84b7071412d45258cb21492290c6590a41149e32c85268a531964294483b8cb620ea419c65b106520de32d8836864f071c1934329838e0ca2192c1c706490c860e383208647071c1915277838e49da0dbc65d036d06c632e81b0a517197494541b38cba06ca0dac65d036920d632d88349073196c41c48df8bfe237aa12c41728494eee3fb93baa6e7070c9b952e5838a4b9297ec28d25f94a762ff929ca8b3009c9d4814f02e1500e32386572805515e32386570bfe15dc3385455807e13eaa29c12f032d06e632e81b8a50719749415451830a0662a27c64d032d51360d186150a15512e00b8144a77b131427f53a78cb610749d35399883a4ef2494c68d0e1124463fd939891c7196423e85e0831319740c448df8cae19142b58670919f24a446748d79222238a272c47909ca125c46b88dea8931adc385544791ea125206ec0d901ba009aa22c151280119963278664a887177425f54418c8a156427c543f92862012a1ec65502920692a1dc54d0f2923664a388d8929f2544329894f103550e6404865307f21fd440d539da73a16e42db9292a86f061c26053db8cba11f42b193daa70f197420e9386a86b239446a459f8b16167aa19c457248950c623c8498a75719549d552df838a4b7a93fc655080a49fa9c4c65b27114f9e1108e3691f311f49f348c9922223e243cc8c910f150be02d80ea91cb2544472542d8d9a1dc2a15c6530fde50aa987c1c5261d50ae3ac8795103e4edc49a45ad8b2216b29c7c591271d24ee49e893aa52f44cc1109296915f232445753d58caa0b6c06593d5086950a61ff92938ca64a4aa13c12f02d1509632e815d031606e2a11c5dd0bb60dba1b6c4c50c710dae1b585df06d94fce9f98804a5274a4c0d25421827e507e0aa85fd02e55076310862307854eb632e93aca71310649c4541b8a3203b29dec6230c364ef2a0cc0912555505e32b8843280550569568196a8271bdc4a15411810601e4013540f8cba05fc0d892c101b2043c9d48170a5eb164497a48bb929a22eaa06c64702fe19740a88601250619cc21c819aa8171fdc3fd869ca5e7164497953af8c2e4ebaa04c6570aee17fc33754078c7a1f7c9cf48c79192231aa02c95711d724f447554038afa19d2a00c65d08364a2a9ffc13502d14f16329840727894ff620583d7087d4efe0bf93be8cc317b42a68660a7f7165431c53f98b2e16440a253f7807601e49fad2ad03354fce2de8498921f197448753c98bae177c487c40d2515220e46188c512a22444441890f279206929d5d3ab0292244c0d2888d919222329f8d085068e407a9f7c6450ae619c29f6c90b10ff251c43f53eb8c8e16c29f4c8c3118a)) (q (ReplayFast.packedGroup 6 0x582607d8f64ac0f248437856058386070411d5603808201142d756018d061dd2affc64b279d5526aa48664ab73192cadc55fd830a066aafdc6130a1157e63e995f78d721f8aafac7e30d7e16baaf9c6210c460f12af8d38d03ed4e3e2fd938eabdf1c7c26847c784b61c9c39087c6a6d30ad481e4445907e1054222419f8c96050c0cf40ddab960372260d2ad26d1037606e815bab9606dc0da815b098157b6a058838abd7021403d8026832b0654311819eabd30b9483255e78ade0472af2c5f10cc9578e8e081011e6d578637895df91fa225aaeec64d0331576e0fb823aabb320244a755d7a0b2416c1ce9042abab062c0da55d38b9a177425e55d18d261f9aa3ec63d28f9573ea91845aab9b15ec08e55cb82ae4a0aae4c17f0331571e1bd8c04ab8b09e41438fecab871bc4ae0c0712b7f218c49055bd8a5e56ee261850ca8e7056ca3953138a86130c23c9312a97f1914add4a9d8bd217cc54e53e590824f92658ccb10eb62f529f2d4bf0ce6172c2e693e4a97f188c3108415297e105441a556f8c8a55baaddc5730ce95316a6281aaab7306141eb8198a8f7190422b947aab6f03ec7b1494b88f2252aadac0f10ace039aad9cf0504da4572ad8d25f23d60cec88e55af84ae568aad6c89310d556ae15092c7055556a63f887ef181d568ead195ab2b52454c1418ee0ab57098c13c82771dc956a6135826d1ded568ead190d71d8a09c485f55a3ab463b0c13e90c2ab4f098c13d827722e55696135826f234d568e13382651d91568613182791de1048e0918160a897002ca25559f808256763609308ab37566cace840707fa2bd2acecae507fe2e92acdd59907f21014573559988020fd42018b00ab2f05fc0cd5595801a00740a24ab98bde2ae2ac9c04308e9252e034894aab231824332558f903e4ee43314ab98bd217dc55c558d8c821682ac5c6d10d9e1782ac4c63d0b41561e2a193a0998b2aec2f88cc4aaef155c27d5575837e098c0e65571aae255da4a7c94f0cc555c6ab883372ae955de842957720ed56166008b33080a333aac1c127028956063f290b6aaff115c2cf557d88ae48a2abdc7d324ed55e6006825aaaef0ccc8165575869a4072ab8d57120d955ce2b28674aae30cec80f48c98c9a066a45cc8c9117155be2b88674aadb17fc339556b8fbe2af2ab4c4912131559e17888a3914622caab2ce7d1bea04047a955638aa6199a93cc09502aa4aaa233c467028649e2ab0c5c90cdd557e22b8f2eaabb535c5c1494f929e241aaadd3c32a855566a6f850eaaaf1b4c0fb553d880e1d64a9e943caaab003404c44e38bce138aaa9c759103d554616f87590f29553e0568026aa9b0b7c085554b8d8e19fa99dc72126755316a56850ea76320241fe881a910f53140be83ff1012221444388bb10fe05a49d8832f0749552693f8906aa8f114c31c542780ce509aaa2c4072a6d550e31e8662aa831dac290553fa7864a12a9ed291103d54ee065810aa94f0ff4a535539880254de06581a8a8c305f44838c7f28c154d639580b304b554ce0be953187f6069a9cec17d07fe20249ce552f8dfa1c0c34e552d8e361a72a95c00d2a550f0e40783c2aa57193497d5529a5e2116aa68c0cd29a214320d1c0cd0345549e3268638a98b05f4a62552583ae002c0f9552391a2225aa90c6e50be61fbc32984c308f21d5c28488e911d654344ab86111031547e24485e0aa3b0334a45547b8b3a51ec274551b8b3a504ea098804aa1b236442a8499028e5432a6dd4db03455466359928d2a2f1a343f1551589921402a89d3cd0cc954463e887e2aa1f203c41d550d80c605daa85c15502ed542623e8520aa0f01f4a82c15302e1540e47f88d9273d18662618618aa0315d427f54ff8b96177c0b854fd8bbe05caa7dc63509fd53e606681a6a9ef11e49b754778c7a17942a0845728ed53d606f8026a8fb51f42d054f38c9a4f6426294f188e61aec27f54ef80b207daa76c08f02dd53ae0a8818925824ea23ecc31d0fb153a6382857b060e12ec120804329cf1b0c23a54e582a24a82a71d09b206e080481254e18bbe05daa6fc8eb121953760a88176a9b716fc28554d98a5e4dbaa6bc3f702fa5182a6ac15328b1534e3ab850f0a1a16fca68c6150345503e0a8940ea99f1c6c3a654cd80a608e2a65c41d036553264758957103d531e3668774a743115c32093a10b3d53161ff943ca9871424a02881892970524066816910fe252aa60c647033552fe2ef81b2a97b1584a4754bb8086065aa5cc15d0ffa10741b754b78c661402a5ac7fd083a20eaa59c04f013152963f794a4a963106ca57c80f106952b647588888143015c05054ab8be204d4a3354a98dee1f7c2ce54a78eb22072a52c7571031528e47293b70a1252863098818a75f185c40d527f98fe4edc9d7927e92a317e44a8549f89961d94290490192022472a4ec7ef1031526e065840703524a4440d5499831606e2a4bc03b013123d647a859ca92b02b496f494b910e23a44a553ff8bd64ffaa49c80929231fbc40d451d8e461474268548f88fa148aa46c4c909f5522e23c850aa91300fc23754878d721d2aa42c4c70c71520e32392c2929b057c4a6548198fe241c33252a9a5521672a3fc59f28fb1bdc484866489c7115c2cf84e328f7238447b54678c7a519aa3cc50f280a2072a3bc59f0dee) (q (ReplayFast.packedGroup 6 0x1b9491f856713761dc43ab9242ae8f19143395745889e1a6434385fd2e871f8c9e75741902a18e2b9fc44f08a61402b9ec0952e71494692791b90f064942a33c5ef28cd5cee3f795d8ae4f1dcc2904e2dac3a0cb47ed49cd8ee614a24c8c22f03ad262e4c889cd0eba262a4c8c75b0eae2642491c57b2e5908467169727124642ec1088e3aae73113c228860309795926ae992aaac8f5924b23573787fe5cd640d81a58b820692b99c2fd08915cc61828448ae5f0724b1a82852c810ede1db8638ae471ff4b9154f987fe53e2b27c5fd2c9d5cb622784510122180c25c572b8ad25ca622984512a815c9e7168e5121be07fc899555b82fa556ab92c64b0b5d5c8e0aa85e0aab7556c0d2474d85221d328ecd1d9065a0cac87e51d9a1de0cfc8ec5721a6120bdc999571f8ace19d2b8ec5e50cc55c6e32185aeae3316ac23952338c8e48ca9d5c6090c2e4eaa5bdc40507fe2deaaccd59917455c4e2a28c36ab3713cc9825599972a1d5c5ce4bad8cb61974acd8bad2e2656641fd8beaae2f002c00680f0ae2b26344c7869caa4b1b4c11186b72a495c4e32d865d175a5664acd8afaae2331b43ae8c52ae17095c12c800d2e155c3e0678b2cae1b071c0e283c6920b1cb434e41bd837a2412b85c68303ad5c2602981169b0b36141368d1eae0f1b4c0f85705842609e45a05703802a096ab80c17d28795bfe35b82332dfb00f40eb56fb80e25be64318894adef1a2c3a656f584ce5a1ab79c65b0cae2122b69d6d316255bc61ff8be6addf1c5c1264c178cba35b460b840707fa2bf260bc65b0cba2c4c1fd8c16addb2efc637875d18a95b9e3ab8bceadbb1d7465e56c980b207ba6b6d6c91ad95ae62038c1693f72edc06689fa9af71c5439a4d6d8cb619746b68bb307e62b9a6b6c65b0cba0f941f38af2975b196c32e959b15e65ae45d64d5d8076026a676c6d32db933ae675820f03fa08546764ceb9ada07e46b0820304363574b738cea99db07e46b68d7b2dce33b2b75c05303e55ba602981eeadcf014c569c6d303e52b365698accadcb03d405e56e381ea01240374ad38cb2197406780cb15a55b86245857eadbf0fcc1f683e715e95b6eb6d8894adbb07cc00d869cadb721b405e56d9880a0fe457e56d78cb619745d78ae907fe2f02b6ac04b2d695b4e1fb8c16ada31a0c12f56cf8452014cb66c6d903e55b2e32d865d08495b2632d865d07e20fbc1f18b00ad8f012c0f256c581e603b2b61c6590cb61ddab60c71904995afe36386f0ad7b16acac9404d809a0b2cb5a56bb8a5e253ab5cc3f717655ade17f8844ad6b1b2c0f1559b8cb61974acd56b38efa59bab58c73f0d395abe96b931126e95ab636481e2ad57196432d96a78e4e5a9ab54c7a70eed550e056877896871794aa14acd8cb2197456680cd16855a9e36c877aad4b13645af56a38de223f444f56a1809e03a2b42c0a905620bbeb4282eead3f196432d969d8efa1ddab4dc6d926595a66056805901e148ce30086729b270d041a290fe9adb35b46c982171ac135b6107821d1ad94416882834724655a5e0b58122ad2b00d422d92f1017d5a4e0169274ad231af414a8750ad1f1c841489366ad1b1aa4b4592e70e69578636395e0ad0f029cb4355e18d4a5784b4553e18e361b643ce93e0ad1700cc93a568989564c12b43c71905660bccb42c8a304990ad602686c9056a0bcc98e81e2ad0719e433e8734ad032344432567f814e0ab412653cb8c024f2ab3ec0cd0a7a4dec0d3567b8eba2072b3cc75b0a761432b3bc60102e559d62ef8833106a1b641b381f6835f06bc2235673868a0cbc86a5671868a0cbc8764c718a8e14ec2a68c70acdf1c6c3a4566d9f9e0d14817566b80a205acb2556698ed2120c29052a781c64a9ab33c4af0d6a00fc239547b8bce51eab32c5ed0a6a198ab31c1250156009ab30c5ed0cd1597e2b483010f89528e2f684790a6a1d7433494a3120d529e40494a6acbb057420881b6aa0717cc3729502acb7255c4ac88eb279a14242da8662a9931d5c98987f5299105062fe8083028205c2b2cc13f2caf192c0cb56559dee435c14391a6aca70aac12c5651807e1ad42578470a14f42b4833878d214d593e09f85aeac4724ec4864e3989161c1a4c3c2bb130d38b671c8213040e087c7164e39ac4608641008e38ac9b5934b2791a8ac47588c717564fa1ce0a0c783564dac9a440413c8f1cac9b09dc13e8ed6ac9700ec04e5649ac9243dc1368f14ac9309c41358eccac8f45bc7748283219159160938328ac873afc141902eac6b590cb1a8ee504de3b22b1ac2752c69590e78c90fb04da45cab20d64104e20a0c86656419dda09ac768563fac7e59048bd82711e45590613982891dcd58fe900916b04ea3c424bec6e10036004c227897912fa025c25e86e512ed58f600c801b281558ee43c8912aab71794aad56399d5209ac7525637a1ee3c5413c91a2ac6b0a1c8615633a1a2449c13490e4ac633b54893828121c958be19d9014ac5b439c76b8281225158ae858827520ad58a61d09056ac4f0cb481756258e4e0962b11c20d2171588611781d2ac3f1af4440561dac3a43c41a48fd2ac3b0d1c1a28ff6ac371af40ea56198db253bab0bc6430bf219cab0ac5ef0cc9584e28686070cc5584641b88390ff64f7ab07c63f0cc5583631f85470cc5582e07280e3004d) (ReplayFast.packedGroup 6 0x53329f4c4a927d15c163a783db2e0960d694c8638b0671b0c4405831830a203c1e2582f81da60b62898638b0231aec38f8748ae0b1d3c35d82f723ae1d24238843f0d2e12a42559811004d449e7a19705224d60ae1ed874f215d4fce2f986e50a864fcac14c7210e91609e3588707304b1a2c3a458238e42097ac10c04102895826715960920d5607e42182ff089160762e585cd06dd4a3611b928d0481581e2e685cb06e25ddcb03581b8d061a4c3f15819819a142ac0bc69304bd6056bff95f68fa31f4440a86832a21604e7e481671c49604611f81e7085105661b5837302b20c9ac07c68d03e5603617291ccb0175ffcbf541a38292068ab38d6711fb20cb47fa58098d7e5ffc3f158078ffa20e2c02c5c70c71600e3e997bab0031ae435d85b2afff1a143498748affb130c297875d2cb6207aa74c09329d15fee35e9308aff320fc22454f581b653d2bfbc3092feb20fc22357f384a60f12bf8c68126655fbe3609332afdb1ecc08d57af8c964bd697a97aeafd71ae43f057e986121122bf3c4850a515f963258638afc70e3c56057e1861210fabefc7ef2dbd5f7632595f5abea4bcab03c1e7004d11362269606afb710a421f555b87ee556a9d8cb3f15fe1fbc9d854cda99a0902becc3db03295f1e2f7863f2f8d5f5e1fd9700aea30f6cba857d5871e2972be9c3fb14f111062098440afa30ff44a757cf8e7a1a72281c5cb0a055336a668098af9b20fc2078442af970ffca4953b1a7622bc2a9bc1492a6d5f264048549129d5f1e3ef92a8af8b038495057c38d76564abe0c13f03295efe22b9240af7b014c04d52a98a82115c9548662af771b043f157b98a4a14a423e8588af6f196c40792cb07894a360f4928caf6b014c0fb57b3871e2b14bd997b089371bac24d57b3a84233240aa8cd30bde18fc33289090dee1f7cac6859d025e115c0b9860319155ec61bd8c08af5f4c142d94a1b8a82286abd6c5fd2ebd206e9d5881aaf5718fcaf24a83871e0dec54157a986064ff2bd3c1e7047d5e9630b81a6af4704fcbc392d302e15e860c283d903355b7e0a4942897d70fac1f28bea95f75b7c57d8b00af3f1d6cadd579d8016003407353a38bfe157c9d1579b8276050c0135799a922185ca1e493f89c246ba46bc54b01761cc4274879711ae24fabcbc5f30c82115c3ef951aadb3130c23c96d88e031bec38093deaf2b4384a80915aaf271f7c62e51d78306066a8bdd1d722f6477c1ce9200a3af475c8b9839922c9475e1d0839b23ad5e4612e868326115e3e22885930bc15e362c89594af171cc43c956058d121a443839604af134e0435896f6af0f593c2fe94712ebd53562e694d4af0b12142bf5633ac665e1413d826323215e168e6826f22b95e0e341868b0e195e060a7812ca9fb172ca7e577f82a60182bbdc6890d22564cbbd577d8c4218dc0cb577b8e12574abbcc183099a02d274ace9f1d2a09ec74c5777838e070c1b857758ba216541938370ae670554b99817692470244491973895f70f9457d5773897e12e435a8474aee346248f5839d242928b62a585470a6228b2bb7c95311760e9247ad5bb10b21e5203bc8f5092901d603a800100ed5db62a186e527415dae3f787572ed3207ca0295ba8283593cbaf814128e15d9e0aa808f02ed5d964b88973004d5d8e0a9807f02e15d8609f8196aebf04fc97955d18d065742a47c563291d5b663f788090eae530ab6bc7fd0fee0c92b48c5ff0abe19c2b46c5c90ce155fe320957e95f70f841f38afa99db070c676567f850e5a3215ac2070569561e2f39586a743179c9d054478bce511a9eac3ef27a91d36390874c87db0fb4b6c4c17982e5b5aad2c2672cfd54e639096909b270d246c9550184c65692662cab91989163e0a6953888f71934a8041218b1e0482226c44d08f55c7e323971eae331afcb8c567580ba59d2b4bc0512d2d4a9e26692a6ac4300f4b104a9d8bee2a72baec0ad04ad5236326948ca9970574a6548f98cb623e20e6c1bb03995d6e148893c925f00d449757598faa1a4c34687750fae20eababc151121d5c6e2fc971aaeab20241f39490a68b0554b3b488b8eae57ec40e48379116069a330c6610a9a243449d8796888320fc220451d8ff61fdc9ef93c7106d14262c89344894314d423c8508891318e4057851c80ab0154250848891bb130c46e5753831606c2aa6c0692a995d0e22786990d0e192cba1574f85fa5d3a9e8c42d27a15d3e1ed82a6a427046c08a80930afd461e8c391bb04ca484a90ed74f06864872ba8c2fd0555487690e834721f55cce2e58370ae5b0f6cb9949b5ae5a26d4a76572dae5a27424c2c98513721cc44e5574fa24e0cfc90e572d871a25fa491c68f0d0e1c344918708ae3b1f7c4df5243811e1c2a91fc6950d0e5cfc4e0874a936b04bc227964f136a26fa4e0c44f08a619342ba84fa936b26d431e89c1138926d64da844f13a21f7c2d086f7121227044e2971d0a565cb44db94772cca26e49ec89ba93834f2c32392331372505c9618841247e272a4dac5e50bd2179c4e089b528ae490aba6c25f054d5cfe326973eae970f5c0c2840f0785593e325964ea883113c2299440ae9317e432193ceae4f114c34a84510d1e159cb935243889e114434786870bfe15e425b84b901261c2291fc9d513a2113c34a868f0d0e1c1c4db854308ae)))) (q (q (ReplayFast.packedGroup 6 0x64499f816b012a023c03e846f0b063c94bd894a900c63c8411994930c7235a4ac287df1a36370c2708dd09ad336e41a38d68a953114c26693a8a92718bca495231ab161c1a790cf212eda0dec5fd4f21990656143729231244e13847905105990656143729104a67f4af40c884d32466210c21e83db13e204f446a86470c0219c4420865702ee054c99f94a930d2574c38186fd261207dc11b543fa87e5636ac29866a87f17a43ef958d0dee56a4a1f558583425612a54c13d0b063c94a549309046e09043698706a953054c2e9868730ae4ea42668638a67f18040bb81530ba60644919843d07b604f442188410c8e195ca4189b5022a3c949d480af0c72615c9848237267e090295ec4d311aa48cc300816f2a0e022404a81950fca210c26983db087a13a479294752e3a261485752638fca0cbcb0e49f18c8e613c4f84bd58efe42a24f8d345026e055430081770c8e19c4919884310822f5493189f10876573402981c323ae4ea434781f293e348cc420884328424d1493186010c8e19c45ea843f07be195c0aa817703364af490687ff0bb6060c31a813d026e14aca5492c32d2227c2a54c7e50342134c38794a92e8a160c29487730d061c6c99982ab224d52a626989b528221a240e081c50d2e1d24ba79126a57b060c31881552eee5e3c95e93a893e30e344f852638c0248cc32386711082210c9a28bd5027a04dc0aa81770342134c93c976700fa160c9318f25282b50540cd5493ab16615c383541583064ab4ada89cca4c710ec11495cc939b1a3c228869508a627325eac13d026e04bca1087e502aa05dc26983db087a10e427495cd17aa074c9068b61096a449e893838d16822dbc39887df24c5449e3738b410e622dbc3ef912723992d8690687e50e1e2d8485487df071a2dba5b0c6e50dce2d82906c38d16e52f560aa817700c61f9493c9767044a08b490694150dca5db46128bd52209505664185e90fbe563447993b7178a3074a538c90a41b1f945ce8a3f17be332416a80bb0fbe3c12800c43f034210a2792c6890d22070c0e08707047128ee51d94a8990f04bc0ca4b778a521e9c2914a3ba82a331c79287e50fbe2ddcbd9838d16e228ecc1c95c69477134c17b83030e9e2e6451d873101763d0a5bbd415198e1f7c2f48f25107e33645bb812f2b1a0e341bd88f316e230149db830527fa10fc61483df29252ddea0a8f25092a321c0b7809516ed321e66387df0fca134cc318c8708ae48341a09000ae9b05541b95745809e039a792cf25295350543f2849509a6331c3ef838d06f62dc46029279190e115c926846f027a02240b74f25a82a1f941ed83d709a610f421c94a9198e2e6451d80bb0fbe3c9441f97b309d21cc4c064f25985233641ff8f24ab9b0dcc1b587f9064d52a621c94150fca0f6c1eb849509a6331c6148b990fbe52a466c883f2f6613a43989855246d52a63ef85e910120ffca48838d12a62dc437b94ed025e5632a19c0912b99505624a8a65ac9e17f4baf86bf0c965d1409f816f02e600fc0a9864b14c92dde1c68b7096db35e469983391b5529963f1869b2829235e09f964f2f0e00fc0b748d5827e593c0b78095007e5e1a24aca652fc60e3ca54877d0c8e134c55e85e90c822db442086752ada14ac55086e508ae125455b971f13be235453583db30c6235c387943291af0bdc22448d585ca235a24ac45708f2125446a8a7911ca1d6c068850e96db2994bf1838f2952191c5658b6d29065a444ef8ab70a960334bb5840714f12db653297e3071e2b2c3f78abd29522a84372979693e327c45bb974d16d961ae0768f52b0d312ac254824129cf0114a735867946a333cba68caea8671b94a19586388de010c0ca54a9871e618ca5458658f3a20caa54c647158a2af44ef884328ae55cc2f486410cea2a8455b852b08ae130c06684790a1652a447358638c8e505c562586180d238aac2fc6830d161c22c2ec0412665616e25a870eb0b34e44ab858578d061a1440a585587f62f62c29c127064d614613c8f1894cb192cbf18a65309f0f5cafe542b8dca50aac26d3052e9160f60a4949aa51b17e49f594712e3529963a9852b2c2e210c420928d05a210f421d984b309a0bdc1c78acb15162994c1e8a78b09b134c3a7838f14d62b2c545873107fe0f44900584b871e2b12946d28d306f0e3cc04c37b150d5d36066976aae0b12ac9698470a51b134c2fc96171082210cc2587532e86192c0d0984f251a050cc2697053012475cba6974927d20e3c4b5838d2f3629940f39837047d5d36c0d974cae0b04ec0a19617108621042fc97430ea6192cc0a874f2e921aecb828749113a1c84150584d9086134c1ed84e930130e3c53589df28cb1cc417280bb1e014a360ca84d30bf2585c42185910c96195c9f597432e36602435f884107b610e43f181970d361f4c3e78183284617840a3894d2c064b4c233928d309a604c3988ba328ca2e0ac27d6171082210cc2587530a56520c2b3838f15962a2c55096d9156d61361c68a64b097337c56297df18596126059825eb08f12042845845a5ca18e2c21c72104b961060e081c505410c6e0e3831b263513a61ed874e89cf139c30384e8b07f172c2e68370a8570b7ca15583d8dce0ffca154bd587f60ffc5ea583b889210fc2078844b073112421f8413108960de9f496890956) (ReplayFast.packedGroup 6 0x5156326863528aa4ab223dc63508f562b631a819ab1571a5c3a554c587f61d6ca6258a9913a14023f5c4790fd54dc602d9370b14f1eec42758a58f6a1d3ac51c5750239563660e958d1841628651a8a1f08ae28aaa78d4f109f555ceab982db05ba28faab9d5731401627e16e8a78aaaf023c17c8177048208dc0a99556b13b626c16e82e91691626e5ef82d916e562662b98752b12f4b540855895979e0334500492b85a629e239ac92b0e69624e3438026b12319142b88670a9f305f4a7c483785da03341f28836b11f024c08e5517aa2e1dac2b2861f0c4214842ed8832a9ef14b4a7b587d920e61f4949588d830a065ac45c4612c9d62262b88846aa0b59642fe813f2c9e060c0c0846b004e5044a82588788c24e3ca4689f096cb621c63b86eb16c9621e37386e516bd620e4419882b10b19142ac968d28dd620e16e8434aa770b6ca9d58818ab219c2c3fc5790ea527c623389f12f3561f63058664b0f71d1427f5875a71261d442752bf8f2a216428740558d360154a3a8153257d61e641e956eb0db1dd4a87493992721e5228ac5150bc161562be883d0ced5ce62a1939ea7d71e6ca8751278ed661ca0a7d86d224e18040a7813f09a6593c323867127d61afcb82816eade317cc0b9c6e50749053e0a7838902e631729f9c3eb17d1250e20296f082e7053c1c48c1930da449c4a19233029e211cc36912702aa18040bb806302e604bc1c486410bd2166432386710a56053c2bb85652f26168447b88db187a115cb9c84969287053c1c4894318314e7e32084570dca4e7a60cc37b17e9250e1c4912730da48cc41e86410bd21664300814f02aa5e4c0b98177025e018c2d088f70dee236c4a18c69071a4fcc5ae927918792d465a886e7183113462688638968b0334261985485cf0b6c1738b44b0ef1b9cbd9587590921e9cc39c7fd0832543ac38c6bb08d94e7e2f9939ea923180c09f84672ec6593c2279490b0df0c04a1957db88fa158cbb9551ba6aa12f2a48d2ad2cb1449e1c4912694e71f7c66348ff8196033453948bb89860334bed48058bd2546a1d2c7ef02fa0ffc404949112a6255445d88ff100a0d0c19883a4b0db053cc12586990a621aaa23c479288d619e2ff855f0cdd618e0658a78b0b34a44a485855835252b4bed539f8b3a23dc37b88db12864e7ac12c3892f31134640797b7078a1cac268580d85b60422bf1c6e521495f6e299850aaa3b1514261951caf330e3c54b579787b20662bbdc6472f415dde2fc93eaaedb191c0cb535588a24d52bb5c87502155d7e05d8f44ae8320f49c4573988f23152adac6bb0d6212daaccc86910bd563622b8c24aae70bb45ef5517907a55ca442c7fd106521ee43d8884a9270fec5e0543f907a500a965d2cb12914fd63588706a67f0b748d652bd837a012c44c52638c6a0672906c4870dbd476663f93b72f31449e0a78c64a0131b942a18794a00314c406881ab295a5e7a790c7793092060c31c4d698d121a6c3f14bd58d061d0c5b0c25f054928ee340951693e32534c2348ed8f66047224ac6870d321f8a0a7c495029e28ea46ac6970e920a8a0a7c647309e053a400c7df1991053e4f886470c0219c429592331086210432b84d311aa053c09b813f027a4e443f28b6125865a446b4816b00fe128c25a910511da200490691d7004e1ddc0e0921d1e422f548ec48ed8fca134c4764d698c8e2d840a7813d027e235491988430c02134c0bb977b02a635a421e90012012475ca2c50098d0e1a3c384500182a604f49fa4d698c0205dc0a9864716c25a44961814f027a04fc46a89f10ce214ac91988431082195c800900923ae35a2804d2331082210c4f888d5029e04fc32b86470c0219c4295813d16c24b0cb48817702a640043f29858a00304bc26983db09d206440e997b120021b84a1f50018ba61f9426995d32b261a04c2b81f50c7208449728b4116de1f7cb1948019002066c31885e090035ffc4008db98d0260925b0d233108623540a7813f16c135a60e093330d0e5162476c3db087a13a40e991272419053e46a89f10c8e1804338852b246605cc0b7814f064223b49619691095612d4045964f032a1f94421884109a60f6c21e84e91ad248346dc8f218fbe56326dccfef201e1e348044d6983a6498a476c1952466210c46a870f09a6235c300817302a605bc1ed843d09d223b404d803d241a1f9489348ed89a648cc42184e908720f6c46b88d50e1e27c43008173029e0c840b780631082020c23781d324c63c8490648d593e2191c30092331086210432b92bd1ad223b40b5809500fa441446a91d705ee3c949d448d5812a018c09784d311aa1f943a797b1200210ec11782351b714416347869910025e3a6dcd21d220a1cc4bb68b8891db35a44f892bd272204f426988d50c8e18049198843108206840bb8db92d2223b4381933f2925561634c869508a65d02a49c7e52f624c243bb84d30e9e48748ec87312b3123b60a9813d11da4fd6b9c93f49b7318040bb8153027a48cc42186471b7250549fa86890d221c1aa0ac6870d1e1c1a6dcd233108236e499fc2f72fb536e6476860102ee054c09e86471b720904984868727e936e6476860102ee054c09e9233108621043238671060650542c14d69a57a04f409784d311aa1f944f892331086210432386010ce2195c21e843909d2)) (q (ReplayFast.packedGroup 6 0x65eead58041266a4ccc15386832cab02b412f4ec9acaa3b22c99c06b0a8a38820b2c165093164860b78177027a174c2ec815332415c860e099332e415d5609e8194a77365e49dc9754b2f317bc33459779082585acbac5210a4a121407359738db20bf418192df002a07cabc8c2930756654c193801d2f2165c601e81d8b2df406c10e9026b0a305fc0da5655b2de595413b9850acab65bc78082832ca965be142828704f63bda764d96f1d923b1414496549d9309fc764596fa1c23b4413e90fab2db083c10b9062aa3f4e34a8f596b88560e2494059698e520962cb3c1512555659631f85490ccd1866328863f0c31658e80a8345225d65862c885950fd1554e1f89552aa9b1544aa6595f87ae066acaec7fd1075656e287850d0b7a5282cacd3890ffa097c39488328b8306a40d385bf0b82185430b8511280a2082cabc151036d65564078832b2a7003c00683ab052609743498326a5c313849705951830a4daaca7c02b0d421384ca6c49108b5640614a97fab0930c8419180170d1a07dac08c72126cd5e7e4208442aec705f41f281a6ae0306a40d385b9320116d629e946b120e16d2166c0cb05994dee9bd970097d714c4bcf4afb97d62beaac4c5e52b1116762f2859c8fb31fe43ec44ef89de6042abfc5e72afd35b63019762982f35b460b534f8e5661229a6c35f076a4d349a7825eaa1b17cca8655218a6254824bec45112f94b8601a92e08983067c26044e58a5a13929dad855276962e6c5c84fab2970b945c059418b7a2082c9dc4c70e595e963e987e88c0f101c303573782fa4edc63f88092e6d2f3606680cb1799181e63f97a5327516d6066853d328219a430586070b6a069ca569818af4b032cbd242cf87de0b6c06582cea9a3033429e99410cce0f7c483883b18fe23943aa94d093ff03444ff59498bca0d041a1947cb28f1d1428059458a7a51aaca1c54f2cc1650629e866728d6241aac8c7b90f5a13f29e6c7450ada13fa462c18507b257720d2cc7f276e207440f86170349193e36087e88b770fcc46188c50c9e4edc9e695910b7564fe3748660b27b0a9c99a82a0b2774edc63f84070b765512764c2811d9164e62c793c30ccd64de0128013028964d60939820b267004c34e59318d6e22029f6d3ed02d13e0e1d3837286370c7418d4e899d1204047c1592f99c24a4c60558f78b2e1654192488b903e16f444553aba91a5e6a43ec87d10fe31fc48593aab1d31314bf356138a7603443ad9613035130e6c7b98e9187163de2a698f6a87b18f466653ababca182ca1e52938be2052420287f52a924eac3059292a8d7239463f80cd0352069c2df946ab25305240d453658bde4d92c3ec38f06f629ea8ecd3ab029217bc3f791d930f96036065980c8dff1bfcc9453c188ae4f02c96c0f51cd52f9e1fd8be6a90318fca409530b2571f6cbd69792b2531be434e55478b26551ac93d53116f1649629a8b94b247154c3345921a55a18e261ac53d1869647e869912904ea3b5ac32c7b330c964761e88c14b2371a1c34c87e6b2331dac4275917898a14929b2c63d26c95e5e0c29796b22b1f7c600459d8c7a16729f9c3e527e511ee3a2847a86db19641b6591381a228caa69c0cd29a564469c7892d0b59643e2c78be4b2135c0461845db8bb60182a68d90929a16436378845b3217233448e54d18a7a5342c84c5bf0a1d641e1728796b20b19343a382ab0d861402a98c17d2a6159a626285572a114fee32c966927f5640e06483df03510b361fd82cca7f71a7495b93fab203182c33158ff8ffa104c41c54db89860334a6d42cd85aa09141665613911231fc47589072c255506262855b2a8154c60659530b1fb131447c58fb8ad25502931d26309f563a62a698e8b1f31b943305413a8261682c7bc53b186963d631a8196b1e71f7cb9c4bbb8eba2eeac78d29103555ff631f97fcb1df04fc0b758eda7764f1aa70c5cb29c163ae2a193130eae130c23c88e92986184442a451d8a3a20d2c74c53518a1639e35d8474b1cb0e3c1c68a60b1c7520c2b988c90c6a53c2b8cc0432e3163860f3806094d3053c53458df850e4192c6dc54d31b563768358433210d636e4839660a877230444f45b18dca50ea2d7c5af28e216c2a6cc4792cc2241c47294d8b1b322741555513aa262312c6bc04103a553ce2ae94f2b1ab38ac81781ff2081634e08a811d0ac603c21f5c14d07d606a2c68c115023a0324295850a97d70fcc5f558cf840a5b52216c42d0862416a844d0a3105a4222c66c6e705d21e529e8d3d120f561560e381c5077d5e2e02097ee91af1d54bc54805871230641c488d718ba0e3c54b98cd279631244028c69319630f4bc99738900b1804bb38b5d18ba4f2c624864130aa31bc3f798cb187a115c3759793100963361c78389152e235c62e8c65319a31a442798cb187a1b942a687e52f26519c935812f29da1c3ac66cc5d319630f4be38c490aea62bc1c68b5cb1970554a0c58c9829e312246bc38f07122a5c4d689af2a0a524446b58c780c66316097816eb187023c08e58c18e8a0c0415558bf88f214b424b58bd8cbe053ac5dc6bb0d724f3a95fc75b257d531629b847901a25312c5cc6bb0e9562de9b3811a90371fbc203881ab16b1a2c3a558b1830a62c2bfbc4132fed62be04798aeb1671c8447858b187ae2322c57c3070239) (q (ReplayFast.packedGroup 6 0x6686b8e89d094070e241ba8a02b0d7520c441855f2a3261ac3f28af5332a41a2a8cc60129b94fce05780ea974b1804a6e88830ad648cc41e8ba527e65464bd653f3a7e6667e3f29068a7e7220c2ac93cb27e666525d2c08b110615ac2ac93cb03f2058c0b7813d027e2e949f9caf530d54bc659e92db8fbe2cca5d2c7e509a6665478291c71caa00acb4091b509e611cc8e686c321ca0a1c96d976e95eb3aac07a8e1695cb41741f4d3f307d22bd41f18ae487d30f841f48ae68117022c9198841107a18040b7813f0fca04f4834979302ee17745d2998d068e406a5d2c70f1749357697880c48ff71244b4a408b8c8e1fec09781970c021fec4418d5d011601fc2518631030606140c098932e460c84b3957238cb65c8a6c3c153251d1fee3fd8d5d9aba015632388830c0204fcbd697dd25a65e1c51d87cf0ab201526aed23310821f948349793107a220cc2d8ba5a0c6200c1c28b748ff7220c91988410c02128c255964f0fca1fec83486310cb65e4c7dd816b03222e923fdc601110612acb27807f094635749198647032e1f9409b816b0ff641a25d2c42d105617823fdc65b1a7e17843fd882b0ffa20a4b6b81f520ba0ae482c83571749357644192330c02191c027810f1aba128c255855f2c9e66743f2819702d6361c07480af1a7e208a6c3c16b0cb65114a659283272220ac2f08d87066236526aec04f1aba3eeaccec0ab02fe03a2ccdc4e12d29665eccb901ab33309d485f58b58d0262d2ccbd04304da3aaaccaca410fbe28d2bc9d79318d5015632386012c9e5d0cbee92d300a9664e0a994749003200466d582d8fbe2f4a5d4c3ef07c62bfa5d3cbaf15d20fdc5d34ba5b22a2ea21aec3a105760d745d254a9826e04f404a807d1e4a009ca5484c90b0506b60d6982caa031804bb350fba71265a4b128832893f1b3c24f870ea1af435cad3950122a5435e86b90fb04d2430acc7c0e12cb965be1189300b2cf049c93b840b064d5fce013818d2fe5655ec8586f2b1c706141d992cab1030a64b1057db87560c9abb7c6a9050e5a2ab89c64531015c1620391d8acb7103422155138a8e199aa42c8432add50e640483f9062e5dbca1c542f8eba130cb2d967aa75f544c21a45118b7a14429ccd4850d394e4e300815d0cae1ff420e94cb2732655c9c986310ce2178428b942e80bf017c0f948838c0251b22ddc8c30b76220c9db85b7275d5be620b945ca7a30574941536982a601fc95547418e821a722d7d2d30b5d1866297960f0c32241a8edd855101e1ff41e29319031910b621693d0a1ff20b43bb49058b261654316862f120943c68788fbf06924212878c34106863f32824c4d9091e116a33bc6010ced3fde7f9907b07320e848234ff387320e748244f518e8a13f215cc2b920ce4da47b042b99ea20ae416590329ea33d4c15b8f509fa75c4c5064337986e14e46274335866a476c7f9834d06663fda19ac337066a43fc19e90e8866b0cd41a790f0866f3f4c7ea83371fb53fce8ed8ff306763ff28edc35106960ce48ed564181f23aaab1ad06b1eca03dc75f5629ac6a590414482731d85579e01796f900e1035e054937501ae21cc454489f913e22acadcc1e3000a0932aadd087211e10dc83555578c6e06e2a8dc0d129d305340d454c98bfe19baa2cc3db2b2d514e2b994531192065431a804309f5101620294c8a8a76264c7154138afa210c33b50018dee514a7e7c18703613346bd6964f0d7e04fc32585fd02de5c143a941418bfa5244a828140993304fcadc4c27a11e58a483c4b359f9e0ce483c4b319cc612449074a73899614a2491c7870f1a49ba3f8c321272204a40b8461581224aaccc981530c2a248c30194588c2b02440b7812f255605540a985dd028e659c30a9993331e0bf4af3860329d2555c0e881cf2b265f6cbb995d30af20f6c4da92ad03361b8421f863b32de0f7c3f88b35196a327c5eb8cd12002309a3f8ca730fe22cc40a78c988fe317a4a0987f118091856a8d809105fa579ccc7816f29d24aac0a9814732ce180ccc9811d0ac6556c2f782fd023a14ac08a80c902de197ccb7999507b626d409e92ad033610fc31d83df0cc6241c63f88e5035618540be8bb1185a59e46115995825e519c599555baece2cf40a382fd0cbe65bc08e852b2ab5546ecc980910c06248ca8d815328b30bf408a97d907b604f4ccb9458aab730bc605955b1999546e048860302e204f44919993331e024417e95e70c06546ccca98e7097a12041ed9459022a665e056993cb32b664c048860302e20bf4ba8974f026e0454cc680ad26a9546ea8d86b70d625d42a8dc0910c0605c4cc782fd2bce564c999951b08fe12f437c8db92ea1546e04882fd2bce180c0b8998f2b26664c1ed813730de0454c9e8709015a546acc9c2fd038207141ed82a0b32307040e18236b31f0244c7756f9adf20732cc6c89d26661adc25e500182fa4002cb7c3d5307565b62a480bb32ca58eeb1d8108a95f65b4cb7529f8836062ca57929f0bbe52540dc56818d46124403a968108b50926124931103c1662e010801f002a1302cc4d335054e074acc3c15127c5624e0e0989326656616cc291c90f0a4702cc2c7890f0e4952cc1c7d30645514ea29957eb30305f40a683f7035565fe32684c50ab661eacbec049005603d4038489b8d4606f422d88cd1135) (ReplayFast.packedGroup 6 0x60bac1ac26104ea415444086b71006413ac17d0af10064292bb0d76120a209c48415761851209d482355b9a16e200c855476184c254643b096050d7a56e44408045007a5d841338fb92096385408097a320aa166cbd78a34af471af4bc357618ec25814a8c86bd04c25d8475e9787b0361d42bb0c7612c0a0984a8c86bd11020d247495605ac0a3aa41318ea4ac0b09e41339018abe7099475455b984c25feca8c4761aa3209848218eab04da406c3b095b9008a5feaadcc26104da406c35e88811f761d44c0d906920be166c3258a350176326a60fd90b0de9234e34987508ec33aac136901b04c21af444081970e9e1d44349871b20ce1f8c755826d20360984bfd90691d5609b480d82610d7a2204bd7877d030a3eec0058045007a417c70b859b146a02ec57a8103006e307c7a9906111960914cce87af11a614143b09062aaa7122c04c5523a04a1ecc8175519aa0653fa1d7c3af0fae0c9aa83c34920d1540ea81828104ea410aa81d05104ce4192a7fceab1d7209a475454d587e60692a54d78708dd5286446895b111223ac066875732b54f1673c92912789525e357845d2923548c0e65479a92e065a479c8f32afd51d682e843d20f550bea65863729694e7ea3985e0a73704fc2fe8174a7270c0c0478114a5af11e429c850e8c271d74a3c45118c26144295fc2db086947de09f85fd273545fe950801b004203aa885c7ef2aa51286b32875d120e23949db94a1094123ce47988e529ed3e7617e843e9e4b19142ac84fa9cf3032c20381a69cab00f40b74e45ac76199a701c3f12ff935569198cbb80aa211a651c63f0a5e50ba06ac0d52f5931063269458982753540bb4c07aa0a5244bc3482187fa1d74404882097e31934bd04bdd8c9a62b42804ba5abe657f2252c5e1094a05da5b0c1c703860daa5a3c6a332992c360c5880f08360f12581c6cb0e320afcadc4933a64e228496b867d1265260e4c18fa0935739e49348491249526a63f7881e9307380c2488f9c927345fc2488e44892b124488543178d621d22072c095255502fe9728721117e0972037c32d23e50156037893901ca220c52080550ab2035465f80bf167a03340768f62817f24e444180550ab232fc06a9233107a336c03780e50c8e51140bf945d272630bc0cb882d17c2302c9c8875b062e47da02ac939246620f403780e500aa191c4418495017e2cf224aca41130630bc1e684949307329c66d818513061d3cb2c8b9f0fca1cc48574983901e06140d08a410cb65e5c5f0813f01961f947b18d55305d01be072806f2466210441e8647130603943ed97ad127201544d492f1017f4e4c05f49a980aa24e43ed97ad185e0f340729995092b05f49ea8be081ab220c2b586010fca125409f80d50d365f724d3c3cd15fd260ebd0831092730e2402a42e98b2a0c9a072d23310822014300888300de0154089817702aa02fa02ad2331082145c32f92331082015446f8c6b1892053c588817f29963062045cc6b1892053c58840558c0248cc42089a9110614ac41e86470cbe269c2c182e901ca31ac4c1893900aa04fc0454055a4662104441852b18d6197c49c89a900aa022e045939f189124e6619814f16050156300864724662104441852b18d626a403782d12c9e5e8c02a976108aa05540c2841f29fe1d5461e86e52a0624e24d3d2331082269c63540d58c0203524d4c7db2f5a5e4a4d3d233107a2104441855900de31a429582d1142630f462a86e508f211ac5df482382a206c2235c0cf257d0356b27813f00aa11accc9817080df208c06a806f2466210441e89a598d2284c16f8bbe85d70bac5ae49a1aa1a23a2072c65b02fe51740a881b101c620ac072978f2752065a4c1d92b0cb631140a78b0d288a05fca2e81510362532c6099761104e06b45f883170fca63dc6d2482381aa48cc4208517900a31aa174c011134226ac4d289a92f0e63cc4d340d5a46620f406a82e90d1207040e286970a2e4f2c3a482a513050ba6174851780de48cc41e957285d303540379233108220f4300864711064f2ca4185670a2e0ba4bb3808f168e5e844118b3b022a03244028ca3185632ec6448c073302130c23c94ad31a12d1e5bc82dd07122e6a411c2dd100a2f82174d89b05ba0ba44028b468a2f196c0bf945d281e209caa340d580de0b8c1699233107a0e245ee408b9882053c584406f811601bc06a87e53346022c03780d50fca41a44419233107a145c037808b011e52a409b80951e4a022403e92ad02d618043238b611a7e196c31c8823104e4a64a114b618cb621c4c7b983490e30cc482c4517a46620f4045806f01aa0254044807d0c8e065c28b8f2528e9145e3f2869925b266847f78163865e467206ac09500a901be0459233108220f43008647174a01bcba1813f2f5a5f74a838197032a606cc0a869b0306061495683dd2c062d82037cba5011648cc42086010cbe54640379767333e5e4cb0280bf86ea302a037d86b01161f945d281f9246620f444181630cbe160c28285171ea62bd4cca8f051caa0294015804900de217442f887110d2035405e80bf04c2053c3a78a3d0e624732b02d2f10fbe053c64d54ffa9fe2b96bbe883a8a2f1f94834808b0c0248cc4209793107a2e94c3588830b06669469f85172e46144cb0295190c8e6484413880f15c966963f299a3a0d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7256ed3cb171e2e7c30089e131e62e5c3a999770ace2e8ca908b9493ef2e642f78c9907ae2e5c3f287df28fa0d0484249f593ea2df242cc4790a5a0b743ad900910b24dba445c389173d1bb65d1860716f10b3e29f89f683bb4edc47287570a7e222a0d4c8af111a2e143fe841930e61d543768ae101960fbc16781a903ba051c1b946ed88322e14a2e86ec95b70dec5cf49f58b1e2de24f0ca6b00aa2e8c5358b8913c22e145c686472d22520ca2b89f50c8e412c57049f5910614ac5ce89f913ee2e524f0cb8d110614ac3239691290648cc46f865f15ba27844fa8ae115c62b6ca5094f916fe053c5c04adb95b62e2a571c05515c62e424fad45d0872565a4f0c65f13ea50344f04b8d830a191c5c6995f17092e36215903893ef0fcc80b49f593ea053c4fb4add8cbe515c5cd8b8d029e503456e4ae380aa197c5d0940d029e2b8a56dc65f172650340a78adaa09705fc1ee819aa073515c6aa50178eae528406685c094d729ac1c78b9e9d671074c0347f78292032c3fb81aa9d53580cace43c9a65e547a03bc5e708ae14b423c807682f305e41e44b47815e5d12553d039042e405a44dc68d0ffe0c9c1b748518612111a3fbd2d52a991fce20584428ddb0e1c535460d8fee0c8a2e1c02f168d1636200951a8a1b15bc27f44e588ae139226ac04308dd11762b09508889b1a3438643199746107457040738d4612343c2845b32161bb201bcaa7006e09d40398ea48583148c3bd407380e600dc13a811f1d6504ce1a4902c80e72a9c0998073006e09d41608eb685875384ba642c1806e09d4397826132de53fa039c89b006e09d41348aa700e612447528eab3102377a123c5fd279d04263df884e80e700dc13a82691d56042444d8037063209d4130807303a662040ea800b1bbe1a040f98ea7037b08340de407388aa09d4397826100e60b0427e8eb1086e0c2c2ba830c80e7091c13a871704d206fc13082c11d6210dc185830d05863a9c36482bd057e39f40868ddf005e083403942c3858639f41628ebb0db21eacb8481f285871b8422a810d0222377c25d844d1d690b0615d82c305823a9c75d969b1cf9113611096a482431efc8174109806e09d45538109005e3a940908275045e377a090c27504d23aaa084caa7006e09a413a81091d563a943648120821300dc13a82691d56042401b827502420c665538133806e09d4752412184463a9a084c1f9024206f401b827504d22a9c084412183f200dc13a871704d206fc5538247057a0afc03981099bbe3aac1178ea480e71a9c225804b1d52246c48e8921264e19fc42888cd10c65b1c2c69049168e1174039807102960c643f9873109aa17ac099810910ea21dc47281210a1a183422685c29d53012c35386f30de21cc45a388cb11a24c9c43296c7070601ca44dc72f026106f63648491005e1a9c44d81bd0e625a8a08fc261256500de553901904c200dc959904a806f1cbc5539019209e4b7470a8455023e4154a8180371d51079602586c9041a0792a81c3491f714b763979518a09f1cbc8279518a12700f40e9504f954e40647e1c2612c412a9e13782871d51047e130932b2b3e56740fc8029008a00f455395031f8665bc111904f20a23f2484a994d214a604c81d81bf014e112c364804b00e6217499388512d8e047c1aa81db20e9413e13a8fb92096413c8188491329e059c0258c7991a221940394aa783f2098474994ff1d723acc6ef996f04461a9c75b8ea709221b24025816710bf01cc42f8865119a23f422d87310de104c6bb08eaf1d5209cc75c40098ec209840048aa704da04c2004c0090ec2098463c96211f87389413a8e1498f300243b082610d7a2644c528e2a932300f44c84aa78ec240641308275154d28a6c2992d9032d00263b08261001228a413a826d154f40a4c52902e945300243b08261203204c61439051314a415a032c06520320a0c823406584e209b480f403784c2567c440869f0d7a60d2004c2610ec228a4b15800929ce412c098904f0d7a018c44097a31f7205bc82a859b02ce200c55d400984c21d84b1581310d7a28a4a7380632f5e002484b909311023f0c0b78167100600da004c2610ec258ac514961f04c204c4a73806300123f340328fc709221d3c3db84bb1f8a136c63c41318f6208c4bc4406590063f1c3d8874e806f2ab405d89dc8013112c0538271037e00ac1308009210a059ccb7961b215207e41118491207e1b24025807310ba4c9c42881bd03ca047c15d835520ee4b7484640098896029c0df802b00c6166c51a80bb006e23440b78aa700ca04c4004562b8ec228a43f2826132de61ac34f86c32c5660d6130996f00560104c1a81d303f2088cc688275214a4254ca6903b0d92012c379891d12422334431845b017601c2c68d051209e412c818994f09221b24cab562b80c658aac35c26132de018c4409309008a58aeb1582751f720d2482a562b82de60bc8579813212a3f242cd8aba94531d841308a292b3e5ebcbb0962b087a0f74c19c64b31195ebe36082612f0d28a6c35876104c26344514864b2f5e60ccb0f996f0bf6168c50e994d04ea1384825594da14a63de2489094b1a3098405d98d0b0674bd4c1993ceb1a3192c97a88810d864f3cb2785fb155a01a463c586baf5e60d6130983530d5626e8278271210161ae44086b70d7a) (ReplayFast.packedGroup 6 0xe8e6ab8397004a1a64194907902fa068499089bb0d2a0084347801b2cfa097c07881f720ae2e8c7b2904107460af41ed861912be48fc4c44995835e25943029321132a0e5c34a8699004a00844be841304be0c9c6134995907e25f64b689d507fe47624b2c9cb1376259429d81af0c0a65e44838c7f12da5f5c34a86990d1e1a1cb8a496592ca27124bcc6e5136d25de4bb86e50dd625e24bbc9b30dce25da4b2d321035e18144b2884113aa1fbcb6f896c92cb405c34c86870fc2191cab694152b71181699089b5035e06844dd8021003603a4227964f323666844b48445819a3d8a0d7c973035e4c841cb89bb0b26008400d865d02fe4efc9d98605088a0c24075985113ee1054ac2864d12f911169df817f0cba0e5c2c98445132a56143258964932b1054bfa4445888a4efc0bf865d072e164cac28b9b0c76192c3268ab913aa1fbc4cc89c513720fe4b5d497d973626644e289b913aa0fe46514967938a26e465189d48e1345bc8ab827721911816990817f0cba0e5c2c9864727ca56120d7d321072e164c0d786570c8e25cc9f292d4835f25cc990802100364efc9d98605035e1054ba198510e12259421f830301d5259634c86870fc20e5c012832900260f6c984993717251c26343868f0e124c840d78967082a4f8c3028397004a1a649df8329089e004c00d8965012e574c2c384f9142e25f4916924f23ce0e644c283db242125f65b2987712f9259699089670c0a5d0c1cb86950042097c4b249678d2a1a1c3a48c410e952596343868f0e121a643f093212e7e5d3c4c2982e835f1a3c0d786870e12181434c88452e861f84adc41af8c0a5d0c99093bf0cba181488286950d1e1dc41cb80250d320ca40bf80130b261a1c00d87e7108a5614326874912ca0c0cb9681f7035e4c245418237023612d43834965a77e26ec2c28ef912ca259c8514965932a271c5e089648c0b4c849df839700261a54010868f0d0e006c2e693e325421dc40fb80eb1c5a0c0c9688605012608dc422972d26114b462e693e302fe19742c992d09c5b05fc32e85931c5a4b4632595849c5b646c0bf8e2d0d0e1a3c38493bf0d2a21143a48a83b3424b4454153b3a64226d45cf532f872625b24b3c53d0a76259a990c9af07122742973c37d13314b760a89418a5ab05fcac252a9a2523d141369192a4ff05740db517f84ce3afa8aad177235209a490f4f518aea3d42827d71b2b3e5d22825c17d2989405e2fc9742a01319342278453328d3fce20e938702ba555a77cc01b00423be27c5c5e525513dd683d8ff320dd2f0607989bb0d2a0084347801b13ee033c3ae877b01d607dc5e041a382fa068a77cc0eb30a12e4e5c983312c3938b632e85930c9a56125e0cf8b06b23dd25d1d08720ae0e7483c4b8b9716436486282671d952e7e0a8917e973b0644990450f911a256c44488eb0eae0ffcca0850e973720244ea4b99aad242aa40ec8090eae207227cc44f08a6193427c4b978cba062caa34b95819637d25c9d61d065e38b25c8c23332e12e3eb979628971b18bc31485e08d531c54354873325ce5a4a5c5cb8b04f209b48aa4b8b9df2098c7734b89ac76198a5c2cc570eb62f025c1c29926552e06322866e914f1d0cbe742518812229c1284b7fa6464f4a5bed2ab0c06510a5bcc6c12f492b8e38b95a495c3626c75b4add81ee377a56dc6470ce929ae1ed981e93f313540cb450b88f2115c26198bf286a142a4fbc41117c20dec5d549f5810605ba4c0d66508f25562471c4032ff9222e4ab88eb29ed1bb623c85370eae57eca4e449b829e260223bc457236d06a60d48a6a863320f4a8b41a995ba222c5cc86ed170a06a45708b9f08ee238c20b831927722e0a23bc47711162e6424d89f9250a241c9db85530a92153c29e8b9d171e2e245ca966931fa2de43aa8ba307e226a2471c1a928ba2b82376c1a9277e2b820d4c47711162e6424d89f9250a241c63f89f51116238c5c181a913ee2e7a0d4c47711162e6424d89f9250a244c48386ed03522de2471c47711162e6424d89f9250a2dfc4834477893627e44458b99172e16442fe8ae315c22e045c7854932ca241c63f88e517162e0c4718b95328a0334261981908ee32645c283eb07e62df4b918ba291c7222c5cc849b13f22b8c5708b81171e65944838b9715b62e242fe8591171a2e8c93f8b7d02aa238c3fc85fd027e5f725c6c49b13f22b8c570888b17322e045c79965120e31fc5cb85fd15b62e2423e85912e4627d25c5c88b1732126c4fc8ae315c22e045c79965120e239463f85490c7e2e5c56d8b890bfa16440be939d29ae536c5d18b7d172a11f4b914b81972e2b6cc458b8896ff31fcc934ae3a3ee2e5a56dc49b13f2222c5cc9943120e31fc8fb8ae115b6508464c955d16f92b6e5c28b9f027e0df4a0f8b7c89372b6c5be849b28422e5a24dc88b17322b8c5c485ed16fe2e3c2a0845728ee2d0c0978b9f121605bca7688d900c6126c5a04b7f8b322b8c5c4888b17322e7c5bf816f025e04f4a3394f332492dfe047838d16812b8e30180912a162b7656d8b7c934353549d9488b9342222c5c249a18c02268442193a4934318049d2884117462e745cf87ef0ca62b744fc89e10aa21b942f986010cbe220ca068ae1074a053c5c18b8f193215645cb8b950b1611e4a5089a129a52b763008add2826)) (q (ReplayFast.packedGroup 6 0x43caa51d8bb0e915286bdd984c978311440d78bc122661dac294435d86ba4102a4ec6b50d664f3aa4bc37918152ffe5ff853d140951f62f785e51999518e007809aa88b0fec3fb54438bf257d2526ca4d07c62922a20c5fd2be94a5ec5c874e85d3165c1744dc78ab24ef26ded2971b7a371aa1ac6310c3a065aa18c2971279501615b9404a83f12aca444dc19a5e37442cd8dc09a4b18b42c8861d29ce4c0c25484fe8b2707142ca85930e421af434e4031806600c469254158b22173c2e298e730e200fc25f529789b64a5aa09c5190f4e43faa06c2252dd5501636581e091831c64a0087870d8e22ac460875ea8030accb60464f8b2a164432753ef82ee05129f1c6310c3a066a9eec7b30e914f2635282010d921bc29e0c48b013d4ee615b98cea6df1b349b753b38b2a164435987e6a6ef18c430e819ca6df16542c986b12a594d5e3cf933b8e361dd28d3c5950b2e0e9c19351538c5a164430e94f108dd15562e298048783116c1e085549e33099478c4e9784c209a44408e969def469c8a98ee104e63bda8a9c28904ea454a8d3cf0122b609c48d35321a64209e4140826721994c8698e8ed104c63bb298ec26904f63b0a98dc279050235ba988d3052f164f3a96ac2172cfd01be1a3806e818b246c48e932710d2518c00080c49b7b13846de52d18d72658295dc6810d061dca94bc4dd1b814a562a7855318ed493e2c897e4a267006c01080e6a20b1934a7850fba1f6152c2a38a18a1f728542a98c749ffb3ff4797924109ba492228dc6590b9e146c31c4ffd9ffa496426d8f449ffb13642708f369fb702b40734885883e22142124fd58c9a13fa6c9cfdb1b263f541a38ffca193005c00e80e6a1731dcc9c593769fb7364c19f83431fb5429e94a841e8497077c988824a87731c6415f83b8a0a71c6415f80a707735b54988824c876f0ee41db50498056040c038503d8ff24d5a818c35f30910f0eb0299968317062c1e14f8bb12a032cc894f2185b6181c065976a920327dca2e45bb8d421b1c4a089010de10b161f985ba81af0b1406b4ba787d22e9a541c02f2d0126a62a18a82807300e44d44ef980565b8a03bc64100ed19462fa86509d4300e4a4b4e9b8ffa43ea71dc3d72cb538be3539048938f18fc7c549438b2e271a357c0211285117e357845e875b09a41d64e2d852a4cea4e6c9cd035d380eb9381ae99470a5cc594c41ae5206ba5e0d72b035d2e8ea2081ae973f4cb4345936697372d8498d4b978ca663aa5b2c7271e412a0e2f493c0945f14c4b6c48f58a6223d250bc18f2f6d271e2e9977489c719042714943803e54aa43bc38931c921d61f9894288bf00e422f48199032501496b481190ea21dc63f890d2e011f6640887d8937719343258474925f029c6ae47398d461384497878d119e1ce24d4c6af2b9e07321d6c2b101525bba095c3ad02564bb24cfc27b05023a924cdc339067a44ba101c203252e087410d8e3a8407080c10582091ca1262e4c581fd0406082c86f498b9316083c10b9132931742e410e90ba92e758bc7ee496f8a5e28ba4b3c1c5001a0084056815a92cb4274270909092bf3a841988e9a92ab429c4aa87830f0e42924aad0650efe418a4a5c15d2b9924a6178931d03c1243e149959e90ab215481e82b32061215615b82ad20a5201e85a90a30f0242c233bc6851251111606883ef034d06be99081af13a20e3c4b641af936a201c0d781a113a226ec010801b01d225a434c868719321f84b8e84448ca314e44a5458b8bfe4e920d7c1af133e19dc4e28973275a25cc487858b0b9a062c00980250c8e5d0c95d458b92e650044e889730cba44142fc85ff0bc6243c4dd928b07be19444b689bf1332263cad489b713aa162c0a5875d08f221544aa89a8921f25cc32e8151121e257c4b28601275a44124b2c6771389257e4b99445121f25cc33b81af1336191c300867102fe05443008021003606c4075810f29b9214647489550dd919de4b9867710a226d45cf8851835e267c206802100365754075840d27924eb432f89d100261a640128687121e646c192971d326e21444b28309087e0f544af4851881a26ec34a868f296221443bd898b24e5259634a868f30da2112487c90f0b9a5d0a403c1af133d19de0d78973133e26bc40389d12e8617ec33b844f2c9e25941c9896e92cb27444dd87ef0d2a1a643478687136e528cb8a48078cee27442f7865f13761a5434c868f0d0e271c5cb8807142e1fbc4d789bf0c7a5c541f8894f12ce14f44b28968942f19dc4ea49c78cee27544e889bb0fde271c4d78e03131d271e32689b893831d741f8881e8cef19dc32f89bb089e11444dc852f280217342ef94b127ba213c3aa87a70f42536425b89b6936700dc83249958a5e18fc2db85bd0cc6537c9b74989843a085c717497d8dd250c24b2c6950d0e2704b9f8bf10e9519de407865b08a6164c0c295268c33210c2be8676835f06bc4e846059012529224dc7ef0bde2024be843a3882a4fba0d7d321072e06bc30289650746186434c8687202e1f84a428013004a25f424d81450329126e34c86870fc2004c34a802107b609743a899a1261258cc24d497d8c8e210c33a87bd2b71257e9848b928c3327141d1c1af0bde2594302899512fa0e5c012869906524c8434a8021107e41e41d183df0732309c84383db04b9) (q (ReplayFast.packedGroup 6 0x438413990be9b1b435cad382852f29360e2908d81a92a54d42914d11aaf2075a685c451297606ba683cd071b1a342c1388d809a0f34446c1827d1a0d344613382651a213b9677b8ee51dda099c78c4eed9dca45cc13e8eec9dcb09fc14082691dc952ee2b48522a94b095c12c8015003a1a2c34981f3064e0daa06ecb61331e06bc06e5321ab9a0dcc09394fca617074cc6b89f4933f4c2c4cf902904f23ae2985d01b31be3aaa467d321119d457612b975d016206c28a8c5ef0cc53fbe1338feb9fd60cc47f74fed807a08940e94fe7850245427f1cfe31fce0cbc8b34fe386920cc47f14ef186623a7e8ae8ef10502464274cce9904ce09d47f64e999d3209a474f523791021a14c2951df84b2095c341930a9fbb4fc4ca993089d533aa49e74ee1a3be0cc491b4ed584c609e47794da3a976439a467c8cf1b460a1cccc4da39d8a09bc7704d899daa099c8684d719ae236246814b35966a52947ee4d899b1209ec1968da29b130cb46c44d71a9b635866b882811ac1536e19682871b4553669c6958b13155316a628345065a3faaa62d6731fa152ee8af826d1e0d517e8e782871e0d358e1988d62a82b3b5c873826721a54fe6cb1834706923f729f8c6830d0a517c12e53c5844e4c029b7d5e31ce14d863418258a6bf099c75144e38986138a96fc2d12c5a09ec13c8f44a40b429484a848d2139480e7e0832f20dd46761fa843ea2b71b4cb75915a834f0fec0d34aa7954e082c0fe9026a2b70554955870ea1e3202c3e7883aa0934e34b7550219f7e467481090f1001e4d821fac3f522b6102c21b82f71f7e57f48ce90f12092192c5bc519d9f7e659cabd868530ba3fea8adc3f5086e41ee17b8d7aa08b585c91981449a9f05f46a74d7b9f7e35ec7fd892d209135ee6bd8fbf9f7e41b4822833f06864074bc590769f7f0cb4198832b065e421480f978b1f7d411683683411f79408687897ef2091351e07192a48b530efc9af83c487eb0fd46a3843d208a4084824907b0b521f9283dcd47087a57f41fa5049a092407c1a28fbea0930cfc1a08fb6a04310f481050459ff640861468ba49ff74fc41a1833f20593fde31a862331513dd6a0e95fc87eb351c21e82f707ea0a340ca8d6f1aa62d4a6bdcd6f21e24bb400797ee9adf0104c2986852665354e7ba8ff7240a0e6c8224d4f90124f121fac2f71a9e2d4c1fa894b16920fec56c43f5969e0fd45a44d4f9a8e10f46a74d4da1ea35341a38345240624b47fd4d4fa0f60cfc81041a7819605f40d393c332f1353687a832d23a9351e1ed84429297572c0ae81b71296226c9964d3980d2387269ac633105e14a268bc2150436437a309c0cf0c2533d6423867499d30c24c514ce781c26142671c0e1023531f648399649353631c4d44c778ab2191433a48cfa64243848ad826d1e011cde3538b87119e1cda63ac32d066244ba5f3c25b2a6a09640c78638974f0ea4478c8f130890fa61f48ba717ce0fd42008afc97cf2f9c57b4a1784b2285c12d4c7398e6467419690e498e70d1c19890d498e33bd41988f0497875d249a597768317106c0c54b8d8efe35ea5c3c6a7006a116a4d8c9b11c422d7e7ad80fb20c126c64d88b1581fe041c6fa49b19c2e03f47a940dba0c238840808eb4818320ec3d488348063178467e80db0bc204344d88031008605dc9fc40318b220444086862d0c3a13fc018829b26064ba411884be80631874088862d09fe5a3c69d84d3021a03cc0609373162a00c40538d4f1a6a09b4a628b418d4a086493a4b1599d233941a892d119e903060868ce700621874088862d09fe5a3c69d80a709a603cc5a08b5f22a6122c69c804b022203cc6a68d35162a07fc0604b5f80625a3c69d80a709a600449b78d390096353469a8b151a9e07fc24980c1818256648244b4189a62c5469c8031014e030443388a11342354a4d8c5e11362036a58acd3504da0a1c69d968f1aa126c6318861d02220434a5d85912ee6454a4d0c719057e093206dc1110bc2036c6a646ff8d025bda1dcc0a703fe09b41dc40db8bc21bfc67e81110c5a187427d810d097219c406d862d0b22339c6a5848f09b631dc6398c3318ea31c429080e11ab22f0c3aa8b1507de26846a3882d18f9036e2f086ff19fa0444316861d09f6043425c867106060bf46738d4b091e136c63b89b116be2e1c63a8c7101b6148496f969b006e34e46a8820d26de353a37fc5e119fa178437f810d022212e45a0862d0c3a13ec6de8d590f7635346a58ce7060e0c042478b8716be3544a6c8d4f006e4bf41068d388dff178430e81110c5a5e3c5c686ff09fe2d063da8d588dff0c0418392e9021a04445a086ff282a345c69d8ce304ea09b46b746ff8c5a16542c887a50f621ad468b846d08ea1cb400886fe96830c0418392e9021a2d04a6ccce71a6a356410c87bb1a9d345e2c881110c5a187427f94e7060218c42ca9495015a5d749b385210d0611d4ac9800b01e206cc1d487e71b25338e6718d191a0209bc5a08d1d04321eec68b52bd80564af2392c72509fd414601b8eb920a209b481454d78c920db24b2c9651d695356113969aa9a71af414f8880998b09a407d82b1075a228c1794ab9998a2ae42f285eb157d4f1e6c998532ae148167fb906ca2ef48148bb91dc901b202c40693c72bd945de1d09176a98b56b406054a5865e) (ReplayFast.packedGroup 6 0x26a4abf4c51ad6e110a30cc6012a16018c9a2812f14824f2ca4186192a02329c6468cdb288a2dd25ddc3d5081610fa4f5cbbb13d601b45044bbb80d2019c5aa488b91161d643ab8bb691172eec62848519086502240cc40d1f39194e1fe888a8be71d7429980cf2ed1126637285f30aa21fbc40c885108f21bb446c80fb0931183e3f787570ca611e430746538fde194c372885108f25432a4ec7df19c150ee067948a885f10bc0854d0b835e038468589cc8ebf078ca1d875e94ff099c75749fd8b22611cbc285e093df0034a4e42e785ce27f416d82d913dd29f653e845714fd1bb637286ecaa9b59d411e549d899253c2235c53f0dca11aa49ad49d11111bb63ab8795126a23949db86ec94cf01a40358a668b771dfc2dd4a638856298a5c6c6a117194c76140931c9c5f104c9ca4b41805a2d025c3c4e1170d1dae0178e2e8d5f005435747678ece1d8c3b581af0d39506e088941a894b180c25251db8832476a287c8090a1d08b6116985aaa8f0f64c7141ad8cb206b239cc2810e712bd635c978695bb559457a80fb15b95276475948aa46352749184bcd8f0648e2595d2b3209d2bbe5e68aef019e2caaa96c387158d4c4e3b28255262554ae1d49050a917130ca45497d88a2114c4be552786da5132a90c2f90229547e0af81e706e1546e1d3939097532ea457855178bda1992a81c57530f5522e296948aa9ff0fbcc414ccb999606a2a6fd6dd17bd1c8e9c28722a7334adc9cc46678a5e199cade488b8eba222cb3d4667a9be199a09cc1392f014c8e29181ae8bcf4c8c3a5450b8bce14b428554fd870e296a479c75711e553e61f782d3275d2bb616c8aeca9e70fc41f38ae69757181c5d554d987520eac1b754c380be0dcaa58c2d3136552661438eae9f3351dc64846f58dea56fc03a451187e21d744e085112cf532f651f8b3b17be032c66f8cbd0eee03b43ae8f9880bf17849c6805e90e7153c64540d390e6034aa48c2dd275d51163749586a85f1d1cb58542b8e62329a3f5c5370fd5371e3228dc681831ff44078419018150a68358431211d20e63fe841d109e20e2a0bd4b10836177ca4c40738d8e01ca540c37515012f062298bc08eeb1a343ba5387819e59e23bac6930ee94c9603485390215117e22f924088d711e423541b7883a05743fe865b0ad6532ca1781b70c6218dc99293870cda1782a07c63f0bde5f22989c4cb0e594c465e4877724dd4bd60a98176a4871cc40d44cb18d0a1c1a656c17d28892f463c6909a979332c45e88cad0eb22f22665c731199132c66588cca97a31d743ab8bd08d231a4434b8774a42f00f415048e38fea238a406d7b90b091476406851c90331d5c40c446b85be11aa88fc551285516e62a999388b6f5cdc48399230b7216dca144f5187c64afa72bc6210c6613ea640c091248530362c793c332451fae06887ea8e830b94722473b8e761d02044c089046d2e5e7a8889d318125f629481ae834b101c3ac81a48c2346dc2488e568c1f18443074957879a05f49ea494b96e61cc45b448e991d2252c87c82891d9d252e14282871e2d23a679c911f0506485a40ec2ab054262ecc1443c986ce0da41e4460f8c1e530a202d3ad129505963a985670c86505ccbb989930fe05946468ce119b6329c65f8405158e17d440e8c0b0fea2e5a40ec643282e336ccbb8ce13132329c3a98567197e61fc646931311d6255c40e8b3d275a30bca538be0903b1d4c295987f191a190ca0b8cdb0ace32fccbb8ce13132329c98988e911b22b1c4be8b7511d6255c40e97a9185d20761ff881c92fb17d4036897c880b190ca0b816519b665dc6709899194e1d4c2b38cbf30fe3234a798e030bf2164432b940f167a1014605934502aa542cbb3931100f2044cc2d8b7529b207cc4c546058c0a330c3ad8be48c0b1d64b734165b0fe190ca0b85f9313265dc3a9852b0ace1814c278164972f052c5cb4a2fac064c44bf792f48c0b190ca0b99770ea6159c295989930fe181466f8c8b194a32f43f7880908f2130ca61875d17bd1816c3f989929e6190ca0b99771c061d4c2b385f90cbe18145178ca9181a2b2c8fb814f167d3036cbb989930fe17e43218753282e159c70194f30c0a28bc654865f029e303459f4a2f871e28ba302c7530ace14accbb989930fe197c6488c7b19021d5c302895711d60decadd8bfb019259740a78b1c945f1b942f983a52922503c5578a2f156d53ce3448d69178552465918a2f165905966188c1d185a308c61087ef0be61b94428952108f22e5c46c816515154fce2fc981531762f0a606d3bf27e60de460653f386f6303a28dc05b0b9e18e428d93f288bf524422f54db9316080c01e9334a9771504b3050f78076045a876cd8d03510cd6344869b0fc607040e3833494c721dc1c3838514c5435686a80e10ad2046c18392a102ba054477b50d581c215a4184811a9def21dc94047098c460f1a131c7091dee09ac1314ef79dee43da037d0d51d8e09ec03750d5865a0cc4b184c7598ea43cc1a391fa9d8f3b1c86a828121d91136342844ca2e75b24b748114a2b3012c36495c2a1c317242e586de9a17114c68550d78c3e188c05a50cda2b23bfc13891a4a17f099c13e91709e3308541078e569def1c2413290dc84c745bc13191a29ddb11442298521035d363686b8d8d1dda099413f90cc9ddb)))) (q (q (ReplayFast.packedGroup 6 0x195cb8998850b8a172c2e6981d06e61c8c498495db0122b1a276c8df0c8e195c300888328ba63bc0b794e102ee5c4c0c8813d0ba606bcb8a92e509da1324609933103822b74467895cae2b18e4c2b84730bce1402940d87d250128461c78a10ada75574af4558599b630bc5208b3d2b0a3382519ca3314892b7e84595e915bd194e4048652acb35c546364499901212625c2c88b17094176318937097ef417475881011c390fb61f696d317ed21d643a8c6eab0f0ffcb2c4bcb8b222f2a287c17d0a1e06aa43ad58716210fb643a83ec9673337461583ff16715cbe2b9811c96f72a2c1ff8a5c88d72a442358a6c95bf2b7c5bd8ba095ef0b94b9743ed87da2bdab9bc3e315e55cbe03489e0958705742104a5994b22b0ab96c817108d5caeb8d842b11ce35521eec26107b92aae1c48ac694b329640a78aaa97f72fec5fe98f318015ca69d3837518115c9e59d814f19495c76557814f14b920de5628a8b14ba277c55b817d106d418e3cd8eec91cf239c4218c6b11ce210cb8e88830c0215c4a6e9062ae3b210c473979889cb19042725063a0c62c42b2cc3fd15d1418e32f98c8a0030324c944b459c2e417c248906291cf191c1c4883d10863384b8d8883207218042b8857d0aca32346538a41197e11e45a28b3d02fe5394b2c80c9199a522c80088e6ae370e24a964b4587e62d140a381769d07040c74157159626053c62555bdab7a293ab88c39315955c2632392830b9a19c254fc39313bd149e54f8526ae07284461d8545188d2a7e29285c90c3e19c250ed7111779276e5838b130eba2ba2035c9db00ce01ac54f49db943a01b44ee49d793b6275ab7dca6716c52d06b818e8f02063e92016c02d0432124cb7d8b40ae0703f407a8f349d035c0c77480fd1d015c0e07a81031ef1481e39082912dc61d2a730ce61240d5c0614a9810add31a04b7456f792de28dab74c68b0ea159f60529628905f196c417967cacd704a41905207a422397c2489206aaab00f4999532384ce3c52931c64d24c53f3e0ab8fcea2e311442299322a2a70054aaa449f895e00fc38591532cd6127a6b3cd671b1609e468741758ba605d287cd0f91e2e09b48b8516ba1ea45ac1368f10adcf019475756e5850e3c727aacf551c355b8e34086832e0607cab6ec26104b529863d18a608bb7177c2ed56d98d9200140f15673ace6416a60fc491183e170ab6ac48b0b1129863668a609eab3abc07a8f54ad0b03ecb42531f8f064c7a947c051251d55e601e97ee83ab012cb3d41d383aa074c3419578a66f188499b54b78c4252daa7dc62329f55b06afe96c0ad8f19345f896c1a3ae1de287dc55121f54bde361804526660bec9844b8da5ee2e32730ce612412124c72e4e61891a123c7304e31a1f20884718438b90ee298c1c58a94ad7f635c0ca56bba49e1fa2b5bc2871e215ad6419995532d1531e7c58af08e4f1c9ca6356b18bf228bab52cca7191a33342858cbe8ff7029407a87faad47138422d56958d921bba9c5c6cd27155a4e00a800d01395a06aca8778acff098412c46af8d5e231412f567d876e2d929cfc65d273d4ee6a3992a0837351cc0dc44a3894612cc2f042c1aa861c9c9a782c08ebf493c3f240c7929a0dc2061c6cb0ebd000e0618003018d4cc607493b9266159ee0158070acf303342855675820a3882b39d6731bce03dc6ff567381f6040474256698cb2144c1db9654accb06040a253b980ae03a2581c8a116054c7e9dc82b7263d160e2458582acc30adcb5a4471891611c2b2ec0f301cd4d4e1369352acb74d4cad681ccac771c6c3cf8291127a2f9c40792bb0e9558cead69692ac5f4d4cad6968aa6a700cc9a9562b8cf6569215ac0f70569512625a9448ac5300b4b6d8b40a99f2284a0054498f465122448c6a50d924f2448d891d264e22440f1800124e94a563ce94ce9437286c513c549252925be4b78a26ac3b0ab436486f111fa227ab02c6d3044e4cb2afdc77f2d7d57d6117889cabbf08049e495df2edd57b614680ad1291264635e829b132135760528d5cab8700d408284db2a5354a40634d5d81f2570a22dc0351aba116aaf1c10309b65a52aeac2612ff551263668233289132e6ad382a0943732e42a38a1aaba7187cc5655c3891a570aae7c1130b11570e26d86a32d291fee35084e10ff553f6130874e9973289c2a68a1497b70294b7244d1901e1342598c38929f92a061c38a8094c3146495c4a0b96624862394c7292ca91d6e2a18a248eaf1d6c3ac87568eb732e43ad8bda93f72764546806b14c1278e4f189fb0196034450549e393c62c1c0678ae8ab7f053c51255bd951e053c54a49db93ba053c4ed55bb84da3c72ad3c7212b334d3c45f825eab174e1431c46e78dce0fd2ac3c3ff07e6305299cd5871951490e9a793389553334c9218ca094af2aa452b814f157d561e61083ff16455616172947587fe51d29bcc68526f120563948814aadb415483482671d7955ae01b8fc8aad300dc841501f84f2407aa4cd0832932407a188c26106212f2ec5d85e68eaf1d5c5e55093a126074c020816e99d733ac02f52ff84c24bfa469c68511a528ce519860f143d559658e860f165955765628731155d5566ab58ac6aaaf3b4419d8f0aaa1b31a43988c48a1fb43f478d826d22e9540624e8508a5ff3b24ad198bb25fd511699982aa9353) (ReplayFast.packedGroup 6 0x5cc33a855907ae521494e81b301162b1a0d9c173290a01449d285cd2c2e0f6c1eb849903660144b0b87e5079642dc97881a905ca556c16783ff0a150b3e1c78c2e83670f2c0bf81b307be27dc16f955a83bb0e3c66d417383ba05cc50941dd82e62a7c52041b78fd652b4a99417380a24a740b981b7151a2a543078adb0ab211aa0dbc1730c1e07740db83f90efa0f2c41b8051271265aa0dbc05115b606dccb541dd8c1e05cc0ee82cf07f22ada167c2ed0a7e014494e8a110dda0b3c56546ed94be1bb452d4a1195460b3c52841dd8c1e05cc0288adb274a05fc2ac85cd03662adc1e583df05da10d41ef88c303ba2b2a307c17300a22b6c2b88ac482e705cc1c38051253a183c03483f914221f94bc98e7b22a65a844f18fb48c1f014494e860e82e701449d285f902e60e1c51e80690fca5e4c73d4a3d80a20e1c94e8c3c94230144b0b46199f6a03dc8e9460f871e30ea1f6cafb07d9142e1c78ce089332004ac043f980a231da045cacb15162b1424c8aa080ab323465f86511679014602a80510c3229a454b88830afa32ea02aca690c32014402a8a110c1e28444418a9d0c3201441fc865f1aaa40e42b2808b00c653940648c5d187a31542858c4894232a74534861900a20fe432f95bd147a284254eca6900a2186454e805580aa2a5a54eca1114d21864028857111062a5a0b9c64711be05ca534c0510c320e3c6354723a89e1c8c31a800b220929661c38a33ae3a2b1a30cc3870c32015455543d987b206a230cc051108e186402883f9107a28cc30088832072183cc48941f19521f946488ccf08ae527484b4a3d8c8e515c0b94a338c3220f4b888ce09423014442346198c320144b9646198c320e242be88832a591c8ea27863528aa00448824619902e014442386192e36220c1c4881707f2018ca2b85710aca183c59e8a41191a329c65f967919991866b8d88170712014442394e50192220c1fc806328ae15c42b296a50c1f220c300864700a20fe4bd6964f25a612acc4494708bd327a45998b1d16462cb42f480bb09c9143e1f994f2845b233c0d4417382fe05cc00d947882e705fca3c91530016006402793b880a310e4420884307ae014466d984b19be30b466d865f0c02220ca2e9727167615ccb8983ff197901461ed83d71086210421e843907f2014467081a902e60e3c565417399c2197c441945d01aa2cfc66787e5029e52741bd8ca9181e15cc46f934502aa2914648813705ca1b94ae6822d238d035606a8cd080a310e41fc805129060594307850f0c322a741eb838f02e518661ed81a907f20144421843d011e4f2c98584e9133d143e1ed81a907f210e4028860f02ca520c07983d71086210421e83cb185e32346668b3d02fa0ffca1c8c0b0c322b1c0a4850f09d25224653942b2af9143e61783ff2906323432385730e46046c65f80c90a6e143a307d851021e5c22028c3db07ae210c420843d08720fe432f83cb0352183c5198051147a24c69df983680a3191c32b88df00a224c45088c25157a5f7c5994931871e16644984a33958e0de460593bf2b09183e21c865f28ba2964519860f19a2326c0a78b328c1f220c295860111be0354b898c830c1e32ba519ca59110614ac21c945d07b606a41eb8841087a0fe432f85990fca28cc5348095071a2da40a78ad894d31f7c2f48af7029e29a46104af796465ce458e4a69829e0e943728c7a9467180446f971314660b943ef91ab2aca0ffc60e860f1845296621c945d07b606a41eb843d07f20f2c6178a41167a0b941ff817d2872302ca10934502aa1f9409b95cd23563fb41a390d8942317e45958a1080a3191c0bf928300a251e2508d2d30b22027c04c94cd00a248c24f0c38f188d27666378c5d187a31544798c4891cf28444ec44ed80123ae21fcd72b07f213b44738d552f3113b61fc972b18d50fe6473865f08720f5c21e884107b613b40b2972f09d20fe44f08a58948f053c65449e1ae5e197c4f093d115be28f61c7971c93c35cbca418a4687f3338466d972f29060fe49e88adf158e323465381a9185e333459e873108ae0ffcc0984d524510fe61fc87f1a92e2b1a1fcd72f0fca18043f88ca7035230bc605873107f23b82276c3db108210f41eb843911ce197c27684e9147a278452cd7b127a22b7c1c78a589487297c0a78ab093c30e3c32f8a430916278453493d115be5c72534d80928ba29a4502c37b140929a6af48bf70e624ce2521ca43301263bc523c37b17f5290e32f93d115be275cb698a69148d28f64738cdb11ce13b427483db087a28f424589e1285657a45204a3d91ce10e41eb843d10820f6c27684e9147a290c473843907ae10f442083db09da13a451e83cb292e4f4457b4a3d947a2b1c56fc6012a1528f6563945d1482329c0d4873115bd13b61ed8841087a0f5c21c88e709da0e3c21c933127a2239c1eb843d10820f6c27688df174228f46448b391a712e8621c933127a2239c1eb843d10820f6c27688df0796290c57bca4115ee2cf2521ca43191e2e8403482e51c2d2bdeb8a806915ee51d460d57159c3a385c1ff994aa663239c21c83d7087a21041ed84ed071e239c21c83d7087a21041ed949709db13b446f89310bf25c4c5638ac513be2b2c5508a8b0933126455b493191be25749e88ac7153a2b14565817395422a2c0b98a5c8e47)) (q (ReplayFast.packedGroup 6 0x447c59e50fb9862281c6168c2f1762447c60e50d9a486097a825d5712722364a81cc07d25e9085689182151ce51fce1ea87f29fef0144bcf4fed87aa5f34c1d4c5198a210fa7b1c051087e112442084289dc3203c0c683c49dab17242ee81769d2f18fc31e8c9a947328e4adf89e49b8b0f6cbaa4da393be2b2c5638a8b15822abc3f7940e980b30141bc8ac09a7315ec9624467827e119c69c4d898e8a63645ee4ca5af6632926b6cb37029e328269ccd6d25592d460fc8b5099c7021c08a811d0ac65c5a521ca431591332e32383d52bf932f627982aa8b53063c00e85a89977485cc9e4cb183e207bc3469350995f2cdc650814f19a932b6aee993d00820a82647ca452e0a280263ec60718f932261ea8194990714ac08e4c77b25e2b1a62dcce117c2336c60587f52a79273689989cc98770c94ab84c33b0aa5fca611c5f102924fb4af24bfb8c0e2ec25edc32f20392d463758b5097570a048d14ba1802e518a5c4c665120e31fc5c49549321d2e265d58c0e970b0bfc2204b69aa6229e25b0c3471f6d2a7e19890789413229c5048a9e8e83154c3a04b39953a1214a1b4b2b909a4972590c7592b1d2bee917839b23112bdeb139078958741e41ac904090ab21549eb489b8efe46f2208d97b022910166f982211e7d06269a7863881bb1044ae58b612eae054496e818901ba101444d817702de0104181981d0482111c08e83270f7232c2555ce2b20d6040475f4a9f83a21a722d4c2530b512a762c894d6859b15241664173a53e05ca54ac77d17090816102931e871707e41c5489184022242497c48f2bc514b6140892e836714b40d94a8db2d64a02534c0f321f5297e32196b094a300ac5ed4a3d8d4257ea508c15f31c12826409931293f3014442749f780a20652037c2d100dd276632193f293af08348ac4179902605e2498d15b2e0d24be74b931c8ccf09d449745d58c7e199a28dc5d50a3523ee0fc94da81bb104406e48f7841a4af2479c29b1fed1cde270873691c356846c448c18566230246ec6432885181630294df19bd06de06881b68bd70fcc2f548db8a822822162c3f30589230e2b48ce2915f152424d485b84c20f0cc21899e906f10f41e147eb84c2190449e86eda5be517cb1646419b463b54a0a43e787ce561a307cef3050e434a2f5c435058b230c1628c7f276e182c30497348bd34a8456198508313062468594108b170fbca4844e78c9a549a271c41d28b911ae9ea860b275d0b3631f80bb171109162a78549186505ceb12915d0bbe5ad2045c41d24fd01de82b843d2085015601b90b080a3139c1ed81a909c60b3427383db00aa022c3a7817332ee1f941eb80510b1648cc23582450bd22b1455b8aa1157a01dc56345e980a205cc27383db32ee1f9404580550e9e0b34271846b0bd6336ca159270848b4e9432386572e3e281c51f85e914021cc412291908bd7022c02884e70b162b6c32f817332ee4f9429582cd09c6053c59989e9163a2cec59e971f0dca04d4a238b2c88d765dc91999952ab265dc40087312e3e2b6c295858b0bd63234666846b197d17ae9f29977317a4bc2271c2cd02e6139c02a808b00a24f941eb858b246632945918aaf18f6308451581492e3e325c8258bc6859b138c05d805109ce05cc045858b15b614accbb93e50cbe0b340a792f116662c7459d873128f5138e02884e707ae05cc04580550b164f9491984e28bd317144a49969259d138e6528bc716462abc63d8cad1841022e27383db035201440b9943f2466022c2f48173063250fc27393e500a265dc2c5923300aa138c0b984e732ee197c0a782cc8bd301449198055155e01540b984e727ca17a402a817309ce4f94a1f831932ee326c07687e5059a3e2c3ef8f628bd30e3c59040778dca01da2dfc14f1569139e2738c6b09ce0144919952c89cf0144919982489cb0e2494044979e0e125c8e744e394ba27a458e8b3d00d217a20d9c4570c8206ca24ccdc51ba6138468e449789c246da1fcc2011c7d06ce23c88dc82e7014402a81b302e6585cb8f94032906338424b83f91999125e9198ac687f3329c09a8cbf191a23cc66d417382e629040d9c3f9036511ae09a84e287f30144b0b83db246605cc02a83f928065c7c274846b1936332c988446bac2e1f940d4838f0fbe557493843f98fca665485b41b383660144919817300aa197c40289d70726284a0d9c17f0c8e01449d281b3032e04bcb8f94030bfe17e402a838913b231a20d9c051274a05fc2ff80550c8e17e44fc81730fca6654c50924c82e70144b0b81b302e60b36028923300aa329c0288ac7199a191c2c583db026a17ac33a8c8d035255fc295806908ae02ec47b84e511c232fc27385652856336a0d9c1b300a248ca0d9c1b30cbe053c0b989312fa906ce02a8ca9036601540b983d7155e5f7c61041b382e61f9402881b325b642da0d9c051274a17341ed83d701e6015494192a1086e5d743b081a882e7014491980512c2e5c6cc128a9500a2162c61d806901e60154b818c4718b617ac22b81352afe23dc47d88db10b6125c2df93fe80ab01449198051297e0154045c9df071e290202ac64500a205cc33a855907b60f5c94e808b00aa4f945508a5d156e2b1c0d48a8b019a0dec54398ff0eaa4b5c47788af059a29e202ad3e500a2585c1c78ccd026a0152045c64500a2) (q (ReplayFast.packedGroup 6 0x335459e943d0cc6241c63f81ab029a302a050c06b05fa10fc22488451056104c32d82472fb2185405082df2896565417f40a180d60bf421f8ce3089220ac209865b30825f642c8998b01410b7e9f1944b02460bda0b2c2df024b01acbec82fd308211244208e030c8e066c31a8637072a0494a418165048e0514020803b2ea25cbc208982704810e56323860127ee64821bfc1af0ac63bb219ac44f27b206ba050c13b0bf64d54ba185092f365a5c050811485bf01ac17e843f0892211420982df306d0bfe04998d285ef65ec208811b0946592a16fc06b05fa10fc224884508265f6409f82df06f6300216fc06b2fb20bf421f8449108a104c123812f05be023c08e852b28ce571a16fc12f05fe65ec6b6811b0a56519a123c06b05fa5decc1d40cf819e286c50c875b146d069e35396a2829717f444e96032fde091a067ca27066901ae0a581a70c2e0f6c5358647277e01ac59e80cf2d222c741ef837e819f052c9df806b034e29ac30b82f716462cec59f8af10eb227a416f8b3d165a03b43bb80cf11ea1b9c7c442f795e22cfc46f8bf1163a0ff457f406b80d60f6c0d38a6b0296185c44393bf139a0e5417b87f2872b197c30b82b914d62eec1ca8be119b6353c617439587b610fc1ef8bbb0cbe185c15c8a6b277e5c9c0a787ef178e308488f880918f660f42dc971c8573291c670406b834e2fc446f8a6b0296185c44393bf05720fd42db87f7072a2b1c0358c8d185e17d42204395872a2a8453c8ac516f6447a3fbcacb072a338215cc3db034e23240bd819517e2237c535814b0c2e221c9df89cd087e0ae41ef90fb115e1fdc66d97df15891fde46a8ac717c21fdc64648d590121fbc46a96df14f123563f7911f307a2a82457cacb19be2f943fb8c90910f197c5208a01147e29140a784071456237c5f88a1f2de243ea43fd89732511fce6658d7a8c2f104c7fb45b787b6069c464818117e2237c17b85b7029516e61ed864723ae29ac6e2934524f24da409b93a931261a240e288d48b6f37140aa923315be5ef421d95cc8573191c8eb82ff3082180481c93a8834f0ae40a593bf034e2cf2220c149110d0ae615c81a719a90cd65348c850a8a327215cc1a714820ae419a8c2f273a16dc1ff863f19b616d4653997f197d0cd65f88ca718fa2f8215cc335034e33840a5841314820f6c5c28cdb24fa242c43f82b8866b069c0a58335102e0f6c563942118a250f4205939d185d0cd60d3814b07b62b1c6709421082610fc3f282f71ff635ec146983085ff19344648195191218c431586370086010465c8bdc857317c40a483db032a509c8ce41a782964efc1ed85b9034e35b42f78ca505fe110421f93fd07be185ca1082b91d2e0cd43f98b23167e2bc44578afe8fe7199448387f3273a2fea3f9cca917ca52046184335940228ac5228a1f066a281a30bc7f31b46185c483996519524764591461798fe4edc9d891d932110ae61ed85b9034e329417f814b27fa0ae219ac54109350ae693c8d7a834f16e40a583db277e19345f888c923ae0654318862b0c6a0cd430b81a705fe11043a2997f201210fc224984105562f7427f82a72d520f7c02093030b4614ac12f83c9270a031c3f682b9166e30a456096df19b10ae607685ef0fe619a415c890715e251ac5e747f393d2323c4ef41a799a628fc645854f034d185e1ed814b277e16e419a88c90c6a2fc46e29421220a14ac30b81a799a62cec51f8bdf034e30b219ac8c90c6a18ac32691d717e24f346698b3b147e272c5ef8c2d066a54c4a9f8cc88c2f0bfc50245b98efa16e4422814b0fe60f6c63b45b982960f6c209837f871a467219ac1950b5a11846b48bdd13e21fe4afb414b8b720f6c32395970296302c19a85b90296197c1bf8c0f15f2053cbef8bfd17e22fa21bfc3db10820e545ff433582960f6c2dc864723ae302c4cc8997150e37143008335275240e41c68b4e866b59dc0a98334829716e40a5864728b1052e2dc8a6b11e6052c6688a41167a0dfc4208ce10fea2f8462d8617293533461c188f387b616e432391d714d60dec4e789d119b62b1c6e28601110623cc609852b19a2329c0318ccd20f64da40a99039191a59dc5ba86e9025e4e8283dd3a906690dfe1ed837f17fd321e643957e9ec740e46bd4335aeda0cd495648f387b616e40ca813f0fca0f6c4648bf11ec60bdc479504b8aa62c827f6c5490a9e2fe263bd07b08912ffe1fa84488b7316e43f885b9306d2e2617f97f8929f60dc63b8b3c91e723cc82545b987b62e247f682f70892456c2dc884522b20f6c6e282f722b6281421f83df129e3a5ca3e8ce1148230bc6058ca70fea5f22502c8c90e8a4024c2092ad17ba0aac9b49302929f17bc8ad83db05ee10fc1ef95a9140a0dec6078be91802202431e894f2f922ffccbf8bfc983b309461097c71839456e1ed97c08b7316e48acd5c719a916e6cc383db1fda0bdc224883f22b250f459e8a4118162f842dc8cdaa2b30f6c0ca812f06f63004c8a89449fdb0f6c5c48d7a9913193446491d7327a18d412f8721320a51125c4cbf119325d5c64482f71fda32bc74b915928fa2e2457c837b167945665028a4099130f6c8ac82ff19122114810844299130fd417f818507b65d2c407840f19620f14644828d24ee19dc553515987b6408421f4b1d93d22cfc58e8b3b15e2) (ReplayFast.packedGroup 6 0xb6c1bf852922e22ddca5e87ab08ee26da1bfc2d7138a26fc4e8845b100a25a494289090dee0b544dc854905b61d040648e4533422714391859d09c20dfa22dc45b0eaa27144e885ef05aa26fc4e589b92c1a151c16e890d127663343ca85b112fe1b844db973d295625b222dc9c513a217bc3a082d71dda25f42958663120e4edc4e5910b13aa2014899883925cd0b5622d898f05ae06bc22793d932fe06a427c82d505a6258227cc1af08b6156c27c99a10e45116e34a86872e7e1d2c26981af089e4f643ef99a113a21a6434387e10d1e1c1c16b884f24d63d244bb81f91396113c92686a304c21b944d1896308b600e417680a7225e474c14691948e8318f44df472385ae1a6434387e10e461d6c8e9472390921ecc620437f85ae1a6434387e124e2473442487bf18810b5e4e282d7137e274403581af0d2a1a1c1bf875113721c8c2b097c7136d1c8e03581af089e114c2288eed1b063ff43d4872286ff06bc22784530ab60cd632684fa85af0b5c4ea89bf13a201ac0d481af0d2a1a1c422874b13961d0419a89690aa62d0c486893b10fa13e42ab89b70dca55444c7433593961a54343874b035e113c19a8985137249242a3845706fe49623a0c6950d0e1d2c0d7844f2e7e26144dc924901763ff422b896906ff158c4db42d7937e18f4a3e806b03521a5434387f10e960b5c4b4874101765cfc4dc42d79396274419a898f130a26e416b98f92c1a151c4db890d06fe24ec46b4741937e1fc44e5806b0d2a1a1c3a5863d13a206a40d7896905ca154c5a1890d127621f427c8557136e16c43aa897d01921d0243ec06b03521a54343874b0d321f844c28f431006641a3f8c81700d606a40d7844f08a611443f898fb11f220fc4dc8969136e02ecaaf46198c323d22420c25f055120660bf86e68fef0f7c41a87fd07d11fce035899f03511fc60d784512a8227523f6c48d1cd11f7e0d7844f08a61934abb475b8f6e1e7c776472380d606a400986872612233a373c05129810a9e77282a70351108e0d7844f08a63c921f6c42310960fb484745098a1245548af8273239d185e1958331210918568238a7f20b50aa61548b8f035117d62fa8ae717660fcc5d745f58bea0fbcb5c45f596020fc457e43e587ca5cda2f1c19f180d16e62f7973a8b6f19342ba8ce913de01e49d487228a23222444688eb12b614422cfd9191091146e94885c08a17191c028945287eb0b441fa83fc8a134554132827f2325128e105969488f7146c055805b01cd110609f95c883ff39cc0ff9148885335e46e7821919f110563ff868d06e60dc41d39852882766148e892690f224972208c40d2372470c3c091c4881b10343c587852395103644d91ba87fb49443c4878f24c10fd63c3879124ad0f6e6f98ed704323cfa1eacd851af10e961d2828505063ae21d2cea5051240a21cacec3042e3baa17fd17f20ad0bf614491ce85ef3aac75782771d49080e1a390b682f762d43588c8082d34acc754412580ca58e4b7340a1a05e42c41438ebe810f5bec4f9406b824a01ac05082fd010e0f6cbec984102d243549df81af29d630120b4c06b01420f6c0b48087024a32ba0b4c47b1191021e101808702f605a49df824792ba0e3ca4b416987b6028403597e107be5f6409795d305fa112441f82470a1605a416fc38f167905a60b491d90c7618fca818ca6848f01acbec812f05fa0f6cc2080a1089220fc563896d1596297454585ef2f960e944a986e10dee4d941bd8abd150e662c09d84c12bd65e9a0bdc3db014201ac17e8449107e080c04397a902f6253a101c087014201ac17e94ed011e66441ed8449136a62bc9c987b90f6608fcba78059015a4ea2043c125010d06ae0aa932106d5049653580a0810f0494050806b07b62e2404382fd1b1232ba0bdc3d503550496050806b05fa05ec1ed97d904062eeccbd8d390249021e03582fd07b6610405097e12fb210346858086840701ac05083db20425f820bdc3db00d6028417e8b89087e05ecbec89b5027e6104a758429048e080a0bdc06b05fa10fc1ef80a12fd22e245cb86150816055416f97d9136a04fcc20997b025e104496293f702da14ac2b487b30c3618741e497511ade0dc43f6817b199a3a5c2f795d918390b7e0aa806b05fa10fc20583df01425fa45c48b970c2a16642f2863d2fb226d4c20812f082265ec9fb816d258a186c30e852b0f6641245a19751121235bc37b83710b3e1fb416f95d92b190b7e2cc817a840701ac17e80a12fd25f64baa89b5026e61048b9993d04a6504408e87b904062dba123c06b05fa10fc0508b8908525fa4bec9755136a04dcc209173327a04bc1299411023a14ac3dc8b430406242437b95890fbe2dd20d5c81900d502861ed806b05fa02847ce8415089205fc0cd8647108905ee6548f99199d021ea7592c109825654208964b32f6021c9dc4125824a10420b4c5f110fa57940a48169120e018c63f9001022905960d298da829b003c0128127018d0496b498cbb04be1c84341955505550286092816500d60bf421f8449108a104c3f880a100d60bf421f8449108a104c0b298412fb25d544da8137029a05ec0479393023a53d42bf417b98160ddc5ba414d80d65f6417e843f089221142098247027e26d4baa816507be61043268c891192475c9fb939302f6304c64180c90bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x372116c2872c6106ae03581f90612424ca5740dd80420c240fc806b21261fac9fe81ab28421f94bfb80dd0352046c5cf847717164bc41c68c2f07fe3382010c02104591c36c8a8c0a845b0c240fc806b212608b2010c3d7004107d6340868304ba00540fa422d92e65fa2010c02103f20c248b9402180d607e48498309131650cc03581f92126007cbc18259045a1ac43868a3b2f5a0082116c30900d608b23f5c97500d606a420587ea92eb10e44b9c06b0352568c76487210f6662da4b8c051109525be1bb838d17e51c2e245870a92db0f9ca498b1292d330e461b8c4f0a6e3182099c969068a04ca4b5c96b068a2f6a4b5cfbd065a3eda4b4cb611f9921de43b8a6316b5258e08296f492c3439c196919e92bb25746b18d7292bb0cb41a38da492b735e41968daa92a735e41a38dd8929f44741a3925e924f439c1a391d28407080c817483791f601ac0d48927106e1c1a493c06b26f213a432683d7145223ec1ae81a929a65eec47cd56d1fc60d2447c48fb87ae50c247ac32d068e3c32383c3d70e0d23ae6bc8d1f04f23662383c06b0e0e0d743f581a88e0f0d74716806b03520bfe17f906a87ab34ec6cb82671a390d7603598b526f213a421e843707aa5fac47d8e2d2c361af4a6982232e42249c38f83d70e0e23d41b588eb211e0d7483c48fb80d64de41ea97eb0b6710f463a93f907ae614a1eac06b26f213a432483d5300216cc3a592b30e4201da1eac4e90c9210f403593790352534c47d83d50b4a0f5cc298c7487ab62ec5e5874b0e420f5247dd4d3194601de21e82d100d606a475f902f04da01da2d9c6492bee16ca47ccfef12bd23d632688f385d2562a475c64d1a7618e45ce92d91fc523861a3832d22cd235e03583c30351235686782831ddd22be457826b2b7522be88082711dad222644491011dae0a24894488991125b9490f4889850a222244dc3a52eb60492444c2831e890e961d29498910f41fc1448eb490fb20e4134827518e11fc603591de89d31a6c03583d723be01ac0d4803709d114b63f88839065e14b47f048399fce3b8a3f8ce9904d209d41978ef48fc3124447b44e989d242c41eb806b0d3613a40d4843d0fc2567cace92e3001a606c12e875b8fe20cbc3ad47e18fc213a4c1583491f911d063a08349065e47ca3f0c43d07ae1a6c274806b035248dc3f087f38fe20cc48e68f4304ce46423f8d19b1e16099c8b247e18d3601ac1eb91de8fbf4d9c9c94795a0220cbc8fa475b9d323f923a0d00f06623fd2391cec7233609e47854687ab8a3a52143c687050e473413c86868e0f186c31581968dcb2e746b08d028d3713a40d746999abe4c6c680469584f20a1c8e6833b23351a3e3439557067609ec77a46879e8609ec782406f80de31ca2d8d0eb0662446a29ed4d31caa5fea27cc5b109f21a1c299853d19391a1eb7b85b1945a16c429d853f144916c65168a230b3b154c64944f9996625bc2a48c9488ef2384ad990e488b701540d441c7806e427200fc01f038e26b2228d05107861ed4227d057205e09b475f41c788a21a6c22781c70c9651020e3c69b03821a240e387e91725113e227812f027e26f4a0389ce88a72fc40d44451870e25aa227c9c300a21a6c0e08689038e1f8cab844238f6e0aa2207c64707430144afe437f933625ca1abc1c50382610422742a3854643b200fc0130d2e008c1ab837f0022007c344869b08722e6c21e806b0382070c1d0874b0f5a08e447d897b06f625d21d0c35706fe10f41d0437f86fe01ac0d481c5038219021d0c06b035207140e088ce86ff004c1ab869b0d2e008c008801f0d1210dc5cd89970386071c561435780d606a40e281c7081e0efc229869703821a24228835706fe0e848bb90e904de4c348bd4357802607140e383bf0d361a5c0e080230022007c34484231a9a2e6c1ab899288a70f444ce440f881e11460e281c100d6113ead181a8881f114403581a90d36070434481c70876113cab883d10fd2270c4ce8c991c76103c205896b12e2274c949899688a31a6c0e08689038e1144ab887e90876585a228c06b03521a5c0e281c10d1236343a594850ea1113e0e081c722020cb48ee4423838a071c1df81c323aa45844c3913687430dfc03581a907a207140e383bf03820e846a6437f80d606a41e881c50382071c8b0832d21850b5e340960085ab004c0e2954e81330a0c8654025802601443738195027a4ab2010c01300d65ba42db98b4803708fcc9882368027274404c844f002626bcb27932e8027004c04c90171389004e04c97430bf601ac4db8013297626e491f994312d1004e04c97430bf626dc227964f12da01ac0d489d100261a5401280210d1e1a1c00d890705aa26649df976505ae275412d8bc1006e272c3a587072fc50b5e9db89d11036263a16ac099089e593c4b6838313a106be03581a90fe610f40504099835e0b5416b971f2466004c00d864730ce0264343868f06fe1c1c4e5842308a2114c0348e7312f22742229c2d7035e0b543239867136d114616b82d5246625b2211c1af05aa0b5cb8f896886ff06bc16a856515b60b5e16a81af05ae0dfc2b2906286ff0b5c16a86870d2a108c3a442d785aa2e8c16a865f00260094010801b13a226e40a788192ec90b5616b89af131e0b5416b81af089e114c22889d108b626fc4dc880512d2) (ReplayFast.packedGroup 6 0x984a9a49d1b18206a24e7c2612b3927361309486918b23140d449cbaf2e06a24e2d86f0351270e5ea81a8937f5dec0d449bd84c24b2a4dcc2612c3d24f6130893c936f5e840d449b584c254924d7c2612dfd26b6130970a93470984b12499d84c252524cdd65f03512666130961a8f8f09843e3499784c25d724c9c2612b3d22061308880931f09849b34987a58a06a24c2c26125d1245648a81a892ff098497241db84c2076a39fc73f035125f6130927a853f0a7c0d4429b853606a20e7c1cf035125ee1309308853b0a740d44299853206a214bc29703510a5614a81a885270a4c0d4428d851a06a2148c2910351095612a81a8851f0a3c0d441d784c2075a185c26106150c36130830c861f0984187425784c2095a39ec73d03510c0618081a885f70bec0d447458e8a06a23a8c2610ea10976130825c85570aac0d442a5854a06a23a3c747035107460e881a88e871d0c0d442a1854206a23a5c2610e952526130894885f30be40d4425384a606a24bcd8591cf1207697f881d0351077666d81dd158a2724300838d16e640e401249778992009a309d949257d17ce6aa884e8b7b14cc2f985bd0c2525d6755827f1d7125ce7318e4904e237ca4a6d51b330604ca470c13325da25aa22dc06b08b51a5647090c106624342347d3271605178e34a868e8027004c2f144678026119a4a5c013141124c60098b3891d3004cb0548af802630ca453c0132c21031e00980c69113004c9cf484580264ee20dcc01303711fae00993988fcf004ca1747df802663b239dc0130e751476009851c8e9f004c81e47118026229a383c0132bd51c060098c128dff004ca39469d8026476a34dc0133241050600981408cef004cc43460f80264fea18dc0130635176600987008b6f004cbcd455580262532268c0132cc50636009818c8983004c260415b8026056a1edc0132a5d0e5600994ea86bb004ca08430980264ea2143c013281509be00993de84b7004c97d425980264ab2104c013256d072e009869c804f004c01341ab8026007c3f285ab2755063e954991f04de183a06ec1952c3e4acc5ee40218dee321a00dc01300d6008412d8137027e04f400f801b01ba4ab4464818f0e9e06ac1819093055209643418693041106ae03581ab0351063e18481ca81bb006c06e801504b604f4010806b04ae0a9c03581a92ff656ba06ec25b027e1f9400a801b004201ac181830904ae424c1549379278d006e12d802100d606a406e801500360c0c184835d04ae635c828401b81ba01e400a825b004201ac0d4811504ae016400d98d7050e233a06ec0dd0042063c143c06b0a7a06a449e83c2831f004c14384e901ba096c00f93a9027a008403581a9072a4e4c05688cf031e22021cac25b01ba04fc09b802100d606a4c6b88cf04b21a0c34983270fd201ba143c01301ba096c00f93a9027e132414394330b6d0a1e12d8193027a04fc010806b035220dc2868501260611cc9b088ce81bb004c12d801f2752064c0c8813d027e04dc035830909d20d7406e84c90a1a1554a7881133241096e00989f5003e301c03594ed212608563f28132804301ac1eb8c99004253b484987e51b2500861eb8c99030a62c437382150fca01ac181909306121d3c01081a91296487210ac3d72eaa60ec0e5c43f089201ac4ba97fb24f6424c3ef82a683573b24153909305aa4e4a0c7c0130d0a1a0404794ed026e0c24c29818f2fee542cb03985727260a9c0c992c8831f53b4047830900d6006ca77939282f760b45f040838d1262aa010c08302f606ac01081f900d606a48498215031e072c71842098fce4f1a041c01304b6082400f817b0356020c010806b03520e54143843b29c20f6c0e583d12eaa301c2688ba5030a62c4afe86e70e9e21143f2862110764874cb982890e0d13465a88c1b0dd230aa1edc17b02de06acb248b7d0ade4ad47fd439583f201acb5f428783f20f6c4578889050638dc869820d240e42f212dc17b0356020c01081f900d606a4cb7870f031e22bc44497890ade045c0e5968f21a5063e01081f90e1e632ca41985f0cee020c035996f02f606ac0d4843b02de506493b85d30bb20a1c5c793672a6a096412d8117291e063ca0e856f09a22112143c06b00424f4a104c17b0356020c01081f900d606a484988e9072a09c414190cb1c6a481c10490ba82f7020c01081f900d61a6c4c8817b0e221bfc14347118026020c0d581130d3605ec4c88079154e070ca2a88c88e0f082c760417b8d360084035817a872b07e478b8ecf04d607f41ca92071db51a6e03581a903560e94041847780d658821ffc0131dc10a1eb758aa6842b07e4c6a893103eb085410b93e68357020c010835d00d607e484981ae81bb004c00f86330c6e4cdca5b81110086009c05a83b332d1020e0fc806b2126020c03581a91d92020c01081f900d662d43a793cb01ba262cc1c81f081bb62d49c040838026037421c801f03f201ac98580210d3606a4c5895050c9a1c1c46792e52eba140428681150106599c23996e313150376009801f03f201ac98580210d3601440d48447106e03744c598b12a0a193446792e5173e14042868115010611cc0fa93f11c5e211206ec021106e111c0fc806b26161a6c03581a93162193446792e509fe1434388402183f201ac184802121261fac22381ab0f72)) (q (ReplayFast.packedGroup 6 0x471c14b918d00b61df408296f524ce1e6c93546ad8f9e07ec2d6805b052e0a748f78f092332458c3568033014e49d444788a1280247b43cd91f092d30cb41a391ee8f9f07ec2d6897100b61d1414b829d256a0cb478491e32332458c3e780a7039a1e7444794cf23d91f3e8f38f0923c6283c8cc405f803e0174029824112c24e3402f87cf0e2125862d287e48b5b016c14f829d0f5a258402d86d30f5a0a742d681f92dd63c623ecd3bb0fb24a84212836e8b5b016c3d6829f18ea016c3d687af12e21d1495a82f392d2288a0fdc97100b61d1414f8aeb03f61eb417985ad18ea4ad44b4c32d1e1e283c8f245ad841e0bce02d87ad053e0a744b041fb853a07ec196919883f707ec196913883f72bac4b8805b0e861d143be829703f62bb40828a0f12d20ab417988b51162224c45085ac92d3458c19d8968941f041426d8a0f03992bb60fd897100b61d1414b8f091dd60cec79e92b51e5655d4447868f1e761e6c79f4aeb95d6016c14e87af0f5a47048a3805b0f5a1e643d789710e8a0a5c14f81fb2b6249748c492b50d1e4904447957495d7016c85587b321352b568118ad1891a1a8cae142e785ce2d6255fcc9b146a15242998caa9577040405e4a9d81fe03e46f24a8981fa2d7a514ce89020e3a0a4b8c29f12d5253e028865b10922db216cc0510a2e030416c8aed15a90b66060894f15a20b64575494f8a8214bc58b49278bea25b41f383e301822bca33bd6db24e916b6b15968a89ef0ba46d48d770676375a273c13d0612361c380417b925a080a02dc3d9053e0144035884f02f6192c02d85ad058a31d43e795f6858b1f54c29417b80d6014442783d9052e0a7c14e87e527f231d4493895303220ba4c2987d702f65ffc27b9195225e49347a484d3041e596a02dc051109e139c1018051109e192c2d681910b22007c35c98152a2257dc98a85a5153a256c3ba924f142a20cc264894f00b60b122d6d3f9166a600498a44e780a2213c27393f9271e6052273c64b0bf662ec028884f09ce1f8c5148c7489cf064432585fb31761644028884f003e1a34bff85ad322254444ad8b9d09ce285426488330cee016c1f64801806625c20bdc8012f260b740bd45158cb214524b8c0a726a621ac4338893114249d433d824c929f25c44a7911d125a288e19691ea942b13d498b4a0fab5a000a1a2c3451fae0d2488d4345868a0d1c8024a0d8e864c524f2c0a7118125a68c096bd23190dfe1bf90f312d247ea10fc21f1a2d26ce91e910906a23ffa4b4c3511ff124ae8308eb501ee3d6a46dca230a6a285229dcfd30a92236a222c445141a152c66944458a92151c50742c580a225a406082c519a62c6c29a8b28858b014422282c50a6e2c62222c54d0a762c5a162c051164e0304627414180a2279450680c1858a03040be839708560f2c0a0863d250a0e244838c7f2ec603241ee8be127aa53fc2228a4119b632fc2b4898682830e246668be101820e241c3817d07964f545638389086a007c0aa8141148109e669b8d4104f233fa2f5c3492ad514f61e484cd17390fce1c38ac081830304162c05107123352060c2c507e610d406082d10a7a1ff4028842b10920f64a1483a905fd14f61ec815529b20f0c29e951888d73e0c1b840c1879617ac49583f307b210d4162842b00a22a242358849083261cc060879b13660eac9ca446b87e610d41e585eb08d52a2621585f327120e2466e492b87e60f6421a82c508560f2c3be82e30bd617cc235d3890712338221ac3750712302a1f9cbdb07960fcc6178a070bde2ec41f7846a87e710ac4028c2e858b2a24162838707e60e2455d43f387e60f641e585e50c7a53e41c38a7887e70e240288387157d0b165448051058a2b04162805107263352162c387058a2b2c32d859106ea10ac0288a8730e64e241ec864b109e29e4aa380c10f3652c2162c3cb07e60b1421a892b07b12a261c4838715112f6e0288c2897ab0c0408e4bcb8af6623a5e3c11f0a012f061ee89ee8be317c49bd4bbbb036097202dc1430b2216dc422805b111111ae16d846a97671f6cbd692f0975f1af43a5417982f229fa5d3c6a726b119a63cb96230cd1104674f91cd04ea3c121fec6ff03610fd620883f50f1a0ff25d1c6b70f892e7e351848d0d8e64324ebc6a30922275a5cdcf0f1d460cf47a44b9782fe23225c5c3d708852e2662297b318cd09861308fdc970b09849a048d384c2234a041c2610105037613080dc8a7b098429e416984c205a20d4d3cd03512dfead581a89297252c0d44b7d995a06a25bdccbd035116a62d481a8915f22bc0d44b7784c2424a035c06b03512dce13096e882e709840b94b6f84c262d20e9c26103a52d8613096fc96a35b1c0d44aa984c22aa25a7c26126f12ce613092948d5f1abc0d44b1daa4206a23f3c7e70351179e13085e6960709849874b0184c2344257ec2611b012bd613094a495cf09846c14adf84c2413a561c26132612af61309236954309848ef4a7f84c22f9a535c261278923c613088f094d309845d34a1784c2285a05fc261017d298e13093d2948b42e40d44a3784c24a5a516c2613085289e1308b7e8e231c440d44a2584c2635a50dc2612601286613098109413098457a4a0584c24df2500c26132dd27d6130932a93e7098474d49f184c265a24f7d97f03512756cbd81a893a7) (q (ReplayFast.packedGroup 6 0x3cc3fc94c6912b3384441971090ef1c1411792f70975205615389b92b451fe67c5970e8fbf4abc47f8a488fb31d1427e47cf891a124c721826b1c651e664f589fa877b0ef440a477b9892151461e475b9d7a428408290688e53013c16a471192561c4473e81051ea51c4607f96408743014432398ad07411a5634a8be2874315941d086ef8dde14821d0c6570aca0e8405686470e2226fcaa1471193a625242e78ae687430e842b286ef8b9251b2356c1cf05551a565238af287431594291861f07424d3a2e3ca89145116c65aa854516ad0bde2d882f704fa407a2d8c2f720b60a0c80d45ad945a0a52296cf3304fe3bf2266c97b2baa2e8a22ec235021a0c4a21cce0d04ce3772077c52d023e264cc0187e50b6216b4266875b08ba28242d6864b087203ba223cfe9065e45a2077c447032e1ecc07745b1823e264c3f297250b8e192c36095113036600ccb0981d14d210e4c1983dc887310e417f452d8a5a127e4e7800d093d16b6b278a8c8a5b1cbc4c986c1300614b229ecf0f065e3a8a28ecef304d23d12282cebf21620a0483544cd939e00341eb8bba893f606cb6e41758b8a05d222ed81b139910560c8815d03624d3c3948b9c87170e2c43b43c191ce0e244ee43b193a613fa0bcc3b102f10cee50c811885e71ad424f42e785ce0d1c1968da685cf35d41988d6485b30b9c16c902d05cf0d1c196907685b30cc480e429fa0fe3ad41419024853b35ac1968d9a852f34dc1968d4284271de4cac409b81361e243c7926e813749643c1925c80bf47841978ffe80b7017cafc805a80e70f64c29405b80e6017c02d87430e7a0a7c00f806b01360f64109985327221f5c14b851d0f36657214bc0511092080a10fcc171a91084e00f82130a3a1e6c1438ae4842701444938849136507eeba280ed099a11748a9409b80e6017c1ec809a839b0a1c9f5851c81374a0c0ae966a80e7017c1d3903101360a7c14e823900be57e404d829f053a07344c58073040507361af8cb080e701cc413805b0f3601ac5ae838906ea0734a5a8b4c839b03041c48ad6835b122c04e407380d60144424809b053e017c03583a708420a7402d842502fe19741b082e90e8a283403993f90fae064c5ce81b1015e1224af781ad0f91026e14f805b0f5a017c00f809b0e221f4c101409b80b61eb402f8743053e1a343f183d900e7614c9fc405f80b61d0c39e801f01360734143805f0f321eb4369826f1065017e0e68817053e0a5c02f80730426073414f805b00be01cc4b887430e8a007c3ce87df256a3a948128ad5204d073602d809b039a07ec36c87990f360a7c3be805f00e61e7439e877b0a0a25c43a28c75256a448c76b911d2226041424680350d460b620e6c06b00a20a7414f805b00be026c03989710e861cf40fc82e7043e0bcc35681cc85e7087471a42e783f2007c3698ced15a65c1c996859500ba1d3c3ec896119d507ee028806b10920a7c14b81fb00be434a0fdc05f053e0b9c896829f00be0b9c769897100b61d14877833122564ad4039877d052e1ecc3d6911903f64482173c05f053e014403582e710923b5a173c07300be016c3be829f12c6548a16cc4db0781084e80c90271d4a279481541fb95a204148639687222101ce14e829f00b61df43a2897100be3b1487387b321ba1eb486f879b21c631cc95a90db006a136c5cf838d00e5026e02d809b0f5a07ea04dc29f00be026c81341fb853e017c817409b81361b8414f829d00d6262c11c81fb02aa21da0fdc97100b6007c1b884150ff21c4204dc6e112e20a7c14e806b0472026c3f2813f1ded026e028806b00b60a7414f89710dc208e402f87430e7a007c6398c750f661e6c42485b1050e4eec38886df090e120c23f8ef71daa00ec04d805b0e8a007c035839505b105ae1ec841e80bf017c0fd86a5052e0a7c14e8c7311ea1a5410980332d16029c44a886d26ba0a7c02f805b003e0144035816b0d8a1c449dd81cd909231d20b5c971053e0a740fd86e1039a090401d823900b6017c63988f50d4a084cb45889711fa1df437786f1091653340b5816d2b720a7c4ae805b003e014403596f310924e349dd8710839b0a7414f805b03f6017c63988f5052e1a5405386a504265a2c44788a12802225c47e87450efa007c028806b05ce31d43d9879b10924eec38886c50de2073492d833123d10736082854113d9017e02d81cd0f361f3c19d89710e8a4ad496881fb0dc21d0c14f829d00a201ac51d95f72a221f9442485990b4a196c878805f04820bcc2458ea1065a41c2179c65b003e014cbda853d0b6d073619d805b12e21d1495a81fb0d4a06ec14b829d039a16b444795f70f9a0bcc8af91b723a21c64225954a85e7016c14e8745256a1f942cc879d05e63a848db42f3a36e12348e041cd80b6073419d89710e8a4ad40fd86a5052e2464179924a9233460c79780a72d164d8ca0041cd867607ec35281bb052e112c0e6889712d21b1cafb87cd12321c64196916892d30cec02d89710e8a4ad44b482f38f3a0bca4b4c32d23f1017e02f81f28f9f1f944b8813f053e07ec370829d04720cec03588768b5b0734b458efa8677085c0fdc29f053a07ec2d6833b03f225a43568d17041f083c72846ad94765baa19dc1fb0b5a016c3e786ad0676283c92987b324d5283e0fd85ad0f9e1ab419d8f3d053a) (ReplayFast.packedGroup 6 0xe741ac8be88b2717442e983711b8636746bf8dbf06b2200c605420b9b5a36dc6d88d0f1afa1384401820b16cd0eb613982711a310ac601a84e10cce2e1a069c2b1075a03ec02480d3115112b610e933c88d72afc6e443d58b2612b41ea803d08d6273caea89dd0fd233ec1a48d1a88d712b424585950b2e1874235864f00b60a4c69d89cb064e1e8c48281a711ad12e605a802688d712b49bb43d58b8a173c25e84ad07aa18c42e885d30c3a067425c8a1b14d61c1495884e9151a11ac4a149dd9a5e0d246e847e9850234a41a48d948973187431884ad033a17142e784bd0d6e122c2ca85910b2e272c02d8293064e1fa469d84b901e61e8c46b86a7120a029cccd490599f6346c19e8d0c91af34bc6e8833d1b411e8e6e18d2b067a367225cc1c10b8a173c25e84b90d6e187431884ad033a016c14987a3139601ac2c986b70b2a16443f489dd11ae0e2a3d1c7a30df224124eec5d3044e4ac44a18a8c895b0704317862d0b22165c30e85c500820514256869a91af16442f98d1d1b2e375c67b8101332912b62cb85910082051424581c10c6218b430e8095144a55e499a9333033612b403586810d3e0a4c1ec80a3016a277446b932d128527766e18d1b2d46374246bc59111a71d74bc945938c6218742c998810335164e2c980410b9e171425e82313319164e2e785c50b2612f4500828d053634ec2458cfd1aa2352c0d3c0a7034d164e318861d07b762040ce43d587b6234c2b5856d0c5a173c30e85c50a02575401e84bd1402164c41b83d48b271af446b8d3b0b261c8437e8b00926334ec46bc8d71a1e099468448d784e2099c6c543d59c5a213c1ea43db838218c4316861d0a02016c14a873f0536577402086312bba16542c885970b9e17145be814507b64a22469c62d0c3a13ea2d9ca69218a0a0c519430386061c8403585b3127a0f5c46b88d30ea21ae449848d791ae033c181806b171624f246bc30300d6235c1eb893c925728b46b348d780d60bdc2d9c3030e422774035430380d60c0c2d98815032a16ce181806b07ae234c2d986bd29a603bc4bd800f064e23e22d9c8d706070c0c495830300d613a4182899911a616ca181c06b06061af4507830529f929a68b5827114652966067908693af3bac4eb8f16948f1a5c3a84a33a2d63b9c1358eca945b342413b8d009453468c14190dc9367364c09395708e1345bc99191a2801365d400495b90e1239f246ad0fd11aa09c41358ed2934738d41358e46926324c46c9498984422622498d9672ae118564d98614901b033c46b475f8fa21d7a241c5230a4a120c3d48772887b3df47bd87851ef10c0e092806a819f01ac067843d060604920add5cb11d2056a187c649322e0c3ca37430394520c0a256d36906110c0e256806b060653f2256c06b019e10f41d2447ba20e3c8c14192008607033c21e806b0f6a0e92067c43d019e1ed4181806b060a074a21dc4910b8600bc63c430f926211ea067c43d019e2834aea806a819f01ac067843d02610c0e098806a819f10ec21e806b019e006c18189ad032a28b47ba40cf945254e497e843b087a01ac187822f032a28cc0678137154222049ad8f74819f12b40ca89d3145a3dd44d18997101a033c44384ad132e274c4d180cf101a4272256c647095a1b9a519c06b06d6140ca858a2d8082049cca88aa0945310f427c806a9447274c3058bc692cf4a2c4b386fe89f3193446484adabfa060c12b40cf8a5613e425680ce941f075c506c041032928260ca88c900760962502c64d13d527fe35e804103ad27b64f68eeb0512462a4f6c27304e23ce204cd0f9013209c44f649fb9e82486c141912493db09ac76749eb84b2066a1dbc9d3076e22fa4f4ce5313cf0a246f24423884623fa4f2c72113bb1af43a849d784ca3bfa45fc9d313e222fc12b49cd96de4fd24e0c637017f049405f83a48133026477549bf937206524d9c9b304fa57ca4d9d04304e23aaa4bcc8810d0a49da305cb03001a640217ed1a905fa3c1a304ca1b13321f0a303c7bd0f5e0aaa203c4070c0e241cb0a860b0c1225e2400c63f2a2509b61368800931709b4b17414d803a05324b8d98911fd25a6b2982a292c703f454e4961805e275a4acc30717950ef63eb83bc84c3098414944418c9611024a4c8cf054924d64e6805a9257282402d4919940a016a47fd5a30541081e103961c8f831af435b87c091eb24d4c9448518a3648cc428889590322cc2428c8510a36191ca04881924660fc432f8a330726323465380690a8a3c845f048518a36500c421c81907e2197c51589e9029e290240fc0512ae10aae76482aa8e132bbc51889ff13cd146e02886472bfa20641f8851b102e220c3df88190e111d761ba870c8e1310ac0288425085917060288d7a8ae31884384451b8cbe2962288c01f02fe208caca884487e30fc428894850a16284a288c50b07e229041c985711106142c4ef83f190320fc4ab785710c8a4ef43cd988487e30fc43fc80f301da19142b8851b0a222efc5e7884310a23e9c29c8bc48a3761e4322857118de330c42188511f4e14e4648451187e21fe4a428b1118d631543f784070eba146c40f43f18ae261e444a87f911060fc45638b3d17c232fc0a485112a890fc63fc88f507e20e4c53c43f18fde0fc43ae89c112b20e4c9cb85c114b923d61c98ab68ff3)))) (q (q (ReplayFast.packedGroup 6 0x1e841ec864f003e1764306836120621c149a397ad0f72629c0a08237062a09840c4934f068a0224882852508f6236a18ad34706c25eb451a8051314e016c18a94e5028214ec09783530392252229dc361268e0f2c099447b88f614ea1e5cb9102dd08de028884f0f420f64327801f0bb21834818934706c25eb451a98a700b60c544018141103a08dc0e498c506a70f2c1a988b92b1120765c885892e89200ea5a87e99406284a3d1cbb301825e4a1b0c64f06c21c8e0bf94cb15190d869a3864f07b2016c02898a7109e1ee43918361023a2e44099436182662e441b0879980a20e2c1e086e50e0a0cdc4f787988e4701449c881910312532c4a4872317221c1408e836107821b943cc8bc1066d1e661e0877b8dca1dea1b0c11d01b60f020c4c2e90cb6049c0c8819325320622094c1292cd60d8494c995c8e4735bc4a446e581822cc2343c3510d0d1a5600e825e8c9f014442443c191ce0e1c1e04643a70a097a317c25f054918b696682a48c4b10944938d6b068e36ea1b0c3612cd5183641d995d0c19180601a86a709c24be22e8c02b157517063a0851d0502058a13dc27b298914762e0895e88571eb441b424b8576092a171c64d0a010b4e168842b2ae662741698bdf131a0b8c06a8bd9070e29e40478013023a2f4c0ca852b025e519c5f042d385ba10acab982d301aa334c4e4989d05a20e1c562808f0026047466481950a5604bca338cda867b0b4496f851d05a20a0413e8267243e464c07792710ba20104ca9833c8ba30a0413e921f05a203bc9388267232625ec3429791066247d228ec51d1e8a09fc78e80ef1e9217444bd86852f220cc478745d18082654c5cd432d8c962d9213dc27b2ce23b1c140832f1d2909ee13d832d0e45173e1ee83ab119d171674a82811fb1058e7f5834902c509a63f98c7104d23bc441c45c186920cbc78645b38cb626f22cdc05110960dfa2c9c4910d920f543794589815a25222bfc6990dc9143691d8bcd2359026e04d91cf23a21e048e0417987520eac0bc40d58c8e014432b89b7033618c431b850d054228340288647033614341ab818113ee009412c857f01aa05122bfc57d17aa013c4c343e787be65741f442a18542569c15543e38bea25b41f183e70d29143632389b705f21702151c5b322d5009691988830c02191c0288d550a1a1ecc15195fd1ec60092151c1c1038a0a8a1dec3bd0c71103e5148efc82d35d5450240d5b132190c961819f003e130400a89d902d2005c94680d50bf2654440e82a7302e52820b4c5f90c86103c0b4974917864c14341884082d3606c12f82a902d20be4517425d80a23192043c64728a101b6341825c80cf1e64428808700da28840338aa280db021c533806d13bd143644187bf246513b65b5854516c513667b280f91d7d11ee23d852f147112664d98c3a88f70e245184477850e20ca235c3d33239116610c82011c790a1623d845905120a147654459ad6e43d21c2c459070a0e241ba8b4c88b325bc5ad837b1695110e89190bd041a38da19bc3370a9e30d221fc8f311e10f6e01b84ec867b47d419e901087ab124448e8921119a218c2e180bb03a90eb682281810dcd0e76138905686f349c4401926486e72ec450380cb15fd0dc61e68a8a86b324ac6b3827d0506357a158c3f11589069e22180cf087d0676318928f04b105d60be882101a263c2018c5d30b8a00c40bb86310c3a065c09ac5910b2e6082018c477006218c4373403182ea04d42c8862d0c3a06a498185011936069c2e7819d0afe17142e885d30c4a162401885290b3e06a42c893030931069e2c8862d0c3a140464d819d0f7e12620cecdbd1a26346426c8d1482eb069c318861d02ea0672105c2310619069ea6992d1034e27e469883491bad069e1d68051026a16440d493030c5a173c30e879f0f6a1edc183852109f611aa09ad435026a05d64dc829a826b16442cb817526ee069c09a859103524c0c2ca85970ba2174c14c97db234e0c9469d837304ea088c6898cfb13ea166c68d41a7826a16440d49303034e2de46e041a78b22165c0bac041028a4f8c2e985c5310205da09acd510c5a18742c881a926061404318862f026a088c97e8d3b02ea0f1c15881a7041636b41958d9c84174bf469d803509c20d620d3c59103524c0c0d34175853228945c18275120904d62c885970ba6171409a804102ea4fba0d3cd131a1e34341ce958c82eb04d4316861d0b2206a49818501045e2894c40822f02ea16440d493030c6218bc1468d3b078e069c22c845704160d64686839d1841082ebc5859103524c0c5c8820a86b34bac4378857174d05d6bc5859103524c0c5c88592826b187431883db0c5a18742c881a92606140409a829926ed04d60ba85d10ba60dc4500813506f20d641ea8d0c86b30cbc1ac8d2687ab16440d493031b3a33bc6cf84e109222a6a09ac59103524c0c1ea850d026a0cbc53e8d9c8a1b16440d493031a5634b467284e109222fe21eac59103524c0c6898cfb026a29f21d6c99905350ac61d68db504ea343a0d4c3d50b22539c327811f0c5a187402d84ff0956349428681a9053201ac02882b08ccf55cc4d2464f87aa1644a73863111910ac64278dcd1ba6365c67b8d1d0f1a040451f41a7856236b40d38d0e856317442e983710cce0ac4686864f1a09199e6ce8d7f0c9f) (ReplayFast.packedGroup 6 0x27e43d3811d078103c6029899307b2014c4c980f1064604d421a84250cb60a5c1918051109e0f043f2835312b216941e440f1886a05aa063c053064604d4a69824508ba062406382390525031e14b8053018e0894191813529a6091421a801f2a320744252819103260f0c0f481e70482109432d93bb104e072c31c84cb099e03c408a84c995ba0f02120c4350786007c0288241124e4eec137995d0ece213a252c053048a534ca8c83d889131224524838715d10f6e2f095ff093a13ac9a540c780a60104191813529a60a5c1228435003e003c028845d047e062411c864f0cb60f641e187fd06d660fc0a680c7105a209c4278145173a1f14aff84c92d110f0e1f4841f048341bc198908c84730f74a8c828103260ecc67f8178843f11740c482811d5a0cc475e4189a0ea0cc4857412383d6107c10f81232be1014e1918a8d07b6003c1228297048200ec11c805300a2212432d884f0786016c21a8323003e07a415283d9269e06440c48145004e0b549278827104a4a64a1182d9254a4d0c17184a50dca145a252c05b0dca2a5c4f189e11ebe39f42708f588313007409d812713861f940c442a580b60a921edc3c307b20f6c1e1805b048a0a92244c0c1177d0f6e244813311c2574434a43c3848a0f6c028884907ba09141e183b3133e1c840c981850646196c4de978d2db912264b58133025704acb2b447b8c9a53f21dec2e90779119ebf797bb0016603a22ec87120d10f6e099896b2bf2173a1a8d0271f8e0d44854430f81822ea2164ca4d149d09160288245052e0bec4274245848a0a5e191838a84bb390c13a8dea848b27e43da8323048a0f740c2905107660eac4e9896b05b20a5c92795d12b2a5b72122c9f9060e07e43df87a90f6a1df418783dd0646003c08f80311f86088c43b8245032613f4b79954707b509161ee82c9006e13f41d5836b08ba09742338a1f1fda0dd4122425d80a22a0412e44678a9e1504515445d9c422594848909b09ca307a164d0ad2116481481d9813059229ba226c6a30b250c3e028830f0f6a213a187c051109e113408f83dd07520e9c3df84fd07b60c1c5c18a25061d1136a9583dc887f041c0808e9c886b193c191872288573ccc798877f1e6910467ae8f610efe3d7a1e5c48503190d4e02d800f00a2167c4cd432386460144424835306c3138c21a4353864603041a2c38916790cde1ee805a86470c8c635942118310c8e635992b00a231943f28c5d128a04bc197838d026605bc83b8b5d31020984112906920aa40fc1568bbe862b1f6cbd687a284d309a43f9430f8a3a3f8c13a874085cf124454187310de909a643e826906620a0420842618756098213dc4fd09121f12116c02f0922012c44c81e482f717ac857416382c61e2c3c2912482c7445c3bf911882970eac4bf843e82831e9422e413982fe211486b819a825304a40078af6825304a41ec800f02f504a600793f9268e2cd4007c051001e04a40a083d900b608b409c884f0f72047408d8b91054a052c5c9981b2ca9052e116814100b604e40948051109e1ee408e8b910236162402788490296058c007801f0b6e1f940c486f90df6592a0c4d3bb05ce2e4c00f826f062a072a0a5c141027208b402d83d90252014442787b9138a62bc08e8189023504e613d81410fca0c3c2fe813f0252014442787b90c96058ca88805b003e04e431a846729f616bc34d413984f605043f2830f00a204a4424884f0cb6192cc0d81632a224ecc116805b07b2003c31c81390646593c325801f1722052c022939b0e0a52a40a98976861f04a4028814104f6212432d87e50c96606c0b19511276608b402d83d9064604a40288345028209ec0b195110fca213c3d087b9045a007c5c883c107161b9406d8705039e0cdc187877a868b003c0948051109252e454643238c5a18ba18ac05b12ba0a943958b9c84f70c5413d8141001e04a411682d91722014442783c1151a1ee4a5c879901b50c56094864e84f7003c16c8b9102de003cbd68129045a0b645c88051008207641139733109e1fa43dc88d30eb5058e35986b7001e0b620a0c00f028228040778ac30a3a23e40b182810e821eb47164141825205043d689f8846f061432687ea828304a40078237028209ec35993b32a221f94c0d894f0c9629fa13dc2370282003c5c94237845a25220a0c141045b04a402898a68283003c0a085e30d32064c0c8812900a20f74424880f0b6505060c9819102524ecc35995112de626f2094c00f00d60f5c067842b025225240378d7104f625fc35993b32a222e72094c42b019e01ac00780ef15861702007d347001e01ac1eb80cf085604a4130897f045a0504c2987d7068e15fa0a0c687069217147e84129801e10ac067951900d5022632698f50a01003e028864f011204a41d583a7314e213c3dc87a10f5a543cb6b800f099a2522094c3dd0113193c9a383d906c25eb404487a328ba10749c883cb129902260448051109e1ee4c5393470eb502261b0864f07b2014442787a102521ee4c53805b01120504a0c8987023a0626bc18b912caa0a920a0c08906c2193c1ec8051109e1e8409482e90cb605040c487d5094a11320c4c2e90cb60c8c19387fd094a2e820a0d2ab02de1134c294089a68e0d84bd68051109e1ee4c5398c3332a0d84044817f046e208a044c051109e)) (q (ReplayFast.packedGroup 6 0x1acb65934f0c961644007882f025205fc75990d9015a539401b806b151904a6325934f0b2220bc094803700d65b2c058805b051e003c02888850c6e202c0ac821f027e079c3f186bf05c608e40d58ac484730bf493492650f0647220f3c0370526079a10fc0b100a200dc03585910c965b2c007934f105e221431b8159101604a4149805b051e0dfca2082a30fc61afc56282e303570e1c5c44129806e0a4c09441938fa2166a059c0330ced02c60958591006e0a4c02d828f00d6003c09487c301620cb432e865b0bae189405996ab04fe109a058c037051e016c007829302521f0c3bc80b10256192c2c8862902b200dc149821e82571f9401b8293001e04ac0d5819327f106ae0bc800f006e0a4c27b895302b105e6058864282b34d3c1de90d90c72202c48a412b801e00dc14987e518e902ce32c85d70cb600dc149805b051e003c094895312b61f0cb538158806f02cc47d812b01661c841ee83ab076600dc48c92d1126a19343db81791606182c00a81ab129d02ce11c80b3093e003c0504239825625fc1ee84370fe208e4b3f825713e20c54341869301620c8c1828af52d762eb414e432389d21934a8a83232e32065a191c4612ba108e611c8315acfe095c349801d2fb508e63f882d882570c54095832304721c849bf891925a20ecc326817884730c5407782388647003c18a80ef11d50c56095803707b904ae47d83d71542267a059c3d7006f0c8c14980370c9a288a01bc3ab02560c8c14989e5016600dc1d583a925fa0dac54640b3803e0ea4191804112ce0a4c4be83b3001e0c5419e803131024bf44c78ed52efe0c246ec80b2867b0c8c14989e5001e0cf48e94339801e1412191c00f075631d2151c00f05460bf48f8833922450bf649191cf0efe1e348e842a3a022404c3bf900a8417082c14d4297927a0a8a140c053004909fe212815906d5069e0ca9665033505663e981593305014e02893e30c8e014c0358657032a066cafe888113810626390874a80a7048c02989f700820eb2029c1a703120c0c342864500a2014a0d3c1890d72207a0c4c64700a24f8c03580510cae069c0c48b8e84f70cf417e426996e61d4413787631065098624a8e20848b0a641014241801e42c211cc00f0dd902ce0598b9c843f003c57b41e9a4921e3492241e7801e31d202fc00f00bd06be6088b071522251c5db4191832238849128491245906460c88e650926489a0c8c48f0fd906261db806a82f709f46f7416b84fe279a0a5d15704e6468a09ad15704e23bf2099c9d7217e4332091c0cf00d6003c30a800f00d6033c06382f7060619340cd95fd030616b2063c0c72106419413e8eb8818f031c1448974818f416c1408eae815f539c46f930280df1eb43cd920d0e75014e96c819a806f03bca8c8261043d003e00783d7006e003c067806b00a603bca698abd12fa59fc134405380a600dc0c8800f019e01ac406897f00de06bc42d82d9106e1ecc00a81aa80df003c067806b09d20c0c41f806f1ae21d7a029c0370326003c067806b30a60ba43eb880d04f2052a01bc00f019e01ac01b88370f661e6c3be805301de2664aea812b03f200f4130956d06923eec7498fb91f9610e421f96f480a704ccafc896a806f003c067806b133e03bc0958261006e05ea007c24500a602bc00783dd01de061409582612a32031c01e95d4801f02bc029829703f20914007805b0526048c09a816b2a0e0d2485490af0f1a06220b5cfc71f763f247e08e931f721e340b54189a0d242bc82a8ebd211a05ae15780a70862559cb774135826a0d2405781230256014c1498245001e3f1c7dd8e931f72029c0b58817105a23047e5416b874e10d42124135815e048c09583a700a60a4c1228435001e41a485490551d7a029c2128817105a2304859412b82563f34197907682570cc41a48fbc82470f6409180af052e014c0e880f1039e10d400f90a7083e547c0954123815e0a5c02981d101e2048c0e78435003e480c1f487fd263204ae12c96570fc9048e029829703a202bc21a83d9084a249c7e0832f20de03c609597a4818f54640cb864d29fa23b43b040af818e014c12294d304c254641ec939100a2003c424884f015e03c4281816b105a1f12078c323018e02bc0298041024e0ebc0288297048a534c130951907b24e44424884f0326007c11281e706be009c30692c90f4e048a057c32300a6031c0938135075e014414b80412b060914a6982612a320f649c8892d058a212432d8b9d03a2007c078822503ce0d8c01383db015e048e08e84c881e3031c122805329a60984a8c8323024e0f640208135075e01440078297058a212432d8b9d109e007c0b5823f251e009c057811b0e220f02063c0511092048c0c9819100a6031c32d80f1121e1b04191813529a609140078051109e54449a1816b04f6046c1e0412380a6031c360951100a6534c1918135018e1b04078865b024603cc4878245086a01445ce8b470e22213c0b5c245086a0c8c3d388550911048e0c9819101e6091421a800f00a22b7442780ed2a224d0c5ce851304f503c602980c713261b040208323026a0a5c1228435003e089407880f315ba016407690c901ce19640a280af0b4a0f645ce816b04de07a4091416b884a249c5fb40f180a22124078805302d643c4bdd416b852e014c11282450646) (q (ReplayFast.packedGroup 6 0x4c6004908682570adc0614129905a03de091884681e3009456240d7a6ea22a443680a50a0e03e405e800101ad03be429940481cf122cb8c40d38012048c22440c58012420a060c009172d022600480892c6d02c6004964c81130024207827704fa3b3203bc009210101d6004850880e70ae459f405f8c4618c40c288be80b700241d24051a3260a247794037801204c2007c54b0a92334a004c03700120144004806b023e003c4c989f501de0c1402d808909d1003e007805b0252002202dc00900d605644cc400f818a00240358037001e0ce44dc805f00b6465202fc00900d60d24058405180ee01ca004c00f1d7e081c004805101ee00dc00790b720ae4d0c05387170c024262004c24100120cda028c00907ba014202dc26723a50146007966d00b603dc01b800f0532017c028853d02de095c0cb807501820cbc8b480a7043e219c4508ae3280244eca6a91f88183065c14c805b006e003c7f49605048901d610d805b02de00dc00780c1065e3fa403a8f4c818300dc00791691f1a01d638b80d301825a12028c0f700be014435b80f080a30a6402d8051006e003c80a91951cf6474c7a4927102ce029c10f821b10d6219c43088a11df22b8ca008fb5229e5354939405f8532016c0048051006e003c02f9015232a39ec8e98f4924d649c419780a7043e1e348fd8867025622848a796ef20620abc91e405fb0060a6402d8037001e14f4073816f04ae08743c68197020201d402f843105ea22cc434821f088d01d60cb80e700b605bc14c82570f1a087401b800f04ea0cbc7f48d33198a01d47a64275832e039c02d816f0532095c3c6821d006e003c8b48dab198a01d47c6419780a2003c0cb8e0e80eb039c14c8257043a016c0b786a1020201d212bc00f1fe20cbc8cf416f801e1e5203ac0e7053200dc007816f065e3fa403a8ff082df039c14c8037001e45a48cf80758e2e01d412b40e7801e039c8054075814e00ac05e886f10ae21ac43087170532016c00784d309c213740b7807504721cca0b7c29900b601440078245047e22740b74075801e119cb0c81cf06ce0da413a816702de01d4245947084eb400c80394712a02539a07bc00907ba03da058c00f04ea3fc413380b084eb002401b800f06920d1c1988fe921a62af48b440f7806e003c82b8051001e03dc71542459fe2404413a8fde81ef1f6c00780f7048a016c00790b11d7e41ac82082758e2e087c98395a481ef016c00780f7053209fc13a8ebe84ff00240078349066240448fa9391024e0b141af83af27a248e441a892681ef1f6c07b4275814e003c13a96ef115221b410f906a84eb003c8358009001e0abc13a9031211d09d60078a9e84af087c3c68734843f029c2e8420780120f720f3c48b2695002601b800f07b2113c0f3800907b206140288037001e047c50082071fd2383c801900b0d463a8c699803104ea029c808892f0d7a401c3db847b0bcd081e1ec8037001e534c02a42039cee49249328f4522960de422641e787b201cc0f394d30671079e00483d9006e003c7f4935f1fe1002610187e50011065e028800f065e39620b7c00f065e4792073c00f065e47c2004c009025e05bc1eb8a8c80134eb41ec8037001e0bfc0f3812f07b2061400781970c3e1934a7e93f90f621e7c3db8037001e57544cc800b001a0c1c073800883cf079c1ec42038c9604bcc46416f80a205ba069c0a901a5079e007803700a906ae110926482b30c1441b412b8d421c5c10e82ad0d92227c42b8732825300dc007845a80a30144062c00f1d7d01ce01b800f0c820a92028c051001e2bdc09487d3018a0144039800f2cd904a602880f7801e080a062c00f00a200dc227405181ee003cc408b91007a031402d8051113a4ccc34f906b216242ac84c87170f1a4ca207bc037001e415a028c037001e415cc40800f00a241aa062d5d506710146c4081f91722003c133805b02b2031411c812900a21e3402d824080a31df4156826700b6029c007805124ca1c5c571878f05de228492a80f301ee3eb428c858725c212ac0f44129855a099c02d80a7001e0dd4176812924ca2b8c45288a910a621b40ef8001017904a63c690b0818b0564156826700b6029c0fc8b91001e01440949265056a1b247d981e7049a500433d926f018a134c0958ffd021e14642c0848b0de2246c47e9327116e06aa0f3c8a51142214c45881ab83c20dd417840c58d9203141788929116a0dec48f84a2818b0e241ba80c5094504ae02d806b17226204007805109a64c14b448093012a1f2c92c8ac5070e1112094c159055a099cc40822503f22e44007812915c6229445588a110a6215c45882f106ea078433c812b2d050566112800f208104ae38b827509a613749829689091649548a38207238104a65c88275001e07e41128129236e49148a286a115c60ab445288a1123e22c4251838905e104a613a87170d4e4ca2058c00f06923a8a01bc03707b20564060812b01620dd457c40b182b20e1c0588159025604a4a2e8193006e0a3c0078a8715160f84c4f91ac825705640608129016204ac59d945d03270e1c562412b825605640948037051e03040078af1061e4cfa0acc03700d602c4147800f0a2e199c835412ba7a204a6095864b0b2202c401b829300d64d3cb658129084210940bf8415249e05640c94129806e) (ReplayFast.packedGroup 6 0x6c343818d0c96065401b805b12fa28944c992fd023e3f0c50081f9089a0b9cb6e95952c921854bc9864f215238a484b87fb1d790b9e1e9838707120e8c03b82ef093e0b9a226d82f1d7240ec7129095089a4292343c6870d2a16044bd8683131e00da34ac05b0d0f063429e82f7ad1e04920c6c0c70a7a0bda033c01b00cd02d6013818d04a602d2048c0910c2919ee25d86148cf342ac851848d2131025604a86148a6b14d44c0467780361ddc595466791be185232ec4c52a121852327cdf51eb212447ae4643afda05ba320c53b0f66002231cc01b177918be374862d8dc6262a312c2a703ca1af43a443d7901e106c0c58ce72eb20f5a30bc3ef2a6d185630a861681e3006c42880f08c4704bc4624617803630f230ac3891919183600d9389224e213a188c01b0621181e00d884f026117ae00d88048bb31eb43d785d88bcf00f40b745e3a29212448a245d9875609ec247828e83b316040ec44c38036319220fc01b17e9035600d80d4861b006c186440b8b4a2f521c2c01b1ded0d3e00d83848483570451e422d848208b4062430580365bb2181c689148d0ac600d802505622aba121c01b083d048e310863703350396097819481a7130c9c340cf938e0d3ca3b406ba5720aa2029ca250141006e091806b00360284181801b00d613e422740519e8a3ecc07a8e768037014c07280cf00d63f0c0988a01023e006c0c280d30816090c0ca8a25060a0142205c571087201ac2058979032915c62b8847a8013002473045d78012498a169c00905a5108e0048422852f002414b414b8012052a063c009018d069e00481a68273002409c419f8012067a2e8c0091261173e00488d48b8b0024c6e4133801204ca150c00905411266004849886b300241ac45c380121c222e0c0091a0d16ce00489ea810f00240434099801202622d7c00913f516a60048a08817f002405f429f80120a7a17bc00905ed169600486068b3f0024356459b80122b822c9c009102913e600484f88b130024acb4581801228322b8c0090ae115fe0048f748a7b00244df4169801205a229dc009141514b600491d68a3b00244e843ff80120ffa28bc009110d008600480208a130024aeb45078012226a009c0090025140e004861686af00241ab44f78012574a275c009278d13a6004983089cb00245bf44cf80122dea266c0090b51132e00488ae899300246b344c180122d42252c0092d81128e0049672893f00247aa449580121aba244c0092ad111ee00495fc88cf00247fd445d8012285a22dc0091f7d11260048970888f002452242a780120a9a0c5c0090315098e0048262888b00246a944418012232221fc00927c50196004806488770024586443980122e9221bc00917b910d6004869c885b0024ca844218012275220ac0090859103e0049854880b0024b8643e180125dc21eec009230d0f6e004896887b3002426043d780124ed21e8c00926d5096e004825a8793002476c43c780123c5a1e2c0091b650f0e0048db0878300248ff43bf80123c421dec0091b5d0ece0048f12875f00247c743ad801247f21d5c009241d0ea60048e5c874f00248b643a5801246821d1c00920f90e0e004920886ff002489e4379801236b21bbc0091f210dce004920a86df002478d4367801248821b1c0091f290aa600482a886a700248364349801233c21a3c0091a890cf60048cf2833700240cd41998012066219cc00907890cde0048e5a866300248d2432f80124212196c00923450c8e0048f14862b00246f3430f80123aba17ec0091cbd0bd60048f7085e3002482d42ef8012386a167c0091c950b360048f928573002474242b580120f1a157c009077d0aae0049174854b00247bb42a38012390214ec0091bfd0a660048f7e8527002478e428f80124852142c009243109fe004913e84f7002473142778012488a072c00900d6006c0c280d3024609ea069c00900d60c0c4dc95dc8037034c004801b00d6296406ec3d11851006e004806b04fe09dc545801b140e039406997c106e60b4461285e5059a308406e889a84af00246bd40e584ee4efc5f480e506ee2d4a072c00904ee09fc5458441184a18f42f293bf17d205fc1d18c310fea51741ef81511202006c503812301ca5cc412b8b21185909fe0918009210e01ac1e882ce84ef002403583d10246421a13ac009175e38b438e871f1a0e24c431c42578aa621ca125c0092c7e26b4142424585124962120c00904822eac78a4241851214b2116d1bb04fa3cca02fc62b00bd087e3ab8cd2843b0024908918504d6445210dc00920fd080e004964683cb002447f41db80121852092c009024906ae3d490fe832b00240ca416787360d6c12540bb801259343a24051817601ac0b392fd00a1059e0358167080a0a240d58e7682cf01ac0b3821b051227d410140bb80d607e4118822303ca059c10d82891cee4924932914b0406012c4c9843b202202ec197822d23ea0d540ed421b9e5e3d1479f8df31dbe1a9c248802f00961b2442f416780d6059c1448ebe82cf39dc1018167132640420f2c06b06061af42698189001225cc77991832262086c2e1804b089a232c21d93270706079210dd18f04e23cfa103c207043612348e48265231d086e8db82652305081e8e082652311065e004903482df0024155412b8e2a04aa0acc55506dd))))) (q (q (q (ReplayFast.packedGroup 6 0x9da1dbc14129f90c762b994fc82830edc1d1814108ba15ec18e861501624c142ec445d823226743e44141876e0e8c3d98140876f1c841d18a1902321ebc53143a38aca031c251835d9432076a18ec4f30f5e1ecc18e43318ada185218ec56d0a761852175c2ed05d501de177807709220e8a167c2cf0c820cc2061c7150096030c40b844c85870ecc4b083c68283046450c814084f70a1413d820d04fd09de1db845c84af02fc29d416d859a12441d740798f7604c2036c38b00da09dc2268079082a20b412b9873069d01e60368277089a0654161803b027e1fc43f2816d104e0d5c3e880790aca1d6c3d987a702de2894999868504ae196c0ca813708f661cc129861d064a139c415857e80f309dc0ca82c300761fc409b8729104e0d5c27b80790c86289405a825684ef065409f87e5058600ec3f881370e520d5c2e287650fa2186413b834f067e0cac2b2912f23f60d746b7831d1229209e0ca806d0e4617141c5813f0fca20863e890b68d7305bc35c85fe8e23046c388856488b71ecc34f4421afd60b62161c1150fe20b0c0ca845b132e108222dc3b508b5207e22685c48587045440f8059069e0b0c1c5481f822a1fc40568357032a0c241c547f1889216040f241d7901648ea08ac1150fe101b6373863100da061432386570c6e075c15047f195ba159212ec5cb2c7a19c412e93dc86d703cc3ed841506d61fc41f48f5683af06542c0978b2666160414086470d865d240d3406d830a060c0ca885b0b0227fc0eb806d054d1d9605889ff0a0919f6143844c8c8312441d245d98bb21902004c4bb00121852204c57b0c29094627b93da815f1d4c05741df881222f442981e103be19f400282508ec73d5c07a8eb08d2b124430a4687a7865eaa2ffc16f30520792040c0810c29175614d84fc8b931d542ea45658ec60e24520447d88fa1852285c64b08f5120e05f874487c717fc30a43a1a992185218dc44d0261095612a825306350c660e1800b002a01640dc40ed8a1620646e380ec84bb1d1407b41fb8c62110206ac03d2fe25032018c14f09d900961d080250d0e0aa2012c6470d0e1a5401880250502206412e83192746013c0fd8fdb01a90c66018802510325e7414094b307e24c1430a88190d2a159418c865f08f60f8a12ec03110320a0401286950aca0c641f8865f12a2619ca7390c92f3a1854a5983e3028a021a06ac7a9054d00c606a8031004a1a54343856502820c1c0868985274619c430a85c9038e527c4c74031804a1a54343856502820c2c11793a30aca1a1c34a802507e20504185822f0062195c30a93052bda071e00481c713da1234249825d1cd905063e2899d054d00960a08843004a1a54343856509061f143b282a713622bf4b6e847d0502454a0a0c5650906046a012c8190049006e00d81408593006c164420b8036082a0d7c01b035d11ae00d846a85d7006c17543e780360f9a1c5c01b0715042600d81088be7006c2f9481d80362e2240ac01b12d91fde00d87f68beb006c2fa43ed80360fb22f4c01b0bd1204e00d8874901b006c4f0480b80362a52402c01b13b5200e00d8a1c8ff7006cb2c47f3803656f23f8c01b13c51fb600d950c8fd7006c44547e9803633d21f4c01b07d11f8e00d88848fb7006c85347d58036629a3e8c01b2f251f2e00d992a8f4b006cc3a430b80360c2a189c01b06251e8e00d8c4a8f43006c61f479980362c123cac01b188d1dee00d8bec8ecf006c62147638036284a3b0c01b18a51d7e00d8c4c8eaf006c62b474180362c1a39dc01b189d1cd600d8c5e8e67006c5f7472b80363162391c01b109d1c7e00d8c548e13006c63446f98036317237ac01b18d51bbe00d8c488ddb006c56746eb80362d72372c01b151d1b0600d8a968d67006c54946af803629ea356c01b15311a7e00d884c8d3b006c63744258036109234dc01b177d1a6600d8bb48ceb006c5dc4635803629b2319c01b161d183e00d8b0a8b63006c584452780362ba2276c01b1621109e00d8b128797006c52742c1803631b2104c01b17e5027e00d8c6280cf006c60a40258d2a1a1c2b284830f8a1d9416081c1004a07440e780670a460f2c307406785821a54343856509061f143b481c1004a252c0e88209063218d41d08426804b1a542b2869901aa006c30a84830d2a159418c83f11086027c29380250dd664cc62388511951009600d8843063215941f8802500ce388427688510b61149e00d88430aca0c6401280671ca2381407f8e6e813f006c012809e89070b042b2831907e21a6c2418633051a0bec52f801b004a061429389ca8c67006c2b283190582120c1f8869b260a00c432b8adf004a061404389bd0a4f64d415a44838c66204c29184832ac10b0616085650a4e1ea433a45278aca149a34dd4090f524a8a160c6950aca1a1c18c87c50ed20a9cb4682c08d3311f42ff889d096d1a562b286950f4219d234ac5650ce2172427b852087c7006c21283e30321109e00d82b506720c7421346878aca2b6c3cd84f70aca1bba327c0bf0e8a14f6a7d8440873b0e7475f452f823e0792292c7ad0161113600d8848835316440d49302817f0b9c08f819b0c6218ac31b8185017d06660cc896b0302061497642e780361934323861f031a1a1c17394fd0f3e1edc29e87b50a4a04c41e98c6518923154297829e85cf) (ReplayFast.packedGroup 6 0x492214bc0f508550a4e1e98766851700bc1458293091e443413591808527268c017428b8f9e00ba0bdc3cf005d05ae4f4816b02f50a16089822f061509fe1858037061909ee7948ded1e6209de25d86948297052c1ee4267a8b60a9a12bc55f0c290946066951d11ea23bc2188879264906d6012883d198106ce1c48ab482e7197c3f98851148504e61f3809c816b04e401b80b5274e06541ab8395048d04e609c819503820e5405a93a7048d04e605a813902fe066c325817307ae595434995d109d505ce05a93a7018205fc0cd864b032a0aa421d97ff2c8a108209cc17f0dce048c05a92a10bbe04e43918832827305cc14280b502fe06d420d88230336192c0ca80c1105a0b5c09c966f2d020aa20b9c0b502fe06d495085dd09ee14a441681b304a204e605a81950382010409c8173051909460bf80b5036a13dc95085dd0a5220b406081b310464e9c13f41b389ee4a842ee852304ce0452070c0b113ca141205ac17f0336192c3f280e1006e065405a804100da256430a88c304a205fc0cd864b0c761b9c28880c9060a1c7c29a84c281b3168437c40b581c200dc03689590c2a230c128817f0336192c37380c102de079439780b50c864b1c9d68257060a1c7c0d986ee816b038401b8357032a13dc96080b101b23f3c2f48115007602d206cc037016207940b7835700da065496080d9258e4eb463a812724ee1c1c346840b2bb50386060817f0dce09dc0cd864b01c209443f287770d3e20743e8880b24e509de0bf819b0c96065413b80410a2109de0bf81230bd21014950815d1f9e1b9c34f8251032a13dc96080c104f602d401d8b1d03de6354375425182fe066c32586e7032a13dc06082772f8a038486a82510bba148c294869f0c2a135495d966f0b8a573c149828b05510a4e13b90d502fe1b9c27b97c50bba0384291819b0c960944060869f0a521714ae781230bd210140ca84d50c2a010409c828ba716074a142c17f0dce0304909806c84ef09dc01b817f0dce1a7c3bb8605216909fe13d82f9070909eea7e80a084ef05fc373881e84cf05fc0cd864b032a00ec087851084af326c39a872b0e661d7c471867481f7406c70880fb1e9d092e71495b720d1083e30582948417180c30a41d3973238aa0a8c9891a2e083c71a4053830a0ad201bc30100a61ed401b8301060e074c18080530f6a016a02ac1f106be0b62029c05306020c1c02a820b084a0274125879f0f621edc14b87c102a109066f582891cd9082e18082e708f50646b21813082a326145b081910cf50276120881280ab0c04183834f271227cc235802f00aa2644227405386020c1c0ca8a25013a014c2c4864b06020aa44cb898f275a1a4cae88498813b06540608301060e095c4cc839504cd014e180830700a626640a84053860e0654180809d0f7e014a04ec301060e4a8408b94e52582065487b809d00b617742e68985135e12da0a8c7b7022e04343db87b50f620c0418382770b9a17740a8844f0e422c0cb4984b72b6a082c3a84277aea6141a133c7b70602099c0868fcf02fe065401d83d084cf0bdc08b42578d121a5c1ab830306021d22120c50f07ca17d2106c63d28fd082e05f851c82571e0c09541d5879a30b20dec5e31c7d065e0e0864d0b0216ca0b6d869000504ce96c819a80e313dc27d4065a35e12448dc404da9f6066a024c39730a500be026802f00e2012405f8133001204c418e806529f904ce01780710e42012453140658e4202fc27a856f0c2a0cf41a4827708b500be187802f00c901e6079831080e300bc02d404d84ce01260178133009201343df80a0809b00bc0248133017e00243dd80a0809302fc0268132805f02fc0998049005e01363db87b1001100be05f813304ce00bc5008008805f14ac09982d1039201243978079051622b449b82ef05fa0f2402580bf076600bc0798111057206f41e382c309220834038885d264e01343c9407982660bbc17e804900f2082c05f81330012065c133811102d9065e35e8615062203cc088856f075e0b3417a874d16721f8415282bf06c501e617780490d7a0bf405f80f50aca01e4167800903aa18542b78b39032e090416582bd0555090607a88f70b35075605f8076837b082c09940799c5a012617782fd017e01e409980c50012095c098807700920ecc1bf838306220834025802b0c2a03cc088856311ee09041d782c706e606ac1d640498c2a0c4407981110ac601245c388d110ca06f416682f5041a07520decb8711a22194cbe81f90619012601782b9078e0f24024820d037a0904163836f03560efa12bc0bf00f2002409987ab0f7e031417e82ef04f6095c1d58285052609fc1b383d5147901e60998079059f0b3c09942fd82664bf42448133044602fc18689b50f6e0022167c23106190a8e07e8103057109e617e837701fa03d41914267862204ca0a0c4bd0c2904ce063814103ca09e419d959b067618540a082a302660b3c1bc849104cd0cee13c83a30ade15eca7e42a384f20a8c3d783a30ade53f2151c2790f5e273213cc14103ca047c13c814103ca26e42eb427984f2050419d94fc84cf0c5413382a286f30ecc13383a686771eb417f4279801214bc0a0c3a3067605047168278867b0f141de849106790d261a4837909220f0a13cc3a3028204c418e83b709921a7c39084f504f2)) (q (ReplayFast.packedGroup 6 0x40bc0c88033052202f482b886701ae42d4b67904103fa24ca00dc0db01ba006c0c980970e8a1ec43cf829b0e863afc85590b5205e06540818e2b007609c410b95e0812f037400d819305f604c406d8ebf032a13640818e2b0076013c04b813705aa0d0c15497ef216d006e06d81d9100e42c43c5801b21550a4e11a831280373afc26c8103003638aa0ecc0db0aa2152c2a98adb0a7e0764649847d01ba0a6c1488ebf205e415c27b84d9020600cc9a985211c5621acb67801b11262a9ca3490aa83b3036c32680c11d7e136429681031c56013cb2e40dd95b604c406d81d90326154c06e8185088253f455490b083b30c2c56d813101b6076414f85450a9e0a4a14fc30b053e02fc33d822f0321076614f81f909a6098405f867903b10c76049811c853f0d7401b87b1061608c4050427188e219e2110c77d0aa20f3c10dce3916de09ca0ecd0990cf608bc817844f0071059e274806681b712cc054c29f209a086c05482711d6902a605480db045e0a7c826829b213a1c5c75a80a70c02227484840db81520a6c84e829f209a086c71081d92136036c11080af2146227417d8223032640dc3bf804b213e059c844869e83b302a411881d884ef15c403340dba136388413b90908153036c830835d00da073c22281c1053e413410d8225046640dc84d82ad0d920d0c1a0832b21423f148398127125a55ec1cb83550492028c0548027009e3d6a14fc29f09661df418e828d052a418406d909d00da08cc258431d8a2e38b484e429f9d6a064c18e8f5b0e2200dc07a8e21053e0a34117830a853f0c74388829f0522428c84e81931d6a409410d87bb0f52426c84f8715069a428496a84d312ca4ad40ca431d83263ad410d831d20c25a3c01b909d05120a3417d9025063e427c85187bb2136123cbb7889710ae2502247d09b204a02b4a71821900b25b24710965d275a123a18fc7a921450c76056819304360b44036835d01b6013c25a9543096e03ac3b490a30f3605bc2f3831d0e520c7c1959072896f0b4406d835d00da086c04284b703a20d0c1958341214241cc7e282552af512de168819302de1e6c85144b585a201b41ae80db09660fd614a823307e912ce812833f0435036e06d811c89631e3c5e8435d818e0d7438844af80ce12ae1e686ea8953191c1f18670894f61cc033449d9bbe385cb3a811c857b0af408e41ada51e06b2247d38304bd0ffe1ff8192888b07e403643f587ea1f140c942af888a0abc03342e78c8e0b9a1d0c23100b505c6323883d0741019e0b8806687430bdc1d0448b807e0f52173c3e305cd122617e875289030fc40c9447f8f760c4a239c01f02d111be03e816888db0c4c03644698812064a232c7450325118e19d85e088c311ac0174171871230ba048c20b012205c222ec3c308fa0f1a22dc2fb03250b9e17e867083bb102c3a9867109fe13ec1f1874700860f5a0eac47d0791064e384819308ba30240ee845b0d3e1c2417396f903aa04c222ec3750e11116e384972905cd110e40485bc811b023437f42e785ce1c22183c47d0a450b9e1838c2d16760b9c4ab8bde860f0c1c0ee837518121c8c9c4443b87c60bd433840f381e6554a218c0f30b0510ae07996d487cb03cc1f2409781e6025a210c0f30b0903a607980e881d703cc075441b81e64f02189c0f306250c2e079830a823b04742b24117822e159208dc11b0ac90ebe1d78564874f0e9c2b2440988121592049c0930ac902460488564881f15d42b2440b8ae61592202c55d0ac90ffe2b4856485f3159c2b241118222159215dc57d0ac9043e08785648227044c2b24085810a1592139c2f90ac901ee03d856481bf037c2b2410d821a159205ac0b50ac900de01b856484ab0ed412a41df8576077a0b3c27302cd01be00c806e875319342d9424184820ea206ac22501a90676315819c87f3260c33d439d873a04c20bac3fb02e9073620781cc84274e24109420d8bca08321f3c1c512cd0eee20783fe829b1fdc04e4023804605320bcc3bb02f10f96245858687bb122c23643d7891611ca1eac48b08dd0f3e245870e879312fc30a43c7896e18521e2c5570c290f0e2b08614877f12a430a43bd895618521dbc4610c290ece2328614875f15bc30a43a78ac618521d1c49d0c290e5638286148127024c30a408d811a18521c1c6fd0c290dfe231861486f311a430a43778e0618521b9c4b10c290d9e257861486c712d430a434f894e18521a4c4b30c2901fe03f8614867b17ec30a433b8902185219ac47f0c290c8eb61944c863b07044a54311803e1c02173c2e719b50c1e0ee83068027004c2b2430799a6336c59d8cdf05ce101c5ef430389d2014c20c927685570aac73841ff888607fc10c83f886031df439142fd8c2a15e42b242f78aee1852047c08f0ac901ae99d806a85eb15ac30a42e78bd61592167cf27325a3e6a166c2cd1bd203e470042cd81fa040c74342c79f2e3c7c07a8e6684cb099483342c39362046608c856484cb389c0808eba826b170c09a827d04ca3ba215ece1701b6040c75542b9927212342498e42856b46148c0848f1c8d019625d8615056a0ae40328e4e857312342498e4c856b12ec30a91b91ca2123c8d8416b82d600ba135c7631c39098605f89d306690876017821d0976185449c826b04c10aae92a849124810a969328e770922) (q (ReplayFast.packedGroup 6 0x1c8c1e7816d03f22e440ed845f223902ee36686d30d1a01bc3a280bb0df618220b6c1d903261d2c39183cf03f2076c8e091471e6e49749b7816d2cc1076e2a685370e7632d41c98ab283b31ec43ea81930e960f3c110829b052208d48a38e7123123cdc92e83b92239073e29e868d2bed06fe1f185f907ad06d67d28fa10efe3e8a0abc20b0bfa0f5a012c0250325054e3be8312820b19c406d855107c503fe0a9846281fb0f8c323881902e221443378b2f029e06d207cc1930aa2152c07e8157020a03fc07c81bf0f021e140e78f3905263c020e7c1cf06263aaa0e7c1f903b23bfc1b3837704663bec0f281cf1d8907660fc807904520a4411a8edb1dd61b2cb5741bf81f203fc1b78f03062608bc19f8ed2820b14ac0c980fd02ae152c0df8e8f020a3e241898079045e07e411a8f6d1f561e2c3528faf13160a4421e41bf832603f40ab87890f021e140df8fb31f523e1c11a847e837f064c3c287890a56154407e81570a9606fc1898710837f07e40df8f8506ce08cc1bb8f8103ca3d9c0e7c189007106fe0fc819300f208a41178291046a10f47b48e8b03b23dca07ec1930a560a8c08180fd0b8e2d0403c87811d1a0a6c19f8e7e82af064c0df81cf0f02055c07c89631bde01e414d833f1bc1055e0c987850f022c542a58dfd1bb6381c702831300f20a4414d822b03f2055c6fb8df903b30afc13641cf9be203e470441bf862a03e414e41579bc603e46fd412d850206543a9812b8086069a083c2cd058d0406140872301bb04e43f182ce81870874145867a817b0f5c055c3350791025e3be8078800f0e5c2724001806601b40008007012e02ac13280bd01ba031c0e881cf018606fc17b83f108e22d143dc8aaa81871114063877d02023ae4753804b040a0adc09585c50a36030a06ec0bd02ae00ca05ec10700da00040198aab0cd6064c09680ab04ca025c003811506ae02f415380c712aa02b40e881cf01ba34fc75590650e2a07649f4905f0e6e34fc2188e390d1628ecb349069279e10543e841d98cae621417a8e390da21b3c444815ba6e203a206ec1010f063ae205ec19300da1af471681db039e037408082ed017a056c0ec9815147638e417a41d99d7a5d243e840dd83b6111406e412d806604b40dfc10700da00cc55580970f7208fa0c8c3710d81055e3d98aaa825b19b455541078e462aaa06ed0432066414c75540ab812e001c0368033022a0d5c08386bd0f3a2e140e782951556504c5fb815701ba02ac1f187228157504c3ce871b0a3202acb61812d285a1dc436b814081bb1e7435e84f32cdd02ae157806701560d1c1cd8d3c815714640c380ab003a0372055c2e90f3a0c9c01387d701562854b374187802e015cae6832082af04543ce86bd170a1c6c28c843107ca13d432b866d032e07ec12e9370825b209441483bb20ba0ce2083c033022a1464003806d054e031caa181cf2d8a0f9ca098aaa812f00cc08a8aab012e14643d393e104cd025e08a8059000e065c0368007044e000413280331556025c3d98193017a0454b8082f1208604b4083850904ed04b65fb839b0872019a083c05906be36e40fb40d789e611c205ec1010f0e3ada04bc11500b201b40038227000200cc1ab82a7018e255405681d1039e064c01380eb2cba156c1e195cb02ae061c2388b45269a025c09640a784721f0c0c94007800e406c0b782f1069a0ccc83495f920b1001e036816f000204041878ea5069a0ccc75e95f91d59000606b8e1705de377c13e8033022a073c00082951c2a029c0038e23020e384c9f0826505661e1ca0088a30959001e6ef8e1705de09f400082951c2a029c0df81cf006611141138e1308660ab455580bd04ca1b2c38c89a1114a214c0f181e1000e0d5494d815b1c3e06443e687d3122e1aac714419185de49dc1a08e0a82b713cc9f440bd8f5e045428c94130e3650b45fb881707360d6c0ef40019c5638941538e17006604540008a610f7209943c18192800338941538e1705de377c13e81cf03a200cc2228e230f1a064c3d380bd04ca384c0ad8599056e0bbc13e85bb12821ce44928e1f264e11c4b5684d3000200145c6415b8e2a0adc177827d0b7625041eb89251c3e4c9cb6c8600820f388c70b82ef1bbe09f40198445052a385471582ad014e1b2413e811506ae1ecc0c9878704ca1464a098bf70736019c4818249114a0d5442984cd2d5a011c01380ddab9603a206bc16f1c220bbc1a683331c5257e470c40bd822a02b4177835700b203acb2e832b02b64d3470c4097806604540b78101061e3ae42198097047e016416a812706563ab204bc22714c23a9c1028eba8067036c24e82bd020e0472015c7230037036c00d906b0056041475f402b803601b46ad8131032a048c27b8357023a046c01d804f012616a412c924f091619e4119833f205d006e00d8037006638ac04b8ebf022e00acb479057073a029c139829b017a40bc43588672c52218485586b126e64104c6a868f009659ec85a86cd0e15025e06d801b006e064c858878b215600cc71581311d7e065427b828909ba3f54139800310d64bbc3b5909900864ad435a90b726660d348174033803600dc0c98adb1ab604c406d8ebf032a13dc01990b11faa1e2c14484dd215609cc00182f310d6426497786a7006a4a1c65040339d7e04347b280a51322) (ReplayFast.packedGroup 6 0x1c8a030c00f015e0ef41df8159022209cc0ca8043075e0e8c35d97c3137604fc09d852d003e009c030815f0709056611d806c82af1644ac99434813b109404e815881af010c27885a707a902be00781950086035c15481570a5a11ec12f8683015d055e278864b07a902be0078157030e065402180d70552039c01b80af08e211040bc819f8e4631d206bc6bb01ad061e00784cf02de079435d872108e20f7400680430c96272c12f4159a2123c9c7cd92352cfa39aa0abc159036a055c0cf864b030e003c0b789cb0d76079a0cfc00f07ba1d0c0b7418782ae06d40ac800f02de108c35d873d0f6611c401f96552c11055e0da81590f6e081c0c3800f02ae0aa20c3c20702b21edc0da800f0552061c325819e840f05643df81b5001e142c1ee86bf07aa010c9fc41b582b2003c27984f1099e16943d587bf036a066c101c637030a05fc3f141fb88522b3469141b5801e134c3be819b055218dc0c2817f030604e412f923922123c9c91a871325a90566057842b09e613c422980c102b106a668e8cf701ea34820acc159013a109434f908e82b3003c154852d0e4605620cfc6830a5a097a057c0af0d7613cc0c3c471033e0f72095cf3f1f5a03d473940af815e039c0ca40af8c8e0a04057812a82b307143bc821304be090c34188a682af0f541ee800d2da104ae0958194815f003c05782a9088205e416c40af8bf24bcc02184710d06191c00782a90a5a11ec12f40a9801e05ba04dc0ad009e03aa02bc43504a6095420c815880671464210400f8d8601140548471001e0a6c02b83bf2ca200ca02bc09b001e0a6c05495390382011436189bb29ce081c238833d113a02bcbff966f294613bc38e8057030e0cec0408a110a520b0c192842100a602d4033824302ad061e12c84b880af5ffc1ec833d0676020402b83c908f6066c09980670c5605fc4fe87db02af1c8c61340af801e1cf404d829b015254e4a7386c3008a11c419e89bb113a06a40e083d908f6066c040862b02fe03b408a409b8152539c361804508e2122440c800f053622740e083d9015e020412b96c50229003e3618045015211c4a73800f091222740078273054e055c0e080450d8626ec05494e7040e11c40c382d501be016411f8383072a0efc39192b90136064a0c3c89d02ae003c055c2730229003e0ab81c1008a1b0c4dd80a929ce081c238833d113a06a40c392f7051a08c41118203043a003cbbc847d004e28442ed888903f5003e0c981c10842003c1e480ab1c420cec12c83230369087610e85892d890876103833d0cb211f447483c92836144c1ec847b02461cb407642038152011436189bb03822274a73847102ae061c11882070a5a080a103c0170276096a101c819067a009c19d83c904ae5b1450881fb88f6065e12183e904d5061e00081578152539c361804508e222740e0808107b102a6054819481db016403393710fb619f40c38c26815307ec0c98197002e1b0c02289bb02ae22740d4944b0b460edc21683d10182048c27b862b015213cc076827303ba01ec153811509824dc409c87db0e461432076c01707a218ac09180c1085a064c0e0820300020a34118822301da176c10386732e2608740d5826b26320fa210ec7f90821081e1f28723090a0534508824304d503b6033941b26e203b4c9d8205858a1f6c33e8c26840703040e0822f044a013c0ce82a7058a080cb89836a84070f9426098e88153055c0228197002e0f44a2583b703f6064c44e94fb053607f42a880a883fb01ec08e41fb832e055c0ca944b076e1b0c02283d7113a0bec0cb801702ae07ec3a282a70e520f44a7d8001081d07ee2d1889d05f627bc0cb801702ae01140e0842d07a20454060819d00f60894162836a836b0a5c0da41578d8601140ab889d03822994a73903902d107ae1e1819283c700dc0c941e18fc6309a06ed6c501b903de14380f68177188c05d41db8832019a0ecc7bf0325073e0e7867a83a30bdc0c941cf85720ad20b6c2310625058619b84910759057601d819c82874a0c0ae945d048d046609882cf07323e3478780f51cb103be7108279020e0e6c74040838382020c15440998b9e02643c2820281772f24106821e801f064c007853f0b3901be17d81d102dd0026004864900de04b4391406f8a7a1a2c340874b032600242d183b7027e134c5c0806f0da61b6436e841328de0a6c14881db24aa3cdc88e862f231101be00485a3170214f434586810e96064c1db813f028604ec2c884d300de1b4436786cd079e51bc0ec81f903b6451c92e8dcb0bc202ec947937126de046205dd1c11e6e02ec05a800302c221ac1aa80ee817703cc9b7406f8012168c09f81430b22007c1d4801f002a121c03786d52d8617842aa824680df1b7c3ff82468013073c0a186490b2214f4346868b0d02007c27d9749291a395c9e78627098a16dc2e5833d017605b4870800900de1d2c39181930eee0784b1d829b060613aa0f0c83503c2083cad383b505b10786224830300f6019cc29855107c101be29e868d00de1d143cf87c705fd002687085cb291a14f4346800903c201bc3a2879f0f8e081a0f0c1930e460aac0efc54d0a6e32da0b6c68d03d607b499a84988177007ca4685b7008e19240e793cf067a172cba484fb098a04fc2cc853d0d161a0426986d30d9a076405d81930e96)))) (q (q (ReplayFast.packedGroup 6 0xebc295868d0266038c09c80ed02d2029c03b40e380ce1b6415783df0356038c0ff84aa81db121c41d86df03da090a071c53b105a05841e040a780ce03740c883cd0be2130a02ac055014e039c35b80b50006102c202840f075e114c09187231c72053448885c50d9a038a073c003002e0a6c21b40a78006015420783af014e09cc1e7401d84060072053c64d00aa1104318862b0c6e02660c282a080ab000c207840b00aa02640f280b10d3e196c326805f06b2289c0b74099935e00bc02a8003081e193404c8275030a11aa04cc64d14460a9a02ac0550006103c1d0830c80ab000c20783af0d622dbc0c4870b0462049201bc745006d014615383b1006d013600785d4806f02a427e40038c9a0134053800301ce015401b821b014e00dc18680a7006e193427b805109f5000e27b8003014e00dc32684fb0c9a11ec23080508007000c0538037032619344c8844109ee11ec0c184fb3046026402840e78c9a1aec03840558cce0152071c1930d3e10940eb4055814e00dc0154003814e00dc3268003087600aa001c0a7006e193400184c5277a13ec38d86bb146e038c13982910882065423d80548007029c01b864d0d220b5c3ba80e300061b349ab87250395038e05380370c9a11040ca84f729f62e140ee40038006029c01b87228007038c053803705ae1a4432680030882065423d85a9030653ec3bc807b0e360152001c0e3014e00dc16b819309a604c40738e7124aa3cdc37186e900062e141224003801e000cb19911c81cf029c01b81df0325038e326807081bb0e5c4d384ec80c31eb403095908177094c03340af876619ea053c35700da04740fe85a880c302fc0544051802e0144015405d83c2019a02ac0670c5618c402180b501ce0f5cbd685a3003e09640768117040a06b2028c0170c9a04b2014c01701b50076793923b1cd6450488483b922f9005e00b88190015005e00e80af0016191c17e825705ee0efc0078017094a0aa200bc0170325007600586470a5a003c23d982303ca02bc00582f505ee191c12b847b05fa0e8c1de831310320654b62813b2f85005e3fc96c5082100569d680668017003c233800b0c96003c2d58198801702bc00b800b078a057a005c0af002a007400b800b077a115421096c5076613c4014865b0c525b0c0d381010e4602ec6ea4029802e002c00a842109e202bc030801d001e04ac15483bd033618dc0c28b650e46037200bc00f00c205bc00e8017002a02bc1df83bd069e1a0407d877d0786038c3d582fb0f7e0154b6281fb014e01440d4802903e64db40f8805d06ca530a07dc0af06fe1a14341800f00c20aa400a842101f6196408c977d286a272cacc41198d0a03ec00780610d060aa408c847b2ca9046634280fb08f61a14057837f002a1084007806102de0c4c00e9853023103ee057837f002a1084007806102de0c4c1bc82a9003a0e8c1de861f0c4206540a18529257603ec13581210e460532090c57f024e132c508927681f7003c03082a90fca007400a80af077e0e8c1de834f01f604820a1c0af002a00741df83bd001e02b4b2e8059047903ee1da80fa82570ef40ab83c50e465b140d4411980ce0f141df83a3077a0d3c154934f0a521de4006847525760484391811882431f6c4168d350352553428a40fb81c6003c0cf40e3803a005405783bd001e0f0c00596c50d7e038c09080fa81c705443df8c7480ab1df40a1401d80c2005c05783bf077a003c00e877d00161a0c34286bf00aa038c09583db02871eac3df81428257062c0954143a246499473986a924d104ae2268c7481c70d44c298143082e49da02ac0af003a002c35f868100c2005c00a83bd001e01540b7806f0f7e4cb43be902f1d7e42c4aef904080ab05fc340877d02de01bc3d587bf014e014401481f300aa0c62014c0291dbe3d1c74882cb112100a6aef95e12299002e05783c306621df40308017002a0efc1de800f08ea05bc005800d00521eac17d87bf01d604ac0539469112e23f49e480e30d4a1bc4363926e81c71a843788a3d0d8a07cc8a6401d802a00740608420803b02bc1e2801d02bd029e7b78e3701ea3b5a00ec17f015e1a241bc801d0ba6165c47481b0803b1c8c05783790d7e1a2434283bd02fe018400a83bf07460d3c00780a701c64aec7f9941702f200741948c74830f38ac7b28a511d7d05e644488310371038e00780af069e0ef41d183bf002a018439186bf06f2029c344817f1a8e0ff2053c6890d0a146407180a711120c4c0bc93f924ee31d20bcc23d06d2050a0afd59303290546251834d049504ee00f83d91422065a030c06109e65f0c0ca4061815e01841e184f30d760e8c09d87490e3629ca09fcebf1c5603d47b2413b827602bc03083c3002a0c4c1de83bf001e04fc11e41458c96162209fc05903860f6209dc0af00c20f0c27986bb001e17fa030c0af077a005427984210f6e1ecc1df800f2c12108c05680eb00b2056200bc015015e0efc1de800f002e003c05783bd077e054200bc1f906261efc0fa4015815e0e9c1d78409077a0d3c00780b5032a010c030801504e60794b4c8114802b0054a85838a802b06540f781f1002a005c02e86db062205141e8862b13f901860578195077e0e8c1de800f02b209cc088813b026207fc03082a907160714bbf830904a612ba09dc0af0812) (q (ReplayFast.packedGroup 6 0x440948ada80c3206414080032d3e01446e3873f009e01540a981f9052201e42a8801100c2388403497d3037101e600e801107c60752030c0510022191426284fb001e0074001810700c2147c1f183c880c30074008800309a615449168f1f22f218b4881405580a2004432284c509f6003c6e3874706ae1f9c137859501320db2028c0550006025c185801104c20144117801104c207fa028c05100aa000c04b8481017e0c2c00e80110cf6030c0e781c7044601e404e82ab037a26ac2a782bf30c229d2028c0550006025c24080bf06160074008826100a2030c0e7867b0446071c03c809d055606f44d5854f057e2f62028c00300aa0c2c03e8472809b004406d40378076175a00ec01d0022006a00ec01d006e000c3268011020900de180801d806e0074030801d009a007400881ef02661194a46819d05fd0136326801100a10076008801d009a0aa40808fd4806f03040418011006e030404180bf0276006405881030a0903060418011003a0304026816904c2063a0b4c083029700440e6819e809b0044001823106160132099c1c308c9040e4dc944e810704cc0a580830312000c2a8801109fa0edcb33809700060b94008816b0586040c4ce8f010f023c0a041c00301060704358816902f208142e885c103bd070615482a704620c2a0a5c011000604cc17282051b22363c10382630296070435b816902f2077a103c133040a004411681898d620622102c0970005080e1f183c683271df43934037806e064a035c77d00d500ae3be802a80c301840c9405d872e0172033c50b00cd015e02b806680671df4019416d8efa05b20ffc451032506461cb819083f71df421541f58efa5b8207ec0fd032505c60b8819281071df404141f38efa108207cc77d01f107c63be8e3880131df4004406f80de064a0f7c483032507b622e819283cf0aec0c9405380a6019a0b9c173032507863be86b883bf08dc03341dd8efa18920ebc5d903250736327819283971df433b41c98efa181a0e2c60d00cd04a63be8128838714940c941b9872e0b220d7c397035d06de3be82d283131df40c441b584d2064a0d6c39708d506ae3be82d6810f021c03341a990a2064a0d3c193039a019a0cfc7d9032506761cb85ac83331df42f941978efa4cea0c5c77d29f906163be877482f7133403341798efa2dba0b4c77d169d05863be87ec82bf1df43f5415d88f6019a0adc77d0fd1055e3be92ba82a31df4223414d872e59520a1c3972a8504eeac8819282731df418b413388a6019a096d6f900cd04ae2168066824b61940c9412183265d0403341198f4a019a084c77d1b7104061cb934e81ff1df4bff40fb8efa602a07bd42500cd03ce9c4806681db0e5c3bc40e9901e019a073c73d0325038e41e819281bb1ef40c940c18f76064a053c7b9032502863db8192813b1ed40c940818f66064a03cc79f0325017e1cb825e809f1df43b9403d8e86064a00ec7b1032500660c280668023017c00b8003003a0bd414080810022006401e873f098e0b8a00cc05f002e1d1c21b401180320044079403d8006007417a82810102106c0fc83f10326013c01e822f046a029c269809c807b020401e8079003a0a0432685f9034d01e600e804f2e8d00f602f803b007a01e2027c081003a0fc433680f7088205740ca400d809e03cc00680e88103007414088190ab20bd41f886570c9a017c00b8003003e0204336843708f60654296843f0e8e1cfc033812f01ee056c24f80dd032219440348b95179d0206040805f08a5020600e82811032156417a80032d8a127cc30819080f312540f2401d80be005c001801d003e01e421b829b00da0204000407980be029c154873f0e8e01e40ca801f003a0cc422080a1069200ec0ce80f7205d0286001801d078a01e406096c51c223d3c07a8ea4810302042d440798c9a017c00b843708f614b4c1181c903ca01e4326800308f6019c02f8017003a0cc4269831303f200e408480a080f3000c060864d08f600741e2833107be0c4c03f824300f20cec0408a10814f193402f8017086e11ec2969822814348ac1d5839b230501fe00180c12d8901e6060801f00f214ac00185a9014e127a03cc01f003a01e402f80c104160cc43268017088210dc0b4847b0c6218ac3a3873f067603fc0a0874f2c7a0fb203cc07f08e5007600180790142007c00e846f08d9028603c8723003a000c0ca803b01e6013cb1a801d000601e41f284c50c9a017c20d81f9002e14040c984d305360a4411a809da15640bc82b862d1d7d0076001809d027e01e404e864d08f6017c220852d0246030400b800307ca1314280851900020a6c148814d2cba016400e409d8e4601e602f80170e8a10da02fc00300aa01e43db87bf0142000c02a8079017e0cc43de87bf0f6e0a1401782a505123cfc6f984911e5d01560ca84f90b25000e00183af081e10140c9864d088211ec02a805f0106027408985a900f601b204ec067016a05ec34d84ed036e1c7a02ac4410c5618c4091864d08f6015404e82a100da0d5c2c0825900f6045402c823e813b000c326847b016a0154205840f0222044c073801f01c61a7c04e40e38006005c21b873f0e8e048c202840f0816038c9ab872308ed038e0018017086e1d1c39f828701ce09cc08984410306193423d9823024602d402a840b080a) (ReplayFast.packedGroup 6 0xc22a8007025e083464d854901b5013600194e70429009e0018009195d008e0048079004618e4011800709da01340139965120e31fc2c78208809b000c011879509da008c026800732ca241c63f953100cd0136001800700123a5c0139965120e31fca98804d0ffa071407494d10ec10136003802718fa0b02013c0030f29008e001800709da00242f78a651d2e19944838c7f00461a64203858f2a621e8c3bd87fd038a03a4a6887a080471a6c00184ed000e152406d85ef14ca3a5c332890718fe0024a988023004a1f942268820804b002408c40238006001c27685ef14ca3a5c332890718fe163c20f400d80060024003800d00461acc1e586ad0dca31f431a40238006002452b8007001a00942a48022804b0094013838914b5009e0038a7905b601348354025800e003416880230a92036c01381eb004a65b4c318a5c804b076406e800708b6005c20d81d28047000c5588a5314e2101c556400d800600340038009004600941e586e50c6a1524cb280db120e31fc2c781190d5d00960018023001a001c004802514a629242a482db01b6009c0e28a5b06fa292a013c0072d8a1f7c7a981d91ec90096012838914ed00960018023001a001c0048025038a009c026854907122ab2026c3ef000e032c06d881103b254ec0318000804f0fbc00380cb05b6006c098906b0a56028440890b1301a0e14144845a804b008c00383ef0b6a06ca011c0030012295a006c0091582001c0069965120e31fc5b48a5c801b000c55740098006008c00382810012206432f800d0fe603c452181710a72038c01296c50fbe3e9a006c0030cbe009c006804d029e32a40d486ee809b01340d486f4809b3384006c023000e009c066800905022064012817101c614e40348e71001a3e9a013c00310322c8c0048023000e14cc06d40238006002440c80250cbe001c01180270e822c7c0d480fd165e151403480e312a239c4592848b2f7d009e0128cbf0006008c012865f029e0e4c3d0402380060a0440c80250cbe29542df8aa48013002440c8025165a002432f8023029e009465f4009804e00241408894804f074423c80090352197c00380cd004622ec0a7825111de2234bb183eb05022b240908a8480470ac41c3800980060a04004880d0dc9002601280090cbe206402a400983a2206400380092a3a50ec29340098006074414088190cbe23bc44680190fe6001c0d180088033206427640098ca204bc0434007800602d400380090cbe079c56d81a901c601ca004c02303c601b40048357000e0134234800b00ae00640c18181009e009c2cf8085079a075a027c46903c601b4003807b079a013a02bc003032a04bc0cd8cd5194e192ca3b8ccc809b01b408e806b01b6023c026854119a9013e09880a700ed0136001806306ae02d403681950236021403d812f09a2066c5918caf155e18ec61140098712001e0048007048d00f6091819500a6049c095403b8006038417f402383c60632004c00303c601b4047811d0a5602d4140819506ae01e40098e9708d217b433189090dee04bc3e880d8800f1a6c00186ef00ae1ff40f18357016a00240368195025e001c153816f00de167c01d852b07fe11a40f3811900f218fca3b94bb120e239401181150192522c0d780130ebd008e0ca808f00f6089412c80228077047408d83f5015a03b40274007824606540f1806d0ffa0d5c073803d024a013408e81fd0236023c01d8259000e0894011c02307a1002605a81e300e2038c03c80750102002203ac1e3018d00260358541001101c600187fd03c60d5c05889f300ea1af40da405780e2015c0ca407183c611a4035c31d00d9015e0978057016a01ac03880790c7e52ec2a09477120e4edc03e84270b62126c033407d89ee048c3608947103600640ae87350c36493a03cc0430c1d01c600181e300ae0d5c03680b5002604f404783d5023a0ffc22687e50fa201c492684570ebd01c603888e5120e52ec2614071a91653dc068880480d7015c04f82c10c7e01ac1ff84690ec2200c4ca84a080d7015c226801a80af000c05a865f03ce00943238281095205cc3fd805702b9018600186ee80af000c02b87990f2a1e840a487ef02e9015e32980558e82053c3b04051880253a2027c7fd00ad01360ed81a68087000c3b3814f013d00de1f984c280231b0427686872fad00260018135011254e4116400380a2052c0088003001201342a880f90cba01fa00ec33f1dad002600480110055002602880110006013c0308037008600742a88055001e01e40358009009e010c0308037000600742a8805500f2061446e401d808600dc00e80110cf60edc03c4043806e007400880af006e018402780510006154402a800f008601ac0288061006e000c2a88055001e007434586d900fa01c4168823b05d501c60018551006e018400880710b8e393a03ec051092a0aa2038c0030aa201840088037009e01441488819010e03bc3fc81291f4d015600e801100060fe413d80f51c4100de0088055007e00da02ac01100aa19140384055809e06ac322801100a90186001804f00c101e602781ab00a2003c035801d002206fc05e406190325b12027c64500a200442628dc709f61d1c027803f00ab06fc338404f8c8a0044027876f02b5013e0288dc70e7e5a7c0278055052201e4030816680f3))) (q (ReplayFast.packedGroup 6 0x13b407491f70bca1be202dc00b0d81012e27681270d35011e1e480170281011600f8057102e04e406a809924b900fe09d80da807703dc06e90b08073007c03a813d01b500d617c80da805b095c254402580ae00ca00fc02500c1004e00f8012800f00ec153816f001e125c7fe80070232492403f924b14c2512408a4007807605bc0078ffd092e0a9c0168f45010201fc79f8f470d6e1b340038133074d00b627090b08047036c03180b502260d5c0368195011e021403d812f04b21b9c0cd863b0d8213b461184c2802b03dc10782910069001607b8291000a083c80d400581ee0a4475580f70e420a443708023005a03dc07680a301ee0a440118017014a0054002905e802b083c39080f705221b840fc8219009e08446fe83a72d925a6402f8014800b029400286e101ee0a4401180390922385a01cc0f7041e0a441d395e71bfa00d6036823b016a5a62011c0f70522083c09486a501ee008c05280ce804703dc1488023006a0a64087832c806b008c07b82911ea603dc148810f069a46fa011c073006a008c07b82910e42083c0a990db074a0d3419991b52bf2465a016c15300c9008e039803500e2008c8d980390151008e011803500720a340228071005a3cb488786a5007e0434b678f9f2286029410080b2807f01c429586e100b639b2016c03904e600d4146804500e201bc768803f1bde00b4023804b2d9a3b7201fc039051a00d4022852b007e043425284f70c9626ec09a8307020501be01c806f014a01f4076c6a5019f085c059407d80720a34038902880df00e401a828d008a01c403791291ed6050c0a8804c80df00e41398035051a011403880c50d4a0d2c1a6806f021a5a6c22c80b3032a00149a1802d1ce901be7a593431f61011603780710a56491c08d80c506960d34806934324d900e6011807100de00d401c899d0b5e047c9234039807201c406280350a561b8413f80451e5a0a0c887822f0482016e249867a808b14ac08b95f500b500e601a807300e214ac07691b3133a05bc3618045130a0b0c0118147012500d603980710a5600e401a807d01da26747c38d5d1e0101f601186e108aa14ac246867b006a024c13f4035807214ac24686a300e200d47a284a9009900e624686a300e601bc07b8291006a00e478140358046136c01a9528807303dc107872105221b8422a852b091a19ec039807d017a040406780f908fa080c0e2804d2f6a44d478390e70402136c01c4101817a1234295814301f2040418341538d7601f20a8c64702b9025610580952a1505363aa8054806704e406d402587120092003c193000d000e0018033000d052e0b68006828f000c238413d800607ec003413b800e000c0fa4139800e000c0f940d381a6001a09ac00307a9025e04b8006826707c4003412b82a6001a094c00700060782093c165000d049600181dd000d04860e58006823b0724003411b82c6001a08cc1e9000d04260db8006820f3034003410585d6001a081c1ab000d03fe400800681fb19a400340fb8332001a07cc197000d03de001818b000d03c62c5800681df000c65740ed881a001a074d04b000d039e4d4800681c764fc00340e1a8ca001a06ec0070006058206cc1a5000d03560af8006819f055c00340cd82a2001a063c859000d030e0018139000d0306b098006817f63e400340bd800e000c08440bb800603fc00340b1800603ec00340af97d6001a053c661000d028600380032d65027ea538006813b558c0034099ad3a001a044c2ed000d021e3ac800681071cc400340818f1a001a03fc783000d01f60019349000d01de298800680eb150c00340738f22001a038c78b000d01be3c2800680cf151c00340578a96001a02ac793000d013e3748006809b0c04003402f85ba001a015c797000d009e01180da804b000c6534023800e154429584a900550046008869a80170e3c37a4007800e0e3c00586f4801b0a3c0a68afa80170e1c003400980162b1a003c0070012002e1c486c080132b1c003c007102e0024226800b23ee1f940068343216d0036003881700120c6a003c00d000e1b02006c0070d3a002c271841f06f61bd2003c023000e0094013800d32ca244c463800b28ba0f7c8fb8ccf0c262f92013c361001500960128003000e008c5578a7932ca244c46381911ea10096001802300160024cb580f701922b2c0e284a7155e172455b402380122b04005819500460e2400194e5027a007c09b88e9004651741ef8009000e327c65a8bd706ea300c9d3812d0886335a011c009098500360018ca8801700340138023068a001c011800b12ae0e245f0400b80462994005820b004a0e240018ccd019e329a012c0070016082c2a7802314ca0dd43f2800902620cbc06d844d004a1c32005c02314ca065400587e508cd002e001812f0016001c74b804d28fa19944898879005e018c5c880550a92013c00380cd085e16d2027c003000e04bc02a8e9728fa19944898879009e54ec5e980cf280e07b465f40558006326ca038ca6809f000c00385490a9e07b464b402f80063a5c003947d0cca241c63f813d0fca00bc188950b02ee02ec0bd852d21ae051cc81404d809a1f94a85875d065d013609b87e5001204c4197850306ea11341a9870d2dae076c06a974c805f0b841e9802f05e2119c1178b76801702fc004800b009a) (q (ReplayFast.packedGroup 6 0x29c71280d731ed001e0c6800d00a2001405a800900062bc400380630031001e02680730036005c002800d00a2000400386110e5e029a006c00317b100260018bd9001a0022007c04301ee03140d6815c801b29940018001032a04bc02f8bd28007000c40c80b5000b00e400040038002003401c801f001a000c002804d2132016c75f4005800200cc014400380060004002800f00a2029c37080030066036c00b9065329a044c712400f800a0034000801b002e003c663805721290016001800d0036005c00280010066003c6638057004224dc015804f16e209cc82f400fac9e00da002c00d0006004c05e800100660144a8b80a7017e038c4868005127601543aa800f09ee008c0fb885504e62dd2007c003000200cc0289517121a24ec02a8755001e17b403780bf024e338401684a680270114000400f803e003459b8003001e29740058ad904e60072007c00100260654599812f00bd0036140865f000200cc0068035001e01940138cbf158e0344038400f800200cc0068035165a019c59e400d800200cc007806905be000c065802710fd0006006865f00022f84032801190322bc2000c001001a20640084001801a206400682e700021fe4025800d05ce000459e8cbf00ea52b40304011801a003e140865f14ba0194563400d8002009400f800d0002004406d81110226005c0268ebf1eca42640c3805b10ce42c445080bd05224d5c82b937521690036007800d054e06540f280bb0082005401e804900e6142200ac00f001a000401282a7024a1c6c05d806b021e048c0ca80b50416542c09b832500a6013402e400f800201b408a8025012500360008011003e0054107800f001a0134003400d808e04e4006401582de000439080c300da005404d8092802b02b40ac801500b203aa00fc04301ee00bc0624011806200ec65b400180360e9c008803f0001001e003801e80170e4400540758c2e002a039c109001501c647a801e8043008400f406f81e2002a033c01f018e002a032c14f003d0186057801e80bf51dc00f405b89c2007a02bc457003d014631f801e80970e4c00540478112002a021c083003d00ee03b801e806701d400f403180ce007a017c3d30015009e1f7800a800700bc00540018016006c1d3808920d6006c1d3812b003e006c1d3800103f2005c001817f0cb23afc27b8123213242ac05c924f0896138435190b105360a4481792a720ae06eca348ea1111e225c47e8027216a146405081b1027e1a2404640278d8e1c64379867f0fba02c485b4003803e000400d8257074e000c2268033002e010c05e803b05360a4409580cd004e07e405b80b9026242648558d57205e415c85a84df09ae51a438c888f114200c41268087167d010e00d83a704ae000c22690b1003e3afc0198017008500ce00f80f701065d7a001c01b074e0044005801f003611f412b83a7000200cc0018017011214ac02680ef32ca244c48688791276042c064801f003614ac27b90990a5213840a6400380c603d4023804d0b96048c7b28003106500ee005808920d50076026906a8003006c000803f00760e9c098814b0039000600d83a706c6000201dc01f0016006c1d3803b007e095c1b18373077e1b84044852b028a537455c803701fa010e2709098807f006c12b804c8077006c2958257074e0efc019803b025601b201dc00b003e1b84044804d01de047431f809d121a24ec015872f09c2125c118833f222500ce00d8257004f013475f401b8036009c01982e7009900ce01f801e80631c649ba8031049d00360068efc8063002c32a817d2ec60e7c43d402d879a002a011c0df2fcd00660728c228023007c07b809701c1003600f893f2375002e00f800b0032197c033804d01b600ec85880172132138475f400b803e1bd400c80670bde583c4838c7f0cbe0034008800b01ee013434e80f3083e1a6c1c08051020e1bac06480230155006600f86f5029e0032008c01f0dea0034c5e801f003200340d0801100850066006803100160a04021801908fa082c34e80fb005a3564b91841e8033007c37a800d0502010c033863f22a2242c46c89090dee299407386f8801b1bd400c84ed00620134005869d001a0dec20f400d803e02d402b80f31d661074045876d0a320032018c01f009600cc32f80310de9012e40c8033803e012c05a80790066107c38f84ed01fe241c63f858d0d35012e261801f0e3e03fc48388e501a61a6a012c025003d00ce005869d0e3e00cc02580430d82013437a869b0bee052406083fb01e5012e005804b0eae4e9c3a0404b803e01dc27680b5274e04e41828120806700cc02280950096138c2268099060a02d4095810523a1012e319838d0dd9011600f813b007f01d406d4033803e010c033803f003e010c033803314ca010c0aa8091025e1bd437c87cb128900b600f83f728c203fa005c05b14ca1be400582810985002e00f800b00ae00b45a18907276e027c34d400b803e02d440b802d00161b0440a8281098618fc03385b90de900b6016804b016a011400580608097002c030805e808b012c03c402d80ca0114016805f80b6017c37a812d09861a6c20384ec80cb007c05a82e700f21bd431f806722a21a6c27680d9120d0116005804500c30a043604045902e1134022405f80b6130c00f863f0d36107c63e87f50806) (ReplayFast.packedGroup 1 0x10006004400080030cbe01945f0400180060024002800b000e00041398b488003006c0028007032a044c168800d00a2000402180f7001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35000 : (runProg 6 (evenMask 217) (s35000,get4 s35000 0) p35000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3047 u124 124),Z7276,(R u1 Z3 1)⟩,⟨Z993,(R (R (R Z4824 u62 62) u87 87) u126 126),Z7772,Z993⟩,⟨Z1589,(R (R Z5696 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u107 Z2275 107),Z6740,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z177,Z3439,(R (R Z7365 u16 16) u80 80),Z177⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨(R u107 Z1819 107),(R (R Z5800 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),(R Z6888 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3733,(R Z7460 u64 64),Z365⟩,⟨Z1243,Z5267,Z1243,Z1243⟩,⟨(R Z1994 u70 70),(R Z6042 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2667,(R Z6978 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4340,Z7613,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u28 Z1422 28),(R Z5461 u124 124),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2097,Z6404,Z2097,Z2097⟩,⟨Z2843,Z7111,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,(R (R Z7299 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u28 Z1009 28),Z4875,(R Z7795 u64 64),(R u28 Z1009 28)⟩,⟨(R Z1620 u87 87),(R (R Z5730 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2316 109),(R (R Z6773 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z193,Z3517,(R (R Z7386 u16 16) u80 80),Z193⟩,⟨(R Z1142 u70 70),(R (R Z5027 u62 62) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1867,(R (R Z5830 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2523 49),(R Z6915 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z429,Z3799,Z7480,Z429⟩,⟨(R Z1301 u90 90),(R Z5289 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2043,(R Z6166 u64 64),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R Z7011 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z724,Z4554,Z7653,Z724⟩,⟨Z1477,(R Z5507 u124 124),Z1477,Z1477⟩,⟨Z2178,Z6518,Z2178,Z2178⟩,⟨Z2871,Z7158,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3300,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z4901 u62 62) u124 124) u126 126),(R Z7822 u64 64),(R Z1041 u92 92)⟩,⟨(R Z1673 u92 92),Z5762,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u45 Z2334 45),Z6809,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z270,Z3613,Z7412,Z270⟩,⟨Z1162,(R (R Z5049 u62 62) u126 126),Z1162,Z1162⟩,⟨Z1889,(R Z5851 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R Z6932 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3854,(R Z7545 u64 64),Z500⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R Z5325 u62 62) u126 126),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2060,(R (R Z6248 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2772,(R Z7031 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4700 u124 124),(R Z7677 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1514,(R Z5550 u87 87),Z1514,Z1514⟩,⟨(R u43 Z2224 43),Z6638,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2887,(R (R Z7180 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨Z139,Z3353,(R (R Z7337 u16 16) u80 80),Z139⟩,⟨Z1095,Z4942,Z7843,Z1095⟩,⟨Z1768,Z5779,Z1768,Z1768⟩,⟨(R Z2456 u64 64),Z6851,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z335,Z3675,Z7430,Z335⟩,⟨Z1215,(R (R Z5220 u62 62) u126 126),Z1215,Z1215⟩,⟨Z1962,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1962,Z1962⟩,⟨Z2628,(R Z6959 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z559,Z4012,Z7579,Z559⟩,⟨Z1398,(R (R Z5388 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2081,Z6304,Z2081,Z2081⟩,⟨Z2810,(R (R Z7065 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z958,Z4769,(R Z7711 u64 64),Z958⟩,⟨Z1573,(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),Z1573,Z1573⟩,⟨(R u107 Z2241 107),(R Z6716 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7215,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3121 45),Z7285,(R u1 Z18 1)⟩,⟨(R u28 Z997 28),Z4859,Z7777,(R u28 Z997 28)⟩,⟨Z1594,(R (R Z5703 u62 62) u126 126),Z1594,Z1594⟩,⟨(R u45 Z2300 45),Z6745,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z181,Z3464,(R (R Z7371 u16 16) u80 80),Z181⟩,⟨Z1115,(R Z5009 u124 124),Z1115,Z1115⟩,⟨Z1833,(R Z5811 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z6895 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3759,(R Z7467 u64 64),(R Z377 u16 16)⟩,⟨Z1247,Z5271,Z1247,Z1247⟩,⟨Z2017,(R Z6054 u70 70),Z2017,Z2017⟩,⟨(R Z2676 u124 124),(R Z6987 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4392 u87 87),(R Z7622 u64 64),(R u109 Z659 109)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R (R Z5479 u62 62) u126 126),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨Z2101,Z6452,Z2101,Z2101⟩,⟨Z2850,Z7115,Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z35,Z3242,(R (R Z7303 u16 16) u80 80),Z35⟩,⟨Z1021,(R Z4880 u124 124),Z7799,Z1021⟩,⟨(R Z1624 u87 87),(R (R Z5745 u62 62) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2320 109),(R (R Z6777 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3524,(R (R Z7390 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R Z1146 u70 70),Z5031,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1875,(R (R Z5837 u62 62) u126 126),Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R Z7485 u64 64),(R u65 Z446 65)⟩,⟨Z1306,Z5294,Z1306,Z1306⟩,⟨Z2048,Z6186,Z2048,Z2048⟩,⟨(R u113 Z2725 113),(R Z7016 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4574,(R Z7659 u64 64),(R Z749 u16 16)⟩,⟨Z1494,(R (R Z5529 u87 87) u124 124),Z1494,Z1494⟩,⟨Z2200,(R Z6530 u64 64),Z2200,Z2200⟩,⟨Z2875,Z7163,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3313 u124 124) u126 126),(R (R Z7324 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1063,(R Z4923 u87 87),(R Z7829 u64 64),Z1063⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R Z5766 u62 62) u126 126),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u109 Z2360 109),(R Z6817 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,Z3620,Z7417,Z300⟩,⟨Z1166,(R Z5055 u124 124),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R Z5858 u62 62) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R Z6937 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3866,(R Z7560 u64 64),(R u43 Z519 43)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2064,(R (R Z6264 u16 16) u80 80),Z2064,Z2064⟩,⟨(R Z2781 u126 126),(R (R Z7036 u64 64) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z883,(R (R Z4714 u62 62) u126 126),(R Z7681 u64 64),Z883⟩,⟨Z1518,(R Z5566 u87 87),Z1518,Z1518⟩,⟨(R u107 Z2228 107),(R Z6670 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2891,(R (R Z7184 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z159,Z3373,(R (R Z7341 u16 16) u80 80),Z159⟩,⟨Z1099,Z4958,(R Z7847 u64 64),Z1099⟩,⟨Z1773,(R (R Z5784 u62 62) u126 126),Z1773,Z1773⟩,⟨(R (R Z2460 u16 16) u64 64),Z6858,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z348,Z3683,Z7435,Z348⟩,⟨Z1219,(R Z5225 u87 87),Z1219,Z1219⟩,⟨Z1969,Z5970,Z1969,Z1969⟩,⟨Z2647,(R Z6965 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4044 u62 62) u126 126),(R Z7587 u64 64),(R Z587 u16 16)⟩,⟨Z1404,(R (R Z5395 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2085,Z6318,Z2085,Z2085⟩,⟨Z2819,Z7077,Z2819,Z2819⟩⟩,⟨⟨Z971,(R (R Z4782 u62 62) u126 126),Z7720,Z971⟩,⟨Z1577,(R (R Z5661 u62 62) u126 126),Z1577,Z1577⟩,⟨(R u43 Z2245 43),(R Z6723 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7226 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3150 109),(R Z7289 u64 64),(R u65 Z22 65)⟩,⟨Z1001,(R Z4865 u124 124),Z7782,Z1001⟩,⟨Z1604,Z5710,Z1604,Z1604⟩,⟨(R u45 Z2307 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z185,Z3489,(R (R Z7377 u16 16) u80 80),Z185⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z1853,(R (R Z5816 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3763,Z7471,Z389⟩,⟨(R Z1251 u87 87),(R (R Z5275 u62 62) u126 126),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2022,(R Z6068 u70 70),Z2022,Z2022⟩,⟨(R Z2680 u124 124),(R Z7001 u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4420 u87 87),Z7628,(R u78 Z703 78)⟩,⟨(R u28 Z1430 28),Z5487,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6472,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z7139,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,(R (R Z7307 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1028,(R Z4886 u124 124),Z7808,Z1028⟩,⟨(R u28 Z1630 28),(R (R Z5752 u62 62) u126 126),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 Z2324 109),Z6784,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3545,(R (R (R Z7394 u16 16) u64 64) u80 80),(R u65 Z237 65)⟩,⟨Z1151,Z5035,Z1151,Z1151⟩,⟨Z1880,Z5842,Z1880,Z1880⟩,⟨(R u113 Z2549 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3823,(R Z7500 u64 64),(R u26 Z462 26)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5298,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2052,(R Z6230 u64 64),Z2052,Z2052⟩,⟨Z2750,(R Z7022 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z772 u80 80),Z4590,Z7668,(R Z772 u80 80)⟩,⟨Z1500,(R (R (R Z5540 u62 62) u87 87) u126 126),Z1500,Z1500⟩,⟨Z2204,Z6582,Z2204,Z2204⟩,⟨Z2879,Z7168,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,(R (R Z7328 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1068,Z4928,Z7834,Z1068⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5770,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6824,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z320,Z3641,Z7421,Z320⟩,⟨Z1201,Z5200,Z1201,Z1201⟩,⟨Z1939,(R Z5863 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R Z6942 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3881,Z7567,(R u107 Z545 107)⟩,⟨(R u26 Z1327 26),Z5364,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2068,(R (R Z6278 u16 16) u80 80),Z2068,Z2068⟩,⟨(R Z2785 u126 126),(R (R Z7054 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z922,(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z7686 u64 64),Z922⟩,⟨(R u26 Z1524 26),(R Z5573 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2233 107),Z6694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),Z7190,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z164,Z3382,(R (R Z7346 u16 16) u80 80),Z164⟩,⟨Z1103,(R Z4971 u87 87),(R Z7851 u64 64),Z1103⟩,⟨Z1780,Z5789,Z1780,Z1780⟩,⟨(R Z2483 u80 80),(R Z6873 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z352 u87 87),Z3690,Z7442,(R Z352 u87 87)⟩,⟨Z1223,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1223,Z1223⟩,⟨Z1980,Z5994,Z1980,Z1980⟩,⟨Z2651,(R Z6969 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4246 u62 62) u126 126),Z7600,(R Z613 u80 80)⟩,⟨(R Z1410 u92 92),(R (R Z5410 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2089,Z6336,Z2089,Z2089⟩,⟨Z2834,Z7086,Z2834,Z2834⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4797 u62 62) u126 126),(R Z7726 u64 64),(R Z984 u87 87)⟩,⟨Z1581,Z5668,Z1581,Z1581⟩,⟨(R u43 Z2249 43),(R Z6728 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),(R Z7237 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),(R (R Z7294 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1005,Z4871,(R Z7790 u64 64),Z1005⟩,⟨Z1611,Z5721,Z1611,Z1611⟩,⟨(R u45 Z2312 45),(R (R Z6768 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z189,Z3498,(R (R (R Z7382 u16 16) u64 64) u80 80),Z189⟩,⟨Z1132,Z5020,Z1132,Z1132⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R Z6905 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3774,Z7476,(R Z402 u70 70)⟩,⟨Z1270,Z5280,Z1270,Z1270⟩,⟨Z2032,(R Z6086 u70 70),Z2032,Z2032⟩,⟨(R u49 Z2694 49),(R Z7005 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4508 u62 62) u126 126),Z7638,(R (R u78 Z720 78) u80 80)⟩,⟨Z1467,(R (R Z5501 u62 62) u126 126),Z1467,Z1467⟩,⟨Z2155,(R Z6492 u64 64),Z2155,Z2155⟩,⟨Z2867,Z7149,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3262,(R (R Z7315 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),(R Z4895 u124 124),(R Z7814 u64 64),(R Z1037 u92 92)⟩,⟨Z1655,Z5757,Z1655,Z1655⟩,⟨(R u109 Z2328 109),Z6794,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z260,Z3569,Z7399,Z260⟩,⟨Z1158,Z5042,Z1158,Z1158⟩,⟨Z1885,Z5846,Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3828,Z7517,Z489⟩,⟨(R u26 Z1315 26),(R Z5307 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2056,(R (R Z6238 u16 16) u80 80),Z2056,Z2056⟩,⟨(R Z2760 u62 62),(R Z7027 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z776,(R (R Z4644 u62 62) u126 126),Z7673,Z776⟩,⟨Z1507,(R Z5545 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2214 43),Z6622,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2883,(R (R Z7175 u16 16) u80 80),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R (R Z7332 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),Z4933,(R Z7839 u64 64),(R Z1090 u87 87)⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6838 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z328,Z3654,Z7426,Z328⟩,⟨Z1206,(R (R Z5206 u62 62) u126 126),Z1206,Z1206⟩,⟨Z1955,(R (R Z5868 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2614 113),(R Z6950 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3885,Z7573,(R u107 Z554 107)⟩,⟨(R u28 Z1362 28),Z5377,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2077,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2077,Z2077⟩,⟨Z2796,(R (R Z7061 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z933 u90 90),Z4741,Z7702,(R Z933 u90 90)⟩,⟨(R u78 Z1553 78),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2237 107),(R Z6712 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,Z7198,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z172,Z3399,(R (R (R Z7352 u16 16) u64 64) u80 80),Z172⟩,⟨Z1107,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1107,Z1107⟩,⟨(R u43 Z1789 43),(R Z5793 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R Z6882 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3713,Z7456,Z357⟩,⟨Z1239,(R (R Z5256 u62 62) u126 126),Z1239,Z1239⟩,⟨Z1990,(R Z6028 u64 64),Z1990,Z1990⟩,⟨Z2660,(R Z6974 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4300,Z7606,(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2093,(R Z6348 u64 64),Z2093,Z2093⟩,⟨(R Z2838 u87 87),Z7101,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z989,(R (R Z4811 u62 62) u126 126),(R Z7731 u64 64),Z989⟩,⟨Z1585,Z5672,Z1585,Z1585⟩,⟨(R u107 Z2269 107),Z6734,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7247 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u28 Z3067 28),(R Z7277 u64 64),(R u1 Z4 1)⟩,⟨(R u28 Z994 28),(R Z4846 u124 124),Z7774,(R u28 Z994 28)⟩,⟨Z1590,(R Z5699 u124 124),Z1590,Z1590⟩,⟨(R u107 Z2277 107),Z6742,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3460,(R (R Z7366 u16 16) u80 80),Z178⟩,⟨Z1112,Z4998,Z1112,Z1112⟩,⟨(R u107 Z1827 107),(R (R Z5805 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),(R Z6889 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3735,Z7462,Z366⟩,⟨Z1244,Z5268,Z1244,Z1244⟩,⟨(R Z1995 u70 70),(R Z6044 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2670,(R Z6979 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4362 u62 62) u126 126),(R Z7617 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u28 Z1423 28),(R (R Z5462 u62 62) u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2098,Z6416,Z2098,Z2098⟩,⟨Z2844,Z7112,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3238,(R (R Z7300 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1016,Z4876,(R Z7796 u64 64),Z1016⟩,⟨Z1621,(R (R Z5736 u62 62) u126 126),Z1621,Z1621⟩,⟨(R u109 Z2317 109),(R (R Z6774 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3519,(R (R (R Z7387 u16 16) u64 64) u80 80),Z194⟩,⟨Z1143,Z5028,Z1143,Z1143⟩,⟨Z1870,(R Z5832 u124 124),Z1870,Z1870⟩,⟨(R u49 Z2525 49),(R (R Z6916 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R Z7482 u64 64),(R u65 Z434 65)⟩,⟨(R Z1302 u90 90),(R (R Z5290 u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2044,(R Z6168 u64 64),Z2044,Z2044⟩,⟨(R u113 Z2718 113),(R Z7012 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4556,Z7654,(R Z746 u16 16)⟩,⟨Z1484,(R (R Z5508 u62 62) u126 126),Z1484,Z1484⟩,⟨Z2196,Z6520,Z2196,Z2196⟩,⟨Z2872,Z7159,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,(R (R Z7320 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1042,(R Z4902 u124 124),Z7824,Z1042⟩,⟨(R (R Z1674 u80 80) u92 92),Z5763,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u109 Z2356 109),Z6811,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3614,Z7414,(R Z271 u14 14)⟩,⟨Z1163,(R Z5051 u124 124),Z1163,Z1163⟩,⟨(R u45 Z1892 45),(R (R Z5852 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z6933 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3859,Z7548,(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5333 u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2061,(R (R Z6252 u16 16) u80 80),Z2061,Z2061⟩,⟨Z2773,(R Z7032 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4702 u62 62) u126 126),Z7678,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1515,(R Z5551 u87 87),Z1515,Z1515⟩,⟨(R u43 Z2225 43),Z6646,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,(R (R Z7181 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z141,Z3357,(R (R Z7338 u16 16) u80 80),Z141⟩,⟨Z1096,(R Z4949 u124 124),Z7844,Z1096⟩,⟨Z1769,(R Z5780 u124 124),Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6855 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z341,Z3677,Z7431,Z341⟩,⟨Z1216,Z5221,Z1216,Z1216⟩,⟨Z1964,(R Z5954 u70 70),Z1964,Z1964⟩,⟨Z2640,(R Z6960 u70 70),Z2640,Z2640⟩⟩,⟨⟨Z565,Z4016,Z7583,Z565⟩,⟨Z1400,Z5389,Z1400,Z1400⟩,⟨Z2082,Z6306,Z2082,Z2082⟩,⟨Z2815,(R (R Z7066 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z959,Z4774,Z7713,Z959⟩,⟨Z1574,(R (R Z5585 u87 87) u124 124),Z1574,Z1574⟩,⟨Z2242,(R Z6718 u70 70),Z2242,Z2242⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7216,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3143 109),(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨(R u28 Z998 28),Z4861,Z7779,(R u28 Z998 28)⟩,⟨Z1599,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1599,Z1599⟩,⟨(R u45 Z2301 45),(R (R Z6748 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z182,Z3465,(R (R Z7373 u16 16) u80 80),Z182⟩,⟨Z1121,(R (R Z5010 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1837,(R (R Z5812 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R Z6896 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3760,Z7468,(R Z378 u16 16)⟩,⟨(R Z1248 u87 87),Z5272,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2018,(R Z6056 u70 70),Z2018,Z2018⟩,⟨Z2677,(R Z6988 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u109 Z660 109),(R Z4408 u87 87),Z7623,(R u109 Z660 109)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5481,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6458,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z7125,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3244,(R (R Z7304 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1022,(R (R Z4881 u62 62) u126 126),(R Z7802 u64 64),Z1022⟩,⟨Z1625,(R Z5747 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2321 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3525,(R (R (R Z7391 u16 16) u64 64) u80 80),(R u65 Z231 65)⟩,⟨(R Z1147 u70 70),Z5032,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1876,Z5838,Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,Z7486,(R u65 Z449 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5295 u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2049,Z6206,Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R Z7017 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z750,(R Z4578 u124 124),Z7665,Z750⟩,⟨Z1497,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1497,Z1497⟩,⟨Z2201,(R Z6532 u64 64),Z2201,Z2201⟩,⟨Z2876,Z7164,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3314 u126 126),(R (R Z7325 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1064,Z4925,(R Z7831 u64 64),Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5767,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6820,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z308,Z3632,Z7418,Z308⟩,⟨Z1167,(R (R Z5056 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u109 Z1930 109),Z5859,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R Z6938 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R Z7563 u64 64),(R u43 Z522 43)⟩,⟨(R u26 Z1324 26),Z5353,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2065,(R (R Z6266 u16 16) u80 80),Z2065,Z2065⟩,⟨(R Z2782 u126 126),Z7049,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4716 u62 62) u126 126),Z7682,(R u26 Z894 26)⟩,⟨Z1519,(R Z5567 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2229 107),(R Z6672 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2892,(R (R Z7185 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z160,Z3375,(R (R (R Z7342 u16 16) u64 64) u80 80),Z160⟩,⟨Z1100,(R (R Z4964 u62 62) u126 126),(R Z7848 u64 64),Z1100⟩,⟨Z1775,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1775,Z1775⟩,⟨Z2475,(R Z6862 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z349 u87 87),Z3684,Z7438,(R Z349 u87 87)⟩,⟨Z1220,(R Z5227 u87 87),Z1220,Z1220⟩,⟨Z1970,Z5972,Z1970,Z1970⟩,⟨Z2648,(R Z6966 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z593,(R (R Z4114 u62 62) u126 126),Z7597,Z593⟩,⟨(R Z1407 u92 92),Z5396,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2086,Z6320,Z2086,Z2086⟩,⟨Z2821,Z7078,Z2821,Z2821⟩⟩,⟨⟨Z972,Z4789,(R Z7722 u64 64),Z972⟩,⟨Z1578,Z5662,Z1578,Z1578⟩,⟨(R u43 Z2246 43),(R Z6724 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7227,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3151 109),(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨Z1002,(R (R Z4866 u62 62) u126 126),Z7783,Z1002⟩,⟨Z1605,Z5713,Z1605,Z1605⟩,⟨(R u45 Z2309 45),(R (R Z6765 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z186,Z3491,(R (R Z7378 u16 16) u80 80),Z186⟩,⟨Z1126,Z5016,Z1126,Z1126⟩,⟨Z1856,Z5818,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,Z3764,(R Z7473 u64 64),Z398⟩,⟨(R Z1252 u87 87),Z5276,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2026,(R Z6074 u70 70),Z2026,Z2026⟩,⟨Z2681,(R Z7002 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z716 78),Z4470,(R Z7629 u64 64),(R u78 Z716 78)⟩,⟨(R u28 Z1432 28),(R Z5491 u124 124),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6476,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),Z7140,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3258,(R (R Z7308 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z4887 u62 62) u126 126),Z7810,Z1031⟩,⟨(R u28 Z1636 28),Z5753,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u109 Z2325 109),Z6786,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3546,(R (R Z7395 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1152,Z5037,Z1152,Z1152⟩,⟨Z1881,Z5843,Z1881,Z1881⟩,⟨(R u113 Z2550 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z463,Z3825,Z7507,Z463⟩,⟨(R u26 Z1312 26),(R (R Z5301 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2053,(R Z6232 u64 64),Z2053,Z2053⟩,⟨(R Z2756 u62 62),(R Z7023 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z773 u80 80),Z4608,Z7669,(R Z773 u80 80)⟩,⟨Z1501,(R Z5541 u87 87),Z1501,Z1501⟩,⟨Z2206,Z6584,Z2206,Z2206⟩,⟨Z2880,(R Z7169 u64 64),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,(R (R Z7329 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1076,Z4929,Z7835,Z1076⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5771 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6825,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z321,Z3649,(R Z7422 u64 64),Z321⟩,⟨Z1203,Z5201,Z1203,Z1203⟩,⟨Z1943,(R (R Z5864 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z6943 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3882,Z7569,(R u107 Z547 107)⟩,⟨(R u26 Z1332 26),(R (R Z5371 u62 62) u126 126),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2069,(R (R Z6282 u16 16) u80 80),Z2069,Z2069⟩,⟨(R Z2786 u126 126),(R (R Z7056 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4730 u62 62) u126 126),(R Z7687 u64 64),(R Z930 u90 90)⟩,⟨(R u26 Z1530 26),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2234 107),(R Z6698 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),Z7191,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z165,Z3388,(R (R Z7347 u16 16) u80 80),Z165⟩,⟨Z1104,(R Z4972 u87 87),(R Z7852 u64 64),Z1104⟩,⟨Z1781,Z5790,Z1781,Z1781⟩,⟨(R Z2484 u80 80),(R Z6877 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z353,Z3707,(R Z7443 u64 64),Z353⟩,⟨Z1224,(R Z5234 u87 87),Z1224,Z1224⟩,⟨Z1981,Z5996,Z1981,Z1981⟩,⟨Z2652,(R (R Z6970 u64 64) u70 70),Z2652,Z2652⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4248 u62 62) u126 126),Z7601,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1411 u92 92),(R (R Z5413 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2090,Z6342,Z2090,Z2090⟩,⟨(R Z2835 u87 87),Z7090,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z985 u87 87),Z4798,Z7728,(R Z985 u87 87)⟩,⟨Z1582,(R Z5669 u124 124),Z1582,Z1582⟩,⟨(R u43 Z2250 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3015 43),Z7239,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),(R (R Z7295 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u28 Z1006 28),Z4872,Z7791,(R u28 Z1006 28)⟩,⟨Z1614,(R Z5722 u124 124),Z1614,Z1614⟩,⟨(R u109 Z2313 109),(R (R Z6770 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z190,Z3500,(R (R Z7383 u16 16) u80 80),Z190⟩,⟨Z1134,Z5021,Z1134,Z1134⟩,⟨Z1863,(R (R Z5826 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2519 113),(R Z6906 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3793,Z7477,(R (R Z403 u70 70) u80 80)⟩,⟨Z1292,Z5281,Z1292,Z1292⟩,⟨Z2035,(R Z6094 u70 70),Z2035,Z2035⟩,⟨(R u113 Z2708 113),(R Z7006 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4536,Z7639,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1468,(R Z5503 u124 124),Z1468,Z1468⟩,⟨Z2175,Z6504,Z2175,Z2175⟩,⟨Z2868,(R Z7151 u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,(R (R Z7316 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1038,(R (R Z4896 u62 62) u126 126),(R Z7816 u64 64),Z1038⟩,⟨Z1660,(R Z5758 u124 124),Z1660,Z1660⟩,⟨Z2329,Z6801,Z2329,Z2329⟩⟩,⟨⟨Z263,Z3591,Z7406,Z263⟩,⟨Z1159,(R Z5044 u124 124),Z1159,Z1159⟩,⟨Z1886,(R Z5847 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3829,(R Z7521 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1316 26),(R (R Z5308 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2057,(R (R Z6242 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2763,(R Z7028 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4668 u62 62) u126 126),Z7674,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,(R Z5547 u87 87),Z1509,Z1509⟩,⟨(R u43 Z2221 43),Z6624,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2884,(R (R Z7176 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R (R Z7334 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z4934 u124 124),Z7840,(R Z1091 u87 87)⟩,⟨Z1754,(R Z5776 u124 124),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6848,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z330,Z3656,Z7427,Z330⟩,⟨Z1209,Z5215,Z1209,Z1209⟩,⟨Z1956,(R (R (R Z5869 u62 62) u124 124) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z6954 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3886,Z7574,(R u107 Z556 107)⟩,⟨(R u28 Z1365 28),(R Z5379 u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2078,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2078,Z2078⟩,⟨Z2797,(R (R Z7062 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z934 u90 90),Z4743,Z7703,(R Z934 u90 90)⟩,⟨(R u78 Z1559 78),(R Z5580 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2238 107),(R Z6713 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,Z7200,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z173,Z3401,(R (R Z7362 u16 16) u80 80),Z173⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨Z1807,(R (R Z5794 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2491 49),(R Z6883 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z359,Z3715,Z7457,Z359⟩,⟨Z1240,Z5257,Z1240,Z1240⟩,⟨(R Z1991 u70 70),(R Z6034 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2661,(R Z6975 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z618,(R Z4302 u124 124),Z7608,Z618⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5443,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨Z2094,Z6356,Z2094,Z2094⟩,⟨(R Z2839 u87 87),Z7102,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z990,(R Z4816 u87 87),(R Z7732 u64 64),Z990⟩,⟨Z1586,(R (R Z5678 u62 62) u126 126),Z1586,Z1586⟩,⟨(R u107 Z2270 107),Z6735,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),Z7257,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3073 u64 64),Z7281,(R u1 Z8 1)⟩,⟨Z995,(R (R Z4847 u62 62) u126 126),(R Z7775 u64 64),Z995⟩,⟨Z1591,(R (R Z5700 u62 62) u126 126),Z1591,Z1591⟩,⟨(R Z2294 u124 124),Z6743,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z179,Z3462,(R (R Z7368 u16 16) u80 80),Z179⟩,⟨Z1113,(R Z4999 u124 124),Z1113,Z1113⟩,⟨(R u107 Z1828 107),Z5807,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),(R Z6892 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,Z3756,Z7463,Z369⟩,⟨Z1245,Z5269,Z1245,Z1245⟩,⟨Z1996,(R Z6046 u70 70),Z1996,Z1996⟩,⟨Z2673,(R Z6980 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4364 u62 62) u126 126),Z7618,(R u109 (R u78 Z654 78) 109)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (R Z5471 u62 62) u126 126),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨Z2099,(R Z6448 u64 64),Z2099,Z2099⟩,⟨Z2846,Z7113,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,(R (R Z7301 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1018,Z4878,Z7797,Z1018⟩,⟨(R Z1622 u87 87),(R (R Z5741 u62 62) u126 126),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2318 109),(R (R Z6775 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3521,(R (R Z7388 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1144 u70 70),Z5029,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1873,(R (R Z5833 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z7483,(R u65 Z437 65)⟩,⟨(R Z1304 u90 90),Z5292,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2046,Z6174,Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R Z7014 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4558,Z7655,(R Z747 u16 16)⟩,⟨Z1489,(R Z5521 u87 87),Z1489,Z1489⟩,⟨Z2197,Z6526,Z2197,Z2197⟩,⟨Z2873,Z7160,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3311 u124 124) u126 126),(R (R Z7321 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4903 u62 62) u126 126),(R Z7826 u64 64),Z1044⟩,⟨(R Z1675 u80 80),Z5764,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u109 Z2357 109),Z6812,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3618,Z7415,(R Z272 u14 14)⟩,⟨Z1164,(R (R Z5052 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z5854 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R Z6934 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z509 u90 90),Z3860,(R Z7551 u64 64),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5335 u87 87),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2062,(R (R Z6260 u16 16) u80 80),Z2062,Z2062⟩,⟨Z2776,(R (R Z7033 u64 64) u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4704 u62 62) u126 126),Z7679,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1516,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2226 107),(R Z6650 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2889,(R (R Z7182 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z146,Z3359,(R (R Z7339 u16 16) u80 80),Z146⟩,⟨Z1097,(R (R Z4950 u62 62) u126 126),(R Z7845 u64 64),Z1097⟩,⟨Z1770,(R (R Z5781 u62 62) u126 126),Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6856,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z344,Z3680,Z7432,Z344⟩,⟨Z1217,(R Z5223 u87 87),Z1217,Z1217⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨Z2645,(R Z6962 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u28 Z573 28),Z4032,Z7584,(R u28 Z573 28)⟩,⟨Z1401,Z5393,Z1401,Z1401⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨Z2816,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z960,Z4779,(R Z7717 u64 64),Z960⟩,⟨Z1575,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1575,Z1575⟩,⟨(R u43 Z2243 43),(R Z6719 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7223,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3145 109),Z7287,(R u65 Z20 65)⟩,⟨Z999,Z4863,Z7780,Z999⟩,⟨Z1601,(R Z5706 u124 124),Z1601,Z1601⟩,⟨(R u45 Z2305 45),Z6751,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z183,Z3467,(R (R Z7375 u16 16) u80 80),Z183⟩,⟨Z1122,Z5012,Z1122,Z1122⟩,⟨Z1849,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z6897 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3761,Z7469,Z385⟩,⟨(R Z1249 u87 87),Z5273,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2020,(R Z6058 u70 70),Z2020,Z2020⟩,⟨(R Z2678 u124 124),(R Z6990 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7625,(R u109 Z663 109)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5484,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6460,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R Z7127 u64 64),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3246,(R (R Z7305 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1025,Z4884,Z7803,Z1025⟩,⟨(R u28 Z1626 28),(R (R Z5748 u62 62) u126 126),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 Z2322 109),Z6779,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,(R (R Z7392 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1149,(R Z5033 u124 124),Z1149,Z1149⟩,⟨Z1877,Z5839,Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3817,(R Z7487 u64 64),Z455⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R Z5296 u62 62) u126 126),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2050,Z6214,Z2050,Z2050⟩,⟨Z2731,(R Z7018 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z764,(R (R Z4582 u62 62) u126 126),(R Z7666 u64 64),Z764⟩,⟨Z1498,(R Z5531 u87 87),Z1498,Z1498⟩,⟨Z2202,Z6574,Z2202,Z2202⟩,⟨Z2877,(R Z7166 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3315 u124 124),(R (R Z7326 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1065,Z4926,(R Z7832 u64 64),Z1065⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5768,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6822,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z309,Z3633,Z7419,Z309⟩,⟨Z1172,(R Z5194 u87 87),Z1172,Z1172⟩,⟨(R u109 Z1931 109),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R Z6940 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3875,(R Z7565 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1325 26),(R Z5360 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2066,(R (R Z6270 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2783,(R Z7052 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z906,Z4720,Z7683,Z906⟩,⟨(R u26 Z1520 26),(R (R Z5569 u87 87) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2230 107),(R Z6686 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,(R (R Z7186 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z161,Z3378,(R (R Z7344 u16 16) u80 80),Z161⟩,⟨Z1101,(R Z4969 u87 87),Z7849,Z1101⟩,⟨Z1778,(R Z5787 u124 124),Z1778,Z1778⟩,⟨Z2478,Z6865,Z2478,Z2478⟩⟩,⟨⟨(R Z350 u87 87),Z3686,Z7440,(R Z350 u87 87)⟩,⟨Z1221,(R Z5230 u87 87),Z1221,Z1221⟩,⟨Z1972,Z5984,Z1972,Z1972⟩,⟨Z2649,(R Z6967 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z606,(R (R Z4116 u62 62) u126 126),Z7598,Z606⟩,⟨(R Z1408 u92 92),(R (R Z5401 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2087,Z6332,Z2087,Z2087⟩,⟨Z2827,Z7079,Z2827,Z2827⟩⟩,⟨⟨Z982,Z4791,Z7724,Z982⟩,⟨Z1579,Z5664,Z1579,Z1579⟩,⟨(R u43 Z2247 43),(R Z6725 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,Z7234,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3153 u126 126),(R Z7292 u64 64),(R u65 Z24 65)⟩,⟨(R u28 Z1003 28),Z4868,(R Z7786 u64 64),(R u28 Z1003 28)⟩,⟨Z1608,(R (R Z5715 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z187,Z3495,(R (R Z7379 u16 16) u80 80),Z187⟩,⟨Z1128,(R Z5018 u124 124),Z1128,Z1128⟩,⟨Z1858,Z5819,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z6902 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3765,Z7474,(R (R Z400 u70 70) u80 80)⟩,⟨Z1254,Z5277,Z1254,Z1254⟩,⟨Z2028,(R Z6078 u70 70),Z2028,Z2028⟩,⟨(R u49 Z2682 49),(R Z7003 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4496,(R Z7632 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u28 Z1433 28),(R (R Z5492 u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6486,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),Z7142,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3260,(R (R Z7311 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1034,(R (R Z4892 u62 62) u126 126),(R Z7811 u64 64),Z1034⟩,⟨(R (R Z1649 u16 16) u64 64),Z5754,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z6788,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3547,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z244 u70 70)⟩,⟨Z1154,(R Z5039 u124 124),Z1154,Z1154⟩,⟨Z1882,(R Z5844 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3826,(R Z7511 u64 64),(R u26 Z475 26)⟩,⟨(R u26 Z1313 26),(R Z5304 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2054,(R (R Z6234 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2757,(R Z7024 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z774 u80 80),(R Z4612 u124 124),Z7671,(R Z774 u80 80)⟩,⟨Z1503,(R Z5543 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2212 43),Z6586,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,(R Z7172 u64 64),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3327,(R (R Z7330 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1077,Z4930,(R Z7836 u64 64),Z1077⟩,⟨Z1731,(R (R Z5772 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6827,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z322,Z3652,Z7423,Z322⟩,⟨Z1204,Z5203,Z1204,Z1204⟩,⟨Z1949,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R Z6944 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3883,Z7570,(R u107 Z548 107)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨Z2072,(R (R Z6286 u16 16) u80 80),Z2072,Z2072⟩,⟨Z2787,(R (R Z7059 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4732 u62 62) u126 126),Z7697,(R Z931 u90 90)⟩,⟨Z1547,(R Z5576 u87 87),Z1547,Z1547⟩,⟨(R u107 Z2235 107),(R Z6708 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),Z7193,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z166,Z3392,(R (R Z7349 u16 16) u80 80),Z166⟩,⟨Z1105,(R Z4974 u87 87),Z1105,Z1105⟩,⟨Z1782,Z5791,Z1782,Z1782⟩,⟨(R Z2485 u80 80),Z6879,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z354,Z3708,Z7453,Z354⟩,⟨Z1227,Z5247,Z1227,Z1227⟩,⟨Z1983,Z6022,Z1983,Z1983⟩,⟨Z2653,(R Z6971 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R Z615 u92 92),Z4266,Z7602,(R Z615 u92 92)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨Z2091,Z6344,Z2091,Z2091⟩,⟨(R Z2836 u87 87),Z7092,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z986,Z4805,(R Z7729 u64 64),Z986⟩,⟨Z1583,(R (R Z5670 u62 62) u126 126),Z1583,Z1583⟩,⟨(R u43 Z2251 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z7244,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),(R (R Z7296 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u28 Z1007 28),(R Z4873 u124 124),Z7792,(R u28 Z1007 28)⟩,⟨Z1617,(R (R Z5723 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u109 Z2314 109),(R (R Z6771 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3501,(R (R Z7384 u16 16) u80 80),Z191⟩,⟨Z1136,Z5023,Z1136,Z1136⟩,⟨Z1864,Z5828,Z1864,Z1864⟩,⟨(R u113 Z2521 113),(R Z6911 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3794,(R Z7478 u64 64),(R (R Z405 u70 70) u80 80)⟩,⟨Z1293,(R (R Z5283 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2038,(R (R Z6098 u64 64) u70 70),Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4546 u62 62) u126 126),Z7641,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1471,(R (R Z5504 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2176,Z6506,Z2176,Z2176⟩,⟨Z2869,Z7152,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3298,(R (R Z7317 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),(R Z4898 u124 124),(R Z7817 u64 64),(R Z1039 u92 92)⟩,⟨Z1666,(R (R Z5759 u62 62) u126 126),Z1666,Z1666⟩,⟨(R u45 Z2330 45),Z6802,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3609,(R Z7410 u64 64),(R Z268 u14 14)⟩,⟨Z1160,(R (R Z5045 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1887,(R (R Z5848 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3830,Z7532,(R u78 Z496 78)⟩,⟨(R u26 Z1317 26),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2058,(R (R Z6244 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2764,(R Z7029 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4686 u62 62) u126 126),Z7675,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,(R (R Z5548 u87 87) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2222 43),Z6630,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R (R Z7177 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R (R Z7335 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z4935 u62 62) u126 126),(R Z7841 u64 64),Z1093⟩,⟨Z1755,(R (R Z5777 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6849,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z331,Z3671,Z7428,Z331⟩,⟨Z1210,Z5218,Z1210,Z1210⟩,⟨Z1959,(R Z5870 u124 124),Z1959,Z1959⟩,⟨(R u113 Z2617 113),(R Z6955 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3990,Z7576,(R u107 Z557 107)⟩,⟨Z1371,(R (R Z5380 u62 62) u126 126),Z1371,Z1371⟩,⟨Z2079,Z6296,Z2079,Z2079⟩,⟨Z2807,(R (R Z7063 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z936,(R Z4748 u124 124),(R Z7704 u64 64),Z936⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5581 u87 87) u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2239 107),(R Z6714 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z7201 u64 64),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z175,Z3432,(R (R Z7363 u16 16) u80 80),Z175⟩,⟨Z1109,Z4993,Z1109,Z1109⟩,⟨(R u107 Z1815 107),Z5795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z360,Z3719,Z7458,Z360⟩,⟨Z1241,Z5258,Z1241,Z1241⟩,⟨(R Z1992 u70 70),(R (R (R Z6038 u16 16) u70 70) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2664,(R Z6976 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u45 Z634 45),(R Z4304 u124 124),(R Z7611 u64 64),(R u45 Z634 45)⟩,⟨(R u28 Z1420 28),(R (R Z5452 u62 62) u126 126),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2095,Z6366,Z2095,Z2095⟩,⟨Z2840,Z7104,Z2840,Z2840⟩⟩,⟨⟨(R u28 Z991 28),(R Z4821 u87 87),Z7769,(R u28 Z991 28)⟩,⟨Z1587,(R (R Z5685 u62 62) u126 126),Z1587,Z1587⟩,⟨(R u107 Z2272 107),Z6736,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z7263,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3105,(R Z7282 u64 64),(R u1 Z11 1)⟩,⟨Z996,(R (R Z4857 u62 62) u126 126),Z7776,Z996⟩,⟨Z1592,(R Z5702 u124 124),Z1592,Z1592⟩,⟨(R u45 Z2299 45),Z6744,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z180,Z3463,(R (R (R Z7369 u16 16) u64 64) u80 80),Z180⟩,⟨Z1114,(R (R Z5000 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u107 Z1830 107),(R (R Z5809 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2509 113),(R Z6893 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,Z3758,Z7464,Z372⟩,⟨Z1246,Z5270,Z1246,Z1246⟩,⟨Z2006,(R Z6052 u70 70),Z2006,Z2006⟩,⟨(R Z2675 u124 124),(R (R Z6981 u64 64) u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4378 u87 87),Z7619,(R u109 Z657 109)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5473,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨Z2100,Z6450,Z2100,Z2100⟩,⟨Z2847,Z7114,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3241,(R (R Z7302 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1019,Z4879,Z7798,Z1019⟩,⟨(R Z1623 u87 87),(R Z5744 u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2319 109),(R (R Z6776 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3522,(R (R Z7389 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R Z1145 u70 70),Z5030,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1874,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1874,Z1874⟩,⟨(R u49 Z2528 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,Z7484,(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),Z5293,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2047,Z6178,Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4566,Z7656,(R Z748 u16 16)⟩,⟨Z1493,(R Z5522 u87 87),Z1493,Z1493⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨Z2874,(R Z7162 u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3312 u124 124) u126 126),(R (R Z7323 u16 16) u80 80),Z88⟩,⟨Z1045,Z4922,Z7827,Z1045⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5765 u124 124),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6813,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3619,Z7416,(R Z273 u14 14)⟩,⟨Z1165,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R (R Z5855 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z6935 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3861,(R Z7556 u64 64),Z512⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5337 u87 87) u124 124),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2063,(R (R Z6262 u16 16) u80 80),Z2063,Z2063⟩,⟨Z2779,(R (R Z7035 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,Z7680,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1517,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2227 107),Z6658,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2890,(R (R Z7183 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z158,Z3372,(R (R Z7340 u16 16) u80 80),Z158⟩,⟨Z1098,Z4951,Z7846,Z1098⟩,⟨Z1772,(R Z5783 u124 124),Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),Z6857,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z3682,(R Z7433 u64 64),(R Z347 u87 87)⟩,⟨Z1218,(R Z5224 u87 87),Z1218,Z1218⟩,⟨Z1966,(R (R Z5966 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2646,(R Z6963 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u28 Z579 28),Z4036,Z7586,(R u28 Z579 28)⟩,⟨Z1403,(R Z5394 u124 124),Z1403,Z1403⟩,⟨Z2084,Z6314,Z2084,Z2084⟩,⟨Z2818,Z7070,Z2818,Z2818⟩⟩,⟨⟨Z970,(R Z4781 u124 124),Z7718,Z970⟩,⟨Z1576,Z5653,Z1576,Z1576⟩,⟨(R u43 Z2244 43),(R Z6722 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7225,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),Z7288,(R u65 Z21 65)⟩,⟨(R u28 Z1000 28),Z4864,(R Z7781 u64 64),(R u28 Z1000 28)⟩,⟨Z1602,(R (R Z5707 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u45 Z2306 45),(R Z6763 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z184,Z3488,(R (R (R Z7376 u16 16) u64 64) u80 80),Z184⟩,⟨Z1123,Z5013,Z1123,Z1123⟩,⟨Z1850,(R Z5815 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z6898 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3762,Z7470,Z386⟩,⟨(R Z1250 u87 87),(R Z5274 u124 124),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2021,(R Z6066 u70 70),Z2021,Z2021⟩,⟨(R Z2679 u124 124),(R (R Z6991 u64 64) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z7626 u64 64),(R u109 Z664 109)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R (R Z5486 u62 62) u126 126),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6470,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2856,Z7138,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3252,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z1027,Z4885,(R Z7807 u64 64),Z1027⟩,⟨Z1627,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2323 109),Z6781,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,(R (R Z7393 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1150,(R (R Z5034 u62 62) u126 126),Z1150,Z1150⟩,⟨Z1879,(R (R Z5841 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3818,(R Z7488 u64 64),Z459⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5297,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2051,Z6218,Z2051,Z2051⟩,⟨Z2734,(R (R Z7021 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z767,(R (R Z4584 u62 62) u126 126),Z7667,Z767⟩,⟨Z1499,(R Z5532 u87 87),Z1499,Z1499⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨Z2878,Z7167,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3316 u124 124) u126 126),(R (R Z7327 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1067,Z4927,Z7833,Z1067⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5769,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6823,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z310,Z3635,Z7420,Z310⟩,⟨Z1173,Z5198,Z1173,Z1173⟩,⟨(R u109 Z1936 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2603 113),(R Z6941 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3880,(R Z7566 u64 64),(R u107 Z542 107)⟩,⟨(R u26 Z1326 26),(R (R Z5361 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2067,(R (R Z6274 u16 16) u80 80),Z2067,Z2067⟩,⟨(R Z2784 u126 126),(R (R Z7053 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z921,(R (R (R Z4722 u62 62) u124 124) u126 126),(R Z7684 u64 64),Z921⟩,⟨Z1521,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1521,Z1521⟩,⟨(R u107 Z2232 107),(R Z6688 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z162,Z3380,(R (R Z7345 u16 16) u80 80),Z162⟩,⟨Z1102,(R Z4970 u87 87),(R Z7850 u64 64),Z1102⟩,⟨Z1779,(R (R Z5788 u62 62) u126 126),Z1779,Z1779⟩,⟨Z2482,Z6869,Z2482,Z2482⟩⟩,⟨⟨(R Z351 u87 87),Z3688,Z7441,(R Z351 u87 87)⟩,⟨Z1222,(R (R Z5232 u87 87) u124 124),Z1222,Z1222⟩,⟨Z1975,Z5986,Z1975,Z1975⟩,⟨Z2650,(R Z6968 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4120,Z7599,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5406 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2088,Z6334,Z2088,Z2088⟩,⟨Z2830,(R Z7081 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R Z983 u87 87),Z4794,Z7725,(R Z983 u87 87)⟩,⟨Z1580,Z5666,Z1580,Z1580⟩,⟨(R u43 Z2248 43),(R Z6727 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),Z7236,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R (R Z7293 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u28 Z1004 28),Z4869,Z7787,(R u28 Z1004 28)⟩,⟨Z1610,Z5716,Z1610,Z1610⟩,⟨(R u45 Z2311 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z188,Z3496,(R (R Z7381 u16 16) u80 80),Z188⟩,⟨Z1130,(R (R Z5019 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1859,(R (R Z5821 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z6904 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3769,Z7475,(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1255 26),Z5278,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z6082 u70 70),Z2029,Z2029⟩,⟨(R u49 Z2688 49),(R Z7004 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4506 u62 62) u126 126),Z7636,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1466,(R (R Z5497 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6490 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),Z7146,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3261,(R (R Z7314 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z1036 u92 92),Z4894,Z7813,(R Z1036 u92 92)⟩,⟨Z1653,Z5756,Z1653,Z1653⟩,⟨(R u109 Z2327 109),(R Z6792 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z251,Z3551,(R (R (R Z7397 u16 16) u64 64) u80 80),Z251⟩,⟨Z1155,(R (R Z5040 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1884,(R (R Z5845 u62 62) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3827,Z7513,(R u78 Z486 78)⟩,⟨(R u26 Z1314 26),(R (R Z5305 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2055,(R (R Z6236 u16 16) u80 80),Z2055,Z2055⟩,⟨(R Z2759 u62 62),(R (R Z7026 u64 64) u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4616 u62 62) u126 126),(R Z7672 u64 64),(R Z775 u80 80)⟩,⟨Z1506,(R Z5544 u87 87),Z1506,Z1506⟩,⟨(R u43 Z2213 43),Z6594,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R (R Z7173 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),Z4932,Z7837,(R Z1089 u87 87)⟩,⟨Z1742,Z5773,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z323,Z3653,Z7425,Z323⟩,⟨Z1205,(R Z5205 u124 124),Z1205,Z1205⟩,⟨Z1950,(R Z5867 u124 124),Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3884,Z7572,(R u107 Z551 107)⟩,⟨(R u28 Z1361 28),Z5374,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2076,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2076,Z2076⟩,⟨Z2795,(R (R Z7060 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z932,Z4734,Z7701,Z932⟩,⟨(R u78 Z1548 78),(R (R Z5578 u87 87) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2236 107),(R Z6710 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),Z7196,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z167,Z3395,(R (R Z7351 u16 16) u80 80),Z167⟩,⟨Z1106,(R (R Z4976 u87 87) u124 124),Z1106,Z1106⟩,⟨Z1784,Z5792,Z1784,Z1784⟩,⟨(R Z2486 u80 80),(R Z6880 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z356,Z3712,Z7455,Z356⟩,⟨Z1238,Z5248,Z1238,Z1238⟩,⟨Z1986,(R Z6026 u64 64),Z1986,Z1986⟩,⟨Z2654,(R Z6973 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4280,(R Z7604 u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R Z5417 u62 62) u126 126),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨Z2092,(R Z6346 u64 64),Z2092,Z2092⟩,⟨(R Z2837 u87 87),Z7098,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4810 u124 124),Z7730,(R Z988 u87 87)⟩,⟨Z1584,Z5671,Z1584,Z1584⟩,⟨(R u43 Z2252 43),Z6733,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),Z7246,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3236 u64 64),(R (R Z7298 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1008,(R (R Z4874 u62 62) u126 126),(R Z7793 u64 64),Z1008⟩,⟨(R Z1619 u87 87),Z5726,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2315 109),(R (R Z6772 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z192,Z3506,(R (R Z7385 u16 16) u80 80),Z192⟩,⟨Z1139,(R Z5026 u124 124),Z1139,Z1139⟩,⟨Z1866,(R Z5829 u124 124),Z1866,Z1866⟩,⟨Z2522,(R Z6913 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z414 1),Z3795,Z7479,(R u1 Z414 1)⟩,⟨Z1299,Z5285,Z1299,Z1299⟩,⟨Z2041,(R (R Z6100 u64 64) u70 70),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z7010 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4548 u62 62) u126 126),(R Z7642 u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1475,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1475,Z1475⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨Z2870,Z7154,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3299,(R (R Z7318 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),(R (R Z4899 u62 62) u126 126),Z7818,(R Z1040 u92 92)⟩,⟨(R (R Z1672 u80 80) u92 92),Z5761,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u45 Z2331 45),(R Z6805 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3610,Z7411,(R Z269 u14 14)⟩,⟨Z1161,(R Z5048 u124 124),Z1161,Z1161⟩,⟨Z1888,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3831,(R Z7538 u64 64),(R u78 Z498 78)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5312 u62 62) u126 126),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2059,(R (R Z6246 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2770,(R (R Z7030 u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4688 u62 62) u126 126),Z7676,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1513,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1513,Z1513⟩,⟨(R u43 Z2223 43),Z6634,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2886,(R (R Z7179 u16 16) u80 80),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R (R Z7336 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z4936,(R Z7842 u64 64),(R Z1094 u87 87)⟩,⟨Z1756,Z5778,Z1756,Z1756⟩,⟨Z2435,Z6850,Z2435,Z2435⟩⟩,⟨⟨Z333,Z3672,Z7429,Z333⟩,⟨Z1211,(R Z5219 u124 124),Z1211,Z1211⟩,⟨Z1961,(R (R Z5871 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2626,(R (R Z6958 u64 64) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z558 107),(R Z3996 u87 87),(R Z7577 u64 64),(R u107 Z558 107)⟩,⟨Z1397,Z5382,Z1397,Z1397⟩,⟨Z2080,Z6302,Z2080,Z2080⟩,⟨Z2809,(R (R Z7064 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z957,(R (R Z4749 u62 62) u126 126),Z7708,Z957⟩,⟨Z1572,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u107 Z2240 107),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u26 Z2962 26),(R Z7214 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨Z176,Z3434,(R (R Z7364 u16 16) u80 80),Z176⟩,⟨Z1110,Z4994,Z1110,Z1110⟩,⟨(R u107 Z1818 107),Z5798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),(R Z6886 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3721,Z7459,Z363⟩,⟨Z1242,(R (R Z5266 u62 62) u126 126),Z1242,Z1242⟩,⟨(R Z1993 u70 70),(R (R (R Z6040 u16 16) u70 70) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2666,(R Z6977 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4308 u62 62) u126 126),Z7612,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u28 Z1421 28),Z5456,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2096,Z6374,Z2096,Z2096⟩,⟨Z2841,Z7109,Z2841,Z2841⟩⟩,⟨⟨Z992,(R (R Z4823 u87 87) u124 124),Z7771,Z992⟩,⟨Z1588,(R (R Z5691 u62 62) u126 126),Z1588,Z1588⟩,⟨(R u107 Z2273 107),Z6739,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3045 107),(R Z7271 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35000 ok35000)
