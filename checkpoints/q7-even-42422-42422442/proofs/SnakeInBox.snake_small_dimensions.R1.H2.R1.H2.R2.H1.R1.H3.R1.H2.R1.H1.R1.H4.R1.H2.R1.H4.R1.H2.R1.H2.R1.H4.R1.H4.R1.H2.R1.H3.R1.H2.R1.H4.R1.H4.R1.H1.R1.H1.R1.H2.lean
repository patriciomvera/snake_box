import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s34868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 1062963872007028816) (lf 57349)) (node (lf 303139) (lf 9297843639466133225488) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 1080987063388209192) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 950363985986175012) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3539287) (lf 792724797909237798) (lf 110511187370119)) (node (lf 12819243151) (lf 9298086833846011674640) (lf 12819243151) (lf 12819243151)) (node (lf 61028197556239) (lf 9298167921729048674362) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 122608297689148) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 878288798956634136) (lf 1062946276330930224) (lf 114908697059465)) (node (lf 34638307680295) (lf 8855355973274968883224) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 1135017065582624840) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 792708305234821128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094446217) (lf 927848738507571264) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 918821193455861790) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 1004396184519131144) (lf 1827037) (lf 1827037)) (node (lf 139105067245805) (lf 6494019607249497178132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3211569) (lf 6494019616045590200356) (lf 1335435)) (node (lf 10847144912192639614982) (lf 927820693310341136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 8265006136212335362102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 1004407181648838694) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3228009) (lf 1062940778772791334) (lf 11476885643)) (node (lf 1071961176731369614) (lf 1134986279391297552) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 7600977398250670227520) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 1062965523690389572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 878307491057238046) (lf 1062950674377441336) (lf 12013707411)) (node (lf 135802505322663) (lf 9298167903037351002136) (lf 135802505322663) (lf 135802505322663)) (node (lf 778329) (lf 9298167931624653324364) (lf 778329) (lf 778329)) (node (lf 16846332147) (lf 936823494652952584) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1269899) (lf 1269899)) (node (lf 12819325111) (lf 1134993975838441502) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 950352989393338382) (lf 6510321741) (lf 6510321741)) (node (lf 8523817073) (lf 882795697656070180) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1351813) (lf 3178821) (lf 9002803831672416895012) (lf 1351813)) (node (lf 31339370061861) (lf 8855274904083629555728) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 1008906380545622070) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1062965521945559082) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3309941) (lf 7010591503803715354666) (lf 87420906365067)) (node (lf 16174686353) (lf 1008889885857480728) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 9298113881832055013440) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573222) (lf 792721504474628104) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268876933) (lf 113262784528424) (lf 1062957271447273532) (lf 10268876933)) (node (lf 66524816023577) (lf 1080950779504033822) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023647) (lf 1080977168320561230) (lf 2023647) (lf 2023647)) (node (lf 16980549861) (lf 6493920524759159963662) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 918839882200645672) (lf 106115691389105) (lf 106115691389105)) (node (lf 794719) (lf 1004399483859370004) (lf 794719) (lf 794719)) (node (lf 14167657960940944228416) (lf 936842191719497770) (lf 14167657960940944228416) (lf 14167657960940944228416)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 7674701308757696561188) (lf 13355835527)) (node (lf 4094042155) (lf 8265042144118633463824) (lf 4094042155) (lf 4094042155)) (node (lf 12249124504285601153092) (lf 8265042167208377647162) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751488355205487820840) (lf 1062965522348212272) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 878285499884830736) (lf 8707746001783609655338) (lf 1187857)) (node (lf 12013838485) (lf 7379562404179991855128) (lf 12013838485) (lf 12013838485)) (node (lf 132505178579145) (lf 918844283200045128) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211049) (lf 8560027915313891016712) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282224791) (lf 900827140340645946) (lf 9003074085033454960744) (lf 12282224791)) (node (lf 138001528610987) (lf 837756400565698590) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 1080987063925211232) (lf 8120901657) (lf 8120901657)) (node (lf 113643491687329514818043960) (lf 7231916388498450808846) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 106113677910169) (lf 138549404860536) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 927853678659469352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 127558315409512) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 101165807665208) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 1099005863165591656) (lf 548883)) (node (lf 1351843) (lf 7084261372214724771856) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 131949449314344) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 1044957720103157796) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 3539291) (lf 8560081975002093977638) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 954842293893496848) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 1080966173606936634) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 127558314950716) (lf 16846282987) (lf 16846282987))) (node (node (lf 14026940553) (lf 918841536568459288) (lf 7674728336952530599984) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 7822347312344609701912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 8265069198701746569292) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 8707655911099364409352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428072601) (lf 1080969474624847936) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576148511) (lf 8855364983772758523934) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1004403881100640264) (lf 1810587) (lf 1810587)) (node (lf 139105000128732) (lf 8707655917696434176020) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7231889378995314442276) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 79172890591248) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 8855337975369133785142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 950357389318963242) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187973) (lf 3195245) (lf 8707908129171172032550) (lf 1187973)) (node (lf 4362477609) (lf 7600770210677578252312) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 918839885153534016) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 1099008065611399276) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46730922074131) (lf 954870333990141982) (lf 8707718987882426777656) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 1080947481909264408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 1080976069211586636) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 1098953083654209544) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 1080976073842098252) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 864791188308672552) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 950360685974847502) (lf 8389369933) (lf 8389369933)) (node (lf 8523751489) (lf 1071946882005975076) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 57728185999397) (lf 7379562399781945344016) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181295691) (lf 1135007169977974838) (lf 7181295691) (lf 7181295691)) (node (lf 16577847527) (lf 1098994318964588586) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 3424633) (lf 855777391849996330) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 83571339755544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 101553901350691461298487312) (lf 9298167925027583557696) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090831) (lf 1044923083607834632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1745045) (lf 131954482479144) (lf 1062963868517138492) (lf 1745045)) (node (lf 106115288719513) (lf 6863008537417445982238) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 113258154360910) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 855771899660582926) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282391) (lf 116559172321364) (lf 105014166282391) (lf 105014166282391)) (node (lf 869299194036617376) (lf 1080969471201902632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843423) (lf 122606553661476) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 828759099197292592) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3539279) (lf 8560172045895129923620) (lf 1122313)) (node (lf 7315365931) (lf 900799098767605776) (lf 7315365931) (lf 7315365931)) (node (lf 15906480331) (lf 900822188511789114) (lf 15906480331) (lf 15906480331)) (node (lf 108807751488355205353373736) (lf 1099000916437008432) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 9003056036550084984874) (lf 44533509398537)) (node (lf 16443187365) (lf 8265006119719660945432) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353737) (lf 927851482454802504) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210993) (lf 747672308961034248) (lf 7584210993) (lf 7584210993))) (node (node (lf 13745439023113) (lf 954870335869190202) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 7822284265248361283614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 123153759010912) (lf 15101272265) (lf 15101272265)) (node (lf 16980599027) (lf 8707691943194918322190) (lf 16980599027) (lf 16980599027))) (node (node (lf 123708011454623) (lf 138549404876924) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 1135019264605519912) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 134155385176180) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1098979474886524984) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 6789149506826970382372) (lf 1204357)) (node (lf 1351717) (lf 8855148803294062952464) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 8456699944) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1071979317867429924) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609028) (lf 3440993) (lf 828753594928267302) (lf 900803498022609028)) (node (lf 16040419471) (lf 1008885489422041104) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 7527172407557188288576) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 129757338239036) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773257) (lf 1080971123154092056) (lf 9003074054247129382960) (lf 97317584773257)) (node (lf 105015777091735) (lf 927825094578389016) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974708232082422267924) (lf 927853681880711244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8892402629997261095088) (lf 828737102253850632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822190145161576596) (lf 1135014321366990912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11732696719620923932726) (lf 954849990877544478) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728715) (lf 1004407179635572744) (lf 1728715) (lf 1728715)) (node (lf 8523833455) (lf 1044916484390223892) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 6789194542823244169252) (lf 4630585349)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 918834387998048310) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 122606955495466) (lf 16443547813) (lf 16443547813))) (node (node (lf 112159850840196) (lf 3285391) (lf 7231916403891613597738) (lf 112159850840196)) (node (lf 7583834161) (lf 711652312464211992) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434513) (lf 8265069192104676802624) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399416036) (lf 6493893499862860808200) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1243039678052057092) (lf 107212987891742) (lf 9003074058645175894072) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 819741997224230942) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 8855392031758801862734) (lf 1827033) (lf 1827033)) (node (lf 13724936103172250681444) (lf 8707745983091911983112) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269909) (lf 112163273293900) (lf 1269909) (lf 1269909)) (node (lf 35738356228145) (lf 100063611633704) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843421) (lf 1004407180038225934) (lf 1843421) (lf 1843421)) (node (lf 8389599297) (lf 1044926383753330726) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 8781478931584518651940) (lf 2617368583)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 7600923351756606799930) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 122607358148656) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3219847) (lf 1062942977796046890) (lf 10671480971)) (node (lf 16308953267) (lf 819738703521300504) (lf 16308953267) (lf 16308953267)) (node (lf 114912858316945) (lf 1080969472141819968) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 6125057697579801018376) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691241495) (lf 13087260712) (lf 1099005860212703292) (lf 3691241495)) (node (lf 34638710399027) (lf 8855256897381701435422) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 9298167936022699835476) (lf 5973385289) (lf 5973385289)) (node (lf 135805928259766) (lf 1098966279539032078) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115221553312) (lf 918844280247222312) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510321745) (lf 116010289201200) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 936845490254381104) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 8707908128071660404772) (lf 40133852274697)) (node (lf 7315365925) (lf 8855355968876922372112) (lf 7315365925) (lf 7315365925)) (node (lf 14832738501) (lf 8855364999165921312826) (lf 14832738501) (lf 14832738501)) (node (lf 131957033582820) (lf 116010825252920) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389090457605750792) (lf 927831143100301328) (lf 7674674293757002055728) (lf 10035389090457605750792)) (node (lf 134152768077988) (lf 864774699795087384) (lf 134152768077988) (lf 134152768077988)) (node (lf 8265082710607389065360) (lf 954873080621727816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194641) (lf 6494019600652427411464) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573028832560988180) (lf 102265521111098) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575931) (lf 9298023791147809767454) (lf 4362575931) (lf 4362575931)) (node (lf 778333) (lf 1135039055949430896) (lf 778333) (lf 778333)) (node (lf 16846250171) (lf 1062927584633257998) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329809) (lf 7084234350616960499728) (lf 12953329809) (lf 12953329809)) (node (lf 8412634141899923931268) (lf 1080977167783411752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 950356289404665892) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 127554087092284) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 7674593222366639472676) (lf 1204359)) (node (lf 10846928731713944436742) (lf 837748699420753936) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874249) (lf 8855274924974350483510) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 1004399485067329574) (lf 7315693605) (lf 7315693605))) (node (node (lf 1400971) (lf 3228003) (lf 855775192826740774) (lf 1400971)) (node (lf 16040583311) (lf 9298239956233342550032) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 8855337980866691924032) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 1004417078864248894) (lf 8389533805) (lf 8389533805))) (node (node (lf 7674638256168252850312) (lf 89620399243288) (lf 855785088431390776) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 9298113859841822457880) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 9298113888429124780108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 927851487487967304) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1008893186406088734) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1062965519663857672) (lf 1663131) (lf 1663131)) (node (lf 8523849849) (lf 792723705108496420) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1122437) (lf 3350935) (lf 7674638258362913259556) (lf 1122437)) (node (lf 57727649128487) (lf 819734305474789392) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 8855392018564662329398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 950373881993625642) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 3178869) (lf 9002803834970951778346) (lf 17043571204103)) (node (lf 62126769446929) (lf 900803493189976088) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 927847084810944576) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399366860) (lf 666607515668217864) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14295408787) (lf 109962102112296) (lf 1062953972912341052) (lf 14295408787)) (node (lf 66524279136297) (lf 918821190502776862) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 8855446074954330406990) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 9002947931467330224136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120957017735316) (lf 113262784872526) (lf 120957017735316) (lf 120957017735316)) (node (lf 4362575929) (lf 1008908577555300392) (lf 4362575929) (lf 4362575929)) (node (lf 16980353229) (lf 1062972117136277518) (lf 16980353229) (lf 16980353229)) (node (lf 8121098337) (lf 828755800662409258) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1044925280483246116) (lf 11208302727)) (node (lf 12550758539) (lf 864770301748576272) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 9298023806540972556346) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642281) (lf 950373882396278832) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955783) (lf 3408255) (lf 8707718980185845383210) (lf 113810124955783)) (node (lf 8929061901273685835922) (lf 8855274908481676066840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353743) (lf 7600977402648716738632) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 738665109706276872) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 1080971125167358006) (lf 8707908142365311565886) (lf 12282175639)) (node (lf 33539064487979) (lf 7379535385880762466334) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 1080980467258097748) (lf 8120967257) (lf 8120967257)) (node (lf 8121131065) (lf 747675607495917582) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805829777) (lf 131954482544752) (lf 10805829777) (lf 10805829777)) (node (lf 1663171) (lf 1080973869248479272) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 14161281084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 97867272781874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 6567806593440074252326) (lf 79791760533807327459983364)) (node (lf 16040468651) (lf 7822347307946563190800) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 8855392020763685584954) (lf 1695823) (lf 1695823)) (node (lf 131957033566408) (lf 950373882933149752) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11879456911) (lf 89619862323216) (lf 855780690384879664) (lf 11879456911)) (node (lf 134152767963284) (lf 900803496411463704) (lf 134152767963284) (lf 134152767963284)) (node (lf 8855446076609772716176) (lf 1008916276150272072) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 7674611221371986198536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 107214866989114) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423205656265465914) (lf 9298059819944828796958) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 679963) (lf 950349690455752712) (lf 679963) (lf 679963)) (node (lf 8389566573) (lf 87970862825492) (lf 8389566573) (lf 8389566573))) (node (node (lf 123705863905425) (lf 7822104113566684741648) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 1080980466318344232) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 90165524004900) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1062953976402378814) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1071971071261786192) (lf 155653)) (node (lf 319523) (lf 684626316653428752) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 123153356161064) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 1004407181514620964) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3359067) (lf 7010555472807673069606) (lf 110511187370117)) (node (lf 16040583345) (lf 927820696531877904) (lf 16040583345) (lf 16040583345)) (node (lf 61028197523471) (lf 1008908579568877626) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846266603) (lf 116011630624828) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773263) (lf 878304192119652376) (lf 1071953475719888944) (lf 97317584773263)) (node (lf 34638307581975) (lf 918817894920978456) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 109959619477576) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 7010555456314998652936) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007061) (lf 954870336271843392) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211743) (lf 9298077834343338311710) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 792708306778325000) (lf 1810643) (lf 1810643)) (node (lf 139104664527069) (lf 765693304540315668) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3244337) (lf 6789167521225479897124) (lf 1597579)) (node (lf 12282290311) (lf 954842291477217296) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147973) (lf 8855301946572114755638) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1044957720237375526) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3260777) (lf 1071947978161750054) (lf 13624500363)) (node (lf 1071961176731336846) (lf 711652306692849688) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 7822338327135587500096) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 1071979320820219984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013756563) (lf 900827138461597726) (lf 1071957873766400056) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1008889887871205400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 1008918475173527628) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1044909887320457224) (lf 16443662515) (lf 16443662515))) (node (node (lf 1532059) (lf 109962102554696) (lf 1532059) (lf 1532059)) (node (lf 12819325087) (lf 86869875294238) (lf 12819325087) (lf 12819325087)) (node (lf 8389402717) (lf 1004396184921784334) (lf 8389402717) (lf 8389402717)) (node (lf 8523817057) (lf 936838893184614436) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1613957) (lf 3195205) (lf 801730897652367396) (lf 1613957)) (node (lf 26940786647049) (lf 837748703581650960) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1080963974181027894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 1062972119015325738) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3252619) (lf 8560118005998136262698) (lf 9731956875)) (node (lf 132504104607889) (lf 1080947480969150488) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 954868682575216704) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995278) (lf 87970057519112) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295441557) (lf 116559171977256) (lf 1071964470836232252) (lf 14295441557)) (node (lf 66524279021593) (lf 86869471985694) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826967) (lf 9298239990318203011150) (lf 1826967) (lf 1826967)) (node (lf 16980549845) (lf 666610814203101198) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691389089) (lf 927847081589604392) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 116008409333780) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1044928582776586282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 8560145024297365651492) (lf 11208417415)) (node (lf 7315267627) (lf 8855337954478412857360) (lf 7315267627) (lf 7315267627)) (node (lf 12249124504285802504260) (lf 8855337977568157040698) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 108807456308923179341512744) (lf 1062972119417978928) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854089) (lf 878288798419763216) (lf 8560226092389193351210) (lf 26939175854089)) (node (lf 16443138213) (lf 7527136356769936703512) (lf 16443138213) (lf 16443138213)) (node (lf 132506252353741) (lf 918844283602698312) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 8707601867903835865096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 918841538850160698) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 7379562407478526738462) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 9298240000213807661152) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 9002803819577788989454) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954585) (lf 138551552344184) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115943859833552900) (lf 1008918473160097832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 129756533358700) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 855785095008075832) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1071986464424575084) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7379409277394614468624) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1135039055815114792) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1062965521542905892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3318163) (lf 8707655927592038826022) (lf 900799099506311300)) (node (lf 16040419495) (lf 9298113855443775946768) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 1135009369001230394) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 129749620514876) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879587985) (lf 927848735823216664) (lf 8781532981377116962864) (lf 11879587985)) (node (lf 105015777091763) (lf 8855364980474223640600) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 8855365009061525962828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 8781442887394336833544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 1080971125838446656) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705591) (lf 927828393113272350) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 74772361216008) (lf 1827019) (lf 1827019)) (node (lf 139105000063196) (lf 8781442893991406600212) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1089541) (lf 3227955) (lf 7674611236765148987428) (lf 1089541)) (node (lf 1035927981061849222) (lf 1134986279256391696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 900819989488533558) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 950360687853895722) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758505093) (lf 3162479) (lf 6789194546121779052586) (lf 13758505093)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 9298077853035035983936) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091597) (lf 1099008066416705644) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46730922074117) (lf 1008913529518686238) (lf 8707800052675719594040) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 1134990677303558168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 1135019264605880396) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 7674701293364533772296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 112163273244748) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260921) (lf 900819985864507432) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305045) (lf 1004403881503293454) (lf 15101305045) (lf 15101305045)) (node (lf 8523620417) (lf 1098968479770247204) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1105927) (lf 3342661) (lf 7674674287159932289060) (lf 1105927)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 100064014827574) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 950360688256548912) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431687) (lf 3449251) (lf 882798990016872490) (lf 113809185431687)) (node (lf 11289920815357025861650) (lf 7084369463003828371480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858317001) (lf 1008911878103760960) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 1062937482117349384) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 10939727912) (lf 1071971067906097212) (lf 1237015)) (node (lf 12953526425) (lf 7084369466302363254814) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002143725928598) (lf 1135020364251758670) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 882793497424855054) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014031999119) (lf 1080987066810892384) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624272048) (lf 105561169854504) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827023) (lf 122606687879206) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 96767761154096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338247) (lf 3244369) (lf 8707745998485074772004) (lf 40133315338247)) (node (lf 4094042149) (lf 7600977371862391160848) (lf 4094042149) (lf 4094042149)) (node (lf 14027432133) (lf 8855355991966666555450) (lf 14027432133) (lf 14027432133)) (node (lf 132506789404873) (lf 116010422599730) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225005488064806920) (lf 878307490117713936) (lf 9003074050948594499626) (lf 1225005488064806920)) (node (lf 16443187349) (lf 8855301930079440338968) (lf 16443187349) (lf 16443187349)) (node (lf 123709085524113) (lf 927851482857455688) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856716849) (lf 7674593206973476683784) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 1008908582051905594) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 8265006123018195828766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 1135030259856408672) (lf 15101272217) (lf 15101272217)) (node (lf 16980599019) (lf 882783596854083598) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780625) (lf 138551552360572) (lf 10805780625) (lf 10805780625)) (node (lf 125908377247941) (lf 112158642372648) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 104464342564924) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 747687702123823140) (lf 1335429)) (node (lf 10773348921001831055364) (lf 711647914015047696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 138546921832488) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 950352991003951142) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3473761) (lf 7674674288259443916838) (lf 2885804043)) (node (lf 12819161231) (lf 9298167898639304491024) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 7600959383852160712768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 130856849883196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817673) (lf 89620399194136) (lf 1044932977064640562) (lf 114909770817673)) (node (lf 135802505339063) (lf 8265096191712208519192) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 8265096220299510841420) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919390896) (lf 7010591485112017682440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7969822186296669536392) (lf 105564056043584) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719620923932702) (lf 8855446048566051340318) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 2056403) (lf 950373879711924232) (lf 2056403) (lf 2056403)) (node (lf 8523800687) (lf 1062930883168141332) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 792723698397610020) (lf 2483200005)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 8265069186607118663734) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 950363986388828202) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3342703) (lf 7674638261661448142890) (lf 1171471)) (node (lf 7583703057) (lf 819738698689347608) (lf 7583703057) (lf 7583703057)) (node (lf 53331750395977) (lf 8855365002464456196160) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 639585917903945736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243039678253408260) (lf 1135014319085289502) (lf 882809985133166652) (lf 1243039678253408260)) (node (lf 35737953558553) (lf 837756396002148382) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 954876378753957966) (lf 1777863) (lf 1777863)) (node (lf 13724918087124272316500) (lf 8560226073697495678984) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1319061) (lf 954876383787122766) (lf 1319061) (lf 1319061)) (node (lf 4362592313) (lf 100064014286888) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 950373880114577422) (lf 14832804045) (lf 14832804045)) (node (lf 8389533793) (lf 1062940782262845478) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 855774093315112996) (lf 4765048839)) (node (lf 57728185999369) (lf 8855301925681393827856) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 8265006138411358617658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1004407182319927344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3416479) (lf 1098971775351881770) (lf 113810124955787)) (node (lf 12550824083) (lf 7084387477402337886232) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 1135012667536113728) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 6272631650169745866760) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 878307492667850806) (lf 1071986461069115452) (lf 10268893331)) (node (lf 34638710399019) (lf 9297978755151535980574) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 1008922873220038740) (lf 8120901717) (lf 8120901717)) (node (lf 8121147509) (lf 6272631653468280750094) (lf 8121147509) (lf 8121147509))) (node (node (lf 8191210140627843072142) (lf 123158389571680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 927851479636181032) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 122607358967856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 1044931881311469616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 8781713118765142343716) (lf 40134926016521)) (node (lf 11879669927) (lf 918813496874467344) (lf 11879669927) (lf 11879669927)) (node (lf 15906480325) (lf 927843785873408058) (lf 15906480325) (lf 15906480325)) (node (lf 1080992019110461640) (lf 122607895019576) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023082331250696) (lf 1008895936393117712) (lf 8560118009296671146032) (lf 1225023082331250696)) (node (lf 134152768077972) (lf 7822320290746845429784) (lf 134152768077972) (lf 134152768077972)) (node (lf 8855378520966094717072) (lf 8855446071655795523656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584194609) (lf 6789167505832317108232) (lf 7584194609) (lf 7584194609))) (node (node (lf 84628054252196339615170568) (lf 107214866939962) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 864777998329970718) (lf 68723839311931) (lf 68723839311931)) (node (lf 761939) (lf 138546921832568) (lf 761939) (lf 761939)) (node (lf 1135045111048913082) (lf 1098956382189092878) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 15100813457) (lf 7379382255796850196496) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 113257751363624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1004399484933111844) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 129753110380604) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 8560036937906308562980) (lf 1335431)) (node (lf 10847144912192706764834) (lf 864770297587630096) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877828) (lf 9297996782744185028662) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 1004403883113906214) (lf 7852564549) (lf 7852564549))) (node (node (lf 1663115) (lf 3309923) (lf 882796790993616934) (lf 1663115)) (node (lf 855780697633505422) (lf 1080943083862753296) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 900825486644019264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 1044957721847988286) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 107212585287704) (lf 882806686598266936) (lf 1204243)) (node (lf 105015642841239) (lf 954846692342661144) (lf 105015642841239) (lf 105015642841239)) (node (lf 8117540287063797563540) (lf 954875279644983372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 8707691939896383438856) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 954873085252239432) (lf 3959676955) (lf 3959676955)) (node (lf 12953575607) (lf 1080950780041494558) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 122606285078542) (lf 2056347) (lf 2056347)) (node (lf 8523849841) (lf 828752502127525924) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 31338833174537) (lf 7084387473004291375120) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 8855446061760190873654) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 1004417077522071594) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3195253) (lf 8560090984400371990570) (lf 43432789811215)) (node (lf 11216124835161333628944) (lf 918817891967893528) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750395921) (lf 8265096213702441074752) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 7674512142180183867400) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 109964249595944) (lf 1098982770468175932) (lf 10268876933)) (node (lf 66524279136281) (lf 927828389891735582) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 1008919574282502222) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 8707908112678497615880) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 1135020368882270286) (lf 1302559) (lf 1302559)) (node (lf 4362575921) (lf 102262634922024) (lf 4362575921) (lf 4362575921)) (node (lf 1810637) (lf 1071979316391034894) (lf 1810637) (lf 1810637)) (node (lf 8121098305) (lf 93469226270762) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 1062939679261163556) (lf 13355786375)) (node (lf 15772115115) (lf 7527172381168909221904) (lf 15772115115) (lf 15772115115)) (node (lf 12249052440094493458500) (lf 864793391492759610) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129453998121) (lf 1004417077924724784) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 3506559) (lf 9002866885365735079978) (lf 13892706439)) (node (lf 12416606373) (lf 837753101628162072) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573265) (lf 7822338331533634011208) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 7010501413119470108680) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 107214598504502) (lf 8707800059272789360708) (lf 10671546515)) (node (lf 34638576115755) (lf 8264979101420431556638) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 1135023662652391508) (lf 6510288921) (lf 6510288921)) (node (lf 66528306077753) (lf 765690006005432334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329823) (lf 1135039060579942512) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 109959216431144) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 14966587452) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162383) (lf 855781796473192498) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 765703200144965670) (lf 79791760605864921497911300)) (node (lf 12819243175) (lf 8265069165716397735952) (lf 12819243175) (lf 12819243175)) (node (lf 44535523139655) (lf 954865383637680186) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 1044957721445335096) (lf 1925227) (lf 1925227))) (node (node (lf 14026940559) (lf 107212048367632) (lf 882802288551755824) (lf 14026940559)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1080973869785677896) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 8560054936911655288840) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715631349911) (lf 900827140743299136) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564735) (lf 900806795349000222) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 1004392885984198664) (lf 1007691) (lf 1007691)) (node (lf 8389566525) (lf 6493992585651732906004) (lf 8389566525) (lf 8389566525))) (node (node (lf 123708011454617) (lf 8264825971336519286800) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 116556286296104) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 116009483075620) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 1044942876427747396) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 1062977066146562152) (lf 90119)) (node (lf 352291) (lf 711647908646338576) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 1135030259721961512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 950373881590972452) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3391835) (lf 7231916401692590342182) (lf 110511187435657)) (node (lf 16040468623) (lf 8265096187314162008080) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 1080966173204283450) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 122609505796156) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805715081) (lf 864780748853870616) (lf 1098975073886765104) (lf 10805715081)) (node (lf 65425170161703) (lf 9298077831044803428376) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 1135017065716875336) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 7674638242969750470664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349897) (lf 1008911880586788928) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 918821193858514974) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 1004399483054063624) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 8707628896098669903892) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3309873) (lf 765702100633337892) (lf 1335443)) (node (lf 15503646887) (lf 1008885487810969616) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 864791192066850870) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 950356289807319082) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187979) (lf 3309929) (lf 1098969576328626214) (lf 1187979)) (node (lf 1071961176328683662) (lf 7084261376612771282968) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523155985) (lf 8265060184905422045248) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 1062977069569114216) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 1098979471933276216) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080947481506611224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1080976068808933452) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 1062924286098374664) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579283) (lf 109964250038344) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 1134993975972691998) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 950356287928270862) (lf 6241820749) (lf 6241820749)) (node (lf 8523817025) (lf 1044925284241702948) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 828752495416639524) (lf 11074183301)) (node (lf 57727649128485) (lf 9297996761853464100880) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9298239977124063477814) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1071972721200316458) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3375481) (lf 8707691958588081111082) (lf 113809185431691)) (node (lf 131954281685136) (lf 83570937102360) (lf 131954281685136) (lf 131954281685136)) (node (lf 62128917192721) (lf 8855446067257749012544) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573198) (lf 882793497022201864) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1220741) (lf 123156241842216) (lf 1098986069003108412) (lf 1220741)) (node (lf 12953526455) (lf 1134993975837786142) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 1080977168723214414) (lf 2023623) (lf 2023623)) (node (lf 1135041812513980628) (lf 738678309348737038) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86441664369572064459407374) (lf 116559172272212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691323553) (lf 954868679756480552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 1062965520469164052) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 1062942981286101034) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 8707718976887310499876) (lf 13356032135)) (node (lf 4093992997) (lf 900799098364952592) (lf 4093992997) (lf 4093992997)) (node (lf 14027432139) (lf 900822188109135930) (lf 14027432139) (lf 14027432139)) (node (lf 108807751456828358694338600) (lf 1071972721602969648) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361898505) (lf 837759150552727568) (lf 8707800044979138199594) (lf 44531361898505)) (node (lf 16443138197) (lf 7600923333064909127704) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556881) (lf 8265069196502723313736) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 6494001586253917896712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 927843788759089210) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260109995) (lf 7527136360068471586846) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 1080987064327864416) (lf 14564368585) (lf 14564368585)) (node (lf 8389615675) (lf 801718803024461838) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910161) (lf 10939777144) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747322053) (lf 1080976068271767592) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 129757338665068) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 1044936279357980728) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 6272640672762163413028) (lf 1106053)) (node (lf 1400995) (lf 7822131135164449013776) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 131949851967528) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1062972118612672548) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3375457) (lf 8781442903887011250214) (lf 900803497552822404)) (node (lf 12819193999) (lf 954842294296150032) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967755) (lf 102263038083130) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 129756532932668) (lf 16040943787) (lf 16040943787))) (node (node (lf 14027071633) (lf 954870333587488792) (lf 8707800048277673082928) (lf 14027071633)) (node (lf 101717107957927) (lf 927825094175735832) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 927853681478058060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 801715504489578504) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6789122479188201341064) (lf 105564055994432) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705567) (lf 8855392005370522796062) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 116007604027400) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 828743699323617300) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 8560054952304818077732) (lf 1409359877)) (node (lf 26940786663461) (lf 79173293244432) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 8855355989767643299894) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 1004403883382341674) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679505) (lf 3211631) (lf 792726996932493354) (lf 1679505)) (node (lf 7583703081) (lf 711652312061558808) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 918839885556187200) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 6051171642093026263048) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243006692703223812) (lf 1080953531370700830) (lf 8707908139066776682552) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 83571340410904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 112158642733132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 7674728314962298044424) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1135019269370642508) (lf 12550627467) (lf 12550627467)) (node (lf 35738356260913) (lf 927841584031383592) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 116008006680590) (lf 15101305037) (lf 15101305037)) (node (lf 8389599345) (lf 765703206855852070) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 31339370061833) (lf 7600923328666862616592) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 1135007170112225334) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1004403883784994864) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 3539321) (lf 936842186350624810) (lf 10671497359)) (node (lf 12550856883) (lf 8855256894083166552088) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 1080969471739166784) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 1071944681372106760) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 13087211560) (lf 1062977062656868412) (lf 2080579607)) (node (lf 105565532897432) (lf 7600878300367170224158) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777753) (lf 8855446078252865290324) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1044923084010487822) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191075032088930599054) (lf 1080987068958376032) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624272032) (lf 1135012667535654952) (lf 106115624272032) (lf 106115624272032)) (node (lf 1826975) (lf 116009886548010) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 855780696961564720) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 3293521) (lf 8560226089090658467876) (lf 40133852209157)) (node (lf 7315267621) (lf 7822338300747308433424) (lf 7315267621) (lf 7315267621)) (node (lf 14832771277) (lf 918836587021303866) (lf 14832771277) (lf 14832771277)) (node (lf 132506789388489) (lf 1004407182454145074) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023080250851336) (lf 900827137522073616) (lf 801737494722134064) (lf 1225023080250851336)) (node (lf 16443023509) (lf 864774699392434200) (lf 16443023509) (lf 16443023509)) (node (lf 132505178546321) (lf 8855392028460266979400) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194665) (lf 8560036922513145774088) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330428896601853558792) (lf 1008913531397734458) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 8855301933377975222302) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 1135039055815180400) (lf 14564270233) (lf 14564270233)) (node (lf 16980598971) (lf 936826793187835918) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329817) (lf 684626310882066448) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172896167502018) (lf 954876376337989672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 950352990869733412) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 107762877497404) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 7010510435711887654948) (lf 1597573)) (node (lf 125355399856260) (lf 9297870661063897497616) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 7084387493895012302902) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 1004396186532397094) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171595) (lf 3514795) (lf 8560118003799113007142) (lf 1171595)) (node (lf 16040583335) (lf 1008885489824694288) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 7822320312737077985344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 134154579509308) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 107212585238552) (lf 1062947375842558002) (lf 114910844559497)) (node (lf 101717107859607) (lf 8855392002071987912728) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 8855392030659290234956) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367650955440) (lf 7231952413996934955016) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7969822190145161576584) (lf 107215269642304) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691405495) (lf 1008893186003435550) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1004417075240370184) (lf 1728667) (lf 1728667)) (node (lf 8523735103) (lf 747687708834709540) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 4630683653) (lf 3244351) (lf 7010555471708161441828) (lf 4630683653)) (node (lf 31339370061863) (lf 8855256889685120040976) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 8855364996966898057270) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1004407181917274154) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204107) (lf 3482023) (lf 8560081977201117233194) (lf 17043571204107)) (node (lf 35737416572945) (lf 837753097467265048) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843418185) (lf 927847084408291392) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399416012) (lf 7674485120582419595272) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10268876947) (lf 107212987940894) (lf 936853181466918972) (lf 10268876947)) (node (lf 66524816023607) (lf 864777994169024542) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 9298113889528636407886) (lf 2023641) (lf 2023641)) (node (lf 13724936101522781798484) (lf 8707800026287440527368) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1810593) (lf 1008919579315667022) (lf 1810593) (lf 1810593)) (node (lf 4362592305) (lf 864793387331960872) (lf 4362592305) (lf 4362592305)) (node (lf 16980353237) (lf 1004417075643023374) (lf 16980353237) (lf 16980353237)) (node (lf 8389533761) (lf 792727003643379754) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 9597689991) (lf 3539273) (lf 882795691481989156) (lf 9597689991)) (node (lf 1400875) (lf 864770301345923088) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8855301948771138011194) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 950367285326413872) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3359103) (lf 7674701312056231444522) (lf 13892706443)) (node (lf 16308986035) (lf 7379535382582227583000) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595529) (lf 105561572966464) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 6493992579054663139336) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 927848737836482614) (lf 1099008059235991612) (lf 10671562903)) (node (lf 34638710399003) (lf 819742002056183838) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385241) (lf 1080980466855444564) (lf 5973385241) (lf 5973385241)) (node (lf 8121147497) (lf 738668408241160206) (lf 8121147497) (lf 8121147497))) (node (node (lf 8191210140077751713934) (lf 131949449314339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 954873077803057192) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 116010826072120) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 1062946279820984368) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 9003074047650059616292) (lf 40134926082057)) (node (lf 12819243179) (lf 9298077826646756917264) (lf 12819243179) (lf 12819243179)) (node (lf 15906611405) (lf 9298086856935755857978) (lf 15906611405) (lf 15906611405)) (node (lf 128108541542600) (lf 950363987328352312) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956873) (lf 1008913528579162128) (lf 8707691961886615994416) (lf 9731956873)) (node (lf 1098979476094877844) (lf 8265042148516679974936) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8855446076609906966672) (lf 1008916275747618888) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584161873) (lf 765686707470549000) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330573028832560988168) (lf 1135014320964337722) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107771) (lf 8855337962174994251806) (lf 8389107771) (lf 8389107771)) (node (lf 761931) (lf 122606955683882) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 738678309751390228) (lf 2072701) (lf 2072701))) (node (node (lf 15101075617) (lf 7526956208386795044880) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 1135020364117164072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 950360687451242532) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 130852622024764) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 8707610890496253411364) (lf 1597575)) (node (lf 10847144904496058220550) (lf 900799095143464976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135164195684672269221896) (lf 837769594705231926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 116009617293350) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3178857) (lf 936839987327369254) (lf 10403045515)) (node (lf 1071961176731369638) (lf 1134986279257047056) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 9298059838636526469184) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 1062972120357503038) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 107212987236382) (lf 936849882932019256) (lf 3422724115)) (node (lf 135802505322675) (lf 8855446045267516456984) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 8855446073854818779212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111830139851395719213236274) (lf 855758700152324104) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 1080973874818842696) (lf 1302683) (lf 1302683)) (node (lf 106115691372703) (lf 9298239963929923944478) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 1004392886386851854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849825) (lf 90170691387428) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 8707655926492527198244) (lf 13221568645)) (node (lf 57728185999399) (lf 7379535378184181071888) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1008906380142968886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 1044951123436044330) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067841052682) (lf 3228021) (lf 8707664936990316838954) (lf 9961593097067841052682)) (node (lf 12953460881) (lf 927825091356852248) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 8855392024062220468288) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574799) (lf 738678308946083848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253525) (lf 112161125400616) (lf 936856480001851452) (lf 1253525)) (node (lf 35737953443865) (lf 954849988058611742) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728663) (lf 9298167932724164952142) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 9003056017858387312648) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 113260637438030) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362543153) (lf 102263037575208) (lf 4362543153) (lf 4362543153)) (node (lf 2072797) (lf 950349691261059092) (lf 2072797) (lf 2072797)) (node (lf 8120967233) (lf 855777398426681386) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1071946878650122276) (lf 10134610055)) (node (lf 1053944578863022218) (lf 7600959357463881646096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124497688531386436) (lf 7527172404258653405242) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500509225) (lf 1044951123838697520) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 3539327) (lf 7674728333653995716650) (lf 13892837519)) (node (lf 12416606357) (lf 9297996766251510611992) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595473) (lf 8265060189303468556360) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211053) (lf 7231862342004387381256) (lf 7584211053) (lf 7584211053))) (node (node (lf 12282159251) (lf 107214598553654) (lf 8707908145663846449220) (lf 12282159251)) (node (lf 105015911276715) (lf 8855274911780210950174) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 116556689244244) (lf 8120901705) (lf 8120901705)) (node (lf 8121032793) (lf 8707628892800135020558) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813471) (lf 131952335110256) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 1135017065582231592) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 122608298491966) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 1044932980823097394) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 7010528451209908797478) (lf 79791760605869319544422404)) (node (lf 11879637135) (lf 8855364976076177129488) (lf 11879637135) (lf 11879637135)) (node (lf 44535523139599) (lf 8855446063959214129210) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449976939) (lf 1062965522885083192) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 89619862372368) (lf 936845484885508144) (lf 88520417992841)) (node (lf 31339772796967) (lf 900803496814116888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 9298239987019668127816) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 8707628889501600137224) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462601) (lf 918839888039215168) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 7822338308443889827870) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 1004393985495842824) (lf 614427) (lf 614427)) (node (lf 8389500989) (lf 738671706776043540) (lf 8389500989) (lf 8389500989))) (node (node (lf 123708011454609) (lf 8855121781696298680336) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503794375) (lf 1135023662652096552) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 90166329311268) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 1062957274937262148) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 1071984265401319528) (lf 155655)) (node (lf 417827) (lf 6862900443329807499280) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 123153758814248) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1004417077119418404) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3440987) (lf 7674638259462424887334) (lf 684626317392527492)) (node (lf 12819194023) (lf 8855391997673941401616) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 9298239979323086733370) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 127557509644348) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879456905) (lf 878307490654584856) (lf 8707718983484380266544) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 918817895323631640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 7822347340931912024140) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856689) (lf 8560081958509419560968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307817394313) (lf 1008913531800387648) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956063) (lf 8265069173412979130398) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 950360685572194312) (lf 2056413) (lf 2056413)) (node (lf 139105000128748) (lf 792714902304587796) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597587) (lf 3162419) (lf 7010528450110397169700) (lf 1597587)) (node (lf 15503515783) (lf 1080943082922639376) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 864791192469504054) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1004399485335765034) (lf 15638241445) (lf 15638241445))) (node (node (lf 1679499) (lf 3342697) (lf 8560226090190170095654) (lf 1679499)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8855355995265201438784) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 1071986468652433516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 927848736225869854) (lf 7674701319752812838968) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9298239960631389061144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 9298239989218691383372) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 1071931485487333384) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 1008918479804039244) (lf 10671579275) (lf 10671579275)) (node (lf 864796144299327646) (lf 837769590141796392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369941) (lf 1004399483456716814) (lf 8389369941) (lf 8389369941)) (node (lf 8523751521) (lf 1062939682751217700) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 7010591500505180471332) (lf 13221666949)) (node (lf 31338833158153) (lf 837748703984304144) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 1080963974583681078) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1071979318270083114) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3408249) (lf 9002839863767970807850) (lf 87420906365063)) (node (lf 11289920815357227327522) (lf 1134990677302902808) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 101553901283135817486237712) (lf 1008911877701107776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503584177088541540430) (lf 936836692550746120) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14295408773) (lf 123158389325864) (lf 1044949469739221052) (lf 14295408773)) (node (lf 12416639129) (lf 86869874638878) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 1135020364117508174) (lf 1630359) (lf 1630359)) (node (lf 8523817079) (lf 87970460172302) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357582479) (lf 116561319755860) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115288670369) (lf 1008911876090232872) (lf 106115288670369) (lf 106115288670369)) (node (lf 778271) (lf 116009483894820) (lf 778271) (lf 778271)) (node (lf 3219847) (lf 1098971778305130538) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7674728330355460833316) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 9298059812248247402512) (lf 7315218469) (lf 7315218469)) (node (lf 13758980293) (lf 9298059835337991585850) (lf 13758980293) (lf 13758980293)) (node (lf 108807751488355205487591464) (lf 1071979318672736304) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44533509398543) (lf 878304191582781456) (lf 8707908131370195288106) (lf 44533509398543)) (node (lf 12416491669) (lf 7822284261949826400280) (lf 12416491669) (lf 12416491669)) (node (lf 132505178579089) (lf 8855365006862502707272) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211025) (lf 6789149491433807593480) (lf 7584211025) (lf 7584211025))) (node (node (lf 1253401) (lf 927848738104918074) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 7600923336363444011038) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 1135030259722158176) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 828740400788733966) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954577) (lf 13087260792) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907840344261) (lf 112158239719464) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 130856850292846) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 1062950677867495480) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 6494001601647080685604) (lf 1138821)) (node (lf 1466531) (lf 8264852992934283558928) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 138546787581992) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1071972720797663268) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609030) (lf 3408225) (lf 801731997163995174) (lf 900803498022609030)) (node (lf 16040583339) (lf 8855446040869469945872) (lf 16040583339) (lf 16040583339)) (node (lf 114912858300559) (lf 1135009369135480890) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 129749620613180) (lf 16846250155) (lf 16846250155))) (node (node (lf 14027202705) (lf 1008913529116033048) (lf 8707908134668730171440) (lf 14027202705)) (node (lf 105015777091751) (lf 9298086838244058185752) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 9298086866831360507980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 7674647250169005228040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969714099905612644488) (lf 107215269593152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216672799) (lf 954849990474891294) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 122604673794056) (lf 1826971) (lf 1826971)) (node (lf 139104597410012) (lf 855765297222090772) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8707628904894762926116) (lf 2483101701)) (node (lf 31338833174565) (lf 6863008529720864587792) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 918834387595395126) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 116009885728810) (lf 16443547845) (lf 16443547845))) (node (node (lf 1679493) (lf 3244399) (lf 7010555475006696325162) (lf 1679493)) (node (lf 4362477585) (lf 9297870665461944008728) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412305) (lf 7822347334334842257472) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167116) (lf 6124958618387998687240) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182981044251920580612) (lf 1080971123556745246) (lf 8781713129760258621496) (lf 10182981044251920580612)) (node (lf 1515577) (lf 1134990677437808664) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1135019264740130892) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 8560172030501967134728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319067) (lf 112161125810252) (lf 1319067) (lf 1319067)) (node (lf 4362592317) (lf 1080963973643681832) (lf 4362592317) (lf 4362592317)) (node (lf 16980386013) (lf 122605076447246) (lf 16980386013) (lf 16980386013)) (node (lf 8389599329) (lf 91270203015206) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 8707691955289546227748) (lf 2617319431)) (node (lf 57728186064937) (lf 7822284257551779889168) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772278987) (lf 7379562422871689527354) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 116010288382000) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3187075) (lf 1044928579018129450) (lf 13892722831)) (node (lf 12282388627) (lf 819738703118647320) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 9298239982621621616704) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194343) (lf 1098966279136378888) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691192343) (lf 138551552344104) (lf 1071984262045827132) (lf 3691192343)) (node (lf 1531963) (lf 8264961087021922041886) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1008922872817385556) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 1062937482520002574) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843104918) (lf 123158389522528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624206496) (lf 105561572507688) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 122606956314666) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 882802294725836848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 8707800041680603316260) (lf 22541666230281)) (node (lf 7315365937) (lf 8265060158517142978576) (lf 7315365937) (lf 7315365937)) (node (lf 15906513101) (lf 8265069188806141919290) (lf 15906513101) (lf 15906513101)) (node (lf 1080992019110461640) (lf 1062965522482430002) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023082331250702) (lf 918841536031588368) (lf 828759092486406192) (lf 1225023082331250702)) (node (lf 101167016476820) (lf 9298023787849274884120) (lf 101167016476820) (lf 101167016476820)) (node (lf 132506252353681) (lf 954873080219074632) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 8707610875103090622472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573011789929414664) (lf 1080971125435793466) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 864777997927317534) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627771322520) (lf 131949852033136) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846315707) (lf 1044913185855340558) (lf 16846315707) (lf 16846315707))) (node (node (lf 15100813465) (lf 6862873421732043227152) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 1008919572671741992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1004396186398179364) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 114359947362364) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7231871364596804927524) (lf 1138823)) (node (lf 1368103) (lf 711647914417700880) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8264979114614571089974) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 950356289538883622) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269899) (lf 3539297) (lf 8707691956389057855526) (lf 1269899)) (node (lf 16040386703) (lf 1080943083460100112) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 8265042170506912530496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930637) (lf 134155384815676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114910844690577) (lf 1135014318682636312) (lf 8707718984583891894322) (lf 114910844690577)) (node (lf 135802102669479) (lf 954846691940007960) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 954875279242330188) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 7674674271766769500168) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7969822190145161560200) (lf 918844288233209928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 9298167906335885885470) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 1044957718224109576) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 765702107344224292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 7231916400593078714404) (lf 4630814725)) (node (lf 26940786663433) (lf 819734305072136208) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 927841587252805686) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 950367284923760682) (lf 1892455) (lf 1892455))) (node (node (lf 43431850270731) (lf 3391859) (lf 8707655929791062081578) (lf 43431850270731)) (node (lf 62126769446953) (lf 864774695634141208) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388905489) (lf 9298086860234290741312) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135037413930598604) (lf 8559928836122088685576) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220755) (lf 107215269134376) (lf 1044939574134423612) (lf 1220755)) (node (lf 31339772715033) (lf 900806791724859422) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 954876379156611150) (lf 1777815) (lf 1777815)) (node (lf 13724936103172250566740) (lf 8781587002582412951560) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1810581) (lf 1080977173353726030) (lf 1810581) (lf 1810581)) (node (lf 35738222010417) (lf 900822184887795752) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810645) (lf 1062965520066510862) (lf 1810645) (lf 1810645)) (node (lf 8389402689) (lf 801734202898137130) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 936838887815741476) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 9298023783451228373008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 864793391090106426) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 1004410480854859824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671480967) (lf 3383707) (lf 8560145027595900534826) (lf 10671480967)) (node (lf 133603213631667) (lf 8264979098121896673304) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 1135012667670364224) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 6789140484234552836104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 1080963977066709046) (lf 7674728344649111994430) (lf 10268893319)) (node (lf 67624193466427) (lf 7084387480700872769566) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288969) (lf 9298239993616737894484) (lf 6510288969) (lf 6510288969)) (node (lf 8121131113) (lf 8707601871202370748430) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805829785) (lf 131949449314371) (lf 10805829785) (lf 10805829785)) (node (lf 1630403) (lf 1008916274136809512) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 122607895838776) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 1098975076840013872) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 6494019617145101828134) (lf 79790579942186610048679940)) (node (lf 11879669903) (lf 918813497277120528) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898132676) (lf 927843786276061242) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582792) (lf 1004407182856798264) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10805715087) (lf 1080971122617221136) (lf 8781478938181588418608) (lf 10805715087)) (node (lf 134152365310100) (lf 8855337958876459368472) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906933904) (lf 9298167929425630068808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584161841) (lf 7231889363602151653384) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330573028832560971784) (lf 102265521160250) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389140541) (lf 900806794946347038) (lf 8389140541) (lf 8389140541)) (node (lf 761883) (lf 122606285029384) (lf 761883) (lf 761883)) (node (lf 8389615725) (lf 765699907515662356) (lf 8389615725) (lf 8389615725))) (node (node (lf 106113677861009) (lf 7600743184681767469072) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 113258154016808) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 134151156957244) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 8781397866791225835556) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 918813493921382416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7600923349557583544374) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 122606687060006) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3211625) (lf 1044926379994873894) (lf 11476787339)) (node (lf 1071953479747289230) (lf 79173293899792) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 900825487046672448) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630988) (lf 1071979319612260414) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 878304192522305566) (lf 1044936275599523896) (lf 10134659219)) (node (lf 105015642742935) (lf 1008889887468552216) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1008918474770874444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 882780298319200264) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 109964249989192) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 1080950780444147742) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1004393985898496014) (lf 6510321749) (lf 6510321749)) (node (lf 8523849793) (lf 855774099891798052) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1220741) (lf 3547567) (lf 8781442902787499622436) (lf 1220741)) (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9298167919530025418806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 1044957720505810986) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593097067841052678) (lf 3277173) (lf 828755793951522858) (lf 9961593097067841052678)) (node (lf 16174817457) (lf 954846689523728408) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 954868682172563520) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 765699906710355976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295441557) (lf 113260637044776) (lf 1044942872669356092) (lf 14295441557)) (node (lf 66524816023593) (lf 1008893184392364062) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827015) (lf 1008919574685155406) (lf 1827015) (lf 1827015)) (node (lf 139104664461525) (lf 9003074032256896827400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 113262784921678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 900825483422728232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 950352989795991572) (lf 1826911) (lf 1826911)) (node (lf 7584096321) (lf 882798996190953514) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 1098968476816998436) (lf 11208351879)) (node (lf 3288686629) (lf 7822320286348798918672) (lf 3288686629) (lf 3288686629)) (node (lf 12249124504285802504266) (lf 7600959380553625829434) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 108807751488355205487820872) (lf 1044957720908464176) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7600770206283894702214) (lf 3178881) (lf 8560172049193664806954) (lf 7600770206283894702214)) (node (lf 16443187379) (lf 837753102030815256) (lf 16443187379) (lf 16443187379)) (node (lf 123709085556937) (lf 8855355999663247949896) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 7674584199774221926408) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 878307492936286266) (lf 8707908152260916215888) (lf 10671546503)) (node (lf 105015911211163) (lf 9297996769550045495326) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 1135023662786642004) (lf 5973286937) (lf 5973286937)) (node (lf 8121032761) (lf 792711603769704462) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357598865) (lf 131954482593904) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 109959619084328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 122609506451536) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408145) (lf 1062947379332612146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110510650499207) (lf 3473751) (lf 6789194543922755797030) (lf 110510650499207)) (node (lf 16040468647) (lf 927820696129224720) (lf 16040468647) (lf 16040468647)) (node (lf 61028331806735) (lf 1008908579166224442) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 1062972119954849848) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015049) (lf 107212048416784) (lf 1044931877553012784) (lf 97316511015049)) (node (lf 34638441930791) (lf 7822338305145354944536) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1080973870188331080) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 6789194527430081380360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715631349909) (lf 918841539252813888) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244511) (lf 8855355976573503766558) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 950352988990685192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 747678906030800916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8265006124671624741008) (lf 684626316250775568) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512007) (lf 116556688949288) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 122606552842276) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1071964474192019524) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p34868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc75a80510442204446888290bd20b1a221c27304fe1f0c77c43f59e0a3cac6c98f0f06f23b7c1fa844306023bac139827f1df23cdc409c6391e6647c41338f34888718dc2218f3704fe3bac31d8f330c461c0433844438bce3c147958d931e1e0de476f82010c7a3bac139827d1df23ad41ad809304ae206c461882b058d0fd61fa8f351026110c79b481386f23b7c13c82671df1110e1fa8f351e0a3cac6c98f0f06f23b7c10082671df209dc1398eb51dd6014418082211026230c45787950dba1b021fac3f5106a3ccc2218f209d8f204c3ca88c3115e1b02221cf051e56364c78783791dbe08041328ef904ee09cc75a8eeb00a20c04119844323da084a41acf051e56364c78783791dbe08043838f2106a2099477c827704e609e475a8eeb1e6e014418082211026230c41a8ec723920b128c3c221000a095a782cf211e0a461c77c4f0586f23b7c13a88a191423c128fcc03f0051086e17f863d043547de050859ca3eb18a43c451c9875247228f9c68323c147c638391ef8c42191c33851eb8b56147210dc201045e086a8f3c5bd0f11475e2da8788a30f0de41328ede9b2b17941104d9386f23b7c6c98f3504e23c826c9d1d71b2a068c6c94d95a3ae0de476f836523cd364e6c98d9523c2461a424c88b1091461e8f491d71e421a1c1ae918706f23b7c100827304f209dc7758f371d6a18f402891eb0d66183431586211e5a3ccc01b8233042608748f6c8bd100547ae79b8f2b06f23b7c38382bf1e6608cc1d78795179d47a61bc8edf23cf3be41328f20a3cb188435985f70ce1478e2de859ca3c311a423a859ca3bf08cc77551dd8f2a335a8edc4670b3947663ca86c0a3af083c1bc8edf1e4209941388ef91e6a475604c868704b93aee1ff80288a2f0f4c28483e087eb18a41bc8edf005600dc0198f2d1d760f5428b83f4a30f3c141bc8edf114309ac790406580ca08aa023c047230d06b646188a0835706b40d58028a3a716e43c447c38cfe3cda005c7c3001547460d5836a8f8b1f1415d51c187aa0fd623983f4904f0f4c30d850907c50de610491c106f23c143168f3504de3c823fac8cf104d1f3e3e787f482631cd409891cd8f9a23023c3c7870b0e1e3a030c0610a95472e1ea83f4a37f211c45fc8b1117d3c5e3208670917b233c40747c98f92204a419c6830fcf1a142ce47c5901e233c40f42298c1600a4114860b00521d3c0b1832a86f31f141bc827b1e550de63e2837923960d4c7904379a37e46d479687cb1e721f9c78b820900820854313862d1e663cd43ad8f211d76142430d8f1707561dfc39b88bd0f9220cc1bc51cb84e63be28e4c7950721470e0d1836a8f8b1f1479c87cb8c621f1e10491c08f8b3bac10487c50f8e470c79947c79e421dec3f38f170eb618448df8ebb047a18ec3e38665080e472439b88bf0f96211c33091cb2399473e1ea80490c660fc28e6d1cd0dda3cd28e6c6d90c5a1acc34086e11e6d472e8df8ebb08aa472c79683d3006a0f8a8e5c6ed08e63cd28e4c5050a123cb48e3c3d5009218cc1f947c78fce3c5c3ad861105fe3cac8df8ebb113e1f1c45d87370a0a142479683d5009218cc1fa8f2108e63cd413482751df11f1677591bf1d761f9c78b91b51e5a0f4c30d80350a124714799875b0c7608f48e387370eea472440787c5108222741f1866108aa1b6434b86b51e69472678b823d0c761fae101821a8f9b1f343f551c7847a18ec10188b90f8a203c10d51c58412470e31391c1808208528dec81111a220a217ec207047a0bf48de4ec782163b1a8dfc1b31d8d46f62218007059146ee29b832aa37315948dbc5b70a39211646188448fcf46d479691b90056011475d82db05d23c3c79c8f21040e047438d8509026246dc3f351b9a36a3cb4104821505ce0b6c174860d0c5a3aec7878f391e423cd408e8509040e1c6c3bf8735117246de3e2882705960d641a88ef904ea3caa8dac209009218cc10a48079186201a8d9c691014609728d8c7c9113217aa35cc5ab0ac6176235ac6b50bde1ae28d7c20500a208728d6c7dd2357235c3fb51a997362a5c05d8d4095670cfc19a834115652b2e19c83431595469e8d39127075e44728d3c3b3077244d28d2c7ad0f321ec4668519f8eae467a8d1c04f0c7608728d0cc0b18121cbc5fc519f8dda1de46b6519d8e46188c3a2519b8c161b3435946798cf22cdc5bb865916e9214e45a8852a33317242b484eb0bb1465e06391908cf319e45a18657168119e632d865d173519de33c85ed0ced465611c822d1dc1464e2e484cd089612528c8c19d039945de2e59176a31f395c72a854aa31b461436b518b8ee21dbc3055189834e00a2221c63b043d10f622185330879461e1ea85170c5e0fd28c2c68b0d1216728c1c56d032546060cf81a1005145fe447866991a621c2333c6690bc2199a8bec44708b545ee228849aa2eb15a42e484d322ea16142eb51798b960fec22584cb092945de1fd8498a2eb0fec2e484d3092945ce2e484df0b5a175a46dc76d0f19225622584768fff05d41b4c7f711ae1fb20cbc7ff112a236a0c6c1970a6e06321b3c3690b360d9a8b8c15b034a07528b7c6230cdd45b62fb85ed22d702b435951698d4a1ab430546e38352073a2b8c6e30dbe4532290c4fb0a4215c42875167833a073a8b2c151037d458e04b809b0b39) (ReplayFast.packedGroup 6 0xf861e983e087c70f4c1f1451189f61442243c5c3090d143e27d850e8a1713ec28541c58b8e07120dec5c70379070e2e381c28f2f17143cb448b8b86122a242c5c3090912262e184888427080410947d591861f52453c8d11175210e4688842900b2344402489b91a222a242ec8b510b91f8e45a87e290fb232c43e488b9196232238ec8d30e3921fe469887e90b3234c42c488391ae220a41cc8391165222641c88a6909720e4425486d911621b23ebc88b0fad20de45888368fd322c43f4400b919e002a443c8cf11551f6e46787da8e3b22dc38e45eb913617aa2bfc8890afd2216443857e9107220c2bf487f910a15fa296c87f0a592206440852c90fb21f4296487b90f614b2950c63b043f080c10f529f82a206fe2e381bea53b156c2e9c5c10ba514662b285b30a3146460ce81d702aa073a407c4fd101d209e01a88269e571734795517b8b9a464276fc5cb22f50fb61ea83ec87e70f541f9472b8a021caa092c5030249085610482148457082c11545dd8b9217722edc5c90bb517662e485d88baf17242eb451f89fa147a28dc4fd0a35114e1ec845287df0f541f743f187aa0fc224ac5cb0929177e2e485de880b0f5c202425d841a097224bc5cb092d124e2e584928933172c24c449b8b96126a1bcc3791dbd0b6610782d883a717340e951678b9a459a0e6c5cd03991b8e2e686e2839f17340e741d18b9a0742946c56925190e760ed839ca3ab08348ea51b3841a46ca8b9c56922e545c62e69170a43f16c42e481f3243d07562e681d4a537066c1bd9280a5330ff42a55207837a15f424348138ab617040ba920710254a5e3c7927ca52b00e404341138226023a28ec5b709fa052428e52938c8619d23c7c6a70e821e3a948d229026e0514947c0a500514a362e485ad09be1762908c5c924214a2e1fc917d083a20ee41d8858a513189c33940c790e2106a060c0c1018e00a2943c57f109a235c441528588964a0e2d684cd08ed4a062e3814d037d49fe3f88174a4fb1dac3b4860aa4f7162493cc59b0f1921464658850a4eb1a9c93a41e78b5e079a93bc3a5069949d6350860aa4e716bc917481d8b9220720f3c5c903ce487a936c07324d949c634a878aa43b159c90e526f82ee2132286c4fb0a1949b692c80f110a2232c3f0526b87f2107a934c1770fb9499e3168786a4cb0824178526387ba106a92dc2f124b60bca90ec74324394986310860aa4bf05340b8525d80de05d28b2c5c7071e459292dc045042920fe20f88530fe51f9641f87e490c31fc43f0417791ae21820b6c1770a4a05b291cc5af0b92078c91c451989fa14623e1c4fd0f85496632e855d00e60fe4255841ea4af1d043c6521d89fa16d490e52558b721e2a929c4d522ed151639e860a864f151c2a28326a4a30afc1e5524f8e5a1e1a926c44b0b390c9617c830d05ed0c8e19185490649492e2b38190a493161c2c4836a8a3b1d0c28e524782b20d1c922c13d0321490e2e49238a483172490f523f85860f428dcc4fd237148f627d83dd0a1548ee01c80b0905f235c41752398ad6176a6c9c5b71b2548de2de81a31e6e48d617581b8a467068c914523187f221e646b88790a5946de27e91b6a45f172427485690bad48b609381b8a45704f4914c5bd0371219e45a8866a44f01c40ba51d78e86475a912c545087d488e1a5818ca4430d2c1e8521f89de177290ec1430a390b5e8c582d6a4370e541e4439d833a0e7290cc5010b390b5e1d0836b06da0b5c09d521781a200a290ac7690f11484e26e8498a42316b427185d6a41f01c40b747858d421dac3c2520b8b9a482a906c5570982174a905c3990dc547ae27e91ea900320fc40052098b361e22418c8cb1061481e44887f191961fc2902c5bd1e6f1db43c447f79e6e1fda901c4fd0b661472900c4fd0a3914661f28518a3ff188435851fd9fc60edc7e651fb89fa14628f4c1f30bb522661b481708123053444c408f811e003404851c98b5e1e228dec0710839465e1668366a30f16f43c54f39859a0daa79bc8d711190e762e6839d02c2073a795c15f232d3c3e0f785b10371235646b88d49e0b1db4775c5b90d561e2a75ac2df06d5365609e81b89b2704fc0dc413b84b6182a09ac13b026a00a2450c3fb088122662e3837f033606fa439c42110e321c441dc8d3109d20d64658872905b21c446987f8905705640c84829817603c240ec5af0bb5206e3fb88d710751ae62e486b89027156c2e9480f8aca16dc28d47c38b660f9428d45e9868215840ba444380f60fd640788cf0fa10b1e328864f0a950196105865100c900261bc8edf0012228212bc6210ce1088631086b280133c147958d931e1e1f0c6c98f0f07ea3ce438d83791dbe187410082211df20b1c775827f04fa110c79b8eb50126095c40d88c3105622641658009102617aa163c2211df2364c78783f51e721c6c1bc8edf1e0a3cac1008301058e20b44588815103a17a475a82851e6e19fc31e91868bd3024c0288d9504ad08866c98f0f07ea3ce438d83791dbe3c14795820104ee09cc13c8eb51dd63cdc18080510c7a0b1c8de822087eb0de476f85e907ea183430f86190c2a3cb479a8f330e0e47a434384730d6517a62f48f3704f247a22f4cd931e1e3c1479585e90f870d4479045e986f23b7c10084431dd617946c98f0f1e0a3cac180867f1df2)) (q (ReplayFast.packedGroup 6 0x99485a4fb19d923ec41188fa4a80b0be409082d8a80703e40878494a80308cc11c9032a7ff1be412b53fd88de13d29fdd0af206a099487c53f9a7f24fec832826f20a54fee135826d22714fe681a910704e243e29fbc62d04294fd63f28896a6ef153c9bb53f3899a175a9f8c1fb10394fbe9b68670a7db08fc80753eb8c861d42244c48927d315d42e953dd83b60f3a9c6c5b723f5485e9c6888e828f4f449ee9167033a07440a3815f242d11462288028a7cf126424b85470b3207523e1c5650f854f963428452a7c7159422053e1824a00a29efc03f0086146a060d3d101814626367829e818303040e9d3d103a607440af91888187030c0648028a7bb16dc8b393d1033a14dc0af81d10a3602540218028a7b7130429053ab87ba0fe42cf93aaa7b3165c23b53d7835207429eac5370a8e10fa947c0a9251d4aae0ed92aaa54f069495353d3873207429e8c15b22cd4f3e0ce81b8a79b07c41e753cb83e24aa29e4cd3f01762a529e3c7a716494f16331807b27871f5c45253c1888e12229dfc7a30f722ca29decb230f422c729ddca8f0f422a529dcc76d06d54b060af92c0959712d422383f915954ede06681d0a74b16b49d253b58aa6157457953b3873e03340e953b199fe1e6467e53afa75e1e643d08a98a75f2a843d68a9aa75b00e497852318b8648c29d5d17d2672216c9d4c8510eae106a9c1c5ad27054e9e2b484eb0bbd14b62e183f90a594e9627285dca74703740e853a180d210ea9cfc5ff0d654cee2d283dd26754e760718f50a7370fe49cd52cba596323c3d18c80a5971e643d78c82881f103c6414b1384be09b413590d0919b09941339100918f1e84641440f87122e62205c559162505ce27d840b10de21dc33488790f9e231c0b9840f0ec122660a688992501231606781188a4301c440945118b4a111c06386ed2595102e27d85210a2223140b987ed0f9e21e4466840a918b103420b8879118a1d829cdc07125f9120e0e284830f2d2c4e2a9856116254e662d2850ea72f10c4212854aa72b1914321854aa71f4e3c24a5393a7264e442ac85610aba2bd29c9c54f0aaa154457a5391962e156c6a7538f8532124a9c6c85908bd4db6311936ca7171ee45cf53898d5602c20b8c14f02e114361ee850ca70f0f7499c538589b217729c1c4e30bb94e060fa85dc87d30fa40a3880ea6ff1d043c3537d8d5622529bdc2cd24914de635d870ea6ef1fdc9a653758b721aac23b5373801e02229b8c55125954dbe04f8028a6db18843c3536b8e12175a9b4c4d90da21c529b3d2ed09154d962c285d6a6ab0d149aa53618eda4d829b1c34324b94d86902839703460dac16f9350a6bf1b449aec4cf092d4d6e02c9294a6b30f642ce53578c621d12205c40b0ec14d5615f935387360f2a9a8c2bf269f0e5c1e5534d8b3e174a9a5c3cb054e03ca9a4c395268f068c3b68f38a68b01bc1a188128bd717ac42483dea60f02ec9838488a68702ec0de530183364c028f9c44d0b7611dc0d791f2a683212c406533f8c560fc299ec0bb11954cee28592c708c54ce62d2917d258e142a99bc88310ad4c3698681bca66b0fec2495333888e220a998c6ab09ce1c5a997c04307dd4cb62a48190a657010c994c62f07e54c9e05d81c0a64b0fe42425323819600a2990c1d501a3034406b8028a63f16f493cd27924514c762dd918103714bbe1fc92ee912b133c44a531b8a66151c0c953198e5a481298bc63323954c5625d85d2a62702ec07653118da2124a8cec2ef233a0be2987c6bb0e194c362958486a617010c8e55271a4e2117a984c38903364a7a983c57d03794c1634086b291a3158c46853038eda1e2a439c3dd0b4a21cc2865301871a4a0297fc04307e14bf60a680bb02de4b5e3f892d681b303648bd52fb812a02c2968c4d525a14aee27492baa5f30fe405d92d710a2107a97bc5690bb54bd62958174a5e700f404452e983461db497452f180aa0222977c0bb11754bb643387fca5d749f42ce52e98f161e242ce86290d0a1aca973c46f01614b9634a8462a5c716bc93986ab1dd61e3c2cb847700860fca3a6c62f0f0d1cae3a682d10e554b8612c836ca5bf458c058452d8a5a214c20f52dd889e1b2424952db8b6248ba96cc1a903a94ae6438850a82bb057495c52d78ff6219445d52d5807202c400b8088a5a7159428e52d187f61252465c3f9090d058e0b188caa59f472c315862f0f194b368d581bca5970f7428692c988b24b1e42e8874818f16941ee80c70a194b160a48744a58721648be483b883620ec22c48b18b6222c2960c15b00514afe29b917aa57b0f747fe52bb8ad2177a95cc2cf02494ade31783f0a56b112c24952b38b5e1772958c5b10bb94abe2238486a55b15f424352ab833a48a2954c1a303714a9e0ad8124a54b147c8e782f8a54716bc936c5690bad484e31283f0a41b16ac2b185d6a40f195c21051e98d1a09728d1c75f084112162238484a3370b3419151958b5a175a565c6bd0909235e31283ec91a70fec21c48d18b56176a467c05b0a95232e0ae80289193128c34b88c388b212140bb88569177170c90348b78d02466a45ac4ab24d922ce2e592128b83170490648b18b9247a2455c33f159522a611b9194859308fc8d141c18b8e070210cc2030431081e10382c88597081c165421d840608721efc3d307bd) (q (ReplayFast.packedGroup 6 0x1e2c3c491d70f1e470437c82e90e7610eca26939329a2182c49e8943127e252c49c93ab128953464a887a5129952be106825d0c0200a2a30c25f1bfd50a61d4832928b6163c2c6858128c139ee2e683a928ca0e9c19483470b1e16342c08e7b2852042ca2d9461a46a1e22a14c5cd075251941d38329068e39ec187946b01ee02b4a2d858d0b021e2c3c4874123aa1acc340829e9cf70ea42e485cd058a07fca354dd79bb6373c1328dc886530ca4a3343b79d2239441368dfe86530edc2c685811bae39ec1d49465065216342c094ad021650a41728789295d39ee2e683a928ca0e9c19482d1050609ec1db853f0a82194c73d9461041e0ea42c685c90a8617342c085310f120b943149429021607fc16281930d561a8401c80b10046182a73dc3b70b1a16046ebc78b28c10ede1d494650b1a160473d83b7065209ec6eb8df700820854171862d0f1a52ba6ebd465075239ec1db832906f647146eb4e7ba8ce17341d494650b1a17242a185810a6209ec08581ff28da0b140c980391c37386c38393f71bed386e3c594ae9bef37dc70d8e09045e388a70dc23d049237aa6fbce1b1cf608cc6fb5465a8ca5344a6b54dba95a1e2ca2d54d7a9ae3a748ea8e3504ca380ca6cc04127ed535e13482711c6a380ca6ac09929a7097402085ef042953461d79465a8ca0ea42e485cd1d0251c41548e51296a0d1c6ed810b03fd51961d4944b1d0217241b89464a96752cc1094dd78b9a37746e48dd7074e08bc18c8dcaa99f1ef464154cda3e25114a5680f90549532e146836ea99317242e68185022207faa62d4c50f4a531e3d58c02a98b172460387bd18215186a3087ab0f6e304aa61d46d0325530613a836ea97f066c94054bd8aba4eaaa5dc627297300ec10a43298a82150c2e68328a96f221c44e54b5a96a3a041dc8e76a96b0ebc1d98e72a9671f5c40546738ce652c62fb86b2a95f0ea4a2d54ad8e0e0b12a55c47f14f952a66c782431bfd5206a408d9704863822a40c2452901529e326822aa8ef521ca3b41018b96172421a810109ed36266c494a71be6091c6c254a7849a09046bd4d899c9a37dc1218d88991f10d40454c1ba596322a5a9c5cd16a6306c647838f16bd2d4e2e68b53189a0e245d24b53871a0e2c5a954a593c6528e4f587a313a152869658c56a8df1e746635467a8de519aa4fc53f0a86088c0648066a93b04f40c9549b932a261c3d1898e844f17ec1138028a93337cc6c2824b1cbd525e323822aa92b14fc29886470e0a10ec33a549380b2015414f5491a922516e2e4945b28fe1edc3cf8d68a92316342c08788a91f2da41ee8b62a91b285c1bf8a46a91702ec6cd54718b9a51c4a45946328bb51745b9548ba8e217345a58c27182b0e3460a5489a91239346f9822f1c315226a448deb0482386aa44c235045a37daa43c647290b01641155483820a07faa40c2511af551fe2e4947f28b635cc3d58d66a8ff1724a3eccd719921e8c669547b9b9637241188d76a87b15042a1943ca8f30ba41e84f399e7238646c282311be53ce679c822d046e35ea79ccd7d048637aa755c58f0b1a3ce26f4cddb0ef637a274bceab1d2e1de47484eab8efa1dec755544da89a51e46f582451c4551e611c822d1c1151366f98e5f04663862a1bd44d0f3a50daa26cc0f0f463012599cc030f3a3042598c5cd068a2ccca268b31071a2ecaa3bd445054551d68f6944ea8e71af42568de7022e3a8aa38c5cd28e22d261c3838507022d22a38c5cd28e230741bf8b54a8e317341be838316c151be1dc83bb1c9951b62e485cd027a07faa35cddb0776374aa34cddb0772375a1dbcddb1ba60edc6eb54679ce60ef4728546597721eac5de544b8b9a512c2e69465166a0e345e754658b9a0dfc1c08b46a8c70e3c1c58b56a8c31724602879f180d517e5e68bcf0f3a2f1aa21c04f288551761c48c5a86530e9c13d8328a8b717243d294598f7a1ec46b554558b96173404a9454a8af17242e68ddd1b2239dc0c281fea8ab03d4a1554538dca514631c8662a89f0144a21544d8b9a0e2c1c48b46969b172c2e6944d17160e2c5a6544d8b960e341c48c368e3b1c7443d543b871a2cc2599c5cd166650ec5de544b976a2ccca24c3871779511e6688ccf0f3a3312a22c6410b961a0437c86d6a88718f410e5441812a037aa1fc0510c7608726b1c7a31ac550f61a2832aa8770e3c5d35439911a4d362a7934ca86f1e646015435945a28943ce8a2aa86728b450d87a5145150c610e942f8cc650b64448818a857015406f54298b1e16040dc5427a84e39ec72682451bed509ea138e5f049237caa13c241049e3822a12c24504963bfaa11c42d239d4ede1cf93b6a8430fe42538486a76f07949db541da83a337c2538d0a99b312e466c541f894612a466e4cd9895a12fc66c541d894212cc673541b8d9a100424954198b66112c26786a907d611da975c5b925d5505e2178625007a0fcaa0ac1ef25754c4e2529312a677154499d54138a4614ac2e987f7037d504616c82f6a81f07b41a583cca81b04fc28d540ba816413480d823b1dc1502ea05822f048e3bb2a05cf190462425245ac0bb11694f3616193cc8e9b18ac3a653ab89664eaa9f6d3ed048a08e41288ed0a7db4fb412582331dc94fb69f68ed4a813501c867905904be43faa03d40704c209ac8165407a076) (ReplayFast.packedGroup 6 0x373a1aac23d045e08ec74d8e032976364212ac101065209541aa82751b62516c240c10b1bb90d5612a832906aa516c207cdb91b450d562e58cb90b9216fc6654255865204042c7858d0b020a0413b8e351d020db41328c5b1c060d641ba8e6d19ae0b8c3c441018652163c2c685410a8616041bd825502020d54207848104ee0db4718947118b6512c195832d06ea0b6c16f8cd71bde1e3407c9455295a35f2240c3290202172c1aa8cb90b92332c2e68b7304aa0a9c2c08531090228c45a68a59095e31bc6da946d013203bc3f18893269a330c9ef851b08d602c25a6ca310216366a518c32902020d542e58cb90b92332ca2d85bf85823344256810b021e377a240c32904aa04041aa8da328b6042c6e7440f8b9632e413f827d04e6368c723945b08fe373c08b8e3a86ab04041aa85cd0b920ca45b587a316dd0d56080837b065217241c683551d5651921aac38f06f6172c2c7858d28e2307c1b6827904ee0d5461182c1146202ec3ca8dba86ab17241c78c210b96307c35e84ad1bce36ec75180bb022e28c2080c25506f60afc2078ba702020d54a1e8481071a0e3c6f24481857e2e1a1abc34b24890d5613f82730f2a391a080cba7081e0afc15e82550b9616fc2e68531020209fc13e82731c6235d47238da328e62d845c5835506ae0dd4240847f174a14745c8859f10fe223c9a64101857e0af41bd943d175a2d346cf84af18de0f1c61982bf04ee38ec7168e1505fe2ecc11d823d1b02040471f4d9f948e0e2451c4c6fa91609dc6e74b4d8b962d3463b4bad8b9a31ba5d3c40f057e17345d38bad18df2e7c2e68e1e975b2eb45d3858f0b1a0dec1b6827304ee0dac755840f057e0af42c08c33078e0b7ca458f371bd22a82619cc33188e1ee46254c33a8e6367c17f8daa975b2e9c20782bf28752e9e2c7858d06f60db413b82791d56103c15f82bd170e0e3c2e587950f4e36ec61a80bb14692e1e3d385cd0f462e6a207c2bf057a09541bd858f0b1a17242e6840f1d560db413c827704e62e1c5d38b930f422e525d3c5cb0b920e3c61d8c3314661af405d8dba970f172c2e485cd17322a5469f8c410176367c17f8dab078e366a207c2bd06f6172c2e485cd170e2e6454a840f1a7e310405d943d04fa09cc6d14b87857e0dec2e585c90b9a2e9c5ad8b93170e0e2c35e8b4f287a09fc1398e46974f0afc15e837b0b9617241c6838f147e31f46378c170d7a02eca1e827f04fa36ea12ac37b0b96163c2c685c904aa0db46f582bd057e2e9c1a98bad23da320c51f8c6f071e02ec60b8daf1b7147b62c7858d06f609541b68deb057e2e9c1a991ed19124f263dc8c8ca3db2e9c2c7858d06f609541b68deb057a0afc1a98bad23da36e49e487a714814f262e580bb0f4e31c28f6c38f057e0dec13e943d1bcb1e9c60c4dc984ca09a46e494d91bc939ce2e585c927f936be13e943c975b17242e68b6116ba1e9c5ad4ba79bd647b45d68daf1bd60afc15e85cb0b9239cc5d39429279251cea1d80bb153651ae3dc8a9ea877172c6a287b91a9150a615f85c90b9a2e7c5cc8e1f8f722e8a5d3cdeb0b1e16341bd825506da2e9c13f87951d252cee2e585cd16821af459d4ba786f61734a1e8e1f05fe51aca1d8ba6975b37ac15f837b0b960a1413e8e93287a387ca148e7305fe51ac5d78bb30d7a2eb2a35c23b045e08f46c78dff29763a22a14cdeb23db0f1c6ed4deb8b1e16341bd825506da0ca42a0854328e2512c8f6832b065a0b6ca1482a528d651546f5546b84aa09941348e0d299a51546bd54298b1e16341bd825506da1724a14835328cf316ca32cc530f46315aa14ce1f1bfe252c11994451d1147b6194858f0b1a0dec12a836d04fe09f46dc942906a63a4c8f6879528b7172c2e68b73197202ec52c51ed8b960b04a2d91ed1971516e2e585cd071a2d9c35e8b6ca853172c2e485cd18b62d5c6298c51017628ec160947318a936e66d7826504d23674a6c8db8a3db11fc6ed81171d09390e2e48e23a86e304a70dcd611ada38263ce8d6e927b04dc0144329865251a4194893d28cd374e2c7858d1aef083c106836e927b0ca41d485c90a861734298810b03fe51b449e81929297252c71882671d21252e13282711c8524f649e83a9065252d413d82c5007216342c08e1a8d271a4c30549399ba6376c1358dc88593080c1644329927a252c49c8329020e042c6bb4deb9b1e37fc1188e1e865324e41948deb065224e41d48dcb127a252c2c685812992536c6bd4de1a3da084a6e5c58f0b1a0b6c6cb4d779b9635dca3d823f238a37826f5c58f0b1a16040dc82dd1b2f53041b54d7b9afa37ac704823f1af535f67118d7d0466365a711c2310496388a9d5c27306d94e4e083935a9cf7016404349399272252e194894305be0ea4a484945a90252624a1c58f0b1a0dac143836e927f396c1358e84927324e401c80411e7224f62e494c492730ea4a2d893906520ea42c7858d0a7e17242a185810f1251ac17582df024a0dac1b7820d01320e84146834d030a019c0148951128e1e8c4a649398552386419483a90b1e16342c0945b0f1251ac17482df1be60dac1188d85030a0e841a643298752516c1d485cd28ca0ca41d3830f1cf617241a3942903fe03dc16081b301520294082949f0b1e0574a57829f0d961b3c056810d0b96163429f85810a62)))) (q (q (ReplayFast.packedGroup 6 0x224e25d846311264d32701c3d50b6e146e0a4851a9bef37dc3db87af131d37de4c887bd13c537ce8fe83ab075a3f226f7c1f1057a0f426f5c7a313bd379e0f8813d031a041c1e849ad9bce26b434d89da9bd307b44a24de78d3a1a644d44d9b8b6e366a6f2c3d507b24a0a6efc5630b5647ea6eec3d907ae136c06784949bb70f541eb85fb0be615a427586710871375e3b9859c9ba716f40a4874324f1373e2e58d749b9718042f9916a9b931e242cd81b89b0b166c3c5408589da0212454d3ed1b0a22a480d82431dd9370603788129b73166c2c381f1037136d62738d9c86bf0d7c2ce4db1896e4cea6d7c39b079d35d62de83d909fe35d26d5c76d0b39369e1c693269b47133c6cec3d507b24dd26cdc567281936462d084a1088e485c9a6489390ba224a042c3d507ae02142b6843a9b1336243de87ab13cd36264c787a3132936169f68f07207608c48444c338c162e1c61987a713ce182a6c0c5b70a3535f69bb81be9af716f46bac76d03461672619c60b170e273a60fc1650a952e9e1cb83ce970f1ee43d089d2930725fc1ee8982969b026412e4b3189b607cc2ee48d389aa234a518c5ab0a35254e32086890c1525162d8924292870b9c0dc493f87e611da12ac255019204041db85bf0b020f2a2dfc5bf127e38c41358dee927f0984a3045bf9ca237cc1328e268b030e5c8ea42558192040412a83c3127109562c0858d04aa032408085bf0f120b7c2c78a3106d62cc22dfc5c9286e390c60887af180d0956064810104aa5224a268f39076e511449c945507860a8a240d4a91ca109560648101076e09541a28d89284e0e6ca2a94451d560ca68ea82a084ab04041db832909022514323822b04aa1506006801701611206064810100720164a4380870696509a194c101076e032429f85310652120401c810900b2521c11594270bda17dc326834b011a10e423987150d65120608089450c8e08ac02f81190e0a095a1dbc3b7090209ac1388e62890337cc1378e0c865307c406442558c8e188412b8473292903260808255183e2d346e980c90a820ca449c81051e722514a5489430c8e0984135826f05aa08ac6f78e0d003a096c9304329865203242a082ab14b21724240454186521724207cbcf178e1e8c5e540c982020ca412a85cb1ca237cc13282711c4e398c0648287051a0a3c70c8da71cce18f4028840f1b0a3ce40178bcf1786087435e847f10222f2449f88050e0a084c30a8e5e881f040419482551be639441328e2701920a3c733828d1b4e172c2e6840f166a2f0c05d847f1436042449f440f820209546f98e5104ca389c0648287291216fc49c40c982020ca412a8df31ca20994713809904e2398c60f8b4d04b6374c2c7858d06d628c416982d512a6103c2a080a9005203245c3947700b251325c3cf392932089c93045418b9a15045e7440f82020ca412a8a31183e2d342c6858f06d637cc72882711cc617345c38c3328da103c5d3945528ee369ca13945b0a832cd41c78ba8881f3704194853f0a82150c2c0853105be4804734840f0a12463c637c0430c564702619c10104aa2e1c2c7858118660b740dc4c338a8614c49224c1f820209546198e511be609941388e27183e398a619c255186637fc130826f1bde307c7064c3382020954135825f076e38c460fd1d507423aaa5d6c4b7192d2e9e2a18531298606525c3c5c90b9a07fc49c4b4d8b9a0e9ca388a3092a717344ca8921071e254a518ce031d0209ac729493f927e381a4a5c6cf0d96182a2dfc5c90b9a0614a41440f8b920d566618cbb0f4632fa12ac041042a18b42c0858d0f1618c474b947e82030954080827505060d5420782c1057a2e1c7498e4704d25364753440f820228c42e68329081e0d542c685810082085431686310f1a3a5c5b8440f820209d41408329081e0d5412a85cb0b1a17242c085bf017632c402082150c5a18c43c6879d196d16fe12a85c90652120652887a314a90d56080827506aa0f146eb435582020a0c13a825506aa2e1c080827505020ca4207848112960a0c1aa82550b96172438485bf08fe32c459dc7a3196916fe71d82651d091206080827505060ca41aa828104f6172c6f78dff1b3a09a470684810e121c1c703847f178635ec6fb94c90b7d120608082750506307c1aace931c8e0994708410186aa0ca459d81010b962e9c13b8db1175a12045a682c10e12293474c80e528ad307e5c3825489032eb40808b3b174e09dc6d882791d3e11fc74c870909020b125d6c10106aa39dc7408e9d04e2535c6e58e0286ab0ca459d81010b9a2d341608ba7175a09dc1398db11c420d5459a80bb14352d3659d825502022d345c38e9e975b0ca459d81010b962e9c5e1827306aa38825c3c3290b9617245c387a30f4233125c3cccd0d7a32d25a6c279174d2cee12a8101057e2e1c5a68e7716760d547108273174d2cee59d8ba704f23a7a5c3c2bf057a040412a8ba704f209dc1398e9f1b6238845c385cb0b922eb405d8bef0f4e2fc25d6ca210d7a289a5d3ce810b1e163460f4b8786aa39dc5a6c3c71bb90956080858f0b1a09545a68e81170e0f1c73b8ba7175a307e1b694d6975b39dc15f82bd0b9209dc1398db11c4251cc1aa8c06974f3a042c7858d0b9a2d1c1aa94d7275638825c3c1011bba2d3612a8a31878a09d46ed85bf9b92) (ReplayFast.packedGroup 6 0x19a4a76872d0f0e1a5422e48138f7a1e8c66184fb18b6066c0a687af19ae16f44c98d890f7233442d085590b9e171c276952f0f1e54ec65c84470942174c409888d111e01a444186690ec6479c3c586a12a7154ee1fd950eaa731cb439d8e4b0c160f6ca9bc66b087954d603a8812a14f3ccc8368231214d54ce32e926a832f065c0e252e183564b8401455318c56472a6bbc1a31aed54be1a18bc72a5b1e8c5e7552b84ce3eeaa94c02f2a4f1864109552590722062a24c37f2891548e3fb94be870705441c181c2aa432014109551f841e082c196551d84de117a5aac38716a9546e1bf838718d149062d79240aa3308dca21551787560ec47e552b981524ae2a8ac0b322f1544e6f98feaaa23083c10683669ba702b40a48743284a374aa87c0cf0da222caa86c3f9093e1072a85c05f045554260a687ff0379541e02a8028831b2a2c53383dd14e905060a0818caa0b46b407854c1a982070274ec5b71d39540e15482af0562289a415c34710553bb62d88eecaa03066c6d354ff81660702a7ec5b1255153ee8b18452a92b0f74a4a9324a9f302ec7a75325893e4c92a7bc3e51b3553d629c859ca9e753cc66f865d17c953ce32c865717a150ee272943aa7bf0f6c9ef54f189da1c5a60ac38f182953be0d18e98a92b525472554ed87ba392aa6bc44729ad53ae5db865918c5392e2a985a50a1536a673c8e4b01ce36a294cc74f25314bb605d844725d90fb631583eca9d30fdc43e54e78e821cec30554c389b24832931c4b524c5217e25e885f298552be2b494aea9cb1b4424b52ed83864bb4a6b54e386da53863488452a9bf12948be54dda316167205cc0b90015536e05d80eea9af129424354d1896e111c99e51eb8ac647aa75dc3d71d75533625b80f290bf03bc3f2885ea9931db41b6825b0d654b1e3ee80ee88c34b1c23054c587b628c29efc12714614ade2b193df256d4a6e8d5929aa98712f434d845ea98346b407745278b8e111c05d84a5222e06f429394b590fe1fe2a57c4d30bad52b6310866ea953111c79c549f85f218a470653c1817606f497693c0a933135c8bb549590ce21d2242c44702ee220c2938484990752546298387190552561bf838d19955246163822aa91317cc2fd8670a90717ec302875124c1375e302860107b2375aa40c5f30bf619baa3fc34b1bcd51ee15f83d0a8ef01cc25b865d10e551ce2fa85fd0ce14c5e55f807313f101260249316910b21f4442546d8e9a0fb2a32c1f507a1518e0d185bd1d6b1db491b83c31d6a3cda948c01703424a42753c1270e5a3a9aa30c4350ced231626b88c4a73319a49cc5405a80a0bc2a2dc5ef0be21dcaa12c5b70a3e46e4a1292fea8af17d430186b2a8ab4554888826b20e94ade2b191eb256e28c2a26c1b10b394e7e2f8939e88c71a1c12e445d88ba15d4231544ba8960e341c48c40a897320c1c78c16a42710ac909544587360f22a1ec7210ee550ee26d84529b3f02ec2434a2f9b3e0e341c78a2ea86f015404354298bde17fc3a2530b8c5e4c2aa13c14d26850c6e18e831b0a954c9e2db82e9264d14c6298859ca84b18a4315851e95af0dd456b5323813202c2062c0c52645507e2db9327a3724c9aa0ec6290e8950363fd87f11cd14ffe201849aa7fb1a5499d53f3813e0a8a9f8c5b70a3d4fb625984bb13e548fe0f8923ea37714d48dd415d833e05729ebca47017631da9dac2bf079d4ece34e845ea7570cbc9284f2b89aa3caa08fc19d22ce074404a811ea7230894329522383da04f491153778ada00e41e4832b020e4dd602c808aa6c7125c24d83fb09f14cb6513807117b14c9e8e7851ea63f082417752e58966298a755c5671d554ae68c09290a54b05ac07652838b7a05243a192a4983b195c32c8a1c96ab0e0c1bf8c1c96932d245aa8b60a4f315a426988a0a22f111c05d81bd25da121a88ac86101e50da61bf814d297e0da42f450b78742466a28dc5b10ac6146a28ec5630a393d7681e88cd216d3d5e7b88f5704ca3d7285ed0bd21b2445c1ac9138a17b44548688351217944561ad8353222949861eb84ff0a95491613a82730655490e2f785f70ce9485e0a98124a40314bc29e8190a3fb14d499651f9a1f644142848f869f1f3e3c899850922752d561bf8b54a3db01548e0c039011546de6cd85b70ace3aac31793df07e1463e0cf820f05b218148c0516b897a12e42518a7a9e7313ec2d2887e88374ae420d4f2b8da24cd20c7c2f905de1c8c16c40d581aa3b7a040c1570102063a776c1a31b293aae09f91b69d4f4b9498f4ea387464f5a371c3a30dc53a7e914813723f13a760a481b89d371b448bb4e99a46600fc74bc76d06da09640584e9387424d1a736c5b10ac60524900450d82c20e948b3415f8b4a143208fc15f023e00a25aac37d07022d52734c56126c521ce2a88872818f154406347618ac21d82733c6870d65089e1058226870b0e14a314e6399b25072729c4ad283d391e1249424919b097c4664e4388164e42598c5b1166138fe32093fe9c6b16b49f94e318ac24ed2716c1e5276507860aa81e09c4f16c47084a318ac628c24a2c1ef128938862b593f09c3f07647954e198eda475a228c499092e100c2284e15833a075c0dc41e183c2482a708c1f32331230e22388c29193111c2d488c89c1b0be417787230e891d863a4833b0ec1)) (q (ReplayFast.packedGroup 6 0x32b43c3872d236e53b466149198b2e16844c986950f021a9c755927d1986506c449888b87ba135464f47618ab216842e9888f10b216842de878b0f121a54396845f08ba11141ed8d9b19864cec64f856d09aa0fec99a8e3f087117463de83290f46316c0cd81eb14b206ec2e781ff0ab212bc05d9315195a174444b87e501de0aac5e745d1895e1e8c3de934d1986366c1f28c9f095e1e8c3de85590ba615d4a10886510a249645e745218ffa46ac433888d27d2121a242c5cb2836486223ec2df07950ca62a293610a8a16f40f587a308fa121447f88fd1506172c2e881ed03d61e8c2428a0308fa2a0c52388fd11fe15142de855914ee168419485970a421274a0d92968a4305342e9888d23560afc79594bf14d20dec1e58a2d065e54d2194c1eb0f46121453b85a103da280c23e8a8311fa23fc2a285bd0ab21e2c3c486a70d420ca424e84b314d21cec45b860b0cd60afc38a4329829a291c0cd85d3111a46ac15f86d1297e06f41bd80b30651121623e854503da16f43d1848515be25dc4bc8c770b9614842e8c6ab1dd6112c26788950b26166c4de4521829a1e8c63685a1097654e2242c47d0a8a07b42de87a30ab2066c3b085930b1a165c2cd876b090a1aac3c3872d015e029c0d9825d12320534445849d0ba2130423b83db0e9a1484285886f10ee46ac3e781bd250203941bd93ab02e914866ce852128364bac4d187c3139124663558b11123624642678895137b506c3a692ea9117166c2cb819b029a222c059935f137a26fc15f8a2f26124a0461b837b02c6494414d830d04464f82517c7fb0fe239a45fb488b829a1aac0de87fd23561f8c44680ef01da4d3415380710a4220fe267873f8da21c4a290cceb0f8634da242c88b0ec2165c24280b30a422c4448d8919057e1b4424d840124fa1a9c9b6870e8a43066c2ac814d0e7e4a041bd883f0b424d145fb92d124a22f7c1978520907f344496886d119c6126c5f580710cba0fdc41f8e68890b1d842cb819b0ab212145838b110b42174c4468891235621440de852b1e562bf456480730cba107a242c559029a12140de47619dd61d84445c49d097613046888b0719c6222c0598e9a911705340cd81bd0ff61fc47348bea8ec316f43c586a11dd6066c44580b30ec24c245178ad116220afc368839b0b960a848d9825d09360684a7a4ad1aa7e4a02517cc3115a216840a693451765222e0cd8761261206f40e0814d06f630ac56847619dd61cfe2ac8485a35622342e9934d0b4254ba23ec54503da16f40f587a30ab2171c3b08a471406066c0a6888b0ec6165c2428a770d561e1c39681b30e7e12742e884a708ee29a41ed87c3151a13ec285886f2356220c23e81bc8e7f0534523819b0e862a346be837b185628ba242c763029a066c47e88ff0b8e168422384a10ba6223444791ab090a3ce415f9309037a4a0435d8a8d147202cc1bd82a3044a49f4353873f0f0d222e0cd8eeb14ee168425085d3111a46ac98492812a7e28e23b0c54503da1e8c25780bb0ec22b7c0a69543111606f42bb9538aa8705342578c6d0b4254e69a28bbc8ec302ec2a281ed0f46066ca9c86ab0f0e1cb43b0888b038254fe1bd8c2b868a4942445c6ab095e15643fd87fd235612243f888670fc6223435d80ef0ba60a9c2ba8713090e5084270852b15fa39a45ef4761833602ec3d18761261206f40a68ad08ec312bc3d185590ff61ff48d584891116219c3f1888d0d7603bc2e982a70aea1c4c387942109c21954615876115f954e62ac819b262a02ec2578b07029a06f48d5888d269a54bea128d1aa62b12bc2d085d3111a46ac0bb95428a8b1e8c3dc87af0a8a35c24f4c5a1262915160f587a30f7a1ebc2a28aa119ae07b4597814d2a72352c4f48d2f0b4212eca9f49e98b961ebc3d189eb13d2068c2dd844b099e506ca9e8d05098254bc3f88891269a357c27e94dda8325372a9ec4cf0896506c2e583fb25ba486435483e711294866305918b243154e6257814d0f5e1e8ca9c85772a7d204e2bb85d28a8b07ac3d187af102607b42a285a12a79550e223930d81764c32a9ecaa1165e12ec0a6953e8a8b204c0f681eb0f461ebc2ac85cf15422cbc9658d2f029a066c2dd953d2a8654e46a5844b099e5064a0d95411a0a01c42a287fb29cb06f405994e48a8b27ac4f488510fe205d40b7875f024e107c21083f707b64b742a2851eaa7305343d187af017654e40de554389823414aa0c1b30f8554f63d181ed0f5e2cbc0a681eb1542357c2cf953d2a7f4d14609553d8f461ebc25784c11a963414a9dc44b1e5554e63fd87f12a5f39a46094d91837a4c1c2bb8177111a4a72244c7fd2356219c446848890271e8c3de87af19ad07ae3d781eb03e21ef43d18cd683d707ac0f8952e8f1f1a546c841eb88aa50940f587bd03e21e8c5788813184e05344c98d890f7233442de8cc30f1e54e42cb876d24fa316c0cd83891afa1274250941b197154e63d181f10f7a1ee46688cc30b7a1e3c4c98d8908aa479c3c5873b0d2a1a8430580f71b2232e445b88b3880222ca409c1f1102654ba23dc47b10f954be3d187bd015a32b2409c1f103d61e8c3de8af110261ebc3d187bd1d26335a409c7a30f7a1ebc66b8455102650963a18149284a1e1a409c7af0f461ef466b85a10ab2330c4098c9f09660f742e9888f10b2) (q (ReplayFast.packedGroup 6 0x2ec257930f09110fa635583e9112a1d341f943e9a35622341f484c1137a35f469943e999de33a4257934c82731e744b8838d0ece066c0dd85cf01c207fc0f585c713ba4b444f0814d0ab64c043fc87fb23561fc444685291a02138409c8d5b2a8e13ec9a6887f095e11141f2cf2b2a9504e61f283e90f861594053812702723aec9d0816e8a53200446e91ab111a1fec3f888510ab605340f589dd0f3a15142dd85c7098201c42e0816f0ae6551c09389bd2a96133c39e92030a3e14cc1ed92b5083a1aec29487968e7b506422584cf2836278c4f0873d22f2182c62492dd0e9653a28bcc4fd0b76557c0d791b6937b130405d955a92e315140f58c8d0a8a07ac56d814d0ab64a943ce87a70a8a16ec0f58973190a322c77586ab12e2165c3c389bd2a824d74396886f22f231ea952c79d0f4e15140f58973190a322c63292a512e1545626284c119fd02e60378bb6816b02d405c41bdaaa654540de497192e224646395553aab235249808b0c837b066c0e081bd071a554aaafc5cb09fa16ec2cd8dd7099e0d140ae8149263e029c057802908064b74a1e87730e520bcaaacc0bb0336369c0de9553829a2cb22a2d5590eda15140f681eb1dd6557c3d59552aabf1db47759542a87312bcaab9438a9ef3574a7b8d02a997532c1b5555d997e53dc64d555b87f21482aacd5590a8a07b40f5954eaab315140f681eb0f6e1e7466a5557895e4ab2aaac3fd0871554eaa187bf1add554664e87ab1a09553e66987ab1ae54bf63548716a54b0fe4253855b029a01c405d89bd2a9e4bf43ee92a4aa9f156c0a6807127b602ec2bb9508917712bc05d85570b820fe4446852102ee22eaaa6ca2300e22f52aa4ca2900e22f6aaa1ccd50f4e33322a2c0ad0a8954fe66a879d19a54f1e54b87b315394b46596879d165526f625791ab02ee4ab43ca89bca2f30f6c98345458376173c0ff81eb0a8a45e4966d3c7165945e69a88b2d0f3a518c59545458376173c0ff81eb0a8938268bc82850651268e4d187b30f4e352a4d1cd450f3a350a2a2c54513461db44eec9dd0f6638224eecd6d0f4e35ca4d1c5bb0a8a0e5c0d1836b059a268c1b6825905a64b34a8880af13ba4ffc2e5844b26b21674014853d0a72036c96891790516023c03353ff9a921e9c6a052d188964ffa4eec55b029a12bc05d89dd0ba60a9c2bb85a3079606f416f84891e6e1ba46b652cd953e1e9c54b49dd8ab6053425780bb25a2174c3ee85772599268e2ad814d072e22443f895430f4e3044a9f8a9e8a8b156c1cb9511034616ec15f935113ba0cbc1a289a30eda5524aa584af017615142e985770b4654240378c0e8a8b12bc44685452a99268e197814d03460dac77582df05b609544d195472a92552c257929d1b822234aa6cbb118220e3c956554b9a921e746a35549953e1e7454e55478b46167c6ad5543952e310c604812b80de550a036c06d025605baaa2ce550b39550e19b8174aa7f225c3f288910fe205342ad806f02ea0cbc19b83cb18860a9c26280f28a8b02ec257888d235605342a28577037954e631784768a8b156c0a688970fca22443f8806f0a8a3702956c177235602ec0e181c10a564ab2a7ac14d0385277636889dd0b2e133c95a941b07ae462c35484770c4a1c424eec5cb0896133ca7a92b485af0e844ee82d6aa6b019c947552f8a8e0caa967c043259d50863369420a40f0f7490354dd80824c8aa6dc56d27aa064aa64c53706595086335860aa6b313fc9ac53e9855e03ba9abd35705dd4f8652484af19254d7e9af8a49098a3262869d15521a6098c88253ab8982129c526535f898212fc529535d8d56138423b531f841e4c7a268c0cf09a24d162258496a6131fa442353078b3e142a61ac4c5095e30d2968c4af29b54a5e225935ca49b13f42e5844b099e506ca6e51b78b96493274dc5cb0896133ca0d88950d521a8c90c4e7988964d7a61bc7a3165d30ae3a185bb02922b4628f8a2f88e61e1a4eec22505452726421889e937b12bc98345d1817617424d1c5bb034613f40a491db0a3d1d860b1832a82bb04dc0ae45d1a60e14ac2454545a54a05ba28cc07100110ca622584cb266907ae3dc87bd0f460ca466883290a8a16f40f587a30f7207b428c85cb13be277454d85d10eda068c902878b0c521d8424e84bb098234a467f844b0d4a0fecaa093350b3a4864320852f111731bc21c47618b7a1db43c592050c52068c3b0839729911d860d1876d1652172c2de844b0b3a518c9a48c47067611bc73c45d186521e8c0f687b9165205340f58a9b0a3232240cd85d1097613046948cff22f202cc0de87fb0fe239a460645d186521e8c3dc81ed165207ac54d814d181a01bc73482ab222914662a281ed065207ac3d187b916522a6c6a2814d095e14642bb93451819146605d84af029a156498a81bd1a5246ac290888d07f24d3467f8d590e861462194c5450b7a07ac3d187bd0ab2173c0dd832903fe36244c98a590ba21db40d18eeb0f1632b434a86a70d42168425d85d3111e216422f845d088a111c1ed8cb91b3612144458cc28ba31ef43d181eb065229644c98d890a8a174465c8919195a12ec3b049198b7a1aac22584cf112a506c775874d24f91d863de87a30652174465c81eb14b236240dd85cf03fe15142ac8cad0b42174c44786690ec2165c48c8f2b193e) (ReplayFast.packedGroup 6 0x293c4e2957d149e56045428a890ae628340f48a8d0f422a1c4fcc39f276915ceabe8a4f2b022a14ac58a8b0b5e4e04ac08a852afa293cac58a8b1c4227e42b48a5f151215842d7849d0baa360c536857310b6214454687a1150e4e1453c8a23262e54ca6c1d58b2afe2a2a2b9d581150a15a4abe8a4f2b162a2c5448e210ae629e426c8a870f422a322b9c455093a27e40a68a5f0ac255f45278479088e13cc5468747057e288c98b808f0cba14b42b98d8b2a3a360aac5ca890f322a32ac4c1b9023f051408f558783ea0f3aabed57d151156162d881dd0bb5560e3b681a32b0955461d29550aaff560c543957f151956168f08c2aab074b8c5429581951a1e8c5444d858b7a3612abfc7a1151155f63d28a8ca5c7138c9715517865e0f42a89c6a90c1517ae1e985ea9be7544c6f995171fc155361cb825c8d2713fc28085910b261a4a8dfc61b237d4c5e98b954d00ea01bc52f5317a62e2bcaabdc62507e555e622b841307bd177e2b585dea37f142428b91bf0e6d55de2848517237e1ccaa74c47f0dce53a2263c6df08fe131aabac70b272e19da098c71b023a04c2ab9c537062a018aab8c7790e6153de7de8feb06a20d6c7dd54e9996634e43d58d44a9cb5394a7494f70f721e846654fbd86a20d647de406380ca08ac031854a84af1c1c12b5475a8ea084aab7c45501612eb65d68a50aadb005c007808aa5a33f2c1168fae972f2e545cb879917312c8e5918b210f322c7a61bd2d10f5e30daab5d56b0f461ebc550556b952a1e645495569802e003c04347278a1200d41f1471f8e3e1c9c17b5567a86e01548c880deaacb062c21b808eaac7047409755618e36081a30ec61d0066084aaafc615042555761178212aab707c491b923e82e30ccc0b855598c4a19d2913c55f244d554e2d084bb25394e8e1cf93a286af151c2998356a61f216498741a5834a0732aa8c16101ba553e0ce81d4aa97115428283dd265e3b12963c0bb0ba24b1aaa3c779181d473608e85090e3604bc8e6873487c704bc98483e2aa870474096554187fa10faa9fc023002a02c2a9dc021002602c2a8ac44f09355396a7295150f521efc6b455159ac21eac6b754f7a9d233443d18cc4a9d31e943dd87bd1ac95396aa18cc6a8334ffc5e38c030f763002a09cb9517261e845cc53ffa7fe1ee43d78c0aa7ff30243d98c0ea7eb2e8c3ce8ba0a7e71eb463e4b3f967e1ebc5a253db8f722e729d0d3571812300c3d38c10a6af4d5c60387a118014d5e3d187b918193bb69fa80ee9d773aec776534b8f5e1e643d68d64a61f0f7422d530783e6234208fc1b3023d4bbe30982c907be210c40852e9830a021a952c61f2a414a2e7ce825f1f7549769f9825ca4071a3c12e51ed8b9a06749ac51b7868a0f328c7c19d25f607328bcc5b10bad3e6e343868306d93dd6818904d04724042776cf991f36093c7d241d1833a074275dcebb048a09047f24ebb9fa609247e44da79f563dd42848fa086131d2c1844c2b8b7a4c0a5aac17723564c325a4c7150e262b46310867493c3077495d41c1911a07024e2c5b103ea176a4dec1dd22cd25c620b83de923303849af8c970986331244bd35705e504e644b81eb027207b44c6898f11ba2464aa1491392260e341bf8cb8922731441c38c769177316c35e8c549027204c3d587b71abd204e660879d1985070eaa8879d0f6e327a0e0c1c30382149440945d182ee46ac2e844898ffa122443385230915225e09c81ed0a8a07ac48988bb095e225a45dc1eb027207b465a87ab1a91225e0f581ed1176225c446934d07d253dc3d5955c922732343d58c5691bb54fc3db954e912f02ec0cd9501112e070245dd1ab2a024ab444bc37f19a922560b381388f8730cc4ec47658346463a39ecb55169117060f78eec82bf15440af45a381ea47b2040c56d010105ce2af81728a2312a428845298b7a4ba2290c4ab25dd0f9624f928a837b1ecc642413983d604e459685290a420f9409c897103d635bc26281bd235622349a692d31ab914a61f281392a2a06ec2e780e103fe05344b8819b03d6340c03885291aba167c9a68d7d27b6225c1bd832f0fca4d2a294cc2b0a430f940f589dc87cb04e40f58b2d0a5204e44b885bb03d6156c1f28eeb0d56165c3c3872d0a424d741ed8d5d0b8220b49834521829a07ac4f289e71aba340c48c859f117635221f2c55b027225c42908529027225c40cd81eb0b8e35cc6ae95470eca13ec2e087f9235621fc44684450b4612bc1f245c1aa76554a2d1d34d0ba6168c6af4529827207ac596813912e207ac2ad95410a4227944f38d031232554c4de8d488a4307ac0a6819b1ae6340c2d188bb0b82552c446844b099e46aca72416f871a066c05d84af1b4e504c29041398f4e25c40f5813902de24544898b251232554c58691ab095e22349a681b3162e1f0c57c83e98aae26f20b7c1bb0b9e03840ff813912e21d9c3d3819b03d6171c0a6855b26021fe43fd91ab0fe222341f4816f1aaa13ec2cf934d10fe170424e84af088a33ec9ff83fb1c124e3c1e58c09065e49720b7c7a703d605bc9698cfa82df4c043fd87f10ab605342dd807102de049c3a18ad087d325c498087f90cd2156c0a68139071a066c2dd81eb1dd61aac2cb876b0ed21e1c39680af0e860fa4270935d1b3a0f6c1f39307138a24643058d330cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3631c8663113a22f416447378c7608fc39ac663285a46ba399c04323b64b7a03cc04d0062185c209957901ca01e238dc2050126013400543e38a12185c08e91cd0d3a0f8a319c23f0c65197e01c8107012a168c1429309065202c2319c63b082e00c430b92ef05921a6ca1742fd8d2a3a647f28041000609a41318fcb0c2e47143e58ff11fee0bf47bc80350c663f8416d8fd90e36197c20387572aed197e3ab871b006a142430b865f0e66105c4608ec30f9a041cab1873182ce023a319cff70a121d6c32f8407082e3b0c08386328cbf00d430b8517237e55dc42486990bce229432f46339fee1d6c045808f00b23aac7d7823d17f50bf613482631f961f2c7fb91c51fe20b9c1708fe11fb20bf420384171d86041c09e808e85fb1d6c13482631f96185c17e86ed0cce197c11e86391f5e09fc7fa42fd8e361d6c30b889f114e55c2001ce991f2e18cc20387371f7e000c7dc873505ce3dda001ce991f2e18cc20387371f7e185c3e58fc71f7601048e2877f042a3f0c2f6875b0e6a3ddc1708fb70e361cc445c88c1117a1fd442482fd1f5a211c1ef80030062558475f82fb2909211e74c8f970c66101c39b8fbf0c2e1f2c7e391c51f861d6c7dd877f008209bc7da87351eee0b847db871b0e6222fc451845508ae1a6c7e08667021e094c0588ebf027a55a239ad1c51f8600d439a4517806a145a39bce99236a3e5a319ce991f2e18cc8e28fc28c6718cc75f8e991f2e46d47df8695082e1cdc1768fc705ce3eec7dc877f04a61e1c5ee47378c663afc74c8f97236a3efc20b80311eee1cd68da8fbf0c2e1f2c7e385090a2e211c45f8fbb0efe1cdc39a875b0e363ee416d8fb68c6718cc7da826f1f7518ce74c8f97007652e431886331f8e3efc083956d011e02c40b3813d08aa3ddc4d7c827006a14244d753a380ae05f404353098502559a952c2330c760144a18528b84fe1c328dcd417085e3aac0475199977e3fa65ef87a517b504b6003812c9fcb3e5c7d382691f393a8e02183f12372472a734ce691d3309c4a954e699f8a09947f942218e0e08826e0d2a5113d31b63ab8c478c7654ca622c89f100a557a621d005082e3ff261dcc3b1fd21d7c8044c3b8eb21d5c7f24c398bfe1ada61ac3830bd317a4a818261251526be9848132907b101c04445e987063ed47cb826b1f750efe35a86b30b7a1dac8b14383a9b20df61be83831f8a09847f9438384de098c7dd437d9f6a3f541348fca8263142401a813082e330d46218c3914ee1ec469785bd02e22e14939894519c62c1c038814d06fa17a463687ed185648148d581770a42344426c85d70a66344431487b11a5e05c45c289b1135e1cec45b8e9307050df60b88b850f6234bc3de83691a4601c49398ce282e305c40ee8c4282e330e40ce87b11a5e05c463683a31d3105c62868c3118762c1c61c8a77033a1ec4697856106820df4914812702e21fc441e8371055e0efa61cc7bd1872348a61dcc3b18871ef46914c3b8f6248e46974c39a43e30d63dd8d2887073444618849901660e0a616c1ef0bbd134e2b484d326ca4cd2614d4c71821308e01c8088983301c425580ec827f04fc2b3819289170fe4255848a975f111c9d9472b8ed21caa5a8c07f251d28be2de87430292147c5179424959b0ad4078495783d2207240dc3bf103602423f3c5bd03461f9c61540eb816603aa345cc4712ae308c3d28c4288a71a2c2294a3587ba1a747fe4959819a3a8a4abcc4312ae563461d495792b228d40f885b12332310c6148957188a4e949838c2d28da30e41ee8baf0cee19747fd495981822d44ac58acd12b2311c60c87fb0fe230d260cd301072e306261ad58b159a310c0608b51029a39a45d74a23854e545a4accc4312ae311462385bd2b162b3407087a3187617244ac495792ae311a4acc1f50bba176c97b83cf0a5e14d429b8c2900e22ebcaba808f0cba3b224abc7991885051e0fa88d08183076c1cf916703a2288c61d958b159a255c4ac8147079a30e4197859f175e030461a80a9146930d64ac8957073e051c0ed83cd175e288c61d8c390b3e0cbc8b3814b033a562c5668dc1274630d2060c14b12ae256406092c1146a034c61a8dc0828f076c0a34a23833a255c4ac839f1445564e0ed839f2b23459cac7c5372b09562eac58c432b1b1e8c623558b928a30eaac4c54b08520652ac0c20f04160c8a4b8c61312e155feabf9019047e429aabfc2110496429aabec1d722f554ce10e942d0cc154761c3814d25d93be686e84171df1419e20b9066aa073ed47e582651f314f4e259934ca3372a7c3ce8a9081b3055c06c4395859a0e548cd836704e60f229dad1b30d0e47dc12e4a8d83da2a329c0d50327022f241598a1aa7030aac1568a52a6ff16a49d9407990961f6403c53778cb62992923c157119d486ea7d859c813b02740ce80de9b17082c106829e9b0701c41b445719b0615c48a386db2291360e8a5914f0dde454a466cd83162623348564d83a066416c1319024951b05641a59247244614d49bb47ff80de15543ff94be951704f43e582ee839b069c0e64a8980220b62542c75f15092a1e123823b20252a163ac915094f31a9c9bf46c98d924cd2536c18902f6152a52fc1e927a507660ec8e1f2571293e2d881f30bb1288e0f485b12b1128361a481ed243515ceac08a852afa) (ReplayFast.packedGroup 6 0x24d20e5c983039605b449a89a511c6487c48048e391c624063d1892a91c7238c2de890107aa17ec2f9895d03ea380c9c185dd124624a44928071123a19d432e9308934b260c499c9350f3224ca4c1c92103952606a51879924dd249e3d189ea924305b442ac1db13f113de86690b304d640aa0e8c16d03b606742e6834f09fe16c41ce41cb82da0d3c27f81cb0b9216c40fa81d1033a0e76ab18dd683a324bc3d089348397072c49587b9125d072e42a892102da0e740ed819d0b9a520c0e581d10b7a48d42f985fb0ce20f5400a801d0f0e372c04393d509ee249c2f986010d6507460b6839d069e009c30282d903b606742e6860109fe17cc6eb85bb0d5e26040e883cf04ee26b485e4981873e05b20e5c16d073a1734490948303b626040e583cc930305b40ed839f03a1249e30086050c1217ec2f98c3325861e8c4e6492182da076c29b88eb873e459a42acfe502d9121e2d892f682db249c42a848702da24844c0941511d526064758e2712b915962b2938c92bb0f5400a83d7003a15a42748fbc924321543de816c90ab21540b68487124249cc6ed88fb1216276425882b90ad25614498837f033602eca60492182da121c2d88921245e2762243c487124f05b449389d90f4a277a493c16d124e1ea44f349278f7605b2490c7b50f76278a243c16d1242260c90f85b10b920d3c27f8487124e4e0c0d78dd6890f121c4a28e2d1229121e48584870a1a0d044c0849f12b926064779247124925764d283f913721e9449a450d87f226ac47d8931093e26e2243c55f0b62242c0ee850d2b0a17744688537093a45ec0598487135623ec4c089c6890f0fe44ae8487088e26ea4aec34110ca1fc43d288ff2a122572716c7a5123526fe3d287b113d526ee3d289b0934b1e9447f4983933e05b43d289a492f70584aa7493782924fc2490c85502da241e3de88eb8f4a274a42acd89139d05b648583d5002a17ec2f9801d131e24dc71688eb124226ec4bd808b0cea12ac32e807324b23ccc79788550f9e26fca4d83d509c6260c4688a3103c6049c483834302d93ef6043843a9377263c4ca89bf1b121e644c3927313212486490949b131e24dc71688eb121602ec4dd8fad8ac20d0c8ed4e2d9b12261c4c789950f42487c4c54ddf94620bb46ef4e038ac6380a4dfc98b131e1e844ca49bb928a241a4dcc19b029a445a060c39d018126de7f58fbd1fb526d60cd9426936708ac152490d888e066c2e1890d11c2246c79c87f92a01266e223819b0b864c043fc87fd1e72219c4e18acb1335149e0a68526933312847d6498180e238b24b3c3d507b254aa4aac5c90b62068c9ac490b921626044df87a51371249e2718d9c9217242c49389bb249226d44a0c5c91ae9249eac589b89217249c4dd89b90f5e26d449389bb13720f5428d89b30e5e18142f987450b6207d400a85fb003a251448592f71332250433a808d0cba01d479e4927937e51644aa8967071626e492489b51c42242c2b0833b002a008c0fa89c50a6e4d9c493819b11321e8409389b724524904ac6d3891b095166a2c89b5249349244dc5459868a5162ac5c799137d51660fa93a8a4931e8c4df4fe5873e4642734ce691fc947ee1a483ca9ddb164c2c6854a8d8f2a6c5cf80bb1a89174e77685d28d8b1db492445e58d8a179436348dda3f623746b453b786fe3222924d2490f1547eea2c8cd70f5e332a3c2c5b50f0a47ec1ea860aa58746549619169170e277a961d34b1ae21ee46b55093829a424a937c7af13a5499e2d785d6a3ff20cc8ff46118c22105c28b48c987f20f74464525b8b86111c441958aa49714dc4e24e2d87f20f74223950d24de121a0a1c143249521ee2e1849f07f213ec2d283dd258621ea0f2c2e924ce08520d3d26524b5033676c82372025018e0f285cd019a25649db8e2d057a56342ca81a70a6e152403185f70c9a0974150558d83ca03344ac93b7057a0a6c15181a723d1283611790f28e57167423292de8dc71cec39541df857e28320aac15503be1b8a8dec3dd2379562e42b845eaafb0554abe557782aa1b8a1cac345072955d6047954aa5f301c42ae814d25f21d7c92353398eae4ce2ab8c0712a2f1694a8b5563903a14dc9b3c39f13794d0e1fc86bd01764d9c9a1537d8af221f2907c55f241d4b5e1fc951ca48f02ec25583f9029a4b5c91350f18ad22712849c55f00e24be220dc55107ba127c1fc841aa10f16e49be43e9a48e022a0cac1ed0329070605d83e92aae070280cd01921e2424c116904aa033421c81c82352031421e1178241210d55860f883d09dcf3bfc773822d1dad04ee09d82a0a3a71da48e9939ea7530e6c1e652fda75221924b8c03112e1498633692fca12b0074013816524c141fe84a824520fd54ce5438ee8aa5716ec23b551787ba0f92a84c14f244d49360c08047087d04ae0a7812a8b6716cc9264ba7857e2e9aa81c4d5266950c631187450bf219d2a17c945069950b60ce918f007e06e2a12c0750a594c261ee8f2f0212023a909c49d2561476e037819b2a1146be271920c9f7f07cc9584fad8b42174a74cd2d52a95230631086f90d610bd6a1e87730e520bd245fc6810dfa1aca45cc46b2425229e31292fe914718ec11e80512a650bf60b5802d00f9000e17e800304d23a6434a8fe5236a3fb2423c54b062e524239ac63b0e69)) (q (ReplayFast.packedGroup 6 0x5b60b681e10382009c0f1801500463c1405841e3aab6526a0f0c0270eda25544838084838305b4042892303f205b64a0802783520214013890b02da257c0f0896d0f761ec44b7897524e6487c0e041e1804e05b44af87bd010905b6042802702da25b43d1897882db05b490f816d03c606a40428027121607064a2896111ce12ac97c890282db06a40dd8085004e242c011801d12de078409381fb12c252042ae84a90cae05b41ce80df11ce02ec9cd81c11e990e764b0855d07f225bc0fe8561274a25a4288896283f7009c4b7808521e22e1a0fccb8701090786013896f010a2e1c013896f0352021448583d5146225a42d88945138a07d448185690bba2584a40849d0cae3fec97c83dd11ce02b44b141c183f6240a0d4c085004e06a40e0895f0f4a25e20e0c1f9004e07040d4896d03ba16c40ce85cd09fe0e720d4c1c103f2173404281a91aea072a0d4c1f92b1e07e40d481e1010a12240ee920b094f26443cc8994891302140fc81a903c226fa0e0c1c103f10f261a390b6838302143d1802712f202143d187af0b9a07020fcc08511c61724013891f010a35d449941e38ad20f5400a83d7003a4aec274843b03fa07ec04341e18b920f6427f85af1b55077e12782491da905b6013816c838335d44f5416d8c02181430485fb0be630cc4b741558cb649aa042c085015a05b2042c16d004e25cc30086050c1217ec2f981c103be055449881e1133e02143e141e183be242c0e0816d1356273c30086050c1217ec2f987c3058207840fb8d8883c3279c2ab83f9080e170c4cc888d112246ac0f0895b02a21d2c9be916483c300542fd85f3129a19d410a8ebb069236220efc1c102da279c0fc856b03c2077c4ec41e18f3620744f141df89de177a0e0c9ab004e25cc0b681c1139e077c0f881e083bf2454013897303be07866fb80c91ae9077e485855b133222443f8888f10b212842d0844702da009c4b9895912620af41cb83c9065e497c09392332766278a0e0c9ab07aa18042f985c91aea07cc71389e31c061adc4cf8a35138d05b60b688fb004e25cc48581a30382077c05980bb14be24c20efc02712e607041cb816d13ce07d40d1839512b6008c00e81df2b22037a0efca5f12620e3c7a441c182da172401389731aea279c4f1879f131d05b60b689310b9a009c4b98697038105be0378acc82db05b4485802712e6008c00e81bb01be23ec48a89cf03a21aec0dd816f03fe522c6ba8df683a3053405d84af091236420b7c8fb13ce02ec0b78dbb1aea1e744f1416f91f6279c05d86bd13b20afc0b741c19aea278a0b7c91511f6005400e894d010e01bc1558eb082db23ec013897312160f540b68931128a273c2578d9b138e4d3444685d12aae05bc4ad838f13cd05be4f386bd070e27640ef898e82db009c4b9816d139e078cabb416d93ce009c4b981e10f56263a013c6010c0a18242fd85f3004e05bc4ec8c331216009c0b789d902da13940e0893113ce1af430085fb0dae38844ab81e90ad252044cf88d1138e0f5400a801d1ffe401c1ee841713563b349d280888383009c0b789d909ca05b4485819b0b7a07044e781f51c0638842ee92f7122a12744cf814d13ce1d9c4cd934313564e9447d41c1804e05bc4ec86010c0a18242fd85f30b9e30ca0b7c027121605b427286af02de24540e889cf13ce156c2de83d507b20e3498091ab111a26644d580ad1b3a4d7447d849d0382267a0b7c3d51c42273c25387ff12b60d244f38d9b1bce271c47d859f0a9e05ba3ffce21139e066c1ea838902a235f46cd89c68d5f009c49089308d2f14344e744e5804e13944e789e30a1b1e744f344e5928a009c48a890b004e07444ec816d03ea1434946899f095216c42e4834f0c02181427f85fb13ce1b5c3b98dd70d7a47b40cc8931029a400c9a184e511f51436013816d1c06271c0fa85b113c6242c30085f313561abc4ec869707aa4bdca40899f11920f74370915c83a305b40fa85b1004e242c0e8921f245e4e0c286899e8ac307f446844a7895e129c47d8085133d009e0b688e1004e07d49c1921f2a7d15660a687fe804f009c2ac81cb93a21e644e94027839605b44708559004e242c2b0890f123607d47019383243e1d9c48689088ac3072c0b688e10336158447a921f03ea005401182bf28ca0f3c197837b1132049cac6922891eb072c0b685591216274c3b393010ff223fc47a80bb1f5a251a47fc19b0b8602b40f889a7088e3ce46e989c08ab3238401381cb0ab207ac49287a312360d3c300802304ba000c0b681bb1216008c00e8927136236d435580df29f223fa493c19b262a266447f888d25364f32492c7af124d23864708b87124737ac4e648e1804e05b430285f30b6207d470192f72902245c470874511da4022470c16d03ea16c497b88e111db23b432b865d129123b64ce8659127523860b680271c06072c0fa85b125ee520448b81bb12160054011801d2012248c6f780df01123d3476480bb11c223dc47680750f422542491cff1069e0b7c91a8fdd1b0a0d648ea8fc2922f16c40fa85dd25ee005400e872d0eae023476489170f0e11bc6e584f2922f248c3d68917134201d44a7492393861cbc4ed402782da009c48ec39b1519009e1a780270c0a0b641a5813d15160bca480c0bb1ea1072e0b68983039637a4471c92b0f46) (q (ReplayFast.packedGroup 6 0x14bc8da82e7042a38dc71586271c7a10fc3ad8253000d081e0008ded040e471471e42079b7e00046f683ab1c5646d471b85090d2635fc016820702ce536472082db07c638a2103c5390a5e1a4c32a843f1afe13f4103931687571a4c6df853d0a5e0cbc0c986931afe05ac0008ded0412164427e8539236a38dc2848abf0476094c7098e3d0c4e09f4323827f0756391424d8b1b162a1af45844693800237b4104892b0d2638ac0008ded0b2a164c2c186ef05da3924a5c94bb0bda18b41708e3d1c5e1e347208e2906de1d6c3bf8c0f191608f41b883511c26334c7198059073608aa377cdbf1b421a4c71580011bda16542c884fd0a7214f4a5c94bb236a18c471e8e371c9214243ad8bfb047a384c13f93930936480413d8d33020a07542b980bb171d1a4e0008ded05d239241738dbf297246d431682db1c6e39047178e290efe04c22f0c03d2a6113fe30a82330c76198a1d5c7070e021a4a1b9c8dd121d00060008e2e843f1d5c20c8d00822f105c47040018002045c396821f0b26160c297877b124e1e241b986650bae0e7623786b486e7164c2c1878911fe51f2000c1170e5a087c0008e2b0b2a164c2c1852f078e0f04719836d0f12176c717877b0a02140c1a282d91c520d4460d4117843e000471583ab0b2616540008e2b1c920e7416f836f1c5e087c28084ff09fa14e429d853d0a5e045c3778e390bc21c1c37e8e3d18de38dc21c8411040e37341b986ab2a7649d4329827d04f638cc0ea83af12150dce0e18cf7192e0dcc63045e1843e081c2f046ef873a087c384810f0bc1045e1ce821f0b0614bc33285e10bb6045c2eb46658b0614bc9b545e1858a087a1d5c3c71b990e764938e2e840f042c6e640019c5e081c0008e130b2a164c2c885390a7a09fc13e827b1c8a126c6d08e3303aa0db41ce82bd0bc219941d58b608ccb1e549eb45e1873a0af415f85950002384c13d853d04fa07547198da10a72164413f849b1c8a38bc2f0838d0d8e249c37091f11c7917860008e130a0216542c9827b06da140c7178e3306a238a416c82230a7a09f40ea85390b2209fc24d8e450bc21e545c545e1873a0af429e80011c2609f42ca827b03aa368413f8e4508fe38e41d58b470492091c71e8d7f086a47021d5c0011c2609fc722827b0f2a38ca1cece2f0002384c13d8e33075616542c9836d0a7a09f40ea8da10a72164413f849b1c8a0e742f0879516e51786489838d1b9a11fc05d8e39022e29621cecc5116ae22ec05d82c11475086602680e300f5001e20b8bda800313f410c8001000e0a0410fc2071c5d001e7178007040f09ac7124007845e081c0038e37006e3684a3a8e4505060002003c80d1112202c3eb822f09fa010c2f08e39043e38f4a0b957b1afe101c017804f073a001a2f0c04309fa22e42358e3d26160fbc31d8e49080e1d6c332421f89fa31bc72080430c761bbc3318661080e1d6c9948e48840f081c27e8218800313f400082198c3e186471b8c6f1c8100060008811100a081eaae8033000f36fc0d98dcc800338cc17f822f09fa001c3fa880300024a8410f8e3d0bc2557401b802f1c6e505c6bf4001845e13f4000804f2aba557c6bf861f1c7a505c71b40079c660bfc11787eb1c660bfc11785e7126238a41038007043124c671982ff045e083c10c8051009e36846bf892b807213fc28180952a0d24a64938e0b04d237b2493c27104ca3902298cdc302d63632263c52f0a61115e0728457098d249631e944f12435494361491f82e232b2486c4c1098a337a46ec8dd11fe1e8c486491b8aa248f23dac9171ade1ed46b949178f3e1ea46b6431386220c4c776490f91fe3354a378cd2921b1e64664490b992e326c0f58b62921334043db8cf4920f241c25e84b914c1241e52d84c519b9240e4358d0292030f746ad48ff91ba1eac3d2879f1acd05c60b88d2c91eb12dc796486b8f623412422ca9d0f3e2a7a1b0cc9d07ba33021afc36106bd131e4608413108a21ac26348ef8e5e53b2476c4171e69239e20b83e091c700d48df45498a9255ca470c03125dd1f0e25a87c2835316a40d441318c3604c220dc5a5083507862af81e091930e649ee48c18c2e55e2088c11125d116ae01185aa91274b4c94146c98d02230206cc1d701b1113e22786c88a2f186c28b435783da0d5a448c5af270922366ee80268147028ca70485f9bca009a3ffcda3004d0b5e6c582d68453560411447c38aa6481a357c2b310bd177e2d0889280db155403645ab80424a422abc5a526e114462d592b689cb0e1c60a44a782924c9a244c39b290d0e760b5807c872b16ec2db91ca83f7010c637847327c64cfa0fcd04d047e40420f1c237046a3b9a0e5c1e303963dd411a823d2075078e0f1907f0482092484441e3a022403c127901a839708b41198a0c8383128453e41bba7da27ec25b8af4835312945d7416da6ae3022042cb7116d21cbc5b7402783820214013816d1249009e013816d03960212013c94502da1814042802703ea17240d481bb0bf60e543a890950ad2078c90f80ad1b9652044d688ed2009078e00a80232ade00740d481bb0046037c04280270c0a17ec0b685f31c061d140fa85b1072a1d442e490950ad2153495481271216078c9c19481275e245c48041e391de24244cb81e189564e6a0e0c16d010a129c0b689bf0109) (ReplayFast.packedGroup 6 0x21a442887e5083e1bdc0784c29a24209b48224c1b8d46544a60ac49b004d2bfe5d587ab15fd2eae65f87a319852ea6270926096fb14f496c4aff99861ef46ae41e99a3607a468987a31a2d2ae62d881dd0bb907a60f48d191a361e6468b41e983d2345a4fcc4ab25f107a655c8ca303ea2ea457f81e916fa2ae465189f91a2a018c2b9927319b616bc9c285dd1a0e127497c49f99a361e8468b41e99a2e346c0f487a5194507a65d58d1503d227e25d5c7a11a352ea67108ca31573345c3d28d1a92bb257455c496392c6303a5ccc0a306bd05562af807502a92d3e0fa938291671b344594acf84664242546c3a30da24f9a506d45f141a304c3d58c04941b1e7c3db8c068587204c65d41f798521ef43d28c0680c70b0c03181f7244126964d8822d04622e1a4b9cfc71f56097c7eb44f789ee25cc1328a8c92e72b3c82b406380c620be0208a7904290c2681b8f7b169e4102164c1f10231018e031882f03e20b0c7cc4063905e2834161897328120ea436c80e11756018c082810901ea0f3c38a8f53052a26dc11c8c1480c72eac1618973141a502441783a90db2038476982c9141a0b0c4b989a528122eac4178ed304a24cc44f586a7173226dc03283090e2a07ec14a843d00c62ea481343098d2a2694161849d09de13b426e810d07a20f3c197837b06112eae1618973141a4cc44d2940913d61a9c4178b9907521b64070826118363b6412882c9136e2eac630c10d1f392eae03282c30e2a0a540fd806320a610f45d4cbdf17522eaa164c2510f8a0b2260dc2c328120ea436c80e1020a042407a83cf0e2a3d5414a89b7280230563e2943e9733101c97f8b9904c24154208841720ae042476c4b99a052104420b84f702123b4a417c973058628344f586a728124cc4417826b04be2e6420392ff2196104420b84f702123bd25ccc9a5141a20bc12f826b058625cca0489eb0db22e642768715182a26c40328295079e04140fd843c982b091430a80e109fe227445e943f1eb603d477a802f175d2e6650682c312e62694a04882f048a097c135861513d61a9c99886d901c24bfc865803717321c5460a89b1175e13fc77a889d01ea22f4a1f8f5a982b2eac14a806321922f7c5d4c38f166d2e660868fba905f28341618973134a502430a89eb0d4e1a5499886d901c22e645d48b87005e305424e84ef09da137408692ff07a20f3c197837b105e105c5d78308905f43ec13290b086132f5c5e98ab917a22eac22385a1029e117c42b882f06122f7a60ac2c312e628345d48b87005e50245cc861513d61a9c99886d901c21c5460a8baf13620a549e64c15880e106420b92ff22112ebe027863b27892ea64b982c328122e644f586a726621b64082810901ea0f3c38a829513623ed430a82651ebe2a3439a840708224bfc87d4b99858608cc12589b1170e041408483cf052a1c525c3cf0104ca3bc21b7c76d06dd26861ec89a096b71da416c4b4f8eae238a506d1c514192c4e323950a9613252c14e4a0d941a48fa567c4f704c240e2546d0cd04be43f2506c2c312e6283437c8a8d159e2a2a546ca0d0df225cc1618acf141a1be458482c312e62a32584c2c312e609941358fb5159f03dc566c3c305412ace132826b1f692a367cc82611f2d2a2e7ce8fbb04be3f2a52fc3d707b2124c0134a0d92e60b0c4f5c8cd13d62834130826f205d283681e8269204127ae4668b1304e23d724f3c2d323a1277e04c89dba3aa480c3c549d1a8962d3c5ad838b1731271e367866b0e2925ce2de955b03e2271c4b9878a938f0b0c2c083ce93830264aa6491b8b4a246a4dfc20d129526ee30f94748e731ce482290bf04be43ba39cc739215609ac811473984ca098481845b58b6a1da439c8788936f40348078261202526c64d8907b04be42024d8c26b04ca41da4d0c3d71342009a4a5c6d1004e252a4d2c1f1134926b62e194a8934f165ca0d927c934b0b0c6d749a189ba12524cdc0031fcd074e06881d2932f12d41ee845c9323000c7e2498f8b5e131c40e498385563b024bcd38b174525d69ca867492e702649014557888e155a4b6c77d267525a60388b3692c7302c32b8bdc8ecb0bbc0c781b900321d924b0c0d31dbd24d64db94f7126a0d4c7db495fa65a2b0a4aecabb07ba2afa4adc34b011d25664ac8247049a40ea4acd0f3048641324abc7991779065e24984950d7602cc0cb8796856f0adc15a8a9692a30ccc559895092ab431c3ab90c292a30cf41988ace929f05841d29320929b539c93e91e6883b157c42887f125ea1072199c333156e2acc562433386662ea419d8bca86670ccc5598bb0929329a467580bb16f50ece3ca83b3184d0fd603b83f52885251e2f694b08817390c205854f0aaa2c7a4a0cff30ef23fda49dcf290ef23c9249ad4f71fb1244e4898ee89267092c7ce4931a7b62e82330c60f0cfa1984a5b86c09227244c84f49278f7a322a48bcf01047e43fa489c24b2025243e6e7802691ff0d1c0c948e1830a023a46eccd1199e1e6466648bb8f4a245a3bfc77f1d491fae6e28ea90a123a823bfcea90eb639f2377cdfb048a3a1a349c239287d195627e85390a5e54c41f6803d0881001e31e87ea8003001c7128e2f000237b4a6c826f1c810eae07e9436840f14f4297949c800f00046f687cb0d26392410380011bda01147248d7f0a72)))) (q (q (ReplayFast.packedGroup 6 0x453445c8f710432450402190892645086620b82189173185413680fb264600fc0218f932282105c6e09452813b233404e90b3117243f488091030dbe19f44928ec71ebd22e604e90b3009e42545f29519102e1f5c879826d0cfa415c49288b91ea943ce8a4905b01d200bc03d90c7880e104c861c8a7228142ce04e8069119a42cc87e8e512202440c840864705123d7c85bcf6d08ae43ea859c09d119a40bc14487d5212a1c4c03488cd1fca289c605811903e607c460087b717913db652f80990c4a010c45391cb1fb24c8c8bb84fd0232028c85849bba12a1c4c51347d581d2038c7b6409d8faa02748199101220600bc30c90b728ea3d7a45cc67d216502763ea88b9212a02744dd4be5a2a609b482e409da12a233404c80fb013a4c8c7f2800d27022f944118c0b08f21a7406f81db1fe5027646680fb264600fc0068fe501321b64411847901be027442a89e106e542de88091030cfa1b74859c8cd1d8f18f414694431d8e4fe2490c63d1242510a858c1b5035e16727ecc20d2316480a4ddc8cd1fb23dc48a9905b228200bc4dd4fd984da41747aa867d0c7a54640718819117a20e440f86c105761e947ce810d1fca2112411c8cd1046454ca8c881910721794146879527f1208e136905d0cfa3f6204ec4f101be02742d881dd03711f5646688230faa440488186dd17ca1a747f28c0a8fab42548178823119a2f943ea8fe520b61a74605502fa05e404a84ac6f30dd2454a849d36d210f49f48c34823919a421c82d905d1046404a843c6d9119a40bc3ea91012206208e14393f90f2a3f94609869d17d51f564668289207a013401780e304da454c14393f90f2a0ed415d8823103e1f54443807b0bca101c23c9087211304347f950879436561c278507f821a3f2a83bc2bb1046201e4038212a09b3e4c0d98ff2a07b3d7c1368f70a05f420413690a0a043188c33a501b945a286c3cf8a2aa01343bc0b58fcb03663e1a803d18706e5400e08382c50cbe0f041524fff8c42083402c9487051200e48ea81ab05ad3fee318894a9f7b10d47de4ff780b2323a7dec6ff1f793fae3838621077d184630e93410c210866018861304324f0ca294fe7862e152a08ac70b086a0452423d3a30116109c2198846991f00e40848c8e897f12fc486c4bb12193f962de8fdd9856277a0e0c1c114e12c4e104805f16263f6e0ae80289fb35464a928e2e8db71b6ca284fc58c5a52e27dec641251112fe25f84b925c9045608a84f8897f29c425f8a5a9f7718ac97f463f97ba1a745e840538c7e014c10e487b8aa221ea7dbc66912353ed628493169ef301bc7bc4e53807250da49ec0a9127933967298ce5096a34227cbc4b514dd286651e807514313dee4f88ae100e62ada4b4c969154e01cc551496980de25a27bcc07117ad2d1e03a8a6095eb27ec0398af4940f2e145c883dd16f50e061c08a0690ff111c43f4ab19ef23dec7cb8381168e285c0378ab09f2f2d647198a069ef73b7c5524f799ef25124a8d838700ea2ac27bccedf15e20e345694f759ef23dd49db8cd09ef32db45cf838116b93dd61c3838d18a93d761c6838718b13d462f786d69e9b066ca5a4f498d321a74694468f8d1e1dca79ad48f16c921fe2e3887f0ff2218c98648db91b61e3490189ea9e67000c7f94c398be230e2796c46f1b093b9e7738b270d3a2c02773c6990d362c1276fcedf143601d45244edf80e201bc5df4ecd85c60dba75dc0fd05453ac635d8ede9c9318f410e95250d81391632e8cf287c700d41f14e43a92a4bf4992475b8eb64302720c67721fd38f639693fc9c73187c1094d539aa61ff271bc07100e62b22719c07100e62ad2717c63d0d85186e01a861a88a3297c2284a8d81ba2a324a8c3a912a1115e018845691cf184c47345498a7a1522460c031118122e602188b89c5b16949874e2b83b650b2714c56d2b113896a8892e09c27544408f4df7880e552a6e0c0331b811f3611f87cc8307060c926461b8c3647324dcc4a5137137be30a92a49bdb474c3c347e780d255fa3b8c7710fcd379e255909295632b7c1bf8ab0924b11fc4924d5390ce354a47fc15911fd379659287a9165937766a087a91a91376e54b87a9153d375e3cf8b2a9ba71eac6464d53888e354a6e7c6bb0e2537361eb83d9182904ee4a5813a9aa7127c46548139026354a28cc4c30a31372e037833d02e9204e3cf88131aa1354e4098d529b7f1254013429b8416083414d4dbb90661ac2061c027018536d63688d8a9b57170c9994da38b1248226d0c6951b09113e26a844f2836539a6cec3bd2231348e26c873e9a43348c3cf87ab1a41348e69187b71a5d3646a8a84f2839f0e940b081ce9b17133495a4d7f87f2127c0bb92ae818f0fe424f80c69aeb1edc5484d738572356e15b8c089333223c4cc4d4f9ef23fb42848ff69a6b043421d40799e22448488d911d00f23d9a68dc46508da167268cd09f0dda4282254c07315f5055625481549a2f1ec469a40f180e212ac0784aff8f622c621aac3551a2e1e9457f8d529a2f353c3d58d5c815702ac0d54d158d3a1a6c6ab4cf18ffa1f8c0764cef99e21e846774d13896e0022683d36309e933762cb859906d5336e2c285970f1132ee921825c8917130c2af80710176122c849474d899e421c3a689a699471e646ac448b8dc2130c1fc848b10ca) (q (ReplayFast.packedGroup 6 0x448413190be824b433c131914c80a72334029823520660b3c1818151024a4204a00822f21fe43bcab28435232a43f4389910122061b747f284491ebe4d1423f89a31a71112601c80990b460a341949566886b10d404781851f950546167823502a104961678303046a394409288cc860708d418182cf8c7a02b40298235206618f422a9103119a3c041189081049643fc14390f90f2a191c14491010dba1864167846b08ca43ec35f910321f21e5472791011ca202647f28fcb036642c47c3920306ca3f64876862308920474882806f0e4d18f611a9103119a40cc0298f010462420412590ff048e43bc14390f90f2a394432382891ebe440436e863d1f96043485b90fc8c7b394432385490512393c88093230cc20b3c006807300de525c18b9397068e2bf2167cf5f0e2643f40728a9a846b014c84a83b705561a7c36082cf205e5004116823520b2411431e8dfb119a55947f286df0e26465438eca8f15321ebc9e346df813216ec2328c8f086a0154151835f19750b3e029869f0d820edc46680ad024b016401c8099041a021c045856d0652009c0149181026a140c0a98125059e5242360c06905522f9484a88cd102a04147ce822d0d8240ba363c26d22991b060848713020a0a1c9fc83cf0f2a334234fc69f015a1a7c5f288cd00a6027406687c504860934822828727f21e541db86470a920a2415590951bf6553c7ce8a9b0e26138c23280992162480c50b854515291a7e5f288cd00a6027406687c504860a1c9fc8795076e191c1448f5520b60aac3308f9d021a415c22b8f6d20a919867f28a770d3a2a8231ec1051f39185e02c80390212211a066c0cd1db2094482c40cd848a090c791409d819a090c1168ee880a70274029910122063c0436e83030c7a1c4c87e86171ebe4d1423f8bf08c2f18f4389910122061b7430b88cc8c7b0c0c01c910122061b748198619119a0264106810908d611947f290fb006e1a7c31e8f5f0d7e20dc7fb8059050e43fc01493f922e218e43ca8d710d8e1984266934a8c7b40cc01b91010dba186433e88cd05120a3484093f90c7a1e543608807115d1a7e084803901321c3c7fb8837051a2082181c039119a4c8c0a8c1051f95014e466909500a61c4c1818be502a2415c30b93451eaa039c23f80ad14f905465f288cd00a61c4c181909504da452430b84ff015a054230bc28d113913fe8a480e71ee10c0e04e88cd102a1f140828f9d04da3fca101c28d2271014e5f2881f08da119484a809d119a0edc27f905b1db200e4084805304063fdc143905927f21b7c31c8795208a1d7c33042039bf60264151835f240642c47ce4053919a416c23590550c2e0f4c33e8dfd1bf21154146828927f2404c3ca8823040618f43609059115e22b433087c92362226c3ae87550eae001c029869f06020c0c3bb871c89ff11ac84a88cd04da3c948a080370c3e13fc41b8ff7050e1c3c44ed3f90f2a303241bd03d28ea40ba27fc8cd04da11ac8a08455051240bc411914d09fe101c2d144ff8c3e00dc1ef89c909fd208e02a8c8e9043015426784e101be4644978481f813a207c08681091d85207e04e88cd102b4c8c01c87c59db209b479246df80b2021c0c28f9c882b25140474391830a3fca05bceb903663b0a04ec09d016e1c4c20a80ad2066440488190fd0dbe1f141c891008f8b440488190fd0dbe3d7c0728150882b2f9404e80ad016e105482b80e91375105604e80ad016e0274389909504da452407488cd02a20a2414690a127f254641da87c482a340f49a294aa816f05448819033220210547af8619005e02dca3a9080816f054483f809d08ca054488184151ebe11ac87d83d32066440488186dd119a0a1c9fc8795016e28b235fc3d71829112631191050ef22a8205bc04d005e08047278e5101323f2c0d990b11f0e480c1b290ed023a54a44018887001602dc2f24415a2021b741c8c67d119a0a24763908082a302742358455072205445f2841520b2415410c8f54882b09b481e914d043245021c8d095013a11ac22a8be502a20e4482d90551eaa19f430b80e3082a404c31e95191022206445e889b1072207c34f86c10f3e0aea20ad05b08d6415430b846508aa02b4323905b0cfa37ec1db88cd01320a1c9fc8795076a0aec40f8821110e226c2f2869f08f21de4013905f0c463f6485883cf14b10e46235802f04da40f48a0861f07220e4ea3a90a0872311ac13691410c3e038c01788cd050e4fe41da907682a32f9484a849d119a054482d8305851219f4763901282a32f9484a88cd005e09b47478e8b2282187c14490a12a32208c408884307be103420a9519102a20dc0598099051a3b1c9fc867b08921afc1da825d11960d3c432839307220544182887c8d870a24850409d919a027445c85710d8643f48199101220643fc20c802f0c321b6c44f88a510861f5c46090fb00864c8c0708baf00f640bc02682891ebd1b0e2b88be5188a416c82c90570cfa183c31c841928a6227445e88872a3240bc1448f5508fe1b0a622c02f04da45248a684190c2a3114a2948b9919a22e4819910320fe440430c802f21fe4c8c02190fb082e318662286da917323345f288b920b237047aa821920aa010c630932287e3101c1f84dc1a0b6416430780fb2646010c82a841728a6227445e9519051240ba45cc8cd04da) (ReplayFast.packedGroup 6 0x27140fa85330a6e0f444a183ce816f537402986bb1376049416882e90366507c02481d1100e0b6c05b41d1906e038c0a8cf7104c63d6a092c3d10d3e05440f681250ebe300c5a18ac503a22fca589c9bf00a6058c09886ff102a43c44dd94bb056926fe40f816292870a540339181128523063ce8d2c8263058c0298373243e16c491788150e2e1364367881f06e6251404791cf041201046b994dd11820d3417482e705b61b044df80b7203622b458940b781c602dc78f8f0d127604c479449bf804e16c42e48549062e088c2029181037217542a58e8d04c60002460c69f02a204941de875f1795205632086270ce91f5652c8a570f3229520b1c053119a058c3ea843583ea10d23eac8cd02c61a3415b89bb119a0a4440a80e3207a3d5221ac28f079d0cae04789bb036610d441b42b7813255349e642b58faa3c840738eb282c70dcc4a282b5069a16c49178d73243e023c46681632862033415b901a85a31d747a342b7855e0adc40a416382ba16c49178d73265e251490f808f0132083419586ff09b218d4013828b05a20bdc0a281b302c600a42ed85330522019a168c2d1137d0cae95881b3064a027480d883705221f5215ac3730b6248bc6b98945243e023c46680990d76230438b80cd09b2114c145832b0e5a0a3c15a8bc1178a2efc5e59495178535ce468851183661442195c5b105f20bc40d981b1026e0a3c2ed85350a6e131c19583650e520b62690c6051295230637f920d256208d60d9919c80a723046908d73046a014c6c491732202440c36e88471c8134866b9823500a634846c4c7cb0f0d348669091009aeb094c11e8f012102274e01d8e7a918335cc11a910122061b7402988c121fe274c4a28847114a43bca32875f1aea3022423c945233e441442381f528f1211e4238c151aeb1d7c666833d1649274e88091030dba53946908c2b114a274a690d1030dba227260ac2e921dd274e877956107a20f2c3af8a9703da076c1bd8d251ac2321425d8b2517361684a91929c930f348460a48dd85c643b2465cd8913a6261c3d289ce8e3b362c2998e34846b014c11a8d73119602b46ba90950e3a07d446883cf0082029c17481e5042a17bcaa690d323420aac410471da12a01040f2871d05562372030c0df00ba01826cec1f32749232e6b980531b3a425402083d103ea232a6e0c631042936766b982351aeb02b49c04d7380a647143874d638f462e9246ed3ff180122ee46e88bb0f6a1ec46b84d4f94a61e9454b4cbb80ae4e8c043817907a131160e18c96982b32ac656879d1949302e843837297cb07ac5024baf945228b43d18a2496273c7c49d818c959b0d34188897495930ef450d4a99944227dc03a8a5c939314cc24d49bbaad6466c54e49418aaa55c215ac3b51b3908d6029823512820ad408481050e1e010484a92b11197085431884a78f0e227215ac941046a014c02093230e1e425415a8d850f0e0bb491488cb094e2514a7242b580824c8c15a889d13472514878808e856b129c4a282b4928308d4a5d8052919707b4253d493010d0ad6a0c871d056a511a11ac053046a23043878041212a08240528215236a17bc2f986310f0e250425389bb119607c41e7954d21a646844568ef504c63c92465c787212a268c0f988ca937742543878787128202944dd81f1079e553479949bb8f0e425405289a3128a18f41a649a3a8320aa4a2349418d3e558442348cb9fe23b0c7f98fed0c663eba460d1c500a522b61288237213d08d602982351159017602e80de917324ec7948eb902623c32456c0412646207c14f48a585d21e1a44fca8f152e1e8c54d489d9c364d2c6b18d7091371e1c4a08d4f17f910d63bb8435181d211e6058bc90f62302241bceb912763ca478f850917f9208e0388bdc903f010497d47f78fee554a3bbc6611ef201c43ce8bde8cc32b043ce8ac88c373a5474185091b8510d621a80711a0a1e8c67b4435955e07ac59042b79dbe2ada11ac43500a601049919095046a198417487870c361c3c15b8777100e207c410d3af152d207e566875c900f3acc1288f6e856f0ad454c87b1056d1dde5298ccf127609440718f6e8c37014c02084350cc20ba43c382352646191c31382e71d46129c16d86c10c3619c433a871309d20a841e1875d2ad6250454e475d81c63b0a30dc7870c360ad41da85731f1e0c3c1a689450e4f1c9c54e87bd15251c9e3d88d748c371e1c150830f069a059c4a286df01c602dc78f893b1e52186c78646df94ae29543d78a508d833dc47b58f431ee63d9435fc779026119868e2869e8c7b088c7ed423580824c8c84a80b3012a08d417482930f0e1984387863d0d7e0f3c0ed81f503da0b6c1b38e1b26964b2cab58b271f5a2e7231ec2b5076a18f454c46bfa12a010404a86610e1e0ba43c3829300be08244c58ccf005218f409b82db254e0d9c7ba466180be525c1a28660846b425411a86610d3f1a7c791824d223d1a7e128824f1e2119863238b130cc2262c15a88f68cc3009c1ec86272a0619d221ac05300824c8c84a91c50e1e289c21a82a10cc20ba43c38c0b12820f0c5e487b11ae5198609281510ebe302221ac43505d20a4c3c38c0b0c7a0ed45e483cf03ea4e8231ed13b0ef244e221ac23517920ed41de829322310c0e3d887bd18090b3e071816b1e8508d614983ca82a3))) (q (ReplayFast.packedGroup 6 0x54fc3c5876b0b2e16342c987871b0a15940bd87770372229441b8039011605e40c394912532539a452ca2f261520dea6d931b120105ee2de878b0b1a164c30b817a902743248298267227105ee2b285bd0f1616342c98f33036605ec0c488ff292110ce2a085bd1856277c3c581f70296205432f80390116021c15287c5080e109c219957d114a0e9c4668313081f08f4119904483ef07dc20742c390260b0a3bbc1b31e651afe40788b90eee08fc8a691511f221afc8894777a14242947bf86bf211d13fe27f94350eee20da40ac8151225240624d84f08297052c85048cda0b2099c86748a5a29a416c6f790a0902b2054119823f1db11f368a9914d20b63c9485086150f99226e1e38f328cc3198456347c5908e3dc20e1c1c30f8a1e7c67c48479eaa099c7ad44ff908e13fc03a81c314c1211e039806f03862bd241bcc0518261eac5e64815a0b23c8c118909e901f44fc78f823f21351cd684f90130492424236fc0b700a51b063ca8e4887d30fa4047464ba0aa099c8654435a19a099c82b414ba026099c83d40b7857e0dca029c053016e0adc21a86df02950c463b4936d12a5052e3c3814b015e3f946e088cc829716bc3c38d85106e052c0f982ed0371052e40790ff2202183c37685af0f161db46c28e4f1ca21aec40a840721e2121c2b494af03ba499c8c68f75093a1934324864b21f2420477683a7051e0a640a58311215a3d7c36090ef23520cfc39a4815901e43fc41b91010dda2514452808f21de3c046ba895e901f16bc7288e4f1b0a46143c386410dae52bc8b746df886a0adc05b80530b5e1e2c36f880f0e2e138c36f85af0f16203c87f921f24e61b643b48787100e226a407c76926da34844a94727835e46140984435856e203c05b80531c9e440472884350e4e43fc37688468e4f16c432086270cde121ca5781af231910d688088cd086a1c9c87f44358dda10d445d47278d1a16c4393480f856e2514407871709c613a427780b721fe1b6488080531136473c87d8815108a441417490ef0ebe35d45fd8be707ba2f6a422c7570ef221144808d2a91372514466903305160a446b9932f21023d7c87d8def082e4b5478048458eae1de46804815a39e146a407c2b700a602dc37f90fd243e16c44a292b1245e07d43ea8815011e2334780829112851f563ea88450f621e9455047c5838633da15bc0b700a60adc4078d89101e440444e86ed0f8a43fa407d101119a40cc1459081101e2274466828b210240cc9d08233111a43fa407c6ed0de243fc87e93a128c218ee1188f008a3f203c8b7851e856f02dc8808053178a0adc31d93cd238a53c414a80ad21fe1c5c84091cf02122c4a31dc6df00a61b3c36586d1004e02dc5e282b71146440431d90ff0da21b6444d48a3a9ce1e1a44dc60f1376302c7af88a305d244143ab8779113602ec6a348a3a1de0f2c3af829511464202605c041052e0a6404a90810796559c1748f01220a08fc3ab95468c77014c05b8bc5238a0ade36880270d961b6436f88cd20660a3c1458291056e0f3c8408f5f03da06cc0288c0b21fe1c5c119863b1bde0874203881109e2044c421845508d63c044b890fa981740cc7278e510dfe43f46058f0101ca08c45d74c0b8072023c21b84291976508438f854a978b1b7c02986cf16ba29e41b94b5d9196302a589cf01137f18cc87d494381ca3d7a44dc89b03b63f2a44dc7570ef22e82379c18702f2152a36fc209041a233205bc053016e1e1c3e586de8d83329c5298c5516da1b0465946df8b7a1e2c34488cd05160a3c14886f30f0e1b7c1e781f527422084446c64127dd1b7ea72888d0dbe20845e48c090f4a3032446c6410dae45d48b748378b7a30ac4ef88cc8de716f43c587690f0e201c3794821904208b411c90589043404c122909e900f08247fd46f38da2009c36785bd0f161a243c388cd041a539a360c19b278102de02980b70d8202bc0568807104207d437992b1042a13342f68f50904322ec15882b30fa9201e44e82b313751d761c5838f16b91b0605b80530de608243e286df117622744e281f521e216c429985370ac60f441e792b1265e0ba414a829905ce0b6c36081b9033e1d7444681092a691d7644e88bb03ea268c3ae88208f8b189c78b46f3919a1a34145828f0de616c439386df2b0e22ea393c6410cee52bc36b46f3913a1bcc9d0905b045a428236fc6f30dee45322b2c1ff1e6513fe5018a010f3a27ea195d2c122f50756a388e80824b4b040ea40b7816e014c2b28b4f015a26ec155885509fe471438b846b09c20cac147812507863cca092c0b700a615945a780ad13760aac42a84ff238a1c5c23584e106560a3c36886bb07a207b40478124865702b42dd83cb079e07b40d982e90a3e0caa27fc455119a0a2c1478291205e0f3c0f684ff0dfe11ac27086df0e4e045c08987c48e4f415413691408dbf1b1c82c44ff89fe09b482b80e71ea915961b984e3243e45cc9c192110e2e48340d98815119a0a3c14893f9076a1f5415a9565233904c60da813082c71c9c36f4131a9f642c205bc163026202dc0f88041042a17bc15b8f32816f04c40b180530da221544df8b130e2e02dc4d1942309e2201c02983d1079e0ba414a8565106e0b9c44d48379fe208e47d74807816e00ec0f681d1aad202c205bc0270412014c02080b70b62) (q (ReplayFast.packedGroup 6 0x341c1ad4079810e010415b91c500a61f2c1ab8787021e13e427a854101620b141fd80d505064e84a07889d252a346403c84a9047a08ec79144a9a2421bb488f4357856e021c029835707d70af4a7243578f9646d40208937042a18343c391c507d653742a080b1058a0d5c04a843d244612a2330c6e10dda454a043c2b7108a043c02984f509f20fec0e1808704fe09ec139827d01aa341c05885850b2e166401f80390f161cdc0dc854703da0f1c3738661048e05ac773905a908b070c0438053108a0ada425c20b0c8e424a422c27f04e609f415e835b02f61f140e38a8f038245dc25f41c781ca151c0e38e68901f041c01c93748cc30f3437381ed02d6198239bcf831efa099c7c946e7a17e44841339044810f070c02982b7010e1b9c08784f909ea0fec9d0810f0e6e09e43e6c14b0f9a518441b87d98dda08cc82d47cd8622192a39bc0d5247610d239ac64b078e1bc67d78ec304623e72373c08706b60adc13c81c300a64e84344c17b02961bc482d822f22420c461e38e68810f014c043889c83070f1c91a411586b622341f54087856e16f43c58d850f0e070c0298689021e13d427c83fb0b7a150408a93a1102a103c01c8087078e060c0dc4115821e54fca9d84f509f20fec2de81150622035405893a1007e192c1e381b88d130adc61585bd0f161dac5a68689021639a2344c2b7185616f43c5876b169a070c029953b2a7e15040bd86e70e6a1f143448e69007207b404347358cbe20549d046e7985616f43c5876b169a165c1888677266a016c04a828101be047c955405b80b60a92365c4c3120d192e32595332121192e3258231150e4112325ced9045e3c4221ac4350dba416c85082311e4910d6851905d04623c9a1f5c3eb22921bb48a343eb8de21bd48a643e7830206e21adc35b22961b748a4435b8dce1bc48a941c3a9ca014e15b82bf00a5055e0f68d9480b70f147344053856e016c13f805306e5022e0d98e6880a7014c02d8eeb0f0e1da44038053011616ec15b805b0e063bac2cb847707ce1da47828279015a052c38088370e0605ec20386d9050a3cac141894b0f8a204c1078def208640941ad88e512ca12bc4b5412583863112045c053056e016c38189670d9e1b2c045820911460dca045c05b00a60adc056827f0d9e0a1413c8701106e1f140a5808b141a20542078233011e416c0c2800281170adc13c870300a605ec4b38701015a02bc2dd8eeb0f0e165c23b932907d6421c344801b0115016e029805b09c21c34336866b02ae04941058b5c82af08345ae412580a6016c270870d238a052c1b982b700a6016c270870d238a05ec056866b0cda259c19485bb1dd63c14843859703ee083c23b842f0e6e08c482e9025208604947aa828110261e541ad8976824b039423f88f080b7014c0ab870d08d602b405784550db20adc092816700b609ec139827d26ea0c4c3e5878706e50c4e40987c5106e192c2a38031009a105c4b888411096221c3ec807d0496417482d867d0c72476202dc12500a602b40ab80af086a022c2d1805b06260dca207c735081e447c1179058862755f40298eeb1e0a3f943c382a50f960e9c41b81f7081e062c1894435886a014a2b3c90b09ff24243de87b119ed049602982b7015a055c38684cf004e029c05784ff041609ec139827d0aca067409244ff80a602b4047843582ae1c3423586d906e63f943c387cb0869055e02982b70e1613fc1b98967014e02bc2dd936d1dd6165c23b957b0ace203caac815702a617f401444ff80a602b43e6873709fe014c05785bb056e1c2c05687cd0e6e211423b8a2f2af521162cb918709fd1f3602980ad015e022c04781570f9a55ec31291b90a260dcc407c4fd1dd616344ba47cd80a60adc38587b78b7611dc2cb90068e6f0adc8e2870b00a63c9c004854704ea09dc7f28f1d1d6639e43ca847f1972352c3db8d3e8c7f287c5e88071157510d621a864a8953023c3e684a9227e426c4079145009e31b2254c4a912ba18fc8a690d121423dc420b87368c7f211431f8071031912a62548845229a08fc85048458ef21a748a88117214912a60c6806f09511f367928f231e3e21147944435906e052c21a87cd082e3c9221ac633086a3b62325c64b22811afe35f889a86af021c045856d06ae10e244dd13f08323c7a35fc41108263c8a03cd1b505ce0b6c35f405380a60afc03c4433906e226c207407980a610cc03c4837919a45323bbd14720ae092c79046f3820e023a36fcf9d1f5e08cc7f8443388660dca344c815175e03942a3ced91e4a10d61338ef4881f103c39a443384f210cc0858f32886716f43c586890f0e54fca9d86cf29cd01e636f8d8900a60afc03c41c9879a05e40e3c1ed272505ee21a914880f31b7c03c805282f305e482c8ed904a641120bcc179048e09247914179a23e092c7884079858216f461589df0f161da43b5858d0b263614a9f953b02f24db4385942124fa269c453929303ee191432381c7054a10cc03c957d0eee16f40dc81c902f501e60a585650eee059c0dc86f300f208bc5438ed8886710ccabe9276886715941a383a6838f54ec2a0953f0b7a025414080df2322047c0dc81c702f74e54517856e82f31b6438684330b7a09ec13e878b0b2e1e1c0bc957d2a9e4e4c2a3849b09e222949ea41798b7a30ac4ef953b0a82) (ReplayFast.packedGroup 6 0x41406641c7838e3292250c5f70d6d071e0e384b30942324a410cef504be3b623dfcc9f0f46326a39ac03111cd1bb61d382a089a31aac2684667894a12ec6584661815a1ad21d5c56f183d0c4e7318cf31a3a127c69c41a58b7a067c2ce40ffa28e3c8420b913c810f3364672405180a6014471f81a52742021ca6c80fe810f4e84a728e3f29b2021a0d2c053034a18b4a5c8312834b014c02886fd0df203fc1ab83130072014402986fd034a1a9c355806327121f14a9d809b012e16fc33985bd0b3a1da44a5431380a2014c37c86fd06260d5c0d2806300a61aac02886f90dfa0c4c2a0953f2a760ad603180530d561a9c37d86fd0d021b443678855129649f42808baf28820ad41688e51026106960d283ab00a6025407a80390a610eae02980510dfa1be418981f6834b0dcc1d5805300a21bec33086cf0dda014a0adc15b034919861eb83d91b7d11260828a8a8757014c02886f90dfa1122028c6670756198407f80512741198633380510cc20eac04393a08cc30144a72414b8c524812088c14b123e1e943d58d1e80a3014ca6c83ab00a60144088846f0e290f9e00b937282230afc02980510d560442028c05107560f9c07f835682230444506405180a61984028936123a919861d583e7089303fc0fb43e78756014415f81f7102a041c3e243ab80a653641d54115822a1efc3d287bd15290eae02980510e6a0f9c1d586610c421a1c04c858110421acc22482a28cc301441f383ab00a61a1c11086210d62475423485b91e6e1db40d193a10306198412a859c90431a1caa68ebb079d0eae029870707ce1cd402891d50b0200e45d382a303da0eaa3e6c35f05450f9e02994e50e0e1cd40fb83e70f991f6692988b30ce91f3602994e506e61aac02887c5813248ea39ac7cd0e6a02749d047358f9a1f1439a93a08f9b014c383809d0f8a0144343858124ba0d5c029870728c60f2a3e2c05329ca1c1c04e81f68f7f2a7c3d58a908e6f1cdc3df46f1812a4b9a189c3130de242023dfd1030dc243fa39bc6e90dee453a378c313115a3ba2376c62d04121a844a646dfa77a2c7a333d4d900a513462de92de80a3014ca6c8050838f325c24f8cb08387070c26841938a7a064a081c59723e9014633381c70206014434fc06306ad071e0e386668ce737ec727825f0001071e0e3810300a2014c14f829d012a0e6c1cb86728d130ca406f467386ae4e24008803f186a0f0c0c741c7838e199e08193a0838f0afc0284103820602741f38103013a03fc0289493191e071a330ce1d1bf608bc738463ba77e4b320e1c89f0f4e51aa081c10300a21cd4801865f054a0f140e144d1a7762a42181c0a7026a4c72081c103013a0c0c1f3c10525a23e72181c0510206027407f80530e0a071e01c829f053a0e7ca4980950b4650dc06f8429271e16142cc81ed07ce0f42081c05300a21c1c0434051a9ca01440fb40ff90424204a0090fe813b071c04e908080a3014c028829f06e61aac04a80ff01ea48ea07fc1c7134a404a028c30300f20144162810301fe1bc2181c051060607da207c5e111a50c0e02987070cbe2052028c05129c901e603c83030f761efc601430398021ef460441ad8c421344a4c867280a3014c38380511eb23d547b7823303ed014616080530e121c1c36c8111081e18ec0d690a3229e41748a580510c2a37bc62384c1096e0c0c3558be2835b1b640d6909d20ae43348a380510cfe185462387a51c9106b636c847f035a2fbc73c925317c612dc5eb41ad88fe1eac3de84c10bca22bc0d687c90cce513c84f463b944a1eac516440f8db22f1c50d840f213a415c866914700a2185462387a3229619fc724440f897612bc5e09297178504460298707081e205416080390dbe044400b8531a7120dca0bec05902fa0d240c5949082db016c0b684f9019a041414383ce89f3191c9f744a98d3e43fc87782531e01129e0c2935a819b03348198f01049643fa21ad0fb082e43fa1f5c2b507d63c02219cec312663fc21f5c94321f90b461688fca86b7015c46743579c462ccc3d78799180d0c4e48b8239046e3c8a15bca5700e632720e3c09d0c7640ca0e1cf9d1f5e08bc7f0414b995a32943d18ca8822b295452c87a314a1021e20783c70dbd01e65e48bc70f722f2a02dc1151139014e03c8053022a362402d407980a6016c3e584a680b70adc02d827f056e014c02d8079010e09f46e6884b022901e602d82b704e6016c15b827f00b6082c03c80a7015a02bc2dd8053056e052c9c9827d00b237348c082c5026a07b40dc414b8296014c44e414b80a601e4056889f0a8e070c02d8455056e09ec13e816d0f8a373403781c710960c4c2358776822b04544ee8d690f36359a08ac7a10f721eb46b540878cc2045202ec5311ce1016e15b805b00a6021c02e82792742227468c87d9022b453436e914e810f0adc02d805300ba09e49d0889d06b6518421a405d83860adc029805d27421f34344405d80a6227402dcfe50296014c043805b106e1bb482d82332741016e15b8053038601e42dd878b010e04542c685931fca029c05680af28e64db49f7867729123c5c3218e09272e4b0402e805a810f070c15b8fe500a605b4219805303860adc0b68fe526da3c5c02d865f0e6901e602982b707d60adc04380790f961e1c13f827d0082014c058809b113a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eea09dc29b02751d96954876485af373416b474d8ffe1d321dfc0a7077d085e4d889b683c7085c0f140d181ba009c06848d799121e8c64248d380063fe2259c4b31491233e59d8cb8832f11140cb48cd8f463122461c7b11919206e5b981eb19a9174e326871485330a0414c871086ff0dfc154833d103516862d085d28f731ee464346af856602ec22380ef0d5e1f742bb8b548ddb327452b86ed15dd22e61ee855107f2390a438c3dd0b4a21c2416c82d123522b63d88b0291571ec45c148799afe215a1f6c8d707da1c5a22cc44707f2127c43c885708b122962a89516914702ec95687dd27d1227e0bb8d9e913b340c3cd8cfa9137127c6d5885722f922366f28aec90e30fe446147d98f761f62425c7990f42349a422c52b244d20a63f0880f80e253323ecc7ad0f42335a327c7d90c9e2cac3cd8b2c8fb3193c59244f989f22e6a3bbc73d165a1ec4597473d8f4a375a39bcc9f0f42326a253c6d9094e46943cd8cd4894f129c66b46ef8176174437743858e7a0e12377c7dd01e11bb66698cb713f22dc2339c7a519f517462e887952559055642881548ca32b643d08ade8c9f193c3d687991651193e59787a1164d178654f8a9d0f362a5a2eccb9b17421e6c5d145a78b4e1e643d68d448b4f350c3d08d4a8a631e843d68ba489f32e7c3cc8b9c89cb1eb43d08d04894f334c3d08cce835332a40d48cb4863f169c18f44a1936a46b4224448990e25432240c0b125be025429e917a85630ac46ad401b80360074611401b98460f9c006801b00aa0caa224c4b1105110de0cd85268867059c4558337184910a67608fd304963e621c2c38528ba309a1d5c3ab19ad109e52c8327864e28221d5cf5d16e10e16272838483a74f440e94385870a2d2a1c0c38707010c9e1c68a3a86433b047e784171fa50c7e2d481e8862b22ac19942cf8b6207744de85370bb10b262d881dd257e1762112cd031a9212ac54f41c983923ada0eaca55193612dc65441c99d5e08cc75641ad835a01bc0398af8835b299403a89fe82fb552456241799c6e2f7a03cc4b91495014e50e925314410146028807904fa05e4028807900a605f401c809501ea14c4a72417d852605f41e580fd094d05e60d6837300a207241128053035a082ca7288cb02f1072602994d900a201e40d6805f292e03340fb41ad80a201e414983cb068a01e4028805329b206b402f9497019a0d5a0d6c053035a01e4028828900c605f402f829324a2536404a93890ce616fc00881db03da037c1a2829700be0194a8594970c9e1c5451784d5075506b602d805100a653649d084f9019905f614983ce82f31b8c93a40ff8d7e03fa055c5ed0941025e0d1836c80f302ac1b98051012e09fc10581791b9a016402980ab04f606b403c94e50e121a9c35586a12726203c01c856d24a6460474b817d087219542f085b51d56364c93a8781026208940ea417d8b7a082c29c853f0ca249f496f417981560dcc029809702f2536438480ab00a209fc0d680790d5604540fb81110eee12dc25284bb02fa494c69f8cb10f4a34ea0beccf519f21e9464b4179a9ca02ae028809704fe373413d81ad00f20afc0bc805b00a2203c9c9856d00a63f1410593a1015611cc23784390a7214fc328806502fa45a419387231bd902ae0558349039105e604b82bf035a014ca6c93a102f20f1c21940ab928e15041154097812e0dcc0d6805329b20144105809703ee033403c8059252a00e4214831f29ca4e2435384d1004602643b6876924fa55f44a5809b844a1bb204bc1ad00f2014402982c901560164a6c8039252a4dd465d83210ada1c5423784270f8a0a841cd822b0c9e3bb404b8357063e10a4a484097a712026c04b85bf0ce6478a15ac3151fcd02ae0d6805329b203341ab81ad00a6536406682c900f2014410586ab175e1504a9f82d1056a16f40d781b303da02ac1e182a11d6a4752055c0cd07960a1c39c940901561d7c562816b059e3e1a164c1ad00f2014402993a105920164a6c8039252a0c7c9ba8cbb0ada10a40be9353292110a63778e4e86430a548fd94a6863f3a2472882451bfd0b26a6c80cc84471a1434190b1186906b603c80510416014c3238621035a1c1c37c87051b9a088c33a811507d653647ff9487086e10a4150831f06420dcc93a85010b7e152a111c053035a1be46e687050e0e014403c822313760fac7ff84890541088e02981ad0df21c1c02880790d56088c24487c50541088e0d680530df21884028864700f21c1c6e686a1041649d4280867524a649f4355870507d62ebca6c85410902525c0988dae835b014c8f7805082db070454740ab90423c0203cc0ab0216041c02994d905820af403c843300a602ac16082bd00a209fc087810b035a3fbc7fa94e91e8d02ae224816d00a6536405587150212033434f40ab80a618840b684490fb21c14028864713425364105869f01560dcc35586a124ea49f428086e3290e046424081308157014c3108051089205b44d0820b00c60b24111839b05421a1c8ea86b701560b5a164c16d00a60144382948705911a7e34f81f6889305b402986f929b2014414a844906e621141ab444980a20a2c0b680530df25364031844903ed05b602d805329b2014427c884b0e6e53949d0816d08931124066484b80a213e402994d9052a53949d08845879e) (ReplayFast.packedGroup 6 0x136c294857f19d233846818c6516ee1a6c3b3819b090515fe0fe93a503ca389c2bf87a119c515fe0fe92b309b60794713857f0f4233aa2bfc1e50d36487c0fe93a50b92207429785291c4e19dc959849d0c0216c43d08c6917be2dec0cd865909061d8c3c4878b0c524ed40548215057a5022241c5a509f6496a0f2c6011c4e07f49d2921f0ac21724a3f89190b8607945ba8ced19fe2bdc67d8cdf029a13ec2aa87470b4a111c3cc89c519fa14bc2948c63071a1d9c0cd857f1e72221440088d90905079648c85c30c0207f42b08e27274a4cbc2d8921f0b9251fc0f28d6f164a34945cd8d550abe169422383dd09f6181440e852f181214a403a8c852a1a1d9c0cd92868c0b349424f8d550d6a35b448a869d0c1248b42ab41e583fa0794909884a83cb158490f81fd274a18040f28605123251fc6b88d27173a2c9c3a3814d10f5212e2b0921f03fa4e940f2860512320c7c3978923109634a2491c44712360f7434e92c88c0b328c6ab41e5a43e07f49d285c9103a14bc2948e270cee4acc24e85b10ac202a408789df28ca07944f594090d2a1974a79875726762fe2300c1fd0c02207495980fb8a6e03ec8bd4601802a029430283d91c3e180449e4919a43e07f49d289191662342c2b08d3107ba3504a3f8b0b1c4e4cbc958867717e201d432e81091e5d24667138b3119cd24566b68d251aaa0f7434e914092271e846954911922235b432e8cfc922319644b8490f9da6403411d902291f709c447d8f1b045e3bba47dc2470462425a47bc8f720e2099487348f784e209a481648cb9226319432d8c84917322e41248ace9173404c11e904490ef21dc32d865919e921de7228d6090bf27041e746c790be416436390fe90bf217c1358271221d217e838826f207521161308ed28a6322e429847ff81562b423e7d05f20ea09bc82047afa6be246452846b1802a4b048b3469795ae2c820dec1bd12a507067028e070b3905b634b81c102da12942578d1c82db05b434bd16b0d2e12b42588a6e8d2f45ac53584c51a11070669c81c10976342a337c9c503ea27244bb46099ada0dd40d18c848c0b03e408782c88c03180c10682090bea27ac3588b4f0d6d17ee3b68d768be707d49594587817633c4a13450d829a53d44b587fb077a49fa1ecc5b103ba4f3a1ebc58727b1069e00a820d26dd009ea0281a715120852011c34b0b7a48ac911813d0b3600e43b2821529b2495a00ac023004e00544f14027804e260400aca2f0029008e3ba80231302009e70180148047005430086050c1217ec2f9802313b2380c619402380461a5a00ac50d004e2cc4286802707b20f5c33780150a1a18042f986b110be54fa011c023004d19be26c93108a1b005433794a50f5e1432337c0151302273a1eac34505b100762d794ae802b00740138015004713644db4015919600743ff80150046018c058401d87aa00744ec89a91246243c4b78027015a23dc4ec84cd22e625143378ab9133a24444c58d83125d00762fd86090c0a17cc3008c33004e16bca578015003a2cc44a280890cde1f3c2668845133e23ec28c8914908b1e843dd89948f9f26ac3dd897e8cdf009c5988015004607d495884cd01610f5601380150c02181430480230bf617cc22a83d518662cc405843d593ba009c4e689c30b5e52bc4ce83dd0be617ec33789d90aa6009c1ea8015003a2cc44a288f70112244425b80711e5e1d5c3af8e4b10ea21dc42987cf108a46f24eec6010c0a18242fd85f30b9e30cc6f589d8937b0dc402849b78da2297a4dac46f23290e664878398936346aca7a41d7833a075c91543998732384c95548f1a15208c479d47e78fce429c8ef8378838f23c40e349a584d23d4a4d0c9a104d609c47ea49a19f3209bc7d34979985243ba365c1791459030e06780c2897f1b2c25f8a611f2e2a3a4bbc5af25664bdc2794975a35e4b8a486d21528091b2e48686ca92e3196c680496baa0a53d23b0d5810ec120b6a5f882d14c11b2e3658cf3096e347221bcc7d1a7210dc68e47618c7a1d824b3c32925e123362e38f4d297d17869d785e0918f38a433b47a78f4e504a460c8cd118e31f23a6c74d118125960a684a5255a4bb43f6852302e9231e4638c7e92a7254c63f495f985e34b46928ce11a1a053c3a5865b2849254e9f98c80928727cc4fb841b13e924ce980814d281924c63be8f3e91834b2c63f44298852230475e82511f491b7e31d86de922f19647d84823904628aa298c53118792306214824504863b222ecc8c11a5514c66208799187d13e627c85310bb1244e32e94ea8f4f1e9c4bc47b3873646da3d3c7a30f4e2e6a3cec9310f661e745cf4909a7ea1ebc6b14907a7a645fc48d4901a43a0dca478d3ab27c101e6262807891cf12bc65947b9841e49920dec1bd0f5e1ee20dec1bd1915239651b87a314711d362e792cb0e9a322a45cc8b90f5e22e43ce8c4a83a70e7c0e948d7983a4dda466c8d70f4e4f2245cc8cd1899228e26a843c90e32bb43d18af08b4312ec2d0474d8f3a3232357c49f1171128e25186ae87031294451432787020c9a34fc69f27411bc62a8926288671d34775437f86e20dfa19ec49f10e10c4e19e8432810f021c18946cb81c21b2a36dc0fb0de1069628181a48433094410c460f8c1e1b6a0f1c2a703c5152607a8e528a87150c2a4429b88e6)) (q (ReplayFast.packedGroup 6 0x5ce27d814d0e8e171c2e484cd2b0629f452083f910fa1fec98040c183ea207429b90f12566051c71085b103ca0e2454d89fd152e15cc5318a110b8a1d1c95580c11c56049c0a7833b08de493c0b9438983ea4acc24e881d0a6e43c40a38e210b6207941c48e2b265e2dfc555892d17362e345ba83dd00e20e6491481d325aa049c77b8f1f10e609a43ab933a8733361471e8da2871307d440e85371c420e244758aaa871307d440e8537071223ac5cd438983ea207429b88eb03ea207495984cd093a15348788147173e2e345ba8b890e8e13ec03887b30d16053c33c852c8233169c4fc93b081872c9c0388cfc80af016c6b289a7139635841c48c7d00ae503c58e80c3079e300408c8b9312660af45474119823e4aaa061c9a7071231f402b940f13562c7202bcd61134e0e2463e8d6500ae07b40ed81f1163a2e4c2068a8e80af030c2cd837b134e48ac9148127073e2c746b08057071231f45178d4d0aa6359468e8b9303364c0444c87f90eb24e62061c9a707320af44e589a700ae0e240288c7d073207c40ec80a90ac200640618b93033616f43c587890c524c1434a8d1d145e35342d284fb1aca1d9c0e983d105d230048f29407292621dc08c9499093a496c69c43998b7a269c02b878b071231f43c489cb128e1f0c3428629260a34745178d4d0b4a35943b381d3151e150423e92ab07322e4c21081af0072488c58e8437186a0a049b1447d951e06cc01f813d05da4bec58e825526c6120421b8b928733269c02b89cb03a60e2463e85bd0f121e2c4a387c30d0a0e645478629260a34745178d4d0b4a35943b392ab24522e4c0f683c3163a0bbc21b804125f64d8a1ccc5bd05c60b9412a92290b3a0f144d043899396269c02b81d306071db41cb809683a716f44ef8c2b240a251c9cf86870c5207a20a4c2e506dd015e4d381d3069605244e581ed027a488c915830323fa480402c80570b1e231c0d681cb1801074e4d389cb0712076c05781d287132e4c1cc8c7d163a269c5178d4d08fa0cbc1a28c010d160e242ac80ad151d11f658e8b93029a0e6463e819b0292269c1e5837b037e1fec3f8847d07361a2a23ec149134e55845478b1d145e35342aa812b18010e660a489a728c64d3a183c47d1e6d05264d3814905f724740114149873231f42dc89a7163a26dc4e182fb029e052451792ab014e48a46a68b9313b606640cf8da30aaa0e2494f873b0ff6358416c87f110621d2419d893502ea0c1c02883c106b225ba0a4c39918fa2c744e189b7134e272c0a281491a9a0af40e98d6518022a3c5c9875d066e15624e1cb1d134e1a2c1a293a9136f0e6463e89a71357076c0f88b93151e35946b0840d926630021ccc101134e1db46b08d650732068c9a48b930d160e3c0118b1d28c60cec20683c5185639d48f0440d9baa560a011c1ed00451026206840901e5269e4d38d64935307fc7f149a7998a1e946b04303815e0c0a0e6c1cd0051268600089a104c2097c6fd49a19c9e09946f848db91b602644f5494d85ce25324cfd0991e3a44cc89b8633227126766b3837518fd0f560d1819f07a9265601f81b123c24b7a4c5ca29056630220d6c7cb0359260615f86de92ff27bc55a807315a925c6200849892df3ddc0b58fb8835b53643c3417d835a05f2328c65115b525ae13490ae92a725ac4a9910e92d7098413790e686a342f4134896b06a242ec11f907892d7257c11f907c90570c8c8dd82e11055257e8ac90d704d244da4a9c2692169253e08481d0929b16f40dc94d90f8e18c493d469f8d3e2eba49ec1b7289924be8a4905704da43f248cc16b048e52cc03e491593423fcc7ce826d1f95244e61b8b228ec31a340f44015802a1d820e9c01503a50c0e00a83028c7b005431e48d9802a3f62195c015065504ee00a813a889f005422748b7802a269a442c015183521ee00a894c909f00544a7484b802a49d2062c01501891f0e00a94e68f3700545a841d9802a0762378c0151c49196e00a94208c1700549474609802a3a6a302c0152a79180600a9218890b005424245b3802a16ca2b0c0152571047e00a811e8aa3005474f44e5802a4baa0d5c015035512d600a927c826b005409a4483802a22da114c0150451108600a918083fb00548b441e9802a182a014c015005105560aa81fd274a108469681e91a5e1eb40f241e983ca120c0aa81fd274a108469686570c022e14a3f8b07029a15840f4855109f64acc24e84db17d6344403a852d0e9212d46184421890615840fe93a502aa07a42a884fb03ca389c90f947f08424acc24e84db0f422c0c5f3895f096b0af46d7442183fa4e940aa81e50f36244a0aac1e508421e8424181e503fa1a6c0aa84e5109e108432b86f107f21eb4a3f84b5165e2c4426d92b2896b120c0f2869b02aa139442784210cae1bc41fc87c300ea2cc45fb442183ca120c34d815509ca213c2108b311a920cf41fc86e10de1108634d84e510c6213c1ee8551096a51fc5658b31161a2fcc32d80750841139642c899682ab0794241856109ca3574a3f8561162e2cc46998acb17f6055443244e583ca120c71381fd243e1584a3f86570f422c6c958867717fe01d415682bd02123c1a241c1e51c4e1584677848303ca389c272921f0906389c2bfc89d1a01120e0f286011c4e07f49d2921f0b922074959852f093a) (q (ReplayFast.packedGroup 6 0x1db43c493b9262e1cb416f933b234e2efa015c27700564da20f1cbbf096e2f02015c51904ee0a34067809f0da211e42e786d9075a078c015826b04da08b417f8f2522a603a40279519005e205c3eb886d00f61324203841308aa430a17fc5b109b230b4106868708c618840d1920d09a61c741f692b1090a1adc0fa859719ba1e249a382df06664464788911b01d20ed425c402b83c61b4406d80cf04ee0eb428c85b109b20a3404f84790db2083427c868708c618840d1920d09a61c741f692b1090a1adc0fa859719ba1e249a3850f05be279c0d3802b05fe3c2c8858f8b21ee013c30f841312310bfe17f82312886248440885e32a410bfe78182ff1dfd14861388f0083c71b44067827703560eb414681e3206a3b54819903f09b24834269871d07da4ac481b81f50f2a0ebc2aa41e38da2033c13b81ab075a1464146809f08f21b640f18ed920a64174a8c881910721e542f243ad89b230b401c89670f89078e26c87130b621364616820d0d0e118c31081a3241a134c38e83ed2562121435b81f50b2e33743c4934705be078c1999049208e3b5c4ae83ad1dbd14660d5827705120a3406786d109b21464809900f202a0eb490684d30e3a0fb495887c5202e07d476880e90971146626c8519211a420c84082712116134c38e92b10a421f140fa8795075e3b942aac413193d146626c851904d6426438e92b10f8a07d43ca83b51dd203a452c45218a420a6c842452184d60a6c84d4519a14609ac80f450f826e05140d3450b84ee4da2283c4012ab106ae13b809f0da213640d584630e2506ae06780db035513e626c86d104ee1c4a0d5c20d008253740d585ad0b6618148e3860889cb126424b853326c9137604a805f0051110e02784432a31133672b9544891b397472f859c891714d4a6441938a5e064a229c6410ec1112e62b8c5303d62d5a1d9c48d08a50bfe17f83b28563101c070816709c905de038814d01c20ac40bb87a91a92130c20385c901c2059c22584cd0e3a38d428c852f0a660f9c6bd919323d20a14978803b09ed1126070814d02ce33342248c9b091632d426e8ca909cb112c71a84cd0a66146424a80af25e11376261807105661a6c07987df0fc221643f8899708ba483c9ef8cbe889300748b98cb5094632a20bbc4490fba46ac0bb8520898b1ca43b944b98ae629241ee8a4a896713749f244ad84823c1a240c9590902092c818445188a20a8214ec6410c8e0a72240c25112b111f65d684bb096501e623e80790f5d11f623e8a51097a015a23ec4bb0972294a03cc48108fa0ca403c8ca688fb11f44738a528903015c652832908fb11f465884b114a111f626284ad1499115e7d48fa11e8a3af422b8fa288a30c3c14f444d906618ac35b4437a64a0cf443187791f6d107e2a789ad133110363b6809688131024206910704c24362206c26f12d5102689c90c904c643e21c4c5f7089a139217dd3f7042a189c38841e58ca607a20e2cb29038a2bac3d28b24838b18ec0364199928a0beca72417390b20466222859724e103ee036805702322a6c2d881f3274a389c9838b311176247c2ee932f19fe35646a2849d01f504666a789450b6222c40f993a51c4e4c1c598854d0bba04646668aeb194e32646598cbd02d31d1c0604119893a4cbc45d87a51a4a33ec6aa8d4101f70e6406240ed8ece2332062c3dd1fda12740dc8127021e155c1378fce8187031422840c1893e0f742d284fb114a45f442b885b246220d40b4815e816b22c407d92b080db015c0f2806d0bc201b402b81f503ca251487892b111a2193c24e959309f202d426686b5265e030467e80c31aae3a6469340c181821e646948f4919fe4af46ac40c19a4a227451a8d54816b04646b68d6f113a35049238a230ddd01b602b85c903ea207429781bf21e23884060817300da2bdc67d8cff18c624cc5ec406d80ae05cc06085c903ea207429781bf028e38840368d59162a355463c893317f101b602b8173018217240fa881d0a5e06fc959849d1c421dd41d48199164a1f044ea89d71ade053403888df190a4c043fd87fd0fe21f8c907806d025202d407641bfab0614a20ccc173018207d4959849d103a14bc2d881e50b9207148d58389029a27e40df81990afa066c0dc8145024e1cac907876d0fde31c471684cd18d50e260f280c102e6071420688d503ea20742a692b31c4216c459483890e8e21d4429885d081207d4959849d103a14cc2978e210b62172422a83dd12ee14a41cc845b0ca206e42bd838d007e1e5c05892fb1d6110360bb91ab03ea4acc24e8e210aee15d42d281bf1602133499e8b0a837f07d4959849d029a01c40df837b079a0f3c19782a7222a489a0e2c173018207d4959849d103a153442687ed038a1694204814d00e2483c9138507234510260b981f52566388458084cd1616496456141c590de07d440e854d256638842d881c507130e2439687871b4606e4237812702be2c021c4c91b0a1e2c040938f2d0371071643787ed0fba21340fa92b3093a20742a6814d00e2489c19787590ebe5194285841f054e10220b9c0c103ea4acc24e881d0a9a14bc87881471c4207942e48a9b13fa2a5c2b98a630e8e053427d81730a5229c452085a507ba1d9c0cd838d038a215c437815f1d4e246a0e2c5c72356235444181c50f2e111405986bb0cdd) (ReplayFast.packedGroup 6 0xb3c189921f0b6248bc532801514e629fc1fc855f029a17143fe880110ce4c943c9888109f628bc2b9450d9aa653d2189d21f11f2005453985b1245e299426c94c30bae15cc29992dd14f222dc43d87890d9a1cb4272891b016626c443742cf8742154c0a683870f4a16c491782cf0a46136418985d729ea15343fd87f10a19148e3d285b1245e0b3c00a8ce10742154c0a6838719d21294956951d0fda148c286cdcb17b50b3e1d08553070e1e9400a855f00e20b3c2f58d0d017612ac28645eb802a1e9416785530abe0e840a68387062653d43fd87f11b962f9a167c55300e2157c2ae83a1070e1e9425b92d70a1a02cc167814d145e34cc2f587ed0fde46ac334809112364c6463945eb8abe372c5f9455d8742154c1c387a50f3e16c4917921f002a2a746808d2b0abe01c425b92d70a1a0c4c6a34553928a1ddc1d083870f4a16c49178945243e00544ff8af9160612dc1578381161a136401594c30bae51b458b853307ba442489e90dd22ae09a4140915b0dfa1262271c57313ea0f744f943a18f4a487c06b8945155a138c51783a10f4a487c06b8b8e89c71e943cf921f01ae2e821d0c7a50f3e487c06b8ba10a0a0e843d285b1245e487c06b8945002a51b45098071055e138c25b83dd101e1f8420e83b925aa3c7a271c01517010e863d285b1245e487c06b8b768667212c25a878a862b16c42eb852f0bba00542e4876d0ee204c2189c0b3059d0beea9b843d0cda1802169c5f50412180c35b89ea859f136436884e481af00541ec803f03ba16c406b85da82d301c46fb415f8b6200549258e2a818f07744f08169018e326c167815f19a50b3e00a8ca9247222444688aed196a250465f415f82be234465f415f8b62077400a80c7195216a44f08c9b03aa0f64093815f07ba21d442e917d270a32d2063c0c70f32005465689e102d2031c167872f193e1a746d842cf83ba1e6417d40c783ba031c16983d9007e077400a82ce85f7234466142d391a23302063c3d9007e27840ee8015018e3274167c81d01af14dc8c740c782d20f6409381dd0b6200549c280c7194251dc5e140c783ba16c42ed853722f602542ee849d07b2049c00a80c712fa035c1f640c78aa60f7499c80c682d307744f0801514962954524855d059e295c91c889111a227c45268a5902d215ca167ca550f322962164c79919350a66649807115c90a565c38ed484b30c544a882590665097e000825f04c209a4730425f9c9e098c746425986262bb211acaa909562a9a00ad2110ad60052100c067005100562718b4f242215a46ce808f0402158c8e380a7046a14cc6da85370a6a25d405794d9238a0f5c12c82cf002a097c14a809713ce1bc403382910e190a562bd8385133d097e27182cf2422158c2b48201238e16b4a6c84770b320f5c8e280af169e4a2c17d828b06da0e14204425989c653643e385f1238a02bc05382090a6e14cc14c82c904b2019c14a827b05f509662b18b4f12ea0fb4014889702ba0b4c1d34235841214dc29983ad069a0b6c05794d9238a00a431e80670532122a100d2110a6e14d45a784e31572080412f820d04b208d41a6823d07420cb4057863c846b138c55c820104be096410692110a6615a46ce808f0a6e08d42f58145026e0fb4033828b04e6089c5a445eb8ac6138c4ba949f233a1c5c13c870c846b25d42718b4f2422367412f8569011e158c13b82350bc606aca4f81b3256108d690884e304be0a3413b829112ea158c6f982350e29097e4ba92110ac62d3c2718ab90402155c2d693830366097ca4f919d13d60a0c386425f812e165ca4f8e0d2a720be2100d2110a6636d42b48d9d011e158c5a785ad09c625d42bd80af0402097c2a386790bc5097e5a691b30bde24fa100c0a712ea2d3c6ce92110ad214cc6da857b011e14bc27184550b921a8c14d846908c61a2c0048ed91e3e3bd410080370c3e097c78087070dfa4ac435f8f231e4e42c431c867f0ee61c642f5468b969e367490885690bc625d433cc679286605e48cc80710e7919e63ea806f0eed174e32385d28ca3104420c8ef704ca3b7231dcac7168a27e45fa46059e3609a477945e39dbe3dea2d9c6e70b66408c13890c48b670994134904e8b4f0d94347457b8af61bb41b88b5f148a322c56e8c7513f2319a2bdc37706ea314462b8b571476313c4fc8ad28aeb023c88d8f11224a3ed47c64557869a15561d091968a4314846f88e0b04de37ea290c52104d609c473045219d1a09b472742679252000474682671bf514668d990b08a1f2364399450b92761dec4984507995a12dc64f42b7993a32ac1b08a57179a0adc47a44f98a6645e2264cc0f0f3e3042242c0731a2500ae26c86d10056139206dc0db221911e60f18fe9096e247c3cf8be887db051409b8028875b05741a6422da81622e411688fb047e094c808423d859a0d32116c8fb28163b5c11e8ed0835706ac11685211da908b6136826f1db106ae7848ee304d63c9206dc271207100ae26c820d013e036c146828904ee06ac61685b10056142c91782ff045a4064921834d04ba143c16681a319ba0bdc311848485ff16c40fa9384845b1b4406782770b62142c1d6922f00561364004828d013e16c426c820d248609740d1822d256a141c304422d89b230b431f85b109b230b4921825d03461c4c34a87ff241a)))) (q (q (ReplayFast.packedGroup 6 0xf342c08629117e1e0435082bd25be0a04020866f1a0e1ff43e04047820220dc1e685810c5222fc3c085bd007e06c417680470ab21a143508833131e131c29c8051000209942c58107021e500c21d80871c09162e97d87fd1a0e38122acc2ed007e040441b83cd0b021e042de86290d66018c38492df256607062ac805082db172c2c7858b0b9205b47398e850382099471d48378c521adca1486830d0a536427e86b504aa42c4a3d41df84a6077a41ac6b70b6e20ca418c1b305f101fe03f856f06b5205e5598da6885310a47f8475d812a029c9b144f589ea1d72409d06104ca4352407cde31b8e09c46ec42298dc608a2302c6051e21200679d8f2304d23bea3add0db0eb6435a3fec49d02da45dc25f47ed84ee1fb23f7c5b30fde09e413891228fdf16cc13c90508fdb197c3b847c19f823fbc1328fa28f6704f4a4f402784ba17bc2ff80268f5f3e8c80082711fdd1e7e901859c840314f429c85030401019e299853700cd1e5e88e912b04e2412a3bcc6ef10251d4e7ab884704e21d4a3b8c5b30c9623ec3aa890f047609a480e475d82da05ee0bd875d04d209c4815475da1ca099483747559da609a47714753934a3d5a369d45b25bd19767e382651f55156600084f384ca371a214cfc304ca53647d2431f8c3609a43f540d583ea17ac18f80a101aa0f340aa89c5090e4ac4214853309e615642d940d58bd60f0405085cf02aa01b42d884872562268c33b84f301aa09e4369827f1cd21acc35a87a10c5253bc6d181b905ba197206ac0a102aa4ac424384f30cee271429985eb13460f042d885cf00da0354058803f03724aa42cc849b04ee09f4734939f07aa1e8432ec917126a2ef22f5c155138a14cc0fa83cf2562121c05084f3186a15664e0828f051a545218fc32f063e5192296c11f07b10c7e15e832f08520c7a271c6b50d0a336c31486b28853028435a85af03ea27141e689770a5e14cc20d82830502126a20dc5c90b2e16644ca81b8863f0cbc05081f5090e0f3433b8275063d02860fa80a128f50c7e3af818d91ee20da0afd2b30e121e1a050c0a103ea234495d8015243e057c17f85b11bd24ac44d1818d08360afc18f8429055601cc32e8f070e0a47140d544298c7625343c38da30d2a1c143368428863f127418f84e30a1601cc03893170c7e2af4397892289c71a5438284e300e64c5c31f872f1b61138e2968375174e255c155865d1e0d10a6a0487570ec1106e0c6921f03ea23444d192b11bd20bfc0af80a1065e4aec00a841b057e0f3c1bd84290a161c142968375174e138a296cf230eae3ca2214c3cf06f625a498b8799174e138c5ef855915f9106e15f818d243e07d446889a31bd24aec20d8bd5262e260a20dc01503ea4aec197921f02be0bfc6f4818d079e0dec0508ba709c6106c34a878708522f7220dc1f5079e0dec0c68de905fe487c0af832f2576005420d84e396b22b5462e8bb718be01bc4b2441b831a07d495882ff243e057c95d801509c60aac20d87051fa9138e27d8bd117be2cdc5e985a50ece066c2f5441b83ea0f3c1bd818d1bd2487c0af832f2576106c214cafb0ab22de220dd21f03ea268c4a68428831b07d4958849d11a24aec6f48e31243e268c17f815f014200542b9875508361a543848705031a282c2718a6728c628f40cd877089c700540fa88d12576028490f82ff1bd2268c958849d02be38c42b9875508361a5438487050a5a06362b98e310cba138c79e872f0319138e2b98075153227d4271844707f2169441d418da65e3cbc7918f07031a09ac4a68ee0883700540fa92bb11a2028490f815f05fe37a471892b1093a15cc3aa89a3265e1e1c20d87530eba28040c680751e611d7632e872f0a1601d44a1475383ea4aec050921f0f0e299c296c79914d1106e3c3841b14ce1a7452d441b8f0e106c4fa8a7500ea142a20dc65d09f61a745008a81142a01d420d814d0ea614b23aac4fb13da28745108a1f140a0f742d2814d0eaa1a5434e878714551d561fc84470e5320ec3aa8458814307d42d892b10e5202843ae870918691dc627d8a3d14d2297452d87670b4a496a3b0c7611b622aec5f089f916711d8655f8b3d13f22fb23aecd8524691ca60fa88d10b62005417494290e5248d417594fd0342097415f89ea8e5330e4a0e40a1903a22442d78015057e028c7ee83cf0e521e0405084c68e9316bc26392668e7b2a1488f875722491ca6343954c8e4f007c00880b08e3309a480646f184d6409a377c6ef04d2099483246efa04e09c486c41418072050222bc4571f4d1b9e75f82651d791b6e2d8922f128a13643688009275a139235fc9df13d519fe2fb867e8d1f252c387468b884206e233fc5ff066519e608692328cdb06e401f93228c7b0ee402845c38a824a521c4c5ef071103062af80c08a3f16dc28f45a79222258a26ec7290b4d082e10584dc88a7083422940b583e602d2107c0410db507a6107872303d111662e184588bd7129443f457989561bba2bbc1b50e4d15760538fea8aa7082c31e4523894a0f7445280e310f245f2244c48912350e8643a885d07ba1694a6f43138c5a189c38642cf8b8a00542d8921f245e1e941d083870aa605342ae82cf14ca29cc2af831314fe148c0489281148615dc2bc8c2b145e1a542b9833d07ba1e4c22c45238f4a0e841c385530aba) (ReplayFast.packedGroup 6 0x4161c273013209dc10041d182be06cc8e294d901aa087c27e8045238e3a8473e8ea51b32371420b816b15e5017606a821f09fa01148e38e831b1a0174743841715e5057ea6c815f05da0b840e882c30446000a179c2cf1abe1ec46ae40d5a9b2035212bc50109fa14e429d86fd0ca6212c3a240d581aa0b8427e8045238e0354171861b0b26160c3c6825704d20bcc0004309802a0dca179c223013209cc0208045041216542c182770402041c04781b90b8207b41b9425781aa13f402291c705c20b8c3f540d583a2088c000825705da0b0c13480d48587087c8e285930b061e3411180011cde1dfc7468ea906b21dec6454257843e1f2c1794223808208241398099169a09dc2f794b90401087e27e8045238e0104a6c87cb042a0b9c16d85ef03a22d34000831f0b06165417381b9078e042c162804129b2164c3e5878d09fa087c97d80150585087e02285830b2a0b9c0dc810b11c2010410a85ef05b607445a68001238a536427e91c7043e3a846e28e6f1d4a36dc6cc811d0069087e02082150bde0b6c0e88b4d00020b9c3e591c509fa01148e382690c363a547358dc31d0e36b408e8e8307c600d40b386f31b1900d61e980350e6a1c6c42041d18b2a164c6cb4045a36a011206ac1b31bb102ae09e8258808b035402280ab0a7214bc8e2843f087204f44a740d58f9603520afc5950b0606e206ac15f0002010405584070b2a14e42c1852f238a10fc21c8fc5129e06e4787818500a209a406a415f815608242ca85030a72160c29794dd03721e6c69a40ab815611bc26f84e10b26160c3e5878d00b503567508ea90efe37143bd88e2815716442c194d908ed02362798dd880ff28a45628c03112a2d0a023c4f70dea502200cc019057a011c00c83c729b2023403f852f0b0616544e2866d03810236080801880ff01fc0238019078e5364046803f036206dc99180b11066157405586b5089a1adc384843d0c524ac4028865d08521b9c3e0877b043d02ae00c808d007e02c42ae9323036e265402383c1078e53643b6878105ba02ac06a90f102be088a055c08d036e26543b68019057e011c16e804700320f0401f9323078e03d2046c019008e0f1c04685bd037248cc8ea83c129b202ac9cf894707aa095c0e880d521e2088a183cee104ca3bea111c9350852232c5dd41d1808e00641e385bd03724e7c1ea923323aa067e1e080f5926a2302055c2bf0031023600c82bf0d6901fe0238019020e0d2c2e1406380fe182a00cc01903660f3c2c08c34804b0a54135831c803300642c091d5034600942de83072771009600c91d50d0e011ca6c80ab18721adc3108629004a018c0e893cb03ea15042b74063803216040da83ce804b006435a8581279a1f1200cc0190c52009401c94d90b7e268404685bd0f024b7c0f880f50212018c0dc92b309ee515c2719305033e125c3cd8086811b011ca6c89a10b7e00643148025007230e435a86b705a61a14341868121620d2ca0e894f0b6e3a7496f819f0e2a1e6c3ff4019808e0d2c02382230b6e31bc2de86b5187202ac2d881b5004a00e4a6c8549068a521410b82f700a22e9c16c831b00320a7c046874d0d92101c1ba9409047208cc184431b92e6205c3bd8bfc858f30141ba8bb88447009402394d902da0c6c61c81d183720f5417b416d807207b40f881d0804b011ca6c8483069605b400c801f004a067c39381f10aa206e42d8891282db011c1a594d9090605b4111806302aa1b7a111c16d008e0d2ca6c84830d6a487c489416da9b2268412a85590c5205b411186b682db1564314953b0a82011ca6c89a1069609541a284830b7a1e0495587430e76458c0b28c6f073230d40d783c3216220cc0b693e5058e21ea1ccc5bd0bd607d487885dd0836263c57c8b03162e12741cc4559808e0d14a6c848305ee15642de946316b61e222acc2f706960d1461c82d9122607d4a7e448386a607c4393854103ea011c0da81af0b7e268441984830ab202ac35b86210adf0d1411588a906ad156690287890ed20d14a08448386a606bc0da89a10b7e20cc0f8953b0a8207d402383c303b6059c31486b70d661e042688733026200441a2873b0e861f0c0b282c7853a26842df88a30ade0b1c5844353a9b217a218ec8451da90c6e2de8dc8808f0c7418d86b50b7a011c3dc89470f1212d431685bd240a0e6c486431d808e0f340d994d905f10c6ea6c804705f206cca3d41d38eb243a2023c629106e16f43c0804707a255841e5946503b606bc2c0816d03a60c741a9831a863b54ec280894a8637074c31488370f02011cab083d12a7615dc39d848283a720dc31485bd0f02011cab0946507a2076c0d783cb0b0205b4350953b0f8620dc02383cb0b020f440ed81af2ac254ec31485bd0f0251940b681d306a64b7c02080110d4204c40d981ed08024d442fc91d705de063c18e83190636194c32d856e86a753642df41d3a9b226820b6c541260a1acc271816d28824bec2e58041134216720b6c4e31a0e1ff4028816d1066396c1308e3a82db00041308e58808f20dc3c085bd0c5222fc02381f5078a042c0f681af036654ec15f86b303a63e6ca6c84e302da1674028800104ca36f47078df50b1638043ca803906a62b7c0b58d7888771d3ca978652808f18a402382bf0d65011e41b85bd008e06e42cc85950202)) (q (ReplayFast.packedGroup 6 0x11ac02193228497070412587c7057e0c243848707058201441b989010d56103c1cc8429066b48140d182df066910a68ea83a7070a204a207c11502220cfc2b6841b081e228220dc4a50976199c69d87a51a7d0cfe08a84bb096e11f467a87a519f10ce63df8c96866b4ee413a836e8613070401082bf06e6092e3848c2c83830afc12c834d0042070438483090d6e1a0c34283730b92199485892b08383092c13c81c105820afc3e3870d06e600542749323007e35cc70641c185820afc38387010e16092c13a827704e61f1c3cb8335067207048978f6906e60ebc3ca847f005632e20e0c1c10fdd0ce636c8051224242448918f67002a19f42e1864b1249092e3e385b2842309c4108827311e2092c1198eee842309c41328211031a092c77e427b977e2f0c55b8579166907e60fc82730b65031e13a8273018d078e38c838a83831df41d791dc818f031c831419384ea09dcaa741738dde418c7cf8273030a031e80a823f1db502ae00a8050804f078c50d402185820afc013802100260824106931f01564e242d940838b7a30ac4ed4027858209ec0b987090d42009c3b681930346031c04185cd07462a341b6813104ee2df2013c1730e1209ec01382c10e4e53640c785bd0d422d340d9803f28d24ac44868781038213420b9c27b02e620bc16085b30e4e4c8c01f8c2b031d09ee0b9827a866b44648948271208d009e0b9802704f71aac2dc8f05066a1e1a013c02702e60b0413d80d706721a9c38487070b9a0b0415f85c30b7a067419f843d0caa07ec63787330a660ff42da87810f090cfe1f1847d02210ce62de878718560cd63e589df0b650cc68da8043264616ca0e3c1c707c509ee013817305820afc0418385074e09ec93989a884f7023c2f18f1281070b0415f8c2b0dfa1c2406381ff062a00ac27282810819009e0b982c1057e0cfc2de8399004e020c6158193a40a0b0406386a10d4e1c2437e87070eda068c0c9827504f60a041b7825703d204044b88130832706cc0d1836d04ee1f1498d8193020212640984083870a0e9c73a8e7722320cc489487070e121a9c8938115022211f4333856d07f6110404188b725bd0cc61388269208e53748604027873205cc15f86ab1e0a0e141d39119225209c41349047218202643e5802682e70afc12c833102e62f2c19f82bf178e0afca964173857e0b041988259243a0a9c19a833914aa32fc2de839919aa2dbc1c7833f198e167c2a79439119e29e421986d10cfe32a443d84bb0b4227a420080b3111e05cc24d4335857e0cc412c8c25057e309c19a833f8ad607bc40e43358f463082198c33506620cfc62582cf0c790cd620d833518220b3ca63441b97621e945d943e3811e178c00443bb818229621ccd191050255f21c5d01d20e208fc77143499036332a19bc9450af5045e8a6811722810c7e2a085b103ea1a2a18ec94521e205f218dc1f505c300642d6846f0bb90b0e08792b08447142c2d3880083a71cf4111826903a62552111c22322621d5c89642238ebe1d648b0421f8e7a257c3ad82690ebe44a2103c1f50799074678d877d1e2102e605c897e832b43ec78090ff022e42020afcfcf07763fb20abc68d0d0227aa05cca191c6602e20a7c015038905260608a02828f015401440c18046030408a40c78b7a3c1490281a3246619b40a440c18b9e008c06380fb059e03044a289f0818f008c3d487a114a9030601187d50b5e0b3c00a927311d229545258a490e8e28bc53c8573097219fc43d80c709b2030452640c78046031c50480151496169427d9273149223a40768a4d062a111c3578a3b084e1e4446640ed8b4a16bc45b941b23921e2c222872d0d2a118448d40d58f4202840364023804603544dd85e121e227140fa80150b62035c9c280a10a9a158c5398a1314fe27fc5328a9d0ae616a434e83dd029a10dc27d879308b1035606a81c30b9e03ec3d081c30be6173c07d80ed0b92271429781bf08de07d42de87871b0a06e44ef814185da39a2076d0f114ca17cc24e81470ae6006453987870d361cb499d40d58b7a4d8406a90f103ea00540a380d7270a02845328a730ae6284c53f8a4307ba169427d819b0ece226a06ac0d501da215450740ed81aa4d8453c88f30b7a19fc43d82bf0d9e03b4355870f238a1afa076c0d5004627ec9aa8a3326c228fc1c5814114f628bc2b984fb14de169422380ec82834d8451f8a7911e616f433f887b145e15cc21986cd14de00640a087870f16076c3968597141e540c41640d581aa4d5447240d58f464d845218a2f0ae61d9c01189ff11f216f42e2874b029e0e2c0ab8eeb08661aac2cd8a7f0f0e277c06a859f09f6156c0ed8a1303364a046be88cd08f61fea0abd361148628bc2b988f90b7a006453987870f161cb42cb814103b6241c5098a650336113c20f8a7e828300646c287870b7a19b406ad2350d3e06b419b85b2804725144dd8023128a26ec0e1834903da06b42de8157245609540a0859b1dd64b7a02ec53d0a5e087c02e81d1032a01742c9815f078a14bc4e2805103a208242ca804101aa0b0c1b640d580ba074427e80d503e20114111800104d2536498b8d9883a3017402286f302af16542c1815680bb01142c9858329b2010402e87cb020e55b4162878d061202c202ec21f040e057c8e28041041206cc02e81d104d2) (q (ReplayFast.packedGroup 6 0x58c0398161031a084411f825303f239a40c48567087e01940f141618cb613fc4858e68824b03940048027057e056402183730f0e0d1c480813d23064ca2029c053001209cc07283c923a902de353837280a702640418027016d004e3b692028013009c16082bf001207fc0098e6904f2014c2e1808f09c21c3421787b680a70afc01382c1001207fc0098e6904e609dc13c8051018e049438587af0852115c138900b1f663ff40298f4e824b1b643868309024a05e41388c42824b3e9c7d28fa10c663e52009c0e5057e009c160800903fe004c13a91d501a2068c9bd866c81a30afc01380d080270afc013801301a31aac1b94013857e0b04013800903fe0394383870900260144a9d85410b861b9c05c843d0caa07ec021853f07fa10841ca8733096a113205cc2c1057e178c1b885550171004e3e086a70d5218ac2e1843d02490026072819d02c20afc01382c1074a553c32f827d032617340e781b5002600243bc81a900a206ec2f1855503ee0dcca3387710f161e1c3b582df0dc6196c1a840098b9a05841d282bf0582009c0c9954f0026073c0da81b30cbe0a1413e95510e0e1c2400480d0838f06d441991e10261034638382f908760c8c3148257106607a2004c557075a034402180af087a071c0e480090222106c08a41c9937a02e2009c095004e0b0415f80130c06181ca9d95112a3e14ec0e491e127121dca0e4c779035206ec0fb811500de24120d4c2770cbe05d20bcc2711e9e3ecc6f79004818f3af476182711d95009e1608015128a150494a85b101ae0afc91780270e121364a2080c70ea605d42f182cf02ca25220bac5470eaa09c41328efc82cb1b2c71b80750291031e16080150b62009c38481650f1609cc2a080d709b25104385922f1ae64cbc4a29295057e0a9c06383bb0bc605d440a81c904220bec1c58edd0efa0d820bac27b179d031e01384d90e161c2416080150b6248bc6b989450a824a5416780c717d62f7c5ff8bf70d962292063c273102a08441d780c682cb09cc07282750132480c1b28323065e0b0400a9323007e0bdc39685b1004e1c24615854101ae136424e922f1ae64cbc4a29295057e0a9c3ea817502ca149429585e30dda03cc3ef87e110b221440d48799123e2bc464f91bd198505d62d8922f01ae00543ea81650bc61bb407987df0fc221643f881a91c621e640ba8af082cb16c49178015059e05c417989031c6e0f746d88f1f04e23b72013c0e5002a25142d885c9057e17742eb852f0a6a14dc013827504e6026401580a3248a122c858823d2405009e16080150b62175c29985dd036648bc6b980e5128a150494a80d7057e05940bd80270da2124c38685970f1605e2013c2c1002a251406b8541057e51043a98027059e05c44a484b7093e2a0a013c027077505e6a1882f705f20c2c11e87791562151c28583af0755059616080150b62175c29785dd036606bc07289452a76172415f87070dfa20cc0e8855706620dfc353945b0c5204c41928165043e0eea0b2c2c1002a16c49178d73265e25142a09295057e0594167817103aa1b6c3f3817883ab08b425b881506e231a20b2c3e3056e05943cc81d486ff21ec35b43318a6a14cc9c841d18b9200542d885dd035e175c29788330dfa06cc07281d105f21adc3c0813109ca09f414091ba85f7328405d8b64804f12740478027049612142558ca0849732442528c92845b2fac25b8bde843f0b3c4a282c10292035c15f8557148e28b41bf8a1683770ebc028416594b232b428384a509a632e2072c24b0582035c0e082bf06e6070401085f50bde17b416082bf0b9200540b281bb01ca30b42a085c3045616c412c81d10b661e5c198802b01464c8c5a6803f03460be417d8623045a11e4a1941d18c5220c495840e5a36a377c01086270c6218b40dd8165002a039416082bf062609e461691790b8609642b492b10c0a06cc0be85e30aea0ebc10f41bb82ca0afc616834c82cb0afca1784d909d21c2c38480150382008416082bf02ca1cb4318844b04e606ec3e289451ae608b412c9199286618ec3b081d10d3a18fa0ddc1bb0992105411641bb97961f14116416589b21c2c3818709002a039401082c10bda059418494dd0c6905962a094411365039601085f10bda0b0415f827505060e9c07281bb081e172400a843709d213643a884410b66017439385410b8210140b2854b0baa266a225c6310b6611064a28258886f008415f870d0c4e16cc6168258881f03940dd82bf081d108e0da872a8377070401082bf0e1218a431682f903664ac41b940e5857e03941a641258b86261c0288a0d024a06ec03a86e68497070405b40e581ca070653c802082e7112c1ba8b7119a607ac66440e5857e25141b940218f8e092c0e082bf01ca25141b980211b0a16f46ca81850496070415f8945073201441b981f7081e00846158211070a05ca072c1c10e1630b415f83730f8e092c072842904ce07040108d850f0e1d0c39d932b02024fac2118a6d245510a602182c1057e0264991801508e20dcc78289da81cb092c0e082bf128a0394152c09901060dca072c1c104960e644a287c7057e0394140877906e610341c240e58496070416080e5128a0e642a094970e020afc152840f86e630ac1d340e58e160afc00a83d71dd60dca029c0e5082611fc11880528613) (ReplayFast.packedGroup 6 0xbe404c801104f60f3c00680af036a06bc0af836521620204368873f091e0a8c186949684ff09fc141c00313d509fe0018521076e02643878717045a1b3c8f48309174e18d446c90b084f70c2c1ae82d90bfe097212bc15f122908fe4118ac682cb12040b24147807202540a34235820e036a116c4650765087e4848b96842302640d790b11a3653820fcc25d287a46cc8fb41e5802a487c99141e389d219d20ead06706f1074636a871c839f083416941c9a3661e7a05fc35f0f3d02f649c893d1b8e37441358dd8800b02f400280be837709bc1348f80835306ec0d441c184c23bf20dfcf8504c23e220d4d0d3035244420ddd0d304de098487541a984d242e20cecf631ec214247a0419395ea01bc5a34189944a15145024075831201bc03a8a610a8a282a0c4c14915ea04e411a412382460d8c1ea944505b1061e8ea836523c105e62cd858f0b2a16241b193b482e705cca2a41778b7a236a0b9c7cf04e209b488241698a7214040f241659e32391c76b41638d5600620b0c87115d105667de864102ae1b5a0a1c16103e2058c0a181f102b22a5a0b1c16103b607c415982ad02c62f944c5416382c207d40f882ad056628920b0d4e503e64e020afc0992366480c858415983ea076c02b81eb1421050e1559381181207d40ed805703d62d0208fc11f04da09bc82e413f835e0dac28c411fa2a609ac83940e580061a3a06dc003058903162f1817d0f4a02e2048c6d929ca036c04889451119024636c94e501b6059c04880c5094e335465491731b3a1cdc0608071003611245b7401b9b3a45cc2d885c907b2077455c95850036029c237852f037e276c0ac8786818b02440b386d929ca036c3d4817113ca45cc6ce8d031bb601c415c80c517460f640ee811f003602bc0538ec105020caa062c0db0db253946ce8ddb0f5245cc68181770f69024636c94e501b603143d487b50b5e03946ed80911a0615a4a5795851bba128c5d1409181b61b64a7287b50f52024428e8d5c8123036c36c94e501ca376c0388407057212f43da84550a0a0f74a36809121f60ee420e882881231ea40b380e50db2376c03884550f6a101c282946d027e07745d183dd097a050c78f83b9083a3c543fd8091066a32320a1c4070e6104fe203957481cb1ea422a81f31c4e4c1c9978d031aba0f7409f815e818b1b64a7280db19aa059c06280c101ca2dbc0ee88d1090e32fc39b801b02d1031636c94e50b62036c66a84a708aa07cc7138b31260e4ac49978737196a32fc35e80c51b420cf2072c6d929ca036c22484a681b71b643ec87a10f7653942d780db0dee1b8437a8657193e15a4a578e1119722964ac292c716e5036e07286d929ca1f643dd87a1028645cc39b894501b636740538af11856296404182b100e2316c1598cb909422dcc1ec81dd00360566176817482871cb43d0891f0d361b64a7287bb02860eec0f98e27260e4ac439b8cc3093a4cea0a1c7a1123e1a6c36c94e50fb216bc3dd814303ba2dcc2518cb9295e1cdc6b98db11985050e36c94e50f761e844688487198636c439b40e58db253943ec91c90f0e1dac3b691d501ca1acc9b6862d28120b1409fc1f3058503963ec878701b71e843dd86d929ca2514578846f22e6367455c873714b22dcc6f382b119710346104820d13d50206a71859c801324bc06d826f04d641ba001c00929b2000c00482c101020054a6e4081800609d400482bf01ca535416686c506e5014e9ea848b244a0cb2001c2c1057e014c142828301ca0204068800312f61592001c05301ca00240ae828301a2020410482c1057e010401381ff11a606ec00140d180a60394381828304fe00242d885d723760b6c2454081928a014c072828304fe002415f8051232e0d1c4158d89073203440b9405380123624040805d058204040298051002a16c405b41258bc60b3c05cc6cb02ca29a40378afc816f1f1c02086d28103002405b8d8900a6020406880b8800700243e386270c62362402982bf000502e60048d8900a60afc3e591c5036a000ea50837519a626440018c3b06b20b6c7ef4081801236240298101016e017410482c1057e0a9c05c8399027a1f1c020831301a205cc0dc859b08424b7c04084cf024a0dd46698a5716e22f3464e88b5196d04965ab8c57176a28ec62788b518a103461bb8371124e320205cc0e502ba014c08080091b1202dc02e820905820afc3e380410626516c01392df03fe1384001808f01723b2a05bd2db0012362405b91c50e1902de26c82c101ae0afc19b80538aaa0392013c19d109d0086193948d084d002600482c100421c1c37e805301ca05640138347016e54ec09e813f11fe049419886a110f502de0688020804f008401382bf016d04961a387b280a70394004813d0202014c17c82ef0e460084314931f00120564092874509fa366c2db814308e606bc226412580721c2437e870705821aac350938910f6224c8e5956d06625552029c009068e0392010c0e5004e0024029802104ce0b0415f815900720dcc2de878b1b0a1e1c2c68721068e04f43a08d95263e0ccc0c3874f25320fa2010c02700a6002416082bf02ea00841b981f7022a36140398399024a18f41a385b2824b0dcc2de8159068e04f46ca9183121500860928009073200842fa85f10bde07040298175004e014416082bf141a))))) (q (q (q (ReplayFast.packedGroup 6 0xec3888079185a077434492f081fb03f406d405f822e3c9415c91010236038c7b88005025e428413f91b5238a017c40f412f822e3c9415c91010236038c7b88095000a010410a85ed0aa6542a08dc2b70572440401e827f02362b24890411b9fe60adc15c9101007a001435d827f1d1a3a4450d80510baa07bc37483b5144e44e438784e90c4e2b3208bc2b7022d00ee01d8209012a207c2d1832928560e7c0ed86b0822f0ae413f910127020014a5d937881fb00f413f80231459017e22a8116807b0ae401e4059856e036a01ed101007a072c792403d800a440413f803d13a6428411c805e807b001407e912105d2455413f816703023e4c01e94dd236a11544d79140807b03f4890818b04fe001402093a3220200f435d8e8d1d22046c8a682392142016422894908237471400240fd800a4404127805fa38a453201ec005007a3c9413f805f220204f406d405f8082094411b914d2142017ca4b815d041500f6002827f007650dc019c94500a1001682d8005006603f401e8f2500aa3a347488c8f229a08cc12482bf214100f61218231007903f67488e8d04fe0014019812f13d602547f9811b1e4a03440a3803903661f140d7815f08460d9495392172856132c07e411b82864284002812f220200cc82d827f005e046ca8c4153a1620d940af4143800a04bc14489ea827b09fc0a1412fa0b608d4792802f0066001413f827d2142510c08dc811100a0b0c04fc46b00ef010c97d4033800a01dc792803307221522019c00520b644840198241045e00f6880827d214100ce00280771e4a448402a905b04fe3a34748813d1f2600cc0b4809f023604bc30e821322aa183430f9141085e505c01e92f30a2a144c0d38153272a06440d7850e825f001414490a120b6200c45e821b0405046e0b4905b027a3e4c019800500ee3c9402a91490d7609fc8a685710c2a18e4aaf8809101a0be43f488890cc6101c2089141007a18bc1f992f3034e14140b3811b025d05a603b8f2504fe27ac15880da827b001403b8f25027a152203bc077220209fc06d814380d2014203bd14920b61aec13f82a701d21bac12180770e22289a03bc005054e27ac361905b04864524074802f0886101c20991410c4a010c0b483f2800b416c15c910113d6050c792802f0486078c88091490dd63dc407180990d763a3474880050582448403b90a10886249420c84130cf645348a0825d218e11c423387cc80ef44048a48f7108fe038c35d827f1d1a3a445108499092e4d1420185850b2e16643368287027e1ccc1869141292e08648a64005a2921bac23f80e3009a0a1403b90a10fa21f5c3ed8887104a00142f282bb070e0a1c89c42c39c7245020f1cf71057244040a18f2520b6090c01789eb04fe0c248a0861f03c60e4a160c16b2099078e15c91011ee2050c792827f13d60c248a08219229a191c071905b04861ba451380110c46078c02841438572050c01c89eb013209fc05580b0857f185c8904143857244040a18ff2846b0ac411a42b9856e09fc06d42b780a207d47f942b184fe268c02842a58a1200d20f4c62303d10a1611b804f07e909fe7f9822783e601420e5c251048645348e2905a82d348340284163a43e014207ec05501fa308a0a8c0911175018e3148063050a054413d86b282a30a143c082ed08d206cc05e406380c608340a8406380c60546176815080c7018c34387c304fd018e14286ab0f061e0401f82ed0c52095403186fb0e0a058c4ca9163096624f20b1c5fd0bee14ec28189a102d202641134063850a1e0c03181b30bb9018e2e982eb050a058c1768063039607da031c2850f021914321866b0ba60bac8eb86ab02c617f41768051022207dc80c833f00c6543c0d98137814602f2031c25513421ce410b823b026e04f40318024850b0bb40a8827f8c521a1c35b846904fe17e4962427f8366026417688d9017903de9fd82610de1026e00186cf01360a7a054c6ab0b7a1e2439d8741145e31bc064827b0bf63a4c3e1953701ee252c0d185fb0b7a000c2e98715053e191404c849924360c54100811103ee02a419f81150556396207bc1a329960b9417182df037203dc2a094410006174c13f811103ee0cfc80c427f8006251401582590e7109ee350820f8d4a006411f82c50d0e083c61a423f8d0e083c0f2810f06a5083e0f286a500321a1c35085bd021a06bc739883303fe0b144d041ff8a721a0410780451b210796342868303ca03e62de85dd035e1d22033c0f9020e019a0f2c6a50d420064a7240c3810e02a425f4087810e030c25f417d821a24520a8c1b30bd1048e0ff85e8810305447af406980d2488c2e790f1063a035405c40118022003400182a513d501d601f80b08023000c2d88075093a251400a922f25aa06ac39f801080eb000c4a280150b6248bc96a800903561364008c5b1245e005439380d7001a25143c385c913d6148404c9323014600fc17b82f904f64fe426e859d03462ac2006c2830132000c1db8521001a4c8c2dd8011036206cc5d381c880230a0c0069323000616ec29083b701320bdc0088b4d02be07242ff812280230be417b8003050600349918521076e20fc2dd81e50f0e083413f83a906ca0d8c95488c904b61cac0f6800905aa196c47081ab017205f403a8799047d00360018521076e0a0c13f803f05ee) (ReplayFast.packedGroup 6 0x471402094d9035a082403480fd063e06dc1cb80b682271f1c31891c5008253640d6820907820b9c16d8367004601a418f80fda2e60054047822281eb15346c0840a81ab178406a80710c9d03562e7806d0afe1eb406a8d0481db15143ce406193d614841db825680670ea4560814902722a8a011c02329b200cc03080ed01ea0f0c2f440f580460954019806101ea00642348473134201e400083cf036647cc85884c505ed03d600c8469134200042dd86290bd206bc8588dbb0d4650f2076c0610066008c00c846908e6268403c800104aa0f440d991f305ea42c2030d1d5004500ce01191d50046006403080ec804700cc01180ed8006016a02ac055000a3e0c1318f868117022c0e08f08811709a41378ef080ab06ec0df403380aa0f441e59561004600cc0ed81ed06f60ea4045405580aa07c41be805503e2535448a405580aa008c02d4055868a008c02a82e929aa03b41be405580aa27aa076c1af07860044a6a87c70082471407e825f035217bc2f8871700a21dec3b98b530845022e484874d137630dc0f58139297e1fdc2ec40238046045c09740238b7a36143c5811700c2022c9148db9035a07b41e383c5022e26042d9816d02ea008c03792512741008e011869f06862a7a045c78705da022a019c1130066015c07a811b01da03d401980570f0e018463f8d691a3e1a6c09e83c503b642f45ca82e3071a1de209ecd850f0e050491440ed81ea03b44f5412f835a27aa08dcd67133a1a6400240f5806603d4089811b00ae01440d691c5058e19644a9411b822603d40198057035a47143e5811b05b60f1c1e089350379046e39e81d30cb20b1a07ac0f50227044c08bc5bd13bd044e019805a81eb00cc02b805b13d60af400087871b0a16f43a0854109ea54ec3c593570b2e12d432c86d5031a1d749b186470aa20f1c3f64033800603d401980ed835a2674028403381ea06b49aa811300660ba41e187c7238a17bc42f81a900a21d5c4a9403387a207b408b91b3051e0a1c38794bb00a21a5c076833b008202640d781b5006639fc1378e4c822f014434b80ed0676039e073826904c243d2089c3cf03b6274407ed4d5081103d61418055841a000c5a680990bde17dc2ff81570106039433a871309da10c42158055002103b661f8375182d039e855826f2189030690281a31d9902362dc84b5011a1cec3c4408d896a07f492a4061835a0002006cd3b0f4234fa000c08d04aa16e405680a7015e0034060800103da076c0d981af05f24c7c17780e713d6099c98183c5071201843bc815d1302274400181c3112a1e9a073c00d000206cc17782f9035e02bc053808d04aa1a94234878123c206944d08303078a0182000ce69011a003418183cd015e09542dc839b0eca24340d8878100024782060c08d03ea0b84734400d815a023400689a303ea01a41708174801b0034046834b015a039c0608079008e015c0e281c30bd222540ed87a681830034060808d28c60f1c1e0922905ba03d2006c0c1015a02342dc86ab001a060c4f540e7811a4db4060867101ce0f1c1e1829c81cf518c91482dd033e17a2060c1af0bd202346c281af05c2368c16f859b1dd6518c0cf40bfa28e438c132906c811b02b405f4001811a000205fc0c1017e5392060c0c108de16e42ee81b308d203e43c082f9136a15ac8b980bf11c20b149c080c5052903064f580bf29ca367406d401b838a45cc6668cb3193201c44fc801a817f1aac14140a181424384132906a814309c41349028811311bc23480f88037006c5b6407988de27aa030c72305b21d0416f822880bf0c3c18c82ee809705e40c34033841a02fc1468200804300cc3ea85b1245e25140a480d7002a017c3c38c2b0e5a0eec01082cf14d229dc50b8a47297e1fe4334804a80bf16c491789450292005435086a707760b3c5348a7711fa017c26c94c3116e15cc8e483dd01da1f0a02fc0d7059e285c0a685b1245e29a42af801514ee1a545418a2f0ae62a7c24f844707f213ec2d283dd0e51016606887130e1e196c27840558e8a4b146c0404b923635cc2b9403d9942292c6548b65192227e457140338142030454f4005800a00f413f80c114590016028803d000a454c13f80550066440438180db229243c417f80a101820892019c05500a200f4002915304fe0aa41dd803303ea4ac402586ff2299015602885cf007a03ec028803d04fe0ab488080db21e219dc46b914c809709fc122825104723c9485089d320b500f602882b9220209fc4a285b100963dc40718f25007a005491792d4807b01540258f711fe606bc01e85d50b62251415c910101c63c9401c803d000a454c13f8e8d1d2246340ac86370c9a19248a690a106b61a4c11c86f701122064203842d11124504309866280ab16c415c910100963dc47f9803d01c63c944a294af0225012e02581dd1fe5012e01e800522a612442d882b92202034413f8e8d1d220a4414b89eb21420254a20822d2856012c79282371fe617540d790b100c21924392918d1296201c36c86ff0c1a4554636914c807b0ae4880914901ce03a47b88f2500a225142a4403b928a0712002c27f00760164002403b84fe03f401e803b220100f602f8dce8077017c8a486eb007a09fc5134005a202017c8a480050d7609fc07380e9055e01047b88f251fe6025440f80552976)) (q (ReplayFast.packedGroup 6 0x26220d3c00d13190696006898481b7003406d419f801a32820cec00d16c9065e0068ca6832700345254191801a32d20c5c00d195d06260068cb2830f003465c4183801a2b920c0c00d18a105e60068b6682db0034658416b801a2b9a0b4c00d197d059e0068cb682bb00346674159801a33020abc00d19a505560068caa829f00345714149801a2bb20a1c00d15dd05060068c56827f0034569413d801a264a09dc00d16dd04e60068b6a826b00345b6412f801a2da2095c00d16ad04960068b70823700345524117801a0d32089c00d074d04060068cd481fb003466640f5801a3342076c00d199503ae0068c5a81b3003462c40d5801a3152015c02b0006348a015c02b09b20354310801501b21ada015c00d09b2035437c84e5019e008401584d301161c1c00a92670ad64eb440f84f7096e247c1678ae300e2009614a80251041036627c92dc81ab000c9b4407b88e6003403d80151b0a0dca05cc00d06e501ee8da80b908e6000c00a89eb013201ec90140b9801a11cc05c91b50a42036c05c91b508e61484085880e8173003423384710192167205bc00d024902d600687870e5a241c5d540b38b0a165c3c54097a43e035a045c08b0122035405a8cff18d202cc04b894515fa02dc6818369243e02e205bc0b3012e03540488cff01d6340a045c0b5016e022c04880d519fd022e00a80d5128a2bf40d180b51a060d043d88d050eda4724615808b0056136406c836f081a030427282df05021ce2045c01501aa338c075921f14d202d415787b11a0a30ac3b681a30b92022c18a83810e120dec1d7836d1c9e08447e540eb81aa02d45bd80d703ce21aa059c0b30169039e167803a81ab02d407380d5059e19ca073c0b7016903563d480b481a7172429440b5801a0ce400680d51922039c045894515c202d45b180d3149203ac64e80ed0ec61db4627819b0a4e169428e8c9481db003405a8b6301aa3244073808b01a629241258447017603ac64e8c9f0ba2215c3ee85b10f16472434a845d01de117c1ed82a70b4a018c5188c9481d7003464d8799193d034e006921f01a5039e0068c9f01ce0b2464e40e7801a327c4a28ae1016a2d8c0738c4f03361d9c980838d0ff2034c0068c9f01aa32444a28ae1016a2d8c0a685c70b621364a618c9b0bae32543a38533032e3ce2073c00d1662251405a85b10eda1e2c07380eb09b213949d680a881d7003406940e7a40a1db42d8878b01aa036634086290da21aca048c00d01210356006801501a502d600680b501ae034e0488c98818f55f406c8e1501a604d205bc09701671ef43d58d02812f33e40068c970f4a33d2045cce9001a324c3d28cea80ff43f4780841321f501ee006876d06e5017e61c8629106a5072019c05f06320c3c0194079969a27aa036cf8723f2047446e406993d63c0402680b300f60b440d98f8723f20bf460a405b85d20a2c17382db220a42b48768f87023a0a92023c945029e2c12011c14d244d0066a72800d80d2011c0068023015a006402d4069801a07c402380b68097039c0b5808a808f0554006403380c60bc2006c069004601b49b089bb00da011c0348023009600cc006936103da0f1c03c80190f8a06ac489806f06ad01e6036804700d2008c02581b3036a00cc006805126c207b41e183c7041a01e43be8255068a0d5c2988913055601bc12d807f0022148478482df11c2152409f8ba909c2271c3b7813a80ff01bc0d186a908e611a423780f50c0204ac2e986cf0fe60a8c3f180ea80f301b402380690046026402581b526c2068c00681ed03b60f0c1e3820d025e244c10f854500f21aa4239846f0c1234f44fc8cf7138e221446c82d5238501e6034806d00464d840258033001a076c10f85451ad60f0c1e393f9071e0d14298405b9856016a036c069001a008ca31805a80d307d4025c0470096045c02592370019012e025805b016e012e02388d1256227148788945134614bc02585b10b9200cc00a80190cda00440d1942903f1012e01980d5073a031a023c04b008e0b84025801900660004034805a808f00cc0258069001a0f1c00c84750b7e268403c800103ea076c0d7802323fe011c076806c80d300cc0258019001a1a8c3548015004616ec0d18069078e0f0c03c85bf2a22025c23486010ede174c5844069809600340198069078217a2034c019002a008c2dd92a905ba0d9a025c00d00660c444f5400d809601a40258023001a30aa025c1f5001a00cc734946504ea081a006c31b001a00cc00c800100d1003600c80330b020f340d9800d0b9226d4177852f0095003600c846f0b020f2c13c8277268a0f348ea93510066076c0d780690f4e1db40e1854500da003412a84b1017636cc8f040698202016a02ec4a901ce254c129808a806701740fa8033035a016a019c11b01fa008c0d1805d03da076c8da81ad041224dc0da806902260f1c17382db06ce536402087c7238a4c8c387860917520a444ad81390066062403f8b3f0a8a30147bc850a8273087c2a281930a162a4c6a88d3d055602ec0ce412f9ace15145d0406981fa01a208dc2e9022703f4080d351004503f60fa805c816f2e9c011405d8f8e17bc02e94dd169a27042dd83cd05ce4aa202ec05d128a01741a58069079901761c18113079a0174034c397004501761c18113079a040402e87c70c62) (q (ReplayFast.packedGroup 6 0x1acc0d080570c821c74157801a805b00841f580510023025400a802b01ae150406f40098042001400480110076081c87d808b000e001400890ff20663c04066846f0d6a09ec3598629220a00b4058803f0c223e1a016c00508de1ad413d86b30c5244143ba801121fe008404a82d103661d5c4718f86802311bc310870500171acc13d86b48013001423780410c5a02c406480090e0a1acc0ff83be80130014064846f008202c431680210076081c727808b077e001e2748050800b04340038011238a00b401782070116002c002800929b9002e0168011238a00bc103808b000e0434004881e800b00b40178011238a081c0458007001200b4856808101263c04026810d00420b44102802f21f6004400291c521fe15040d98055001600c402e87c700b617b4228822a806300b4780804d215a00bc87d80310022471410390ff00d201f401a9009023a0b6c876400b9e0243ec01883d321fe1f443e9800b108601b439a402fa36a0042016c011238a001c08680210076027c23583090102038c06a4005805a0044017804f236a43fc8408005137e05f2027d1c5002100be002817d0022001c086802101c6020404f91c5007500b60088007021a008418494dd08aa471401d8194802304340108005035627ac00882b3055609b40718f5505220c1408f401193d606ac1db8521000e0434010802d009e191c008802f040201cc144854301160b449cb831700ca1d42008c10d13d600b403f8f87009e191c003830921f606ac01080050862022c0388061002205dc0b991f90a3e34544d740618c8e4082017c10d0a420edc4f5802d00fe3e1c02781ab206600bc003830900423604030880910161fa4424809d00ee43b4aa180710116109403540778c8e00840f4869102a601da04ecf8721f60014008817702e647e468a882680ff00840d9807785120b42035c0052066186401790fb076e14847c380611012202c3f4884907be01dc22a854100d501de00290330c3200bc4bc9009025a2462035c2b5292d018600295272065013e00289eb005a0a2c8818007021a0c248198619035600bc10386c7019a3182016c007021a27ac184802d0116081c0d59081009e0274010800500c206cc1688291051a034a030c021011601c47c39033005e27ac00295291006202445e87e90266550c8fc90ed0c461c8c2299443220500b60d59081009e027400290330c3200bc003810d13d60c2487d8099080e00b4058803f1f0e01ac28b83e102e654a448c8803101625e445e87f50fae0b7c03e90ed025201841a782cb0bce0872035c0052066186401788491016084a016c0070013137c0284007821a00841f58007001206cc002806b035627ac07482911f0e40cc8818289005a186404e90811bc2510a035d1c5236a03fa004cec301d23f2a003c007080e043401083eb000a43f479080090556098c866829122960a2484e95191032222430791c5228d001e086802107d6001404581a100ae0aac13180071e424334035829122960a24146867d213a1b0489a4007800a043402b826300420aac0d083eb01d212ac6c68d8f0356035477a8ec305223c9c144828d0cfa3ba478e8e2f115e1f2400383011e1a47140a9846701fd015e01081a107d643f403f8f01098201dc038807b038a251402b41a18566130c87e410d821a3efc02841979c4e01420becf0104c63bd2086c051032e13ac04580ad021a082c0be4197a38a05f2024d2d30091064e6c68e83082e3a1a0c4d27300a103f66ce805081a7440c87c867d0dba1b02055c0c91af500ee15982af01c203fc05581a9007636346c780d308da11bc00281ab04c63bd40c9805103ee251426f9285026a0714045818913f203f20c9c09903420722069cd8d01aa034c02840d5800a06ac13194dd1de9034e35a827b01a61acc8ea862d004902ae15780e101fe00ec0288f1f002a00ac27480d70a82022ca2082d11d6614440f581bb07ba02ec0c5403b856602ac02880d502ba45cc045807100750576070854125f616c44a2803f038a0f640389441295e022a06ac0ab00a2038c15982af01fe12741688dad1ed63dbc2ea8417011645cc93c843f032e06241fb94d7088e25140ee8863038a04d442c89b926fe0354069815c8157038c15780e101fe02ac2a08051005613a44a280d7011635cca20807103263dac1ee816a8417473c7618ff1082e3fb2103c4351e01080e1018dd318fd080e3d294ce82ff14e427e888a80cb045c032817f0e3e29b2100c20104063c041239032840709341208ed884033c44822824321dd056e00b809502b507f611f86b283cb18ac239866103ca1aca0fccfef1fda10447f841a18342068ca6941cd9e4e450c20b914e81ff10f407f808a82b7056c0e64115a74e19da010c1150b9e008404880fa83ef0e8c29641f5a4da022a0f8c0031ccd064e0c98071029d07be08389ea8137251405b400d801a026a01ec00d0079006e006801a82a300340a840a9801a02a2091c00d024505860068160818b003406241ed801a0cfa0f5c00d05f5079e006834883c700341aa41db801a0a620e9c00d04b1072e006823c8387003437641c1801a4e020dfc00d119d06f60068384822b003408a4111801a04420ddc00d1e6902160068084836f0034a3341b5801a07da0d8c00d123d06b60068c828193003406441a9801a) (ReplayFast.packedGroup 6 0x1f94078402781ae008401580152576022c022881d0ac651b401e8051059e009c5c88a07009e2e2a013c051059e00f40228015257620742b1946d011600844a2802b004e015c0268b1a804f0084a36808b1a6e2c446a483dd00e20da47628c7707ce009a028c03d008a005495d881d0ac651b42a692b1093a022c06b8021128a00ac028805903b655d40c540598042016402b816a80b35344432885107f227e48de816880a3022c010812f0376013c0bc403da576035c4a2802b002a00f2022c8d1008900f601e82cf02e1011602292bb002a4cbc04580d7128a00ac028805900b6015c4568b0480b72c3c3d88b0c80b32bfc58b405780420f74027c5a50a46013a028c08b0042053c0e1816b030605241d088ee809f000c7e740458042035c95d808b008a0b3c0278051005601c45c588a51721014600a88ab1701013e02280150056008495d808b0abe4ac424e814d009e014405d89f900b62f9a028cd0f0f623432027c045059e0054015802101ae4aec0458071265e25140278df707ba0f9ca158f4b0176352401080bb059e00ac3d88d4a809f00ac0268d171a65013695d808b13f20fe40f089b9024e53f463d4045802a00ac01080d72576022c2af8071265e251401e81c3008a01340c589f902d1013695d894501ae00ac00a803d0116008403892b1093a37dc1ee83e728563fb47a580bb03221cbc4b64045811605e409781bb010a1222019cecf273a3f5a00cc113037a03da003c0b90032001c782876d022216f490285fb1856068c39686290d2a1a8470c837f03c600cc0108db1011619ac06486a1259e013426a921b0a5e0114aa087c50e122682026c66b07fa54dc21c80390a5e1342019c5bd185617ec902876d0006076403192a90cf20414054402780ea48ca003c0b9003201742de8a7900ae069433f887b004e001c200950e800f02e402e81b7003228bc0f18027000e044402b81a503b204e40cd81ad0b7a29e433f887b01da1d9c0b689ad0ff2029412e94ff0019009e019801f001e018402e805700a202e400c85bd14f2069433f887b0bf22d34053800312960034027802700b2075c38281b5042a170c08b804c8067018402e8057017200642de8a79034a19fc43d85f904ba01942a0872701620fb402080031296003401981d7022e063a032c0b9003229e4036406180ba015c02880b9003216f453c81a50cfe025412e806d004202e400c85410e4e207c06f81470006075c012816100de06d2028c0b9003201740db85bd14f2015c0d2867f10f603b43b385c5145e078c27d84330d9a100408885a500c204e40cd8065012a02e402e81b70b7a006451781e309f6015c07685c50ece29e40d2867f10f61b3420084330222169403081390336019497d8019017201740db85bd14f2015c0d2867f145e078c27d80ed0b8a1d9c43d86cd080210cc08885a500c204e40cd8065103e006405c805d036e16f451781e309f6015c07685c50ece29e40d2867f10f61b3420084330222169403081390336019412e803900a1019605c801924a6126c0f68445266e0462028c05700ba018409c81ad00320144001802501ee048c0898293068e085c0da823b0e71018605c801900ba16f453c8057034a19fc43d84010d9a10cc01080c712c2058412e80b10072010406e92530936126404580b300e21c2401240578172017400c8a2f03c629e42de806500ae1e8c33f887b00d206fc219811100c202e400c85bd14f219fc43d81d91166079c065856080d302e400c805d0b7a29e403280570cfe21ec2fc8a2f03c601a408894bd0116196c3c780e480d302e400c805d0b7a29e403280570cfe01ca032c0b900ba06dc00c8a2f03c629e42de81a70cfe21ec2fc8065032201a401084af269a223c42c806b022201ce5a6806d815e0854000406b895e167c00c844708b6117c1ee86950116196c072406982021d9c00c81a7017228bc0f181d9000e04ec088819b083d019605c801900ba16f453c81a70cfe21ec51781e308661004088950f00c31b342a7859f004212ec4f4888f10b20464a81808b016a0f7434a85de80bb01441b8820280b7372c430816e80af04f43d181a480a71e64075404f8ba64622019c9eb053e00cc150404d82ca077c4ac84ad1dc100ee48a89eb0132020c06489eb0a4216c40af825b0366251401d804d0356013c0a8802b002a2e64991813100860d943b7851b05de1d14311870f0516045c02980b6809f03244f5852102be06cc4a282f903960bda026c03b13d61f144a29173011d00ee026803b017101367f289ea807707cc48a40359df209a4476915a80633cec209915c805b10642088f3104d23bda003c6ab00f6139c1eb9254800b001c016800501b60014001800502160454028402d800a03fc004c10f01b5001e00280db0086001c0cb80fd07dd001e002810f044e1ae40284005800a002463784fd0c560a6c2398043001600c40e78035000e07ec0cb802c800f00140048007053500d631583950a7e0ffc210844c8063001400484730c56002c0c4829a801301440028009006200bc31080ff0c5a198413d916d014a03842e785c91c4e50ec26d808b01f61b5c0c98207039a35ec37291d5281100c60b18008805f02b40fe86608013002407f802d800a1884010802d00a217244a285b12562175c0d7852f0ad247fc419808b295a)))) (q (q (ReplayFast.packedGroup 5 0xb5c01b861f1ba251d41178da9030a045a008c00b001e00043e286ab03810036005800f00021f1435581c10016003c000809923aa068c3e28469009a004c263847308de0024055817f0022022a000c00d29b2000200cc945000d00462ca85931caa3964208848c801b003c0058541000e251494a400b80220024026800b0f1627ac04c80128017001c008800d000a003c0108009009a006c00f89df004a00042a0872728ae251c00589450c52009c00c80c50122121c00e815d03661b5c192829e804f0f640ee9585007e14dc0ad8028803f001c006804d0eda1e24314801e80370034107401180220264a6c808280230824006800f00420104008862d001611bc239808d004e022c003809103a206640e280c11572006c038802d005e0abc3d285791a81009e018843c803f02240054011801a0014004878705da0ba404880550332012c0e2400d8012013400680d10f161e1c3b5876d0ed201e431891c501c9003600380c90d421a9c355800f24e600aca9d801106fe009c06b8945035e00343b68e93038e026c08b81d31b0d00368ea800c801f003c00f40318c4e085200fc009003e0df40268fdd003f007c002827b015a00c4359862b0c425364004803501160c84027826b009100d600f8009015a00d42d58463002648cca6c88c5026d012675e84171f41007e2d5803508c648cc009827b015a00c4359862b0c4253640048109017a028c00f808b03f2012402784111f9e09ac7d0404f9f4a09ac7e940499f4609ac7e84035a9b200242f44031a482001a017cb9b0f4a04d2016cc891ade2e7c1b480f4801f07cc003400980120264007802d08de020a016c00f00120264009808308d203e4003400f80120264041800903e2052c8ea4009801e002406d8003020e02b4016827b044207f40f2862d006900b606d80ad020e0024007817b005a00c40174035800a02fc21e808b1df209940ea40318092022c8e78035000900be871915f04d2451a016d1c502f5007e06784d700a1003e06d804f093a000c02b800f28ae007c343810b0b5609e4009825d04e609d491991c30242182c0618067149d007e00f800f009e022c01686210c56041c002802f0062104c834826521bd00c61838004805f1944002402d801e000c017401fa9b2003e02b804f0116003c01691cf238a041c00f402d811607bc0028175082610640c688a70141007e002802d100200c4209826921bd003e13c80570006013c041820d093a003c00f808703e616aa02bcd9d000d01268e28049087901461fd804d22ee12540819304809f001c24e92a2809b16bc0034045859e001a01ec0bb29a2491c28688690762) (q (ReplayFast.packedGroup 4 0x92005c015000e16c400488d1256212742ed854d0002004c005852f128a00443bd8375005a06e40a2801b002e025400e803300420bb401d400b802a001c0138011001605540ac815702ce1d649c34013802a001c2d885db0a5e009c2e48011055e3f2c1b883af077200bc7e68fc905ce00642f44011800e0044009801e801700a400540098012002a009c013001500d6022800a8063025c005401997320062017d4fd003100b60d18018802b001c00a800a805711ac02183f1001a18bc73640298056059c4a280970286491c09240278056002a012c039003a005c00d40218002032402f40038006002a00fd2b1000d004600880068033001c00f802501b2050400585bd0032025c0158009025606044fc8020804b006400385b10016025c00a802b059e2d840d88c77001200f4010c01300224ac2004c00903e9007e003801f00160b3c461401f80a6050200cc019000e007c09f80e715bd007e09f87bb15b50076070883c80370384058401389de0082008c1f30041003e2d28522801b101c1f7400b80020542004c4e9011500060058009000200e4026878b0f0e1dac3b68dc100f10006005800f004200240268001041a1f1404c91d50d0e1ab4237847308d2004c0d1800d2976004426680c90c0235ec32386411256385c6d28df11cca) (ReplayFast.packedGroup 3 0x14038855f0032006c0bc819d114a16a409794c507c9006e00a8019000e16c40048011000a01c40188027003607ac0cf8c190956161c1fc87dd0afa227a00dc011000e16c4004800500e2004c0038019004e061c3cc81908033001c2d88009002200140188027006a1ec45d18d49001701c40054017805628c2005c4ab0b0e0fe4005857d1b3d002e038886510d21fc43f28023077a03ca002c0030366001c2d88009128a00c40138011000a002a009d4d124d24c4a005c015029e046c0c185a929a2218c42c94df07b60f74518816a800b001c3ba89450eed000e00385b1001225140088013000a000c0054013802a))) (q (ReplayFast.packedGroup 2 0x240088001008e002c0aa4017802a001400385b10012251401880170032067401a8b8480330044452807100022aba00bc0030366001c2d88009001a28c40188017006a2e42006c015008600341f8862f23d5005e00181b3000e16c40048031025e005c9064005802a000c0d980070b62002401880270022) (q (ReplayFast.packedGroup 1 0xd46a54003800606cc00385b1001200345188005128a004425580170176002c00994d100e221a43f280ef001e000458c400b802a005c00280070b62) (ReplayFast.packedGroup 0 0x488003000e0014013800102ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34868 : (runProg 6 (evenMask 217) (s34868,get4 s34868 0) p34868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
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
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h64 h70 h78 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R Z7384 u16 16),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4749,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5408 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z6318,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3724,(R Z7503 u94 94),Z176⟩,⟨(R u87 Z1182 87),Z4887,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,Z5745,Z2012,Z2012⟩,⟨(R u113 Z2708 113),(R Z6572 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z4056,(R Z7656 u94 94),Z386⟩,⟨Z1371,Z5032,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5814 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R Z6820 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z605,Z4564,Z605,Z605⟩,⟨Z1576,(R Z5289 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2313 109),Z5980,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3189,Z7215,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7411,(R u65 Z29 65)⟩,⟨(R Z962 u23 23),(R Z4792 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,Z5667,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6372,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R Z7535 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1198 87),(R Z4903 u127 127),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,Z5761,Z2051,Z2051⟩,⟨Z2762,Z6638,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z4216,(R Z7737 u94 94),(R u65 Z440 65)⟩,⟨Z1404,Z5049,Z1404,Z1404⟩,⟨(R u43 Z2211 43),Z5830,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2924 113),(R Z6850 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4616,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1609 87),(R Z5310 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3269 64),(R Z7300 u16 16),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,Z7432,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4855,Z1000,Z1000⟩,⟨Z1888,(R Z5701 u127 127),Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3848,Z7589,Z328⟩,⟨(R u87 Z1237 87),(R Z4947 u84 84),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨(R Z2809 u23 23),(R Z6767 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4288 u84 84),(R Z7778 u94 94),(R u90 Z499 90)⟩,⟨Z1432,(R Z5204 u84 84),Z1432,Z1432⟩,⟨(R u107 Z2236 107),(R Z5847 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2990 90),Z7041,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,(R Z5374 u84 84),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6188,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3290 64),(R Z7326 u16 16),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7462,(R u65 Z127 65)⟩,⟨(R u22 Z1097 22),Z4871,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1968 u6 6),Z5720,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2650,Z6478,Z2650,Z2650⟩⟩,⟨⟨Z353,Z3976,Z7614,Z353⟩,⟨(R u90 Z1341 90),Z5012,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2087,(R Z5793 u124 124),Z2087,Z2087⟩,⟨(R u64 Z2845 64),Z6788,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4520,Z7844,(R u107 Z557 107)⟩,⟨Z1507,(R Z5267 u127 127),Z1507,Z1507⟩,⟨(R u43 Z2252 43),(R Z5863 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3076,Z7111,Z3076,Z3076⟩⟩,⟨⟨Z809,(R Z4722 u124 124),Z809,Z809⟩,⟨Z1755,(R Z5390 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z6276 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3394,(R (R Z7353 u16 16) u94 94),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R Z7390 u16 16),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4774,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,(R (R Z5412 u84 84) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2520 113),Z6332,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z189,Z3741,Z7507,Z189⟩,⟨(R u87 Z1186 87),(R Z4891 u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,(R Z5749 u127 127),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z6584 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4092,Z7667,(R u70 Z392 70)⟩,⟨Z1385,Z5036,Z1385,Z1385⟩,⟨Z2175,Z5818,Z2175,Z2175⟩,⟨Z2882,Z6825,Z2882,Z2882⟩⟩,⟨⟨Z610,Z4574,Z610,Z610⟩,⟨Z1584,Z5294,Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z5992,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7234,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,Z7416,(R u65 Z34 65)⟩,⟨Z982,(R (R Z4796 u84 84) u124 124),Z982,Z982⟩,⟨Z1873,Z5676,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3811,Z7557,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u22 Z1212 22),Z4930,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2055,(R Z5765 u124 124),Z2055,Z2055⟩,⟨Z2772,Z6694,Z2772,Z2772⟩⟩,⟨⟨Z463,Z4232,Z7744,Z463⟩,⟨Z1410,(R Z5053 u127 127),Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z5834 u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R Z6854 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4636,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,(R Z5353 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3273 64),(R Z7304 u16 16),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,Z7446,(R u65 Z71 65)⟩,⟨Z1004,Z4859,Z1004,Z1004⟩,⟨(R u45 Z1904 45),(R Z5705 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2612 113),Z6442,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3860,(R Z7597 u94 94),(R u87 Z332 87)⟩,⟨(R Z1278 u26 26),(R (R Z4951 u84 84) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2073,Z5781,Z2073,Z2073⟩,⟨Z2816,(R Z6774 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4300 u84 84),(R Z7783 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1445,Z5247,Z1445,Z1445⟩,⟨(R u107 Z2240 107),(R (R Z5851 u124 124) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),(R Z7060 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z756,(R Z4690 u127 127),Z756,Z756⟩,⟨(R Z1672 u94 94),(R Z5378 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,(R Z7333 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7469,Z141⟩,⟨(R u22 Z1104 22),(R Z4875 u127 127),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u70 Z1979 70),(R Z5724 u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2654,Z6488,Z2654,Z2654⟩⟩,⟨⟨Z372,Z4010,Z7625,Z372⟩,⟨(R u90 Z1348 90),Z5016,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2092,(R Z5799 u124 124),Z2092,Z2092⟩,⟨(R u64 Z2849 64),(R Z6797 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z567,Z4532,Z567,Z567⟩,⟨(R Z1514 u94 94),Z5271,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z5867 u124 124) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3137 109),Z7133,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z813,(R Z4730 u127 127),Z813,Z813⟩,⟨Z1772,(R Z5395 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2499 49),(R Z6288 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3417,(R Z7360 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7401,(R u65 Z21 65)⟩,⟨Z883,Z4780,Z883,Z883⟩,⟨Z1849,(R (R (R Z5416 u84 84) u124 124) u127 127),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6340,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3760,(R Z7522 u94 94),(R Z193 u84 84)⟩,⟨(R u87 Z1190 87),(R Z4895 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z5753,Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z6588 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z396,Z4108,Z7683,Z396⟩,⟨Z1392,(R Z5041 u127 127),Z1392,Z1392⟩,⟨Z2179,(R Z5822 u127 127),Z2179,Z2179⟩,⟨Z2889,(R Z6839 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z614,Z4584,Z614,Z614⟩,⟨(R Z1594 u23 23),(R Z5302 u127 127),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2322 109),Z6000,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3213 64),(R Z7260 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7424,(R u1 Z39 1)⟩,⟨Z992,Z4839,Z992,Z992⟩,⟨Z1880,(R Z5686 u127 127),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R Z6416 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3823,Z7571,(R (R u70 Z296 70) u86 86)⟩,⟨(R u22 Z1216 22),(R Z4936 u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2059,Z5769,Z2059,Z2059⟩,⟨(R Z2782 u86 86),Z6736,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4244 u124 124),Z7764,(R (R Z484 u14 14) u26 26)⟩,⟨Z1418,(R Z5196 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z5839,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2968 u26 26),Z6865,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4648 u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1630,(R (R Z5360 u84 84) u124 124),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6140,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3277 64),(R Z7315 u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,Z7450,(R u1 Z100 1)⟩,⟨Z1008,Z4863,Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z5710,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R Z6460 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3868,(R Z7601 u94 94),(R u87 Z340 87)⟩,⟨(R u90 Z1284 90),(R Z5001 u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2079,(R Z5785 u127 127),Z2079,Z2079⟩,⟨(R u87 Z2823 87),Z6779,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4312 u84 84) u127 127),(R Z7789 u94 94),(R u43 Z531 43)⟩,⟨Z1467,Z5254,Z1467,Z1467⟩,⟨(R u43 Z2244 43),Z5855,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7066 u16 16),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z5382 u84 84),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u64 Z2449 64),(R Z6246 u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3351,(R Z7337 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3708,Z7479,Z159⟩,⟨(R u22 Z1113 22),Z4879,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1987 70),Z5734,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6534 u94 94),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4022,Z7646,(R Z378 u16 16)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5020 u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2097,(R Z5806 u127 127),Z2097,Z2097⟩,⟨(R u64 Z2854 64),Z6806,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4542 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u22 Z1521 22),Z5275,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2297 45),(R Z5871 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3151 109),(R Z7141 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z817 78),Z4741,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1780,(R Z5399 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6302,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R (R Z7365 u16 16) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,Z7405,(R u65 Z25 65)⟩,⟨(R Z957 u23 23),(R Z4788 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1856,Z5659,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z6356,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3769,(R Z7531 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1194 87),Z4899,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,Z5757,Z2047,Z2047⟩,⟨(R u22 Z2749 22),Z6608,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z404,(R Z4118 u127 127),(R Z7733 u94 94),Z404⟩,⟨Z1397,Z5045,Z1397,Z1397⟩,⟨Z2202,Z5826,Z2202,Z2202⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨Z618,Z4596,Z618,Z618⟩,⟨Z1601,(R Z5306 u127 127),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3265 64),(R Z7295 u16 16),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,Z7428,(R u70 (R u65 Z62 65) 70)⟩,⟨Z996,(R Z4848 u127 127),Z996,Z996⟩,⟨Z1884,Z5694,Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z3842,Z7576,Z305⟩,⟨Z1221,(R Z4943 u84 84),Z1221,Z1221⟩,⟨Z2063,(R Z5773 u127 127),Z2063,Z2063⟩,⟨(R Z2786 u86 86),(R Z6755 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4278 u84 84),(R Z7772 u94 94),(R u78 Z492 78)⟩,⟨Z1422,(R Z5200 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z5843,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,Z6872,Z2978,Z2978⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4664 u124 124),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u64 Z1638 64),(R Z5368 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 Z2363 109),Z6156,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3281 64),(R Z7322 u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7456 u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1082 87),(R Z4867 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1964,Z5715,Z1964,Z1964⟩,⟨Z2646,Z6470,Z2646,Z2646⟩⟩,⟨⟨Z344,Z3882,Z7608,Z344⟩,⟨Z1306,Z5008,Z1306,Z1306⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨Z2840,(R Z6784 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z548 107),Z4500,Z7808,(R u107 Z548 107)⟩,⟨Z1471,Z5259,Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R Z5859 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3065 64),(R Z7086 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4712 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R (R Z6258 u16 16) u94 94),Z2483,Z2483⟩,⟨Z3359,(R (R Z7344 u16 16) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7490,Z163⟩,⟨(R u87 Z1178 87),Z4883,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨(R (R Z2680 u84 84) u124 124),Z6546,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4038 u124 124),(R Z7652 u94 94),(R u70 Z382 70)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5026 u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2101,(R Z5810 u127 127),Z2101,Z2101⟩,⟨Z2867,Z6812,Z2867,Z2867⟩⟩,⟨⟨Z596,(R Z4552 u127 127),Z596,Z596⟩,⟨(R (R Z1542 u14 14) u26 26),Z5283,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),Z5970,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3169 64),(R (R Z7179 u16 16) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z821,Z4745,Z821,Z821⟩,⟨(R u43 Z1789 43),(R Z5404 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6313 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R Z7373 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7385 u16 16),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4750 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5409 u84 84) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6320,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3733,Z7504,Z182⟩,⟨(R u87 Z1183 87),(R Z4888 u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2015,(R Z5746 u127 127),Z2015,Z2015⟩,⟨(R u113 Z2712 113),(R Z6574 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z387,Z4080,(R Z7657 u94 94),Z387⟩,⟨Z1377,(R Z5033 u124 124),Z1377,Z1377⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5815 u124 124) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,Z6821,Z2876,Z2876⟩⟩,⟨⟨Z607,Z4568,Z607,Z607⟩,⟨Z1578,Z5290,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z5981,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3201,(R Z7218 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7413,(R u65 Z30 65)⟩,⟨(R u87 Z979 87),(R Z4793 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1866,Z5668,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R Z7536 u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),(R Z4921 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨Z2763,Z6664,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z449 65),Z4220,(R Z7738 u94 94),(R u65 Z449 65)⟩,⟨Z1407,(R Z5050 u127 127),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R Z5831 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z6851 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4618 u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z5311 u124 124) u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3270 64),(R Z7301 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R Z7435 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,(R Z4856 u124 124),Z1001,Z1001⟩,⟨Z1889,(R Z5702 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3854,Z7592,(R u87 Z329 87)⟩,⟨Z1247,(R Z4948 u84 84),Z1247,Z1247⟩,⟨Z2068,(R Z5778 u127 127),Z2068,Z2068⟩,⟨(R Z2810 u23 23),(R (R Z6770 u16 16) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4290 u84 84),(R Z7779 u94 94),(R u90 Z501 90)⟩,⟨Z1433,(R (R Z5205 u84 84) u124 124),Z1433,Z1433⟩,⟨(R u107 Z2237 107),Z5848,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2991 90),(R Z7044 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4680,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1657,(R Z5375 u84 84),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6198 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3317,(R Z7327 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z7463,(R u65 Z128 65)⟩,⟨(R u22 Z1099 22),Z4872,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1969 u6 6),Z5721,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2651,Z6480,Z2651,Z2651⟩⟩,⟨⟨Z359,Z3984,Z7618,Z359⟩,⟨(R u90 Z1342 90),Z5013,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2089,(R Z5795 u127 127),Z2089,Z2089⟩,⟨Z2846,Z6789,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),Z4524,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z5268,Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z5864,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,Z7116,Z3105,Z3105⟩⟩,⟨⟨Z810,(R Z4724 u124 124),Z810,Z810⟩,⟨Z1756,(R Z5392 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z6278 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,(R Z7354 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7392 u16 16),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4775,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,(R Z5413 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6334,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3756,Z7508,(R Z190 u84 84)⟩,⟨(R u87 Z1187 87),Z4892,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,(R Z5750 u124 124),Z2021,Z2021⟩,⟨(R u113 Z2719 113),(R Z6585 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z393 70),Z4096,Z7670,(R u70 Z393 70)⟩,⟨Z1387,Z5038,Z1387,Z1387⟩,⟨Z2176,Z5819,Z2176,Z2176⟩,⟨Z2885,Z6826,Z2885,Z2885⟩⟩,⟨⟨Z611,Z4576,Z611,Z611⟩,⟨Z1585,(R Z5297 u127 127),Z1585,Z1585⟩,⟨(R u109 Z2319 109),(R Z5993 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7235,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z7417,Z35⟩,⟨(R Z986 u84 84),(R Z4797 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1875,(R Z5679 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3818,Z7568,(R u70 Z286 70)⟩,⟨(R u22 Z1213 22),Z4933,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2056,Z5766,Z2056,Z2056⟩,⟨Z2774,Z6696,Z2774,Z2774⟩⟩,⟨⟨Z474,Z4236,Z7755,Z474⟩,⟨Z1411,(R Z5054 u124 124),Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R Z5835 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z663 109),(R Z4640 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1626,(R Z5354 u84 84),Z1626,Z1626⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3274 64),(R Z7305 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7447,Z88⟩,⟨Z1005,Z4860,Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R Z5706 u124 124) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z333,Z3861,(R Z7598 u94 94),Z333⟩,⟨(R Z1279 u26 26),Z4992,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,(R Z5782 u127 127),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R Z6775 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z512,(R (R Z4302 u84 84) u124 124),(R Z7784 u94 94),Z512⟩,⟨(R u90 Z1451 90),Z5248,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2241 107),(R Z5852 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z7061 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z767,Z4694,Z767,Z767⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R Z5379 u84 84) u124 124),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3324,(R (R Z7334 u16 16) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z148,Z3691,Z7470,Z148⟩,⟨(R u22 Z1106 22),Z4876,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u70 Z1982 70),Z5728,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2660,(R Z6498 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4012,Z7628,(R (R Z374 u6 6) u16 16)⟩,⟨(R u90 Z1349 90),Z5017,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2093,(R Z5801 u127 127),Z2093,Z2093⟩,⟨Z2850,Z6800,Z2850,Z2850⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R Z1515 u94 94),Z5272,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2275 107),(R Z5868 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3139 109),(R Z7138 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4732 u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1774,(R (R Z5396 u84 84) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6296,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,(R (R Z7362 u16 16) u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R Z7402 u94 94),(R u65 Z22 65)⟩,⟨(R Z907 u26 26),(R Z4781 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1850,(R (R Z5417 u84 84) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2525 49),Z6350,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,Z7525,(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),Z4896,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z5754,Z2043,Z2043⟩,⟨Z2731,(R Z6592 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z397,(R Z4110 u124 124),(R Z7700 u94 94),Z397⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨Z2195,Z5823,Z2195,Z2195⟩,⟨(R Z2890 u128 128),Z6840,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z615,(R Z4586 u127 127),Z615,Z615⟩,⟨(R Z1596 u23 23),Z5303,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3216 64),(R Z7261 u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R Z7425 u94 94),(R u1 Z43 1)⟩,⟨Z993,Z4844,Z993,Z993⟩,⟨Z1881,Z5688,Z1881,Z1881⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3825,Z7572,Z300⟩,⟨(R u22 Z1217 22),(R Z4940 u84 84),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2060,Z5770,Z2060,Z2060⟩,⟨(R Z2783 u86 86),(R Z6739 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4248,(R Z7769 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1419,(R Z5197 u84 84),Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R Z5840 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2970 u26 26),Z6869,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4652,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u64 Z1632 64),(R (R Z5362 u84 84) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 Z2360 109),Z6146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3278 64),(R Z7316 u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R Z7453 u94 94),(R u1 Z104 1)⟩,⟨Z1009,Z4864,Z1009,Z1009⟩,⟨Z1939,Z5712,Z1939,Z1939⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨Z341,Z3875,(R Z7603 u94 94),Z341⟩,⟨(R u90 Z1286 90),Z5002,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,(R Z5786 u124 124),Z2080,Z2080⟩,⟨(R u87 Z2829 87),Z6780,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4476,(R Z7791 u94 94),(R u107 Z542 107)⟩,⟨Z1468,Z5256,Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R Z5856 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3053 64),Z7069,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z775,(R Z4708 u127 127),Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6248 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3352,(R Z7338 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3710,Z7483,Z160⟩,⟨(R u87 Z1175 87),(R Z4880 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1988 70),(R Z5735 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2677 u84 84),(R Z6536 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4030,Z7647,(R (R Z379 u6 6) u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5023,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2098,Z5807,Z2098,Z2098⟩,⟨(R u64 Z2855 64),Z6808,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z589,(R Z4544 u124 124),Z589,Z589⟩,⟨Z1523,(R Z5276 u127 127),Z1523,Z1523⟩,⟨(R u45 Z2298 45),(R (R Z5872 u124 124) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3153 u127 127),(R Z7143 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u78 Z818 78),Z4742,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1781,(R (R Z5400 u84 84) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6304,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,(R (R Z7366 u16 16) u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z7406,(R u65 Z26 65)⟩,⟨(R Z958 u23 23),(R Z4789 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨(R u49 Z2530 49),Z6364,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3773,(R Z7532 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1195 87),(R Z4900 u127 127),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,(R Z5758 u124 124),Z2048,Z2048⟩,⟨(R u22 Z2750 22),Z6612,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z406,(R Z4120 u127 127),(R Z7734 u94 94),Z406⟩,⟨Z1398,(R Z5046 u127 127),Z1398,Z1398⟩,⟨Z2203,(R Z5827 u127 127),Z2203,Z2203⟩,⟨(R u49 Z2902 49),Z6844,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4600,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1603 87),(R Z5307 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z6108 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3266 64),(R Z7297 u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7429,(R u65 Z64 65)⟩,⟨Z997,Z4849,Z997,Z997⟩,⟨Z1885,Z5698,Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3843,Z7583,Z309⟩,⟨(R Z1226 u23 23),(R Z4944 u84 84),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2064,Z5774,Z2064,Z2064⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),(R Z4280 u84 84),(R Z7774 u94 94),(R u78 Z496 78)⟩,⟨Z1423,(R Z5201 u84 84),Z1423,Z1423⟩,⟨(R u107 Z2233 107),(R Z5844 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2979 90),Z6874,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R u64 Z1640 64),(R (R Z5370 u84 84) u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6160,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3282 64),(R (R Z7323 u16 16) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7457 u94 94),(R u65 Z118 65)⟩,⟨(R u87 Z1083 87),Z4868,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1965 u6 6),(R Z5716 u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2647,Z6472,Z2647,Z2647⟩⟩,⟨⟨(R u87 Z345 87),Z3885,Z7610,(R u87 Z345 87)⟩,⟨(R u90 Z1335 90),(R Z5009 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2084,Z5790,Z2084,Z2084⟩,⟨Z2841,Z6785,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z551 107),(R Z4504 u124 124),Z7819,(R u107 Z551 107)⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z5860 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3067,(R Z7098 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z806 78),Z4716,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1731,(R (R Z5387 u84 84) u124 124),Z1731,Z1731⟩,⟨(R Z2484 u128 128),(R (R Z6260 u16 16) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3382,(R Z7345 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z164,Z3718,(R Z7492 u94 94),Z164⟩,⟨(R u87 Z1179 87),Z4884,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1997,(R Z5740 u124 124),Z1997,Z1997⟩,⟨Z2681,Z6552,Z2681,Z2681⟩⟩,⟨⟨(R u70 Z383 70),(R Z4040 u124 124),(R Z7653 u94 94),(R u70 Z383 70)⟩,⟨Z1360,Z5027,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5811 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,Z6813,Z2869,Z2869⟩⟩,⟨⟨Z597,Z4556,Z597,Z597⟩,⟨Z1572,(R Z5284 u127 127),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z5972,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3171 64),Z7190,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z822,Z4746,Z822,Z822⟩,⟨(R u107 Z1815 107),(R (R Z5405 u84 84) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z6314 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R Z7378 u16 16),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z7388 u16 16),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4768 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5410 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6326,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3735,Z7505,Z185⟩,⟨(R u87 Z1184 87),Z4889,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R Z5747 u124 124),Z2017,Z2017⟩,⟨(R u113 Z2713 113),(R Z6580 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4082,(R Z7658 u94 94),(R u70 Z390 70)⟩,⟨Z1378,Z5034,Z1378,Z1378⟩,⟨Z2155,(R Z5816 u127 127),Z2155,Z2155⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨Z608,Z4570,Z608,Z608⟩,⟨Z1579,(R Z5291 u127 127),Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z5984,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),Z7223,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7414 u94 94),(R u65 Z31 65)⟩,⟨(R u87 Z980 87),(R Z4794 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,(R Z5669 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6402,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3799,(R Z7537 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1200 87),Z4927,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨Z2768,Z6674,Z2768,Z2768⟩⟩,⟨⟨Z455,Z4224,(R Z7739 u94 94),Z455⟩,⟨Z1408,(R Z5051 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z5832 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R Z6852 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4620 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1615 87),(R Z5312 u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),Z6122,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3271 64),(R Z7302 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7444 u94 94),(R u65 Z69 65)⟩,⟨Z1002,Z4857,Z1002,Z1002⟩,⟨Z1890,Z5703,Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z6438,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3858,Z7593,Z330⟩,⟨(R (R Z1253 u84 84) u86 86),(R (R Z4949 u84 84) u124 124),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2069,Z5779,Z2069,Z2069⟩,⟨(R Z2811 u23 23),(R Z6772 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4294 u84 84),(R Z7780 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),(R Z5206 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2238 107),(R Z5849 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u124 124),(R Z7053 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z750,(R Z4682 u124 124),Z750,Z750⟩,⟨Z1659,(R Z5376 u84 84),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3318,(R Z7328 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z7464,(R u65 Z130 65)⟩,⟨(R u22 Z1100 22),(R Z4873 u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u70 Z1973 70),(R Z5722 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2652,Z6482,Z2652,Z2652⟩⟩,⟨⟨Z360,Z4006,Z7619,Z360⟩,⟨(R u90 Z1343 90),Z5014,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2090,Z5797,Z2090,Z2090⟩,⟨Z2847,Z6794,Z2847,Z2847⟩⟩,⟨⟨Z559,Z4526,Z559,Z559⟩,⟨Z1510,Z5269,Z1510,Z1510⟩,⟨(R u107 Z2270 107),(R Z5865 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3115 45),(R Z7119 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z811,(R (R Z4726 u124 124) u127 127),Z811,Z811⟩,⟨Z1768,(R Z5393 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R Z6280 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3399,(R Z7357 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7398,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4778,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R (R Z5414 u84 84) u127 127),Z1841,Z1841⟩,⟨Z2522,Z6336,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z3758,Z7509,(R Z191 u84 84)⟩,⟨(R u87 Z1188 87),(R Z4893 u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2025,(R (R Z5751 u124 124) u127 127),Z2025,Z2025⟩,⟨(R u113 Z2720 113),(R Z6586 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z394 70),Z4100,Z7674,(R u70 Z394 70)⟩,⟨Z1388,(R Z5039 u124 124),Z1388,Z1388⟩,⟨Z2177,(R Z5820 u124 124),Z2177,Z2177⟩,⟨(R Z2887 u128 128),(R Z6830 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z612,(R Z4578 u124 124),Z612,Z612⟩,⟨Z1588,Z5299,Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z5994 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3209 u94 94),(R Z7248 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7418,(R u1 Z37 1)⟩,⟨Z990,(R (R Z4798 u84 84) u127 127),Z990,Z990⟩,⟨Z1876,Z5683,Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3820,(R Z7569 u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u22 Z1214 22),(R Z4934 u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2057,(R Z5767 u127 127),Z2057,Z2057⟩,⟨Z2777,Z6733,Z2777,Z2777⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4238,Z7759,(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,(R (R Z5055 u124 124) u127 127),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R (R Z5836 u124 124) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,Z6863,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z664 109),Z4644,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1627,(R Z5356 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2357 109),(R Z6134 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3275 64),(R Z7307 u16 16),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,Z7448,(R u1 Z89 1)⟩,⟨Z1006,Z4861,Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R Z5707 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3864,(R Z7599 u94 94),(R u87 Z334 87)⟩,⟨(R u90 Z1281 90),Z4998,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2077,(R Z5783 u124 124),Z2077,Z2077⟩,⟨Z2819,(R Z6776 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4304 u84 84) u124 124),(R Z7787 u94 94),(R u43 Z519 43)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5251,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z7063 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z772,Z4696,Z772,Z772⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z5380 u84 84),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3326,(R Z7335 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z156,Z3694,Z7474,Z156⟩,⟨(R u22 Z1108 22),Z4877,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u70 Z1984 70),(R Z5731 u127 127),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2666,Z6504,Z2666,Z2666⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4016,(R Z7634 u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1353 90),(R Z5018 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2094,Z5803,Z2094,Z2094⟩,⟨(R u64 Z2851 64),Z6801,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4536,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1516 u94 94),Z5273,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2277 107),(R Z5869 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3141 109),(R Z7139 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4735 u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1778,(R Z5397 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6298,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R (R Z7363 u16 16) u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z7403,(R u65 Z23 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4782,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1852,Z5653,Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z6352,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3763,Z7526,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1192 87),(R Z4897 u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨Z2734,(R Z6594 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z398,(R Z4112 u124 124),(R Z7701 u94 94),Z398⟩,⟨Z1394,Z5043,Z1394,Z1394⟩,⟨Z2198,Z5824,Z2198,Z2198⟩,⟨(R Z2891 u128 128),Z6841,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z616,(R Z4588 u127 127),Z616,Z616⟩,⟨Z1599,(R Z5304 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3220 64),(R Z7293 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3609,Z7426,(R u1 Z44 1)⟩,⟨Z994,Z4845,Z994,Z994⟩,⟨Z1882,Z5689,Z1882,Z1882⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨Z302,Z3830,Z7573,Z302⟩,⟨Z1218,(R Z4941 u84 84),Z1218,Z1218⟩,⟨Z2061,(R Z5771 u124 124),Z2061,Z2061⟩,⟨(R Z2784 u86 86),Z6742,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4252 u127 127),(R Z7770 u94 94),(R u78 Z486 78)⟩,⟨Z1420,(R Z5198 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2229 107),Z5841,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2971 u26 26),Z6870,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4656,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u64 Z1634 64),(R Z5363 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3279 64),(R Z7320 u16 16),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3660,(R Z7454 u94 94),(R u65 Z115 65)⟩,⟨Z1042,(R Z4865 u124 124),Z1042,Z1042⟩,⟨Z1943,Z5713,Z1943,Z1943⟩,⟨Z2628,Z6466,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),Z3880,Z7606,(R u87 Z342 87)⟩,⟨(R u90 Z1287 90),Z5003,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2081,(R (R Z5787 u124 124) u127 127),Z2081,Z2081⟩,⟨(R u87 Z2832 87),Z6781,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4488,(R Z7792 u94 94),(R u107 Z545 107)⟩,⟨Z1469,(R Z5257 u127 127),Z1469,Z1469⟩,⟨(R u43 Z2246 43),(R Z5857 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3057 64),(R Z7073 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z776,(R Z4709 u124 124),Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5384 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2479,(R Z6254 u16 16),Z2479,Z2479⟩,⟨Z3353,(R Z7339 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3712,Z7484,Z161⟩,⟨(R u87 Z1176 87),Z4881,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u70 Z1989 70),Z5736,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6538,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z380 70),Z4032,Z7648,(R u70 Z380 70)⟩,⟨(R u90 Z1357 90),Z5024,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2099,(R Z5808 u124 124),Z2099,Z2099⟩,⟨(R u64 Z2857 64),(R Z6809 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4548,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u22 Z1528 22),Z5281,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2299 45),Z5902,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R Z7173 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z819 78),Z4743,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1782,(R Z5401 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6310,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3439,(R (R Z7367 u16 16) u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,Z7407,(R u65 Z27 65)⟩,⟨(R Z959 u23 23),(R Z4790 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,(R Z5662 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6366 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R Z7533 u94 94),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),(R Z4901 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,Z5759,Z2049,Z2049⟩,⟨(R u22 Z2754 22),Z6616,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4192 u84 84),(R Z7735 u94 94),(R u1 Z414 1)⟩,⟨Z1399,Z5047,Z1399,Z1399⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨Z2916,(R Z6848 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4608,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1604,Z5308,Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6112,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3267 64),(R (R Z7298 u16 16) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7430,(R u65 Z65 65)⟩,⟨Z998,Z4850,Z998,Z998⟩,⟨Z1886,(R Z5699 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3845,Z7584,(R Z324 u23 23)⟩,⟨(R u87 Z1235 87),(R Z4945 u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2065,Z5775,Z2065,Z2065⟩,⟨Z2795,(R Z6764 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4282 u84 84),(R Z7776 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1430,(R Z5202 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2234 107),Z5845,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2982 90),Z6876,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4670 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1643 64),(R (R Z5372 u84 84) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6174,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3283 64),(R Z7324 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7458 u94 94),(R u65 Z125 65)⟩,⟨(R Z1093 u86 86),Z4869,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1966 u6 6),Z5717,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2648,Z6474,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),Z3886,Z7612,(R u87 Z346 87)⟩,⟨(R u90 Z1336 90),Z5010,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2085,Z5791,Z2085,Z2085⟩,⟨(R u64 Z2842 64),Z6786,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4512 u127 127),Z7823,(R u107 Z554 107)⟩,⟨Z1503,Z5264,Z1503,Z1503⟩,⟨(R u43 Z2250 43),(R (R Z5861 u124 124) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3069 64),Z7103,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4718 u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1742,(R Z5388 u84 84),Z1742,Z1742⟩,⟨(R Z2485 u128 128),(R Z6264 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3392,(R Z7348 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,Z3719,Z7493,Z165⟩,⟨(R u87 Z1180 87),Z4885,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2000,Z5743,Z2000,Z2000⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,(R Z4046 u127 127),(R Z7654 u94 94),Z384⟩,⟨Z1362,(R Z5028 u127 127),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5812,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,Z6814,Z2870,Z2870⟩⟩,⟨⟨Z599,Z4558,Z599,Z599⟩,⟨Z1573,Z5286,Z1573,Z1573⟩,⟨(R u45 Z2310 45),Z5976,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3173 64),(R Z7193 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z823,Z4747,Z823,Z823⟩,⟨(R u107 Z1818 107),(R Z5406 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R Z6315 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R Z7379 u16 16),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z7389 u16 16),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R (R Z5411 u84 84) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6328,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,Z7506,(R Z188 u84 84)⟩,⟨(R u87 Z1185 87),Z4890,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,Z5748,Z2018,Z2018⟩,⟨(R u113 Z2714 113),(R Z6582 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z391 70),Z4084,Z7663,(R u70 Z391 70)⟩,⟨Z1383,(R Z5035 u127 127),Z1383,Z1383⟩,⟨Z2173,Z5817,Z2173,Z2173⟩,⟨Z2879,Z6824,Z2879,Z2879⟩⟩,⟨⟨Z609,Z4572,Z609,Z609⟩,⟨Z1582,Z5293,Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z5990,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7229 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7415,(R u65 Z32 65)⟩,⟨(R u87 Z981 87),(R Z4795 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1870,(R Z5671 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6404,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3800,Z7552,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1201,Z4928,Z1201,Z1201⟩,⟨Z2054,Z5764,Z2054,Z2054⟩,⟨Z2771,Z6692,Z2771,Z2771⟩⟩,⟨⟨Z459,Z4228,Z7742,Z459⟩,⟨Z1409,Z5052,Z1409,Z1409⟩,⟨(R u43 Z2216 43),Z5833,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R Z6853 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4632,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u127 127),(R Z5352 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2335 45),Z6124,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3272 64),(R Z7303 u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7445,(R u65 Z70 65)⟩,⟨Z1003,(R Z4858 u127 127),Z1003,Z1003⟩,⟨(R u45 Z1892 45),(R Z5704 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3859,Z7595,Z331⟩,⟨(R Z1276 u26 26),(R Z4950 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2072,(R Z5780 u124 124),Z2072,Z2072⟩,⟨(R Z2812 u23 23),(R Z6773 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4296 u84 84),(R Z7782 u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1442 90),(R (R Z5207 u84 84) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2239 107),(R Z5850 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3005 43),(R (R Z7059 u16 16) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z755,(R Z4684 u124 124),Z755,Z755⟩,⟨Z1668,(R Z5377 u84 84),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3320,(R Z7330 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z7468,Z139⟩,⟨(R u22 Z1102 22),Z4874,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u70 Z1976 70),Z5723,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2653,Z6484,Z2653,Z2653⟩⟩,⟨⟨Z363,Z4008,Z7623,Z363⟩,⟨(R u90 Z1347 90),Z5015,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2091,Z5798,Z2091,Z2091⟩,⟨(R u64 Z2848 64),Z6796,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨(R Z1513 u94 94),Z5270,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),(R Z5866 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3121 45),(R Z7128 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z812,(R (R Z4728 u124 124) u127 127),Z812,Z812⟩,⟨Z1769,(R (R Z5394 u84 84) u124 124),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R Z6284 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3412,(R Z7358 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7399,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4779,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,(R (R Z5415 u84 84) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6338,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3759,(R Z7513 u94 94),(R Z192 u84 84)⟩,⟨(R u87 Z1189 87),Z4894,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2026,(R Z5752 u127 127),Z2026,Z2026⟩,⟨(R u113 Z2725 113),(R Z6587 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 Z395 70),Z4104,Z7678,(R u70 Z395 70)⟩,⟨Z1391,Z5040,Z1391,Z1391⟩,⟨Z2178,Z5821,Z2178,Z2178⟩,⟨(R Z2888 u128 128),Z6833,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z613,(R Z4580 u124 124),Z613,Z613⟩,⟨Z1591,(R Z5300 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z5996 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7257 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7419,(R u1 Z38 1)⟩,⟨Z991,Z4838,Z991,Z991⟩,⟨Z1879,(R Z5684 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z6414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3821,Z7570,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u22 Z1215 22),Z4935,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2058,Z5768,Z2058,Z2058⟩,⟨Z2781,Z6734,Z2781,Z2781⟩⟩,⟨⟨(R Z483 u26 26),Z4240,Z7763,(R Z483 u26 26)⟩,⟨Z1413,(R Z5056 u127 127),Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z5837 u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,Z6864,Z2958,Z2958⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4646 u127 127),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u64 Z1629 64),(R Z5359 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 Z2358 109),(R Z6136 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3276 64),(R (R Z7311 u16 16) u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,Z7449,(R u1 Z91 1)⟩,⟨Z1007,Z4862,Z1007,Z1007⟩,⟨(R u109 Z1930 109),Z5708,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),(R Z6458 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3866,(R Z7600 u94 94),(R u87 Z336 87)⟩,⟨(R u90 Z1283 90),(R Z4999 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2078,Z5784,Z2078,Z2078⟩,⟨(R u87 Z2820 87),(R Z6777 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4308 u84 84),(R Z7788 u94 94),(R u43 Z522 43)⟩,⟨Z1466,Z5253,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R Z5854 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R Z7064 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z773,(R Z4700 u124 124),Z773,Z773⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5381 u84 84) u127 127),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2435,(R Z6244 u16 16),Z2435,Z2435⟩,⟨Z3339,(R Z7336 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3707,Z7475,Z158⟩,⟨(R u22 Z1110 22),Z4878,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u70 Z1985 70),Z5733,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2675 u124 124),Z6518,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4020,(R Z7643 u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5019,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2095,(R Z5804 u124 124),Z2095,Z2095⟩,⟨Z2852,Z6802,Z2852,Z2852⟩⟩,⟨⟨(R Z587 u16 16),Z4540,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5274 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2294 u124 124),(R (R Z5870 u124 124) u127 127),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3150 109),(R Z7140 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z816 78),Z4740,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1779,(R Z5398 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2507 113),Z6300,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R (R Z7364 u16 16) u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z7404,(R u65 Z24 65)⟩,⟨Z936,(R Z4783 u127 127),Z936,Z936⟩,⟨Z1853,Z5658,Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3764,Z7527,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1193 87),(R Z4898 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,Z5756,Z2046,Z2046⟩,⟨Z2748,(R Z6596 u94 94),Z2748,Z2748⟩⟩,⟨⟨Z399,Z4116,Z7708,Z399⟩,⟨Z1395,(R Z5044 u124 124),Z1395,Z1395⟩,⟨Z2201,(R Z5825 u124 124),Z2201,Z2201⟩,⟨(R Z2892 u128 128),Z6842,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z617,Z4592,Z617,Z617⟩,⟨(R u87 Z1600 87),Z5305,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R Z7294 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,Z7427,(R u1 Z45 1)⟩,⟨Z995,(R Z4846 u124 124),Z995,Z995⟩,⟨Z1883,(R Z5692 u127 127),Z1883,Z1883⟩,⟨Z2575,Z6422,Z2575,Z2575⟩⟩,⟨⟨Z304,Z3835,Z7574,Z304⟩,⟨Z1219,(R Z4942 u84 84),Z1219,Z1219⟩,⟨Z2062,Z5772,Z2062,Z2062⟩,⟨(R Z2785 u86 86),Z6743,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4276 u84 84),(R Z7771 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1421,(R Z5199 u84 84),Z1421,Z1421⟩,⟨(R u107 Z2230 107),(R Z5842 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2972 u26 26),Z6871,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4660,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1636,(R Z5364 u84 84),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6154,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3280 64),(R Z7321 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R Z7455 u94 94),(R u65 Z116 65)⟩,⟨(R Z1068 u23 23),Z4866,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R Z5714 u124 124),Z1955,Z1955⟩,⟨Z2645,Z6468,Z2645,Z2645⟩⟩,⟨⟨(R u87 Z343 87),Z3881,Z7607,(R u87 Z343 87)⟩,⟨Z1293,Z5007,Z1293,Z1293⟩,⟨Z2082,(R Z5788 u127 127),Z2082,Z2082⟩,⟨(R Z2834 u127 127),Z6783,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4498,Z7797,(R u107 Z547 107)⟩,⟨Z1470,Z5258,Z1470,Z1470⟩,⟨(R u43 Z2247 43),Z5858,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3063 64),Z7078,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4711 u124 124),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2482 u128 128),(R Z6256 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3357,(R Z7341 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3715,Z7489,Z162⟩,⟨(R u87 Z1177 87),(R Z4882 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1990,(R Z5737 u127 127),Z1990,Z1990⟩,⟨(R (R Z2679 u84 84) u124 124),Z6540,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z381 70),Z4036,Z7649,(R u70 Z381 70)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5025,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2100,Z5809,Z2100,Z2100⟩,⟨(R u64 Z2858 64),Z6811,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4550 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u22 Z1534 22),(R Z5282 u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2301 45),(R Z5968 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3160 64),(R Z7175 u16 16),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z820,Z4744,Z820,Z820⟩,⟨Z1784,(R (R Z5402 u84 84) u127 127),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6312,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R (R Z7368 u16 16) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,Z7408,(R u65 Z28 65)⟩,⟨Z960,(R Z4791 u84 84),Z960,Z960⟩,⟨Z1862,Z5665,Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R Z6368 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7534 u94 94),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),(R (R Z4902 u124 124) u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,(R Z5760 u127 127),Z2050,Z2050⟩,⟨Z2755,Z6620,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R Z7736 u94 94),(R u65 Z434 65)⟩,⟨Z1403,(R Z5048 u124 124),Z1403,Z1403⟩,⟨Z2206,(R Z5829 u124 124),Z2206,Z2206⟩,⟨(R u113 Z2921 113),(R Z6849 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4612 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1606 87),(R Z5309 u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),Z6116,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3268 64),(R Z7299 u16 16),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,Z7431,(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4854,Z999,Z999⟩,⟨Z1887,Z5700,Z1887,Z1887⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3847,(R Z7588 u94 94),(R Z325 u23 23)⟩,⟨(R u87 Z1236 87),(R Z4946 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,(R Z5776 u124 124),Z2066,Z2066⟩,⟨Z2801,(R Z6766 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z498 78),(R Z4286 u84 84),(R Z7777 u94 94),(R u78 Z498 78)⟩,⟨Z1431,(R Z5203 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2235 107),(R Z5846 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2989,Z6879,Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4672 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1646 u16 16),(R Z5373 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨(R u64 Z3284 64),(R Z7325 u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R Z7459 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1096 22),Z4870,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1967 u6 6),Z5718,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2649,Z6476,Z2649,Z2649⟩⟩,⟨⟨Z348,Z3887,Z7613,Z348⟩,⟨(R u90 Z1337 90),(R Z5011 u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2086,Z5792,Z2086,Z2086⟩,⟨Z2843,Z6787,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z556 107),Z4516,Z7833,(R u107 Z556 107)⟩,⟨Z1506,Z5266,Z1506,Z1506⟩,⟨(R u43 Z2251 43),(R Z5862 u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3070 64),(R Z7109 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z808,(R Z4720 u127 127),Z808,Z808⟩,⟨Z1754,(R (R Z5389 u84 84) u127 127),Z1754,Z1754⟩,⟨(R Z2486 u128 128),(R Z6272 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3393,(R Z7349 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z174,Z3721,Z7502,Z174⟩,⟨(R u87 Z1181 87),(R Z4886 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,(R Z5744 u124 124),Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6556,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z385,(R Z4048 u127 127),(R Z7655 u94 94),Z385⟩,⟨Z1365,Z5030,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5813 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,Z6819,Z2872,Z2872⟩⟩,⟨⟨Z603,Z4560,Z603,Z603⟩,⟨Z1575,Z5288,Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z5978,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,(R Z7206 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z828,(R Z4748 u124 124),Z828,Z828⟩,⟨(R u107 Z1819 107),(R (R Z5407 u84 84) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R Z6316 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7380 u16 16),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34868 ok34868)
