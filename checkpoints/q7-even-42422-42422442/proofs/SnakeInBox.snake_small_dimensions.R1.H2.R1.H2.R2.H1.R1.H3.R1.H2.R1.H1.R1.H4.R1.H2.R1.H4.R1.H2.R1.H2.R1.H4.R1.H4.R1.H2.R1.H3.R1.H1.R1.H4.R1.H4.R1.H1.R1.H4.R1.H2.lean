import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s34426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8707800044979138199594) (lf 57349)) (node (lf 1026913085091496068) (lf 139648916504700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 1080963974449463350) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 6493992581253686394892) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 2885984269) (lf 1144026465202847820) (lf 2885984269) (lf 2885984269)) (node (lf 12396716473473078771788) (lf 1117005965608026190) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 17114734831) (lf 6494001589552452780046) (lf 17114734831) (lf 17114734831))) (node (node (lf 114908697059465) (lf 136350381768824) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 9150512885654113337368) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 1044957720103157796) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 801734202898137130) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969714099905612644488) (lf 900827140072210486) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 1116979577328959518) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647)) (node (lf 141304291852512) (lf 8781397866791225835556) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 1597587) (lf 3457353) (lf 8781505959779352690736) (lf 1597587)) (node (lf 31338833174565) (lf 86871082795038) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 112158508154944) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 7010528436916257636364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468623) (lf 6715326495137909162008) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353737) (lf 140752454746120) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 747685509006147604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7527028273677414498334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 140751649767472) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 1071953479075741744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 113262784528448) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 92367298756648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 9002803831672416895012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 8707718987882426777656) (lf 13221568645)) (node (lf 57728186064937) (lf 1116985076229275688) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854107422429315212) (lf 139646433460288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1153019370537369612) (lf 16040943819) (lf 16040943819))) (node (node (lf 1207006482449645572) (lf 3441021) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362477609) (lf 9150341748868272947224) (lf 4362477609) (lf 4362477609)) (node (lf 778329) (lf 1004392886386851854) (lf 778329) (lf 778329)) (node (lf 132507057660081) (lf 7674638249566820237332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220741) (lf 878294296917508126) (lf 1220741) (lf 1220741)) (node (lf 101717107875993) (lf 918821190502973470) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 140753864745076) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 1098979474886524984) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031887) (lf 1117002671837872200) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 9372026945722454507560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 9002947931467330224136) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 6494019617145101828134) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 8707800059272789360708) (lf 11208302727)) (node (lf 128104447385737) (lf 131951059927104) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 1144024264971616328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 1153051256375050252) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 87420906365063) (lf 100065222246435) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187379) (lf 1116976278525181976) (lf 16443187379) (lf 16443187379)) (node (lf 1827015) (lf 122607358967856) (lf 1827015) (lf 1827015)) (node (lf 8389599349) (lf 1062939682751217700) (lf 8389599349) (lf 8389599349))) (node (node (lf 6715326495144419672198) (lf 89620801880094) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 8855355976573503766558) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985919) (lf 1062977066146562152) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1008894837821472912) (lf 1080987066810892384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 7674512144379207122956) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 8781713119864653971494) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1153055656434892842) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 819738704729260056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1144014369366966326) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 8560027917512914272268) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267621) (lf 1144027564714475598) (lf 7315267621) (lf 7315267621)) (node (lf 114912858316945) (lf 9372026976508780085344) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 8560054940210190172174) (lf 17114718415) (lf 17114718415))) (node (node (lf 114908697043081) (lf 139651064135806) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015777091751) (lf 9150593950447406153752) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 1004407181648838694) (lf 15101272217) (lf 15101272217)) (node (lf 9372063017957968363702) (lf 1044928582776586282) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7969822190145161560200) (lf 1008913531129298998) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926222979120) (lf 7527091329569755938856) (lf 175926222979120) (lf 175926222979120)) (node (lf 106994141370981130044981282) (lf 1153011673687425032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 8781532981377116962864) (lf 1409359877)) (node (lf 26940786663433) (lf 1008893187614048286) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939107644646129676) (lf 1117005965339246656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579047833768) (lf 8781415867995595816972) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (node (lf 16040419471) (lf 7600770210677578252312) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906966728) (lf 1004396184787566604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 828750302298963988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 1080947480969371672) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 9150341752166807830558) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827019) (lf 1004407182856798264) (lf 1827019) (lf 1827019)) (node (lf 136904835801273) (lf 882803394237464626) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319061) (lf 131948912050211) (lf 1319061) (lf 1319061)) (node (lf 918844288368394372) (lf 8265042157312772997160) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 7674647250169005228040) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1153022670682914852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 8707800052675719594040) (lf 13221666949)) (node (lf 101716168335525) (lf 900819990696493110) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806735) (lf 9371864833728054919240) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 8707691942095406694412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940485) (lf 3359103) (lf 9731940485) (lf 9731940485)) (node (lf 11879653521) (lf 7527091320773662916632) (lf 11879653521) (lf 11879653521)) (node (lf 778263) (lf 1062972117136277518) (lf 778263) (lf 778263)) (node (lf 141303419117745) (lf 8707800032884510294036) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080563219) (lf 107212987432990) (lf 2080563219) (lf 2080563219)) (node (lf 16711622825) (lf 1116979577060065310) (lf 16711622825) (lf 16711622825)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756252) (lf 1071961175657136190) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843072142) (lf 1008918479804039244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 900819985864589366) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 5460875833932270125068) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8781713136357328388164) (lf 13356032135)) (node (lf 128105521160329) (lf 918844284810657864) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 1008918475039309900) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 738678309348737038) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 9664200739) (lf 13892722831) (lf 13892722831)) (node (lf 1515685) (lf 7600959361861928157208) (lf 1515685) (lf 1515685)) (node (lf 1630359) (lf 122608298491966) (lf 1630359) (lf 1630359)) (node (lf 16712114405) (lf 765703206855852070) (lf 16712114405) (lf 16712114405))) (node (node (lf 31337759285257) (lf 92369916002344) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 8265069173412979130398) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 792721504474628104) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204578889919) (lf 1071986464424575084) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 417827) (lf 123156242071648) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 918834387863830582) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 747685508469276684) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 7231916403891613597738) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 7674674293757002055728) (lf 1597573)) (node (lf 15503532199) (lf 927825095786348568) (lf 15503532199) (lf 15503532199)) (node (lf 8634004080183119200394) (lf 1080973869248479296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 6272640659568023879692) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187435657) (lf 3244399) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243179) (lf 1144037460319125600) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353743) (lf 1117024657305698416) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 8707655914397899292686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817673) (lf 878301993096364056) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015642841255) (lf 1080947481775046680) (lf 105015642841255) (lf 105015642841255)) (node (lf 778333) (lf 140752455024682) (lf 778333) (lf 778333)) (node (lf 13872496543863466164280) (lf 140748898172970) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 253979) (lf 100066497888310) (lf 253979) (lf 253979)) (node (lf 614467) (lf 819747499480105000) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 9002776810074652622884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 8707908134668730171440) (lf 2483134469)) (node (lf 57727112241161) (lf 1144001176435408926) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 1117015860944044096) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 7010555458514021908492) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 711652312329994264) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 950363984375562252) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 1044923084413141012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677893637) (lf 89620399226904) (lf 1677893637) (lf 1677893637)) (node (lf 35737953443865) (lf 7379517371482252951582) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 140752455139384) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 1098976176351641650) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1810573) (lf 136352529055808) (lf 1810573) (lf 1810573)) (node (lf 1630279) (lf 8855355982071061905448) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 7674701293364533772296) (lf 7852630117) (lf 7852630117)) (node (lf 3211535) (lf 8560226089090658467876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1153051259327840312) (lf 1006706695)) (node (lf 97318121824393) (lf 1080963975791640630) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 9150593976835685220424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 1153025967607234572) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 131953274978448) (lf 9150404799263056248856) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777875) (lf 1004399483859370004) (lf 1777875) (lf 1777875)) (node (lf 9445818464106941382832) (lf 765702107344224292) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671562903) (lf 927831144039825438) (lf 10671562903) (lf 10671562903)) (node (lf 4228276267) (lf 7600959365160463040542) (lf 4228276267) (lf 4228276267)) (node (lf 778319) (lf 7674476113383164837896) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 1044942876427747396) (lf 2089087) (lf 2089087))) (node (node (lf 15100813471) (lf 112163273277516) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874249) (lf 1080963973643763766) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 6493893502061884063756) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 8707691956389057855526) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 8781713142954398154832) (lf 9740061028098481635332)) (node (lf 8560118005452542083208) (lf 1117002668415320136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 9372026965513663807564) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 1062937482520002574) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480967) (lf 112161125957708) (lf 10671480967) (lf 10671480967)) (node (lf 2007205) (lf 9371846792941266337816) (lf 2007205) (lf 2007205)) (node (lf 794713) (lf 17181696160) (lf 794713) (lf 794713)) (node (lf 8523817079) (lf 882796797167697958) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054252196339615170568) (lf 1008898686447255592) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216672799) (lf 9371873817837565493278) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345441441) (lf 882793497022201864) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099197104318) (lf 140753461575790) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 1117024659922944112) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 9150512902146787754038) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 828750301762093068) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 9002803834970951778346) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 9002839867066505691184) (lf 1597575)) (node (lf 15503515783) (lf 83572548403224) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 927853678659469376) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 8707610877302113878028) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637135) (lf 136349106536568) (lf 11879637135) (lf 11879637135)) (node (lf 114912724066449) (lf 122606285029384) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695761) (lf 8707800029585975410702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638247921714299016) (lf 918823944382414872) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653869361651925158) (lf 1143997876692549656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 1004410480854859824) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 882802294725836848) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269899) (lf 109964249595968) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 927833887450071080) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 8707628889501600137224) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 1153025970157371442) (lf 4630814725)) (node (lf 31338833158153) (lf 918826692624613416) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 131949717749824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 8781442889593360089100) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 7379454317788934766616) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1531287651155116100) (lf 1062972117002059788) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 132507057856721) (lf 8707610881700160389140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220755) (lf 1144003925751349272) (lf 1220755) (lf 1220755)) (node (lf 11511308765289750265880) (lf 9150404802561591132190) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956932425629850) (lf 1062972121565462608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 936849888300892216) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217785703672605851654) (lf 1008898683830009896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 8781713118765142343716) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 8781713133058793504830) (lf 4764852231)) (node (lf 101716705222821) (lf 109960827043904) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912858300559) (lf 1080973870054113352) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 8707800028486463782924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1216014782356905990) (lf 113262784528419) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12282388627) (lf 918817891968090136) (lf 12282388627) (lf 12282388627)) (node (lf 1777815) (lf 122606687879206) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 855774099891798052) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 1080953531370700830) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357364723738) (lf 900806795214782494) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1827023) (lf 6493893499862860808200) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 1044949473497514064) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805780625) (lf 1080977173353726030) (lf 10805780625) (lf 10805780625)) (node (lf 99135754527527676485877768) (lf 8265042165009354391606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 8781289767206029213708) (lf 7449927751) (lf 7449927751)) (node (lf 3309861) (lf 8560226090190170095654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 128654337392778) (lf 1008918476381487180) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843418185) (lf 9150593980134220103758) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 6493992582353198022670) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 123154966773827) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 918817895189413912) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 1004399484933111844) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 1071947981517602854) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094446217) (lf 1144021519011135528) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005191840) (lf 1071944681372106760) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304358969569) (lf 6789149506826970382372) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10773348921001831055364) (lf 1144046257687216240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 9150593966940080570422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1098966279404814348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 1153022671085568042) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 8781695107665167712298) (lf 155653)) (node (lf 1368103) (lf 139651063988348) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9372026953419035902006) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 6789140486433576091660) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315218469) (lf 1008919575893114958) (lf 7315218469) (lf 7315218469)) (node (lf 12396716473473078771784) (lf 9372062995410194464846) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194319) (lf 8560036925811680657422) (lf 16175194319) (lf 16175194319))) (node (node (lf 97317584773263) (lf 136352529252472) (lf 97317584773263) (lf 97317584773263)) (node (lf 93696104730989123407855638) (lf 927825094444171288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 140752454975524) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 828755800662409258) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822190145161576596) (lf 918841538581725238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028280) (lf 9372062969021915398174) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 7674584199774221926408) (lf 942183) (lf 942183)) (node (lf 141304291786976) (lf 1153012775078117412) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 1153025970023153712) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 900806796556959774) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1144026463994478656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 7231889365801174908940) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 12819194023) (lf 711652308303462424) (lf 12819194023) (lf 12819194023)) (node (lf 123709085524113) (lf 1004380791624548364) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488242360368) (lf 765699907515662356) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 1008889885857701912) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 7600815249972386922526) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 140752455073840) (lf 1810635) (lf 1810635)) (node (lf 141303956283625) (lf 1098975076840013872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269909) (lf 123151745286179) (lf 1269909) (lf 1269909)) (node (lf 125907840344261) (lf 1144006672785080360) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 8707655911099364409352) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 1153018272636338212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 1153025970560024632) (lf 11074117765)) (node (lf 57727649128457) (lf 92368641425448) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898083468) (lf 7600977402648716738632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 7010591487311040937996) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3473789) (lf 9731940491) (lf 9731940491)) (node (lf 7583703081) (lf 756688308603781144) (lf 7583703081) (lf 7583703081)) (node (lf 729159) (lf 1004396184921784334) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 8707655917696434176020) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 927828389891932190) (lf 136901614297257) (lf 136901614297257)) (node (lf 761933) (lf 5239505895649074839560) (lf 761933) (lf 761933)) (node (lf 139654823035114) (lf 140749837697080) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 8191075032088930599054) (lf 109964250021960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1116985074887098408) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1153035862943596552) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 8707628905994274553894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 9002947964452679057476) (lf 13355786375)) (node (lf 101716705222793) (lf 136349106503744) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125297806) (lf 8855365009061525962828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302051020) (lf 1153055654421626892) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 9731956871) (lf 100066498052150) (lf 9731956871) (lf 9731956871)) (node (lf 1466533) (lf 83571205734424) (lf 1466533) (lf 1466533)) (node (lf 2023647) (lf 116010423418930) (lf 2023647) (lf 2023647)) (node (lf 8389566565) (lf 1071946882005975076) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 107212987924510) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 9150503881753393463326) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 738678308946083848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 1071984265401319528) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 8707529812508821061644) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 6567833617236861780010) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707664940288851722288) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 83572547911704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 918844280247222336) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 8707601870102859120652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315267597) (lf 1080987065535823968) (lf 7315267597) (lf 7315267597)) (node (lf 123709085573321) (lf 1117015861212676192) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 6789194530728616263694) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114909770817677) (lf 734173610880778264) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505339063) (lf 1008889887736987672) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 140752454991910) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 1062942981286101034) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8264961092519480180776) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 7674611236765148987428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 1153029268558086192) (lf 2483101701)) (node (lf 57727649128487) (lf 1080950781652107294) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 113258019799104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 1153014972490792972) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5033517067) (lf 3408249) (lf 5033517067) (lf 5033517067)) (node (lf 12819161231) (lf 8264852997332330070040) (lf 12819161231) (lf 12819161231)) (node (lf 8855378520966094717072) (lf 950356287794053132) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419363561) (lf 855771900063236116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 1080971123154092056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 756691607138664478) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 1004410481391730744) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360920) (lf 936846589766008882) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319053) (lf 131952334995520) (lf 1319053) (lf 1319053)) (node (lf 8412634141899923931268) (lf 8855337967672552390696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 7231952413996934955016) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 7674701308757696561188) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 8707908139066776682552) (lf 13221798021)) (node (lf 92919941079177) (lf 918834389206007862) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 8855365006862502707272) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 8781478918390379118604) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 7600878297068635340824) (lf 16174686377) (lf 16174686377)) (node (lf 974919) (lf 140752454795278) (lf 974919) (lf 974919)) (node (lf 9445818464107210014928) (lf 1153049057888632852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080563207) (lf 900809546275553310) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 86869740617758) (lf 16711622809) (lf 16711622809)) (node (lf 1843421) (lf 6272523563778688778248) (lf 1843421) (lf 1843421)) (node (lf 1711436586065690716) (lf 1098982773421408318) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140077751713934) (lf 1080976073842098252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 918834384642506806) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 6051171644292049518604) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 8707655927592038826022) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 1153051260133146692) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 927851484065415240) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535523156041) (lf 9371954907919625748556) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 747685508603494414) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480971) (lf 10939924544) (lf 10671480971) (lf 10671480971)) (node (lf 1515669) (lf 8855337958876459368472) (lf 1515669) (lf 1515669)) (node (lf 2023575) (lf 129756533358700) (lf 2023575) (lf 2023575)) (node (lf 136355885498596) (lf 792724804620124198) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10330428896601853558792) (lf 107213658521640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 8855364983772758523934) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 801728703729385480) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204578824383) (lf 1099008062188847212) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351843) (lf 123158389555296) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 9371864823832450269238) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 765699906978791436) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 7674638261661448142890) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 8560118009296671146032) (lf 1138823)) (node (lf 100616656707719) (lf 1008889889079164952) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 1117002666804314176) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 6494001588452941152268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879669903) (lf 1117024658647875696) (lf 11879669903) (lf 11879669903)) (node (lf 123709085573265) (lf 9372063014101892137072) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946225) (lf 8560117990604973473806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559497) (lf 89620398735384) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617327796375) (lf 9372026936926361485336) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1004403883784994864) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 801737501433020464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 221203) (lf 107214598537270) (lf 221203) (lf 221203)) (node (lf 1614019) (lf 9371765736944066543656) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8781397851398063046664) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1153014974101405732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 31339370061861) (lf 819747500822282280) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510062301325) (lf 123153624596544) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 7231916387398939181068) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 855780697633505422) (lf 9371657641756916432920) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 1004407179904008204) (lf 1990867) (lf 1990867)) (node (lf 141303419363505) (lf 1062937482922655764) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243006692703223812) (lf 83571205759000) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 7527091324072197799966) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395)) (node (lf 9445854497302006923448) (lf 140749435043890) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990879889287708812) (lf 10939760704) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5302198343) (lf 918826691282436136) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 8707800041680603316260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8707746012778725933118) (lf 2617319431)) (node (lf 128104984289447) (lf 1116992772810670134) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 1008916276016054344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 8707745985290935238668) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 819738703387082776) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 140752454844436) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 792723705108496420) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 927848736225869854) (lf 10268893319) (lf 10268893319)) (node (lf 1414164371210584090) (lf 8265042151815214858270) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1040479) (lf 8707493781512778776584) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 1062957274937262148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357598865) (lf 1144026466477916236) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877828) (lf 1116992771199598646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 7231763265011608305676) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 1153022670817132582) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 8781713156148537688168) (lf 9740205143286557491204)) (node (lf 8560118009301034123400) (lf 109960827469896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434569) (lf 1117004866096398412) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 1098966279539032078) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 113810124955783) (lf 112163273441356) (lf 113810124955783) (lf 113810124955783)) (node (lf 2007189) (lf 8265060162915189489688) (lf 2007189) (lf 2007189)) (node (lf 729161) (lf 1004393987374891044) (lf 729161) (lf 729161)) (node (lf 8121147447) (lf 936839992696242214) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560988168) (lf 1008913530189774888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819292319) (lf 8855446048566051340318) (lf 12819292319) (lf 12819292319)) (node (lf 141302345375905) (lf 936836692550746120) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445881518900173848766) (lf 140753864228980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 927841587118587958) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 882793497290637324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 1153018273038991402) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1153022671488221232) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1143997877900525592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 1008918473160097856) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 8781397853597086302220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468647) (lf 1144050654458658936) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353741) (lf 1004407179635572744) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 8707908115977032499214) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638256168252850316) (lf 918841536568459288) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651925142) (lf 6715371534432717832222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 1044957720908464176) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 936845490254381104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671579283) (lf 112161125400640) (lf 10671579283) (lf 10671579283)) (node (lf 5167980613) (lf 1008898681950699560) (lf 5167980613) (lf 5167980613)) (node (lf 1892515) (lf 1153014972222357512) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8560081973902582349860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 8707800049377184710706) (lf 9463472261)) (node (lf 57728185999397) (lf 927833891879370792) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 1144046255204073536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 9002803818478277361676) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731336846) (lf 7600815246673852039192) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1531274456746983444) (lf 1071979316256817164) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 132507057856689) (lf 6494019607249497178132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 1143997876692082712) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 819742001921966110) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1099008066416705644) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1044936279357980728) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399822) (lf 927851487487967304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 9371954888128416448552) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 9003074047650059616292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1153051259730493502) (lf 4765048839)) (node (lf 97318121808009) (lf 112159850332224) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967695) (lf 9372026963314640552008) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 8781587004781436207116) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365067) (lf 107212585435160) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 927825091357048856) (lf 16308953267) (lf 16308953267)) (node (lf 1728711) (lf 116009886548010) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 882795697656070180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 1414197356559417370) (lf 9371846796239801221150) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 2089183) (lf 7674485120582419595272) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 1062963872007028816) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813465) (lf 1117005970372755534) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485861384) (lf 8855337975369133785142) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 720657313635139596) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 8707800042780114944038) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288686629) (lf 1080976070419546188) (lf 3288686629) (lf 3288686629)) (node (lf 62128917192781) (lf 9371954909019137376334) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 7010501416418004992014) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 123158389719136) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 9371864807339775852568) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 1004403882979688484) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 1098969579281874982) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715631349897) (lf 100066497396790) (lf 101715631349897) (lf 101715631349897)) (node (lf 139650796011678) (lf 9150666011339979096094) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005126304) (lf 1098966279136378888) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358904033) (lf 7674593222366639472676) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11342749829) (lf 1144046259834699888) (lf 11342749829) (lf 11342749829)) (node (lf 8560262138234951729288) (lf 1008906380411404342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 140748226920460) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506491) (lf 8707718980185845383210) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 8781713122063677227050) (lf 548869)) (node (lf 10846928731713944436742) (lf 711652313672171544) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7181295691) (lf 1116992771468492854) (lf 7181295691) (lf 7181295691)) (node (lf 108807751456828358694338600) (lf 7010501415318493364236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92918464454789) (lf 3260777) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315218445) (lf 1117005966950203470) (lf 7315218445) (lf 7315218445)) (node (lf 114912858317001) (lf 9150666047623862812768) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 8707610878401625505806) (lf 17114718443) (lf 17114718443))) (node (node (lf 114910844559503) (lf 10939924604) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407757334) (lf 9371873814539030609944) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 1004399485067329574) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 882798996190953514) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822186296669536392) (lf 927848737836482614) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 1144001175227432990) (lf 175926223028272) (lf 175926223028272)) (node (lf 843843) (lf 8560027915313891016712) (lf 843843) (lf 843843)) (node (lf 1157564758855909600) (lf 6494019616045590200356) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1089541) (lf 3195211) (lf 7674728336952530599984) (lf 1089541)) (node (lf 57727112241189) (lf 918821195066474526) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 1008919572671742016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 7674611223571009454092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 11476983951) (lf 7379409281792660979736) (lf 11476983951) (lf 11476983951)) (node (lf 132505178546321) (lf 122606285062156) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312604388730732592) (lf 792721505279934484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 1008913529116033048) (lf 1812127763) (lf 1812127763)) (node (lf 35737953558569) (lf 8264898036627138740254) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 140752455090226) (lf 2056413) (lf 2056413)) (node (lf 141303956185305) (lf 140749300826160) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269901) (lf 123156241842240) (lf 1269901) (lf 1269901)) (node (lf 125907840311429) (lf 7527172394363048755240) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 8781442887394336833544) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 8560118002699601379364) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 8560172056890246201400) (lf 13221601413)) (node (lf 57728185999369) (lf 1144006673993547816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 8855355999663247949896) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 7674674273965792755724) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583834161) (lf 9371702677753190219800) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 1004399483456716814) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 8707691946493453205524) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080579607) (lf 878301993499017246) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 1008893184392560670) (lf 136901614297241) (lf 136901614297241)) (node (lf 1024093) (lf 720652915320127496) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675347548) (lf 882809991307231294) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843104918) (lf 1144024269602144328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 9372062974519473537064) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 6789194543922755797030) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 8707908145663846449220) (lf 13355835527)) (node (lf 128105521225897) (lf 9664692288) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125265038) (lf 8855446073854818779212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307833233612) (lf 720657313769357326) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671497359) (lf 100065222352950) (lf 10671497359) (lf 10671497359)) (node (lf 1466517) (lf 1143997876692058136) (lf 1466517) (lf 1466517)) (node (lf 1826967) (lf 122607493185586) (lf 1826967) (lf 1826967)) (node (lf 13724936103172250681444) (lf 1098968479770247204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13745439023113) (lf 1144003926154002462) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 918821193724297246) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 747685508200841224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358953151) (lf 1099005863165591656) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 319523) (lf 1117015863829921888) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 8855355989767643299894) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8781316788803793485836) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 6789194546121779052586) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7010591507102250238000) (lf 1138821)) (node (lf 10847144912192639614982) (lf 900803498022076440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 927851479636181056) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 8781388846397831544844) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261111941) (lf 3162479) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315169293) (lf 1117015862554853472) (lf 7315169293) (lf 7315169293)) (node (lf 132505178595529) (lf 9372063005305799114848) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 7231916388498450808846) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107859607) (lf 9371954879332323426328) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 1004399485335765034) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 1071950180540858410) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595987) (lf 1080971125167358006) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8707628904894762926116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 8707800048277673082928) (lf 4630585349)) (node (lf 31338833174537) (lf 1116979578671136798) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 1144027563506122816) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 6567833600744187363340) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 16040583335) (lf 8855148807692109463576) (lf 16040583335) (lf 16040583335)) (node (lf 8855446076609906966672) (lf 1004399483322499084) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 882793497827508244) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1116976278525206552) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9371702681051725103134) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 1044957721445335096) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360888) (lf 1044932980823097394) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1810593) (lf 131954482479168) (lf 1810593) (lf 1810593)) (node (lf 1026930679425286276) (lf 900812292772921384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 8707718976887310499876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 8781695115361749106744) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 927841588460765238) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 927851482723237960) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389501035) (lf 1153022669072302092) (lf 8389501035) (lf 8389501035))) (node (node (lf 13758472325) (lf 3408255) (lf 13758472325) (lf 13758472325)) (node (lf 16174686353) (lf 8264961083723387158552) (lf 16174686353) (lf 16174686353)) (node (lf 974871) (lf 116009215361044) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 8781713109969049321492) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 136901614182553) (lf 1144001175226941470) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810637) (lf 6493884492663606050824) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 140750240350270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829785) (lf 1117004870861127756) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 927841584031465526) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 6124958620587021942796) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 1153018272770555942) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8707908152260916215888) (lf 1122313)) (node (lf 8560118009301034123428) (lf 1008916277358231624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750412365) (lf 9150666036628746534988) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 765699907113009166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955787) (lf 13087408192) (lf 113810124955787) (lf 113810124955787)) (node (lf 2007225) (lf 9150485864056349065240) (lf 2007225) (lf 2007225)) (node (lf 9076798002143725928598) (lf 129757338665068) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 801732003874881574) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 918841537642201128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341879) (lf 9150512888952648220702) (lf 8523341879) (lf 8523341879)) (node (lf 141302345441489) (lf 828750301493657608) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099734106334) (lf 140753327358060) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368227) (lf 1144037461594194016) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 8265069186607118663734) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 792721504743063564) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 8560081977201117233194) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 8707691961886615994416) (lf 1204359)) (node (lf 12282290311) (lf 1080947483117223960) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921925) (lf 109959484866624) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 7231871351402665394188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468651) (lf 131951060025456) (lf 16040468651) (lf 16040468651)) (node (lf 132505178595473) (lf 1144046255204171888) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913489) (lf 8707691943194918322190) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6493974569610265067656) (lf 107212584779800) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135801968418983) (lf 1116976278794076184) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 1004407182319927344) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 828759099197292592) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302683) (lf 1144021519950659638) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 900812289283194920) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 6789194542823244169252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 9003074054247129382960) (lf 2483200005)) (node (lf 26940786647049) (lf 92368640933928) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 1144037459110920256) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 7674638245168773726220) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 6715371531134182948888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 1004417075508805644) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 1098966279941685268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 107212585271320) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 8264961087021922041886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663131) (lf 140752455188542) (lf 1663131) (lf 1663131)) (node (lf 9445854496202495295672) (lf 855785095008075832) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1302559) (lf 13087244352) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 8855446054063609479208) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 8707908128071660404772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 8707800055974254477374) (lf 1543626759)) (node (lf 128105521160359) (lf 100065222819894) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 9371954905720602493000) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501005) (lf 8781532961585907662860) (lf 8389501005) (lf 8389501005))) (node (node (lf 1216014781350232070) (lf 3539327) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3691405331) (lf 9371765728147973521432) (lf 3691405331) (lf 3691405331)) (node (lf 1777863) (lf 116009483894820) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 801730904363253796) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 1008895937332641822) (lf 12282175639) (lf 12282175639)) (node (lf 1414197357364789290) (lf 8855337962174994251806) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 778271) (lf 8781280757807751200776) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 1098986071956291652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123705863954585) (lf 1144026468625399884) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 100063880151094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 8559928838321111941132) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 7674701309857208188966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 1153055660595642472) (lf 9740205152082650513412)) (node (lf 8560118009301034107016) (lf 1144024266179592264) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62128917192783) (lf 9372062994310682837068) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 6125057700878335901710) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13892837519) (lf 113262785069134) (lf 13892837519) (lf 13892837519)) (node (lf 1098979476094877844) (lf 8855355973274968883224) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 991321) (lf 1004396186398179364) (lf 991321) (lf 991321)) (node (lf 8523800691) (lf 1044926383753330726) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560971784) (lf 92369916493864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325175) (lf 9150593953745941037086) (lf 17114325175) (lf 17114325175)) (node (lf 9445746397716005191888) (lf 1044923083607834632) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9408965512754617893054) (lf 6272640672762163413028) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751766533) (lf 131952335093872) (lf 2751766533) (lf 2751766533)) (node (lf 8560262142083443769540) (lf 9371873831031705026614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 1044923083876270092) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 8560118005998136262698) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 8560145030894435418160) (lf 1335435)) (node (lf 1384489) (lf 756691608480841758) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1080976068271767616) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 6494019602851450667020) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243151) (lf 139647641436284) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556881) (lf 950373879711924232) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 8781713106670514438158) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850312) (lf 927848735823216664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076626847213796245654) (lf 756691603112132638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007643) (lf 1062972119417978928) (lf 1007643) (lf 1007643)) (node (lf 141303956300009) (lf 1044931881311469616) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671579275) (lf 112163272884288) (lf 10671579275) (lf 10671579275)) (node (lf 4899512325) (lf 1080956277062369320) (lf 4899512325) (lf 4899512325)) (node (lf 1990891) (lf 7010555456314998652936) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8707655926492527198244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 8707908135768241799218) (lf 10000343173)) (node (lf 57727112224777) (lf 1008898685172187176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 136347764326464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 1153018271025725452) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176328683662) (lf 8264898033328603856920) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1531287651155116052) (lf 140752454778892) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 141303419347153) (lf 8707628896098669903892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253525) (lf 1144021517937393688) (lf 1253525) (lf 1253525)) (node (lf 12416639129) (lf 9371765731446508404766) (lf 12416639129) (lf 12416639129)) (node (lf 794717) (lf 140753327874156) (lf 794717) (lf 794717)) (node (lf 1040507) (lf 1062950677867495480) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777367054) (lf 1008916280780783688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 9150666016837537234984) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 8707800026287440527368) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 1153051257985663012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 1153052359242137662) (lf 9597689991)) (node (lf 128104984289445) (lf 113259361976384) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532684431) (lf 1117002667073142856) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 8781695091172493295628) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956875) (lf 107212988088350) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177395601554) (lf 1008889885857677336) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023635) (lf 122606956314666) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 936838893184614436) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 1116982328389730334) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 7600977379558972555294) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 8707502788712033533960) (lf 1826975) (lf 1826975)) (node (lf 141304358985975) (lf 1098992669026058320) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15100813457) (lf 113262784905294) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 9150485880549023481910) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 6272559594774731063308) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 8707908129171172032550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3342691) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288686605) (lf 1117004867438575692) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192777) (lf 9150666037728258162766) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 8560027918612425900046) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697059469) (lf 131952335257712) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508531) (lf 8265069170114444247064) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 140748629737510) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007049) (lf 107214598045750) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356228145) (lf 1080950780309930014) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397715736690848) (lf 140748226887688) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303956250849) (lf 8560036937906308562980) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15369314469) (lf 136352529088632) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443769480) (lf 9371954895824997842998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 6125057699778824273932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 8707746001783609655338) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 9003074050948594499626) (lf 155655)) (node (lf 10847144912192706764834) (lf 756688309945958424) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99740291179273090748661770) (lf 9372062982216054931510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487591464) (lf 7674584201973245181964) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288637453) (lf 113259362353230) (lf 3288637453) (lf 3288637453)) (node (lf 123709085573325) (lf 1080987064193646688) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 6494019603950962294798) (lf 17114718439) (lf 17114718439))) (node (node (lf 97316510998665) (lf 13087408252) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 8855446045267516456984) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1004403883113906214) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 936842191719497770) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576584) (lf 1008906383028650038) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669808) (lf 819747495453573160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843811) (lf 8781388844198808289288) (lf 843811) (lf 843811)) (node (lf 141303889133792) (lf 6789167521225479897124) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8707746005082144538672) (lf 872488965)) (node (lf 31339370061863) (lf 927828394321231902) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827885064449117683724) (lf 1080977167783411776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 8707628891700623392780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 12819193999) (lf 7526983234382605828120) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353681) (lf 1004392886252634124) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 801728704534691860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 1080953530968047640) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 8855193846986918133790) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 950363987328352312) (lf 1810587) (lf 1810587)) (node (lf 141303956185273) (lf 828760198708920370) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805747853) (lf 123158389325888) (lf 10805747853) (lf 10805747853)) (node (lf 1026932878649893058) (lf 7600959370658021179432) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 1153018270757289992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8707691955289546227748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 8560226100085774745656) (lf 11074183301)) (node (lf 97318121824421) (lf 100065222328374) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523139599) (lf 9150503904843137646664) (lf 44535523139599) (lf 44535523139599)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446953) (lf 819738699360550936) (lf 62126769446953) (lf 62126769446953)) (node (lf 729111) (lf 1004407180038225934) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 1153025968144105492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691192343) (lf 89620801388574) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 1080950779504230430) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 6051162634893771505672) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 1062953976402378814) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191210140627843104910) (lf 927853686511222860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 1144006672785571880) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8781713103371979554824) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 7674638259462424887334) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153049061109858372) (lf 11208417415)) (node (lf 128104984289417) (lf 139647641436224) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092016033906830) (lf 9150593979034708475980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302001868) (lf 8707529813608332689422) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 113810124972175) (lf 107214598701110) (lf 113810124972175) (lf 113810124972175)) (node (lf 2007219) (lf 7527172385566955733016) (lf 2007219) (lf 2007219)) (node (lf 2023623) (lf 122607895838776) (lf 2023623) (lf 2023623)) (node (lf 16712114419) (lf 140748495519780) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301653) (lf 1144021518340046878) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956087) (lf 9371864810638310735902) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348688) (lf 765699906710355976) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887615) (lf 140753058922600) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 9150503894947532996662) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 738678309214519308) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 7010555475006696325162) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 7231952435987167510576) (lf 1335429)) (node (lf 12282306727) (lf 918817896531591192) (lf 12282306727) (lf 12282306727)) (node (lf 13893197963) (lf 1008916274136809536) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 1153011673955860492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669927) (lf 123154967003232) (lf 11879669927) (lf 11879669927)) (node (lf 114912858284177) (lf 1144037459111149664) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946281) (lf 7674638246268285353998) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773257) (lf 878294296514854936) (lf 97317584773257) (lf 97317584773257)) (node (lf 135802102669479) (lf 9150666008041444212760) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 1004407181917274154) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 1098971778305130538) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595979) (lf 1116999922186387510) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 9150404808059149271080) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 8781415881189735350308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 8781587024572645507120) (lf 1409392645)) (node (lf 57728185999399) (lf 86871083286558) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 1080987063388209216) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 6789194529629104635916) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 16040386703) (lf 9150296712871999160344) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609906933904) (lf 1004403881369075724) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074417) (lf 936836693356052500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677893651) (lf 1116999920173121560) (lf 1677893651) (lf 1677893651)) (node (lf 66524279136281) (lf 819741997895434270) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056403) (lf 1062972119954849848) (lf 2056403) (lf 2056403)) (node (lf 9445854497302812229816) (lf 1062947379332612146) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220749) (lf 136350381572160) (lf 1220749) (lf 1220749)) (node (lf 1026932878448541828) (lf 8265060171711282511912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1153022668803866632) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 1153025969217847332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3490133) (lf 8781713129760258621496) (lf 1105927)) (node (lf 101716705222823) (lf 1008906381753581622) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644900102929465414) (lf 9371873840927309676616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 8707718963693170966540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030800529) (lf 8855256894083166552088) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104422856315682838) (lf 122606285127700) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 9445818464107209818288) (lf 747687708834709540) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 10268893331) (lf 10268893331)) (node (lf 1116994424628641944) (lf 7527172388865490616350) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 794719) (lf 6789032397843495747592) (lf 794719) (lf 794719)) (node (lf 1711436585663037532) (lf 936856485370658884) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10805829777) (lf 112161125793868) (lf 10805829777) (lf 10805829777)) (node (lf 57729259970569) (lf 1008906378532094006) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 6272532573176966791180) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 8781695128555888640080) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 1080973871396290632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434573) (lf 1080976069077368908) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573222) (lf 792721504877281294) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706443) (lf 109964250185800) (lf 13892706443) (lf 13892706443)) (node (lf 1351829) (lf 900803496679899160) (lf 1351829) (lf 1351829)) (node (lf 1777753) (lf 17181597856) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 828753601639153702) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832560988180) (lf 927848736896958504) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341855) (lf 927828392979054622) (lf 8523341855) (lf 8523341855)) (node (lf 123709622460577) (lf 855771899257929736) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099733975230) (lf 1099009161700474990) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 8855364996966898057270) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 801728703997820940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 8707655929791062081578) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 8781478938181588418608) (lf 1335431)) (node (lf 15503646887) (lf 1116976280136253464) (lf 15503646887) (lf 15503646887)) (node (lf 59928551710789) (lf 1144024264971190336) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 7674593209172499939340) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243175) (lf 1144046256412147824) (lf 12819243175) (lf 12819243175)) (node (lf 123709085556937) (lf 1144050653250683000) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 8707745986390446866446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674566190327676371080) (lf 900827138058944536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 9372062965723380514840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 950367285326413872) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 855780696961564720) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269907) (lf 109962102112320) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 918826688061112360) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 7010555471708161441828) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 1153051258790969392) (lf 4630683653)) (node (lf 57727649128485) (lf 900812294115098664) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 1117024657037197376) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 8707655913298387664908) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 756688304577249304) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7852302357) (lf 1044957718492545036) (lf 7852302357) (lf 7852302357)) (node (lf 141303419347177) (lf 140748226986004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 1143997876691820568) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 8855256897381701435422) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056347) (lf 1099000917779185732) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 882806692772347960) (lf 2056315) (lf 2056315))) (node (node (lf 10551960965571011592206) (lf 139651063988288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302181895) (lf 9150593959243499175976) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517)) (node (lf 3326223) (lf 8781695104366632828964) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 8781587032269226901566) (lf 2617368583)) (node (lf 128104447402121) (lf 1144014370574942262) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 9150666034429723279432) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630988) (lf 8560226075896518934540) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1216014782356905994) (lf 107212987195422) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 11289920813158002606098) (lf 900803493190172696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023641) (lf 122606553661476) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 828752502127525924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 1414197357364789274) (lf 9150485867354883948574) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843423) (lf 720654014831771656) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 140750643003460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954577) (lf 1008919579315667022) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527523827993837576) (lf 1144014369366474806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986864231) (lf 8707502790911056789516) (lf 7986864231) (lf 7986864231)) (node (lf 3260709) (lf 8707745999584586399782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 1153055660864077932) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 927853683088670796) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1144026463994871884) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 6272631653468280750094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600770206283894702214) (lf 123154966773795) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 9150503878454858579992) (lf 1499191) (lf 1499191)) (node (lf 729113) (lf 950356289404665892) (lf 729113) (lf 729113)) (node (lf 8523800679) (lf 1062940782262845478) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462601) (lf 107213659013160) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551833759) (lf 1008893186271871006) (lf 140200551833759) (lf 140200551833759)) (node (lf 8302034753247350751392) (lf 1062937482117349384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358969585) (lf 6494001601647080685604) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6778331173) (lf 131954482577520) (lf 6778331173) (lf 6778331173)) (node (lf 7969930299079227113608) (lf 8855446061760190873654) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1062937482385784844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8707691958588081111082) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 8707718983484380266544) (lf 1597579)) (node (lf 26940786663461) (lf 819742003264143390) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1117004865827602496) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835670185) (lf 6789167508031340363788) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583345) (lf 6198817661073102192664) (lf 16040583345) (lf 16040583345)) (node (lf 132505178579089) (lf 1004417075240370184) (lf 132505178579089) (lf 132505178579089)) (node (lf 111225344864161882050265136) (lf 738678309751390228) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7674638256168252833928) (lf 1008889885857439768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 7379454321087469649950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770045978) (lf 1099000916437008432) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 141303956299961) (lf 1062946279820984368) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805797005) (lf 113260637044800) (lf 10805797005) (lf 10805797005)) (node (lf 5167947781) (lf 1116985074618204200) (lf 5167947781) (lf 5167947781)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8781442902787499622436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 8781713126461723738162) (lf 11074084997)) (node (lf 31339370061833) (lf 1080956279210246184) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132620) (lf 1144050653250650176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 8707664920497642422284) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8855193843688383250456) (lf 1450033) (lf 1450033)) (node (lf 1531287650886516756) (lf 122606285078542) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 141303419347121) (lf 1153014973027663892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876933) (lf 756694358199435294) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 900806791725056030) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 140753462091886) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 1071957877122252856) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 1080973874818842696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 1080956277868068904) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 8781587002582412951560) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 1153055656032239652) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1153055657777070142) (lf 10134560903)) (node (lf 128105521160357) (lf 123154966773824) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 9372062992111659581512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957302051044) (lf 8781713105571002810380) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113809185431691) (lf 107213659177000) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515699) (lf 1080947480969347096) (lf 1515699) (lf 1515699)) (node (lf 1728663) (lf 116010289201200) (lf 1728663) (lf 1728663)) (node (lf 8389566579) (lf 1044925284241702948) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159239) (lf 1116999920575774750) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 720657313366704136) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 140751448309840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863905425) (lf 1144027568137027662) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514274869385) (lf 900819989354315830) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 6493920523659648335884) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 8781695105466144456742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3178857) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315267627) (lf 112159850725452) (lf 7315267627) (lf 7315267627)) (node (lf 12396716465226540220488) (lf 1080977168588996686) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735759) (lf 8707601871202370748430) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 131954482741360) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638441930791) (lf 8855364980474223640600) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1004410480049553444) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 792727003643379754) (lf 16712130743) (lf 16712130743))) (node (node (lf 6789122479188201341064) (lf 900819991971561526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669808) (lf 9372026940224896368670) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (node (lf 141304291852528) (lf 8707610890496253411364) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 15369281669) (lf 1144050657881211000) (lf 15369281669) (lf 15369281669)) (node (lf 8560262142083443753096) (lf 9150666024534118629430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820872) (lf 6272631652368769122316) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375425) (lf 8560226092389193351210) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p34426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x365c0f788a5051a3542138c1f51b6200c46d485c321d20d446cb41f783c607e20fac02f1b0609c46cb82831b7a09ec6cf82ff052e36341128dbb0d760a7c6df85db0c6a0a746ad80a700ae0a046a881f703ea00c46d481e30626370436983150b1221f43fe87e50f2e083416a8008862b16ec1c68db3086e199a189c2ff005e360c14b8d8d04420bb46d642ff805e360c17f8d8d052e0a8c6cf827b1b2d0bfe0178d8304e2365c17f82831b790bfe1388d97006236a40178d8303c609ec1408d9f1aa20a7414f8d5b1b7e18d42ed90d10fba1f7c45b88b90faa21dc17f8dc10b6e1b4c0fc80050b110bfe0178d8303c6327464f87350b8607e42dc90db086e36ca138c02f1b0607bc1488d9f050e0a244418d50806300c486f8d9e840f170c3324031806200bc6c190d91aa20a441408d9680630c4c10e802f1b0636c41038dbb0b5e00c43ec8867102a0b7c13890ed1b7a0a3c6cb82811aa2370c35f866305ce0b9420984371b7100c60178d8303c600c2103c21d05be36b41298d8d05fe44040178d8303c6081c10285db00ae43c2189c78d05be36b40178d830442363411d8dbb0bca0c540f88c9d193e43f46de90ff0d7616ec312850b05ce1cbc38e82d10626197c33183dd0c761534065843a862b07c436b831521c6086a3c6c02f1b061e348758d968f1b0b7c6d6878d22031f7445b87d5005e360c0f182e705ca37046b085b7006a07e287fc6bb0b7617941298622a1fb00bc6c182df1b5a08846c690ed805e360c14190ec806300c40fc50fb85ee1c3419c50b989aa135c85c50f98dfe43de285861f0e611e360178d83051e0a446c68db104421e326dccdb91b6543d64338814a1e7179c3ea50f19b7e0a846ad50ef885e14e2875c28121b23542871c01505b9437e0f8802f1b060a1c13d82891aa2365c441cdbd034f02c486f4031806a00c40d38d608e6b170c0178d83004a00e40188db3075e3542034c06904351cb639684d70e691f9e45388828f571aa432f478b91721eaa3c4c7890011110e3c58008805f110c6cf81eb0fce00ba3c6c1e505fe081c10285db00ae36fc1548d5a805f110c6cf81eb193a327c1778d610f1a00bc01b8d511b66438c6de827f21d5438e21b90e28f1b110c6cf81eb193a327c3c68dbd051609fc6a890eb9b2e229605881b1034a02ec13c86450a711e361778d610f1a354402182f1114a3702871cc9d193e436a451c8a31172220286dc1b1034a18e433250d9835635ca452c4b71b660ebe1c98437075d1e361778d6121d6110c6cf827d1b2e07ac31e88a5043a0ba46d68665082609e4051865f0d1a03043d590e30f1a0f0c30e88811b761c3430348a58886367c0f588a50402010c6a8827d21b2365a452c4431b3e07ac3f3c58d0b8e36f4145827f1aa2365c3f0c0b104f11f1e45b87e68f3b1e743e347258a6610fa38ec5e50436188c03380690e4a1c74276479987260eba3c8c8931149179e45b87dc88bb1e443f043c18b121e6443e4065872a019422e85e7078118e631c863b0a7143660218d51001a110c6cf81eb0516437c6de4443a1b2110c86c90ed06a2436a876c28f1b2d436686c90eb85e23702874cdc30c7a1afc32f47f38fce22dc3f950e78726012c2e683aaa1cb167432f50e3896e36cc870c393009617341d650df8c7a09e286cd0d91b1943760f28206a1b3436486dc2e31b5143661778d6121b2191c25b8db2a1b30ba46d682fb03ca1b4c1778d6102460b5c3f4878d0fbe087412e8dbb0baa081a86bc7df21ab22e43f44443852e36c21ffc1e9045e0bec1ff41a79aa2069c6b943ff87fe001c16b443d8886148c21e50d3881a10fa3d6c7ad1023229c408464783d6012c2e682008177191c05d827890f31e4443c85888cc7198c2c68666a1a3079c02b8208a19f232c3e450cd8b7e1882865c5350875432626787cd115e215a863c33306520cd455a50c580a617541044db9871a00e41d08db9079612dc6b04db99b820f2c6dc50c3977e1b845de412783e242a4011812703654306139826b0b82188285fc6f10e2e42f61c390bb915a22bc40150b98aae15c42b7876d0a66117a859d0b3163e2d5c2fc8b549043227c41050b78aae14142518576a16b2a9455685f7155d03860708f74a16742cc59485f7164d42ce2fd85fd16f518ae36186298c56162c3144d858456087c6c250978aae141c3be85789eeb06540e14d198ab2425a1f4c1e503c6079c7ba43dd87d20f742764d179a32345c2764cb1996232cc27650b1a1561a2a841d083039642be0ce802287ff175410543f987fe13541fc50ad8eca1e12855c6410c7e14e2854c1970332008a853c50d030d42964358609917e2122303c6090afe181a05ec19d0179428e45f886aa143100c212509f881e119a84ec1eb03da09c241ec55b09da1d7429c47698ab613b43b485388f371e6c41e44c9899a13243aa509b8ab20eec204848508c142662ab848b212f0eec23250958776155c2458460a127155c24b85490ae942460b9908f8f92232c3df508d868a143c0c3508b8aaa064439e81bb21131d540c4c7d110e6234a0bfc18909b205fa843c0b904f142162e886350ce1420e0ab819b039519860658660a103140c19787128a230d9483d44c18982144425e507f8a9e13c429e8564a0fb06540e2507b829a06e283cc4fd0ac102be05780b30a71) (ReplayFast.packedGroup 6 0x38406180f90046055c7ba51f18a9a032c0d951ef836e146c22851ed8806108a83cc4fd0a9e05cc8979078a3d7102421f51138ab60ddc88951e98076025a8f3c147060947960618022a3c71d4439c87830e92186436e8730a3c31fe43e540db8aba036a44dc5570a92125c2bb481f9136207a8efc8c5106321cc41851dd909e231289cc5572271476e1ea8d519aa220aa8ecc6fb069636fe39787330dce1e32438cd5b07a51f0e2a78dbf10e221b443988af11661f0c8cec503066e01bc2fe919c8acb153c2b251d7894a02440c084e907f9473e27d91cea3ab0cb43798712a3a70c643a45129828a44a28e8c549090e10e28e7c8bd0e914736455870ea39715540a281b8a39311c48cd509180de42428e3d12d02e5471609681828f93131c3e451c38c760e028e0c7ff070946fe40191bd915e207a8ddd19102e546e63e188af10060e0a8dbc4c51b7946768ce8172a36b05440e98091030145de2a99176a367039408e51778e7a45da8d8c71711522326465855311921d5287ec55b21f946be39e855306da1be43aa47e98fd246b626384c5211146ae1a5872ca353156c33f876d09ce03a48a151a789f61cf41b787e8a34b0cb48d1c6f30e2d46862ae91a085ab15741bb82d4a3430de40e2519f82ea206a8bac55522e91f262aa83870ffe200c46588af0f9222b40dc919d899a1c5a8cdc3b307b1466635288ad113722bc44d5197864a0b1c1c351958df61cba8c9c39b07a5462e166811aa2fb0da437883330aaa0514281918b22f91e5600488670f2944ce2aa9132a23f05140b7507b8aaa0dc483d4d938776447a6c3c4e90301213e439884e906b37146c382251b2505d6465883482d705d4263816aa32344b4401518f90ea20241c4489d913e22728c6c4d909d61cba8c5c8cb0ffe22a43df83870e2e090c0b951298e761bc48c250558aaa44a22f6c33d0bd91a56347869520a922f63898319863222f28c4c361028a0e0c3328d96a30f367c400518586de42262a99088a30745b43894dbd8aa636f28c0c1390282008a8bfc6810f0d45462a785410e7245428bec7c9119206e428e8754863322fc4554317862e13ac18c5141a2821c3a844d089037145ee37084bca2f3142489ec155067a44f28bbc6f106c636f28bac1b922e719941c351718c760e12853c091214d45be85481b2a2db1824455516b8196047a8b4c08300f2008a8b3c6f119391f762a784fb0a821f728b2c50d03051fe645f87f8a2c70e6c25c51618076033a3f6c8cb0fd9457e45587128d0b1a148ad50eba1d605fa8aed0d91151214e4658853099d456e38087050b4d45661b286672231455e28e8dc0a2ab155c25085050ae9202e34b87169013202c404515391a220ee44f883aa25715541b8912aa2a31d5486d8564a29f129c2bd514d8bee1c5a8a5c063013545162ab81d12289158627c847d0ac145262f28624a28f02bc011514582ba0dcc83e5143892a11928a0c4cb07b144fe287872f09d644f609e8182a2771ce46e051398a92126c2ba512b8e7244ac83d513786ae0b4c18d51358cd20ae2882c7ff100e232c43987c910e244140dc51339b7e051443a81b90fa7202c3e951318a9212742bb47ef915e1fba897c86d225b22bc3e1512b83123702894c6670371449e45f88bd0e9544963ff8807119621cc3e488710372145c2b2512386ce36e4851463b8c762322890c7ff0701447e33f845ea1db43b43e4511d8e821cfc2d350df89661cfc36d47d18fa2437c1c2511b819615342448409087544660a68d96a22f16ec32f511580da05ca889c15d221144464398870a21f07742bc510da11e05ba885c1451b2d44260e7907ca20f156c1bc80a18d021dca04fc09f001602823c6c6110f1944162638564a2071a1434385a6a2031b9c37485a6a1fb1a043b6467b8e761d2233bc6770cf6169a878c50f03051fa62a987e8a1db232c43447e98aca21a446587c911921fa2875c079010642a26d9c50f0e6906762a98db281c3056c07040db833a036c0e1481589ee2052874d07f0706438e43890df90e6201a43ec50b0c321cca424c87d1091436e43490d991962322851c5530df20d9c3aa4dc18aa61be41b887549b7f13f42b24dbd8eaa36e646488cb0ffe0e0a6d9c54107ba327445e84c5117e21ac2b24db18df20d9c64e413b827604d40114dad87760ff26d4c7c50e91367e45f88bc9b2f15541b08191037136364278873118a1d226b0c3db1ab721246a8c8bf1039212e457884a993f0b9c18d4c9d8aa61ce41ee8755110722f443ec8bf1199205625e816f0f83212445f87c08fd306e426687548fc305440c147dd8e9215943e2d0a311791e3637d855b0c16169c3a086770ed91cd60aa81828e3b21cc3e846d790e221cc4594667870619963e4863b91961ffa2f6c1550e0e0c6a21bc36506523cd21eec7390e910c5619a850302e50c4e03a83018fba22dc3cf42ff8bda17ac27642d58e0e1dba034c1ed0bda01a2001c02f1b06000c6cf827b05120a1c6cb8dbd1aa2069e0f781a684e322cc0fcc8730f8907d62dd862283c716fc1ee8626806307bc3f0400383ea36c40188da9005e360c0f182711b8216dc36983511b2e0a4c14782951ab636346df80570602176c10687dd0fbe22dc45c87d50fd20b5c001812303f2358411082eb1b5909c61388dbd005e360c64e8c9f0506)) (q (ReplayFast.packedGroup 6 0x764048817ea5bb100c42c52cb893e4b2a96dc4d709d6060296cc04507514b5e2758182a5ab0ecc8a152d38a1e186c1a68732a47314f42788477073648e288dc54d0196446c20492d1875a171421f52cf83964b3607580f100454b2e065843ea59317f48d252c78eee1bec39952c590fe180245fc6fb117d21de3418876a587023c0bf52c182a2036c070813aa57f1bec3b652bd89aa13a40c252bb8df2489a95cc6170b4d45068de886322814ade2048466a56b17343cc52b3907621ba958c151030d4a9609e92a4a55f0e641fd52ad86d64aae0c89206a3ff054c8ff44dd89ba14e2954d0d902ea1ce4335875309961152953c6690ee94a961a5817ea547018413652a189ce119a94fc37703894a7601e81b29ac30e6c2a18d6109754a6e8c184bca5330dbc8e55297808a0eaa94ad1dd0e894a4e4158609085612ec948c0bf23ed4a3e2a981470df220944698752a51b113c8a98752a51702b4067528990da46f41ed52878942152c2828576a50b06540ae837303891f063e084bca50705747ba5281a37a0f5293fc5190e8949f60ae870706ee0c6a93dc533088149e60208098a4ef1c1c1bb8774a4eb03440e552178322485a937c7390de249ba939c3490e6149c62668712a4df19ac3a9526d867647ca935c37323e51b6e38182db0db549a628c8752a4cf06e428e8754a4cb02bc0675157a19e436483dd15720f5498e39c86f10ea5491625c83b1248909c692a82712345498601e8098a48b0e641fa521d9ab612e20acc159243937061b892451b81497e39e925d8de21d528d1c32f2345496e1dd8460a4b3031c0115257873648f292ac147065e05ca929c6f122a149461d98450a49f1804926c85d1101492e02083a8a2831b842fb91408b87170c39852498b86197a923c5070efa15f290ad0cf242936160af8d84a48b234c38e81bca48703a4231524181d2047291fc68308c548f629e86e120fe429685284b8a2df1534065916ea1b7436c2b2523b873612ec211882f109948b607080fd01860324916523989761824435856290e3150c1cd8871097548de42d88d2a46b113c34e879b8f362282919c3d31aa335442115231821248be2a5916ea45b3dd4915c157004548a637892278e721d52912c0e50229488e26c8f74a4430e6c7a9475b904e233c3ad521f8efe15f290ec2d90255486e8b684b8a2bf102422f481589ee1b842a284bd102a1824266915ea433152c2bb52178e7a0dac844521581a206da909c157025548463ca8588a41f0f24429520d8b7e0eaa3e0c7c102d947ce107831ea34f469c38751ef8bee0f6a8ecc7890f71475e3709080a39f1b5c16b51a789960f4a8a1c403089d44a6200864b087d44961078316a21f19ac22751058b7e0e9a862c1fd03f61e62845c4430f41420e1dd83f49b7f018c2764d93859a3c6a6c2c1590045232e237864f0846113c0ba8828917f1ddc6df48b98aa247ba45bc1cf23e522be28791d8915b15048e748a78a9e449244fc54f220922562ae9082912714348eb488d832244a2445c191234d1e363bb878c91130dbc845487b891a364a43bc559228521ce2ab910e90cf08a46c24569846243120ddc555037508160f2820485af153c2b441e983d20b5a104c1e5041108360f2820c87430e341d044518aa211422b3c54f0acd1d562a98754837f15540df41b78aaa06da0dec55503791d5e2a987568ea7154c3a9475b8aa61d6a22ac55108a9113e2a8844e88a71544229485b90e6216a412c8731049208e43988228f1f229c3c747a3914e1e8a42ec8b910b9101e45c8406888722e4221480f9172203a3ddc8b90f75219645c888a905f227c4174827915e209a431c8af1159215e45f8856905722fc4154859919621623fbc8cb0fed1ff63fe889490c31ff444448458ffa211240bc7fd102d1ed643387b48f4f219c3d347f591261fd23dec8930f791e2645b878890bf22dc44647af916e1eba2c4c87b0b11217643b85888a3f218c28f485b90ca147a42cc85f0a3d215e430851e899f2164267485590ba133a413c857099d209642d84ce903321542674407904a101a3cbc827080d0ee640c83b880131e5c00447938f2600223c7c78f0011482e37891858e7a06448c252098baa082e0f2820a8ac3153c2b05207829a06e62aa81b8a40b13f42b1c54f0ac5480e0ca81cd02a207123acc5530eb1420637990808a23155428851318aae44c28dac50d236945e60ed91789b670d146d950f9868643e2070c55d01c13dd62ae8f74a13f156484f43a787260e9a1d6c39307591b6e25986daa10f07bc843412b896a04aa100c1eb0401086e0f6821a8af7155c2bd45798aae15e22bbc5570aed15d62ab857488230e5c20843a987260ea21d5c393075511862ac84608afb155c2be427983de09e2231c55908c5117e2ac845e88cb156423244678ab2119a3bac55b0ee91db62ad876c8ee3156c3b84d83805e360a16ec1f105b942360aa908c839315740e4507d8aba41f20e1c55d038507162ae81c4838f15740e3476f8ab61dba3b9c55b0ee5226e282889aa1bf1c0486f40bb83de02ea849c505212548060ec80c9018647fe011813b029e06028a7c54b0aae07748a751fda19647c28fdc041087547e628586190e6147de09681b2839715740e540a18ab60d7405051098aba05741b99108a3eb157488451f38aba) (ReplayFast.packedGroup 6 0x217c43f4611a7b2184469a8cd19a460df46984611a7b24f6c9ef852909c6156c2ab84e50a42134c3c087830e621b0c35b861b0c22186421f83a70352341c9d9831b05c633fc1608cd1096e347a9efc4e309ca0b9c9eec31b1a0d4f6e9ec8d1527b60bc41438cfca7b7138c2ad855709a61e043c187310d6e0a2c69953d989c613949ec93d327ae0b9c178831b1a0e34cc1468cfca7b334d427184e51a0e341418d828f05c6329668182811a2114b6652852d0a4206cc17782eb05e6335c67893d7050e33829ebc4e30ab6155c26987810f061b1439853d58ab6155c3648782a7a7156c2ab86bf0f054f4635d82d0a79f17a410d4d299a5208cc67e53c98aae156c9e44c9b843a156c2ae837b1a2a34a4113823f193508662cc821900454eee2f2821a9a57018402e82b69a2f0e6c59f4cff89c2138c27284d319fe345c1198d2a9a0f156c2ae93bb1a0e0db4684c36b1699341e9dd855b0aba2cbc1b78bd69a0b138c272832105be0c7a67dc31106120bd2679ccf31a2633e41108d0499e733ec67982331a0d33ee113821f19f5326e6848c9b279b17949e5c06104354f263c08cf0a78f112484253c580a201d29e1c05100e1485e37c9216a78343cc9d553bf8a824c329dec5b70da61b929ddc3630ab615741af836116794ee62ab855d027a07829dbc53d26194ed6151831ca767156c2ae93b3163a0dbc5d153b38ab615741b0836316594ec6271855b09ca15741bd82ab06394e8e02993a2a75f0dec14b831c8417014c10553ad8ab2157405680f91a594eae02b93a2a753018401153a780ae08229d2c33d030d4e8e2ed8208a7430cec985539f8baa08229cec4f105ad4e6e10493998c064e5e43087e49a5b017407b4d019a0234b4689823719f54e5628485789a37143c3994d019a02346c11d8cf89a0308cc1208d00a727142c287809c8f5b00cc1d087ad01814e4628481df2261318e1d9847108a1312e6258c4508e2318a621c47b08ea11f46214c4b88da11dc625538f873611e4830538587da16fc02083aca6f7076c94346138122224c0c0861309d21e641fb52b389f211c42b14f2189f24dea6c5c4f905ad130e23a866b09861d4c26284cb0ac64acc22744c391a2234c41d9111089e130c2b14d818c2e1cc21d5c0410b7e0fb41d54d7f9ed23c8434d8f628487360411b822b048635fa6c0cd81047a08946c54d81a70a36029c6c03d01394e2e76a8eed044a3cb2876c9e70bee26f22e3c5c704013eee27890ec9f43121c2ba4f919f223eec13f8fa09f7b3e8c707828b1f794e2605d8643210e14e236bc6d70e2d4e1e1418eb2a70b08c47bb53838bc21c229c0c4d7220d4dfe29f8562a6fb07b40f5826ea67719547b65157829a1bcc27d83712676455c2b251cf8e761e728a6c4fb08fa473c8a6537b8a82158a8aec8d11076443a857c7390e2645743a9415ba6c607240e3815b215d4de68ad8772810b0374071802280f7021403d80228d0b1dbc3428770a6ef13f42b253758236047445bc0c9116d4dce43087daa6e311d499940098012180a9b7c73d26654db626c84e907f5481e98c9206a6d70a247c4475b81261d6a9b4c6f922a14d9e8f08356a3cb03248f25213894a047a0cdc19b24254d9638983190e9d4d8e0ab907ca6c314cc3b8522b82b648aa887c47908060ecc887535f81ca071a9acc54926b14d7607281c8a5ef4bdc38b51838dc2460a99cc54926714d6e28284a30af94d6624e857aa6af193c39d874aa6ab1414250857ca6430e6c7ab5183a30612e2886c85b118936365f2840317dd21462a286e11b1a12f2154c27905521d043ba479d8caa1d2a3adc61d094a0fe238ac6f30de230221e4c4d90af10f1e1e3884710a21824429879d115605c41e487148983051488691ca897f0ecc3ad43c7898212fc1e381710f7e1e7442988b526410f1e1e383cf10a622a438a53538a2a15929a8c5430979178e2f185e109d94d3e34582b6a69b1be4999d3330ac54d2e37886f314ad4d260a3816ea68f0e6c25d5345a3ba0f72829c6550736414a9a1d1110ac51b5e36b8562a6831bc43798bfca67f140c431912d0e2e13340b7533d892215ea99dc5170a2a4222439c54b10e54a6e27a86e10a8a4a6a99cc49b0af54cde2828578a66b0e6c7a248a786ca05344538382a667232443450eda1da0b5a998c6e10e254cbe285861907e94cb66cf87caa657003404c523b89e648ea994cd9f0e911e5e43c8796a64f03d4233524da49a18128abd15710d147a603091e8a64b0e5c29c53238d021dca990c3c50e2900264308008a63f475c36b907ea63b12e41cc843aa63719fc22f5319a1da41fa98bc7330ede1dcc37485df22394c5627581caa62744743b65311a0fe4c3e1b5819110d2433c90347f18fe21fbc38e907b919e41ea986c19106de1cf43f4530b841e09b2984c1fd04d916262c490f507414c1e0fc8172a60b0cdc2fc8718a533064494c5303846a406a980c61b0e594aa6335873921b24aa43ab80d106ba0722835c39b20d5485e0a69216a5ff22ec3a2516d897245b438752fd9b3e206297dc73b10b220a297cc73b10b14bde41288b2a5eb053489d92f38df2209c46752f18ef24652977c7d311694bb606381b2a5d744442b252e9868e05fa973c15301354b961dd845ea5c701fc0a98180a5c3218c8de91a6a4ff193c93f8422a5bf))) (q (q (ReplayFast.packedGroup 6 0x10ea67ac7430a7133ce370848c99d30e4c1cb80cb0881339e378936e99b3126421d4cd38bee207a668c25b0401332e03681148cc3167c2c88660878f1bcc19783c6996337147ef82231f6d219e87689e28487129465e4235848632c44338f7d046a363a664c393072a14341fd4cc7832233161b78755198713340dc4cc18ab612c41ca8ca38e0e328a65fccbf08da11dc4dd4cbf938e11c44dc4cbd87260e54048850d07ed32de24a8cb28c2714343094cb59c5e392413f8e1e99670e5c1ca931a9963090c6d08f9b04463f22657c393072a4cba654c25d0a51329e0c88ca0994b143c25883950dfe328e0aa84ec99433eec0dc4c9f82ba0c7a64dc39b133932664ea839b1389207e239919b103e1a92207c0df081e1182591c777257d2aee24981dd0af512362a2929509790d56246908286a70d5428e83529573183c95c467d8bbe18fc2d346798a0e1de437d931725e1192632886a08c23152c9ca45cb8a2a147489945c78cfa19e42d345a9841e0c722b4cb9f0dc22e822acc2cd148d14b61d6843a834f010c0d344e583ca15a2271d0f303ed138608391e8875f07bc13c859f0045069e2e58200821f1384087855b0aba14b40d382e305ce0b940d58ce906f60c4417b8ccf19ae336401a83af03ee1f542f3820500a6015c64c93ad197d0ebe2d485b90b6e16d469b8d3b008a0eba0d3c4e1021e06ac67484e5021e06ac0d384e30ab6157465a837b063a0a8c6788ce119ba09ec13f8cd70ab233b2296c4e1034e043c27184d303564f2429682e305ce1cbc39893d7193633cc1888d291a2914b60d3810f035613846748cb505823382294c5c100860802270c1a7021e138c272835d1a0e0c7c18d820f05ca4ecc29484e1066206ac673452989ca134c0d58182834f0c8c0d38d0706764ecc160836106c6156c2ab855d16f214868c7907e89c30d842ad855d06c62aca0d3c1a7021e06ac67441a785d2043c2ad85570aba0dec19f84e1034e14843c08d031a2209ec69145218aba156c1bd8309067e138417b82ed05d60b7c14e829f27a6334c6928d411a16332c69f81230da6015c2ed81e921ae0832270c2e909c2340c69e82890506348c1488d1089c3156c2ab8780821f043c29484e10a5a14846628287051633046648ccb0ab30bc42ac45218a5a1384294810f09c6139429085c719a24f7c2ac861106fa34741468cf905c64f72308cd13051634ba2acc4e30ab6155c26985588b8f138c2ad855709a63454143828b19fa34cc69a82f10ab31e043c186b70e6114b62708529021e328c6578cad06fa32cc290c52105c64ec2270c10f09c2138c27284d30a5a328c14e829919623414683452d8a5a14a42ac855709ca15742698611020607849dc829d05320a4c0c28d0500ba341c07b8d0f001a0a041428cfd1a66096c2e346118a52043c27184e50c22331c6658d07193e4f5a308c61115723302294c10f0a520ba43248cc71982328c6838cc706764ecc1608281198a330c1478d048c9314a41748abb06760cf459193b30582341415282990c912c8e27084e30aae13942ae84d319d232c467e81e102060a1c68a4abb85d214a427084e309ca134c6838cb119fa0a041438d0f05263452294c2e9021e1484294829d198114a608785210a52328c308c2810522330a294c10f053a14862908529198233e413e82a719e914a61438281198a0a9c6864521994632b4653827b054e32a2087c55b0aae148408787810f060cfc27084e30ab613942ae84d306f6341c65882e919fa0a1c68a86bf051a34ca087ccbd0a4214b42948d23021e3284013861105d20bac16f82ed1a06334c6928d410da6048c2db8abb05ee0c240f48d0b0f8e088c3ea81f69577156c2ae837a8c2334d465e82e91a06341c6828281051e3442087c5570aba05ec08781e08a53148465e82e9050e340a290c52d09c6156c272855d0c22148455d8d23197a2c8c1438d030a520dea591cd23197a09f46884abb8a5a14843088ab90522329465e4ab985c632d2324ccad19f20a04686452985c64ed2290c52d0c2232dc55c8abb06ba14ac29484e30ab6155c272855d09a60dec3c087830e621b7417382f1063a34040f682ad0546085c2908d1f03b22c8c67d864b0c9244044bb865512d933ee2ab855d19f633fc3a388c5222234c483f8b249a6306448e54cff8ab615745e39299165533ee3e590cf1b3e21a43a3907f17711d1e39d87469647156c2ab855d15862b1454f93bf1579148629585290a4233ec35e86491646110267dc5290a4210fc21d865916470e4c8804abb89c6156c2ab855d09a61e0439882f127420dea55ccab90ab6155c3c0861b0f052ae62ad85570f0614a436185210d6e10fc355852d0c2215742ad80d1196e33fc0d48cbb06f60d742ab87810e46186417a8cfb05a633cc15b82771a3e076455c85590aba2c8c5958b21163e19542358d38957315642ab819106a61fec888871d23962aec55c8abd08e2362a68fc55b0aae15745218a45143a4efc51e4cbb8b8232ea67fc4e509a633fc0d4818499ff156c2ab855d03c2046436187829977098401f82009973095c9e64cb78c224f5c1738cb589c6156c272855d275d18463088cb3195e0df46568cbd195e156c2ab87810f064f549e993d70e161a3435986c5196a32e41788cbb196e329c2e8862f089216bc11d86010ce2) (ReplayFast.packedGroup 6 0x2bc2a17d42b1e7950b62c6859d0dd5300e3798c02a8573acca14c1691aed509e0ac87071b0a008c10a831ea84b1724a11c0450f3150863838772a5ff1cec68f92fea83f198c7b64d039a0648a2a0ec4d30a7102c62ad80bb016214e43a08278a83717dc18c54198e0e1dd43a093b5041e00c415a45dd8a8e1772a0bc46d26fd505627a917aa82702c40675411892a118a83dc7cd20f5503e6cf879ca8071bc48c25243892a1a0c92153518bfa150c1cd90168bbb1c4ca0188aa873f151c8e7438f816e0aea02dd3510972214c091839f00b6177409987bb071d4a8e9518274a81b083c15a5407909e12e233bc67726454a8e951809882b3065c0ac540586de497a9fdc6e127f5339ea03940d185e04f4901853f281e339c5e884fb0ac621b443181cd18721b848ea8b9d25725012a07c477182246d4530540d985e2b7ca068bd1263e30e2a06d40d1871339e27d835d06ee339c61d540da80e057461784fb032a5034697907d18760d74929540da80e502e0e78a6098071bc460153fb8e724feaa03d407187150260688466a80f30bc9fb8b46a80b429460854039b3e4feaa00c53f27ea21ac6cf91cea7ff018404d44179b3e18242a384f50dc212e420b9356a14b11dc1cd90a50ac54ff632a8746a7ef151c27d85651a7a1b849fb53fb8caa1d129fcc21722394fde4358d9f10d215542a381910e76216420bc4170e890f6e2fe83daa767143404892c1276606021dec3bd275d4fd629f9376a25f447c8979376a68701b40969342a7e70b1c521431986321c428c2c14523094fc62fb85f9146d4fbe1c091870e8d4fb68c383849b5b14142458daca17f0da446484c7217d1f260c883610f924f929f5d1990e2d4f8e9f19036a7d3461c1c453e1a19e43649f053e786d2415428e8dbca7cb06441b09174a7c73c7c2b9902ca7b74f6c79e48c98de20da41c391750ffe147446453e186d2497428e91caa7bf0d8c9eed1c31a51423e1b081451a62423c18a53dba0a215cc82453d9a19e43640dd851d24b94f5e0c883611a494f5638783190e894a3620183b325194f4e0f7922f0162008a9e6c68106ea0aea9e4c4910d0615dc26a8464a69f1bcc3788bd6a57304f495c521b8b3607bc2d0934ea3ff0e5425884ec8d43194c35050c5a18a09d280bc4f52435401e26c91fe80d7038c10a806a9fe3134426f81809f233e447f8828904f6401a7f8d03505063fc27fece3b096e377a7f4cfe9051609f47fe4fe9a04e0a147f45011a0223a2c2249016a77f16342ca86268257053c09553b989a2137c0c152d789ae4b5a10cc21904354ed6292853703654ece687850d0122032490085930b361e64311936ca4830b3424a9240a76307c40f6831c8d630b3408d86b10571361e26a8d8680d70ef40354d0f8122343c6644dc186c237029d7c3fd07ee16fc3cc53ad80ba00ec04d5161833204f41a3916102fd4e961608b8aa6df065c0f882dd0b4642a29afc5790aee12843bf53578a86215a90ec4ff0a8e0e6c370921d07a54d1e0aa93a48e231c442628718a68711e42fb8c4aa45b1bcc19486e12459486e90d8718a65f05540478341030d33ce27a8cf2a3e70dd43838155068247ca98dc34725854c5e06781b281df03bc84f49459012495a4a1c943128a008a982c555149a294452a93570e764bc60c8840322194b2e4b0896300454b060a98081030148c6284854b0aee020c03c9230a573025497452a7827a0d1c0c1529f86c648f21e4c1c70392149c1e452958de20da464e525b891e496a946c6f10e7a19ac9465257858a0e0292ac46f2347100c32785f7234548f637885430dc23272916c4f526c947a6282848b0aed47462a3839b2305468e27f85470dc20e6c970882d0845113e1d984030a860e6c1e9881b02ea21642278737254d44060e481c709b2149c2bb50f38a8e1b841cd867b21db477425c50af89263eec7efc4d50aed3eee074868908c93e86249857709aa1364230853503853e062a193469b8b166c0f681ef0b421a2c15a4dc186be0d8c59e4da18de242ba6c7c54726ad0aa605b82a88217042c9164d8b839e4b026b0c4f924ad3506281930484e3140c1384d3f829a3702625c4f31ac121c62798870915f1ddc45748a583de229210cc1ed0431310e6218c4a9a7b13c491e4d3b8a06468a69cc54d2595101e281925487730e44203438f871e0ee2689c55b1a252aee2a58aba9a6f1ce485144e184a2138269ac5491f4134ce28392f09a5f057494f487b8ab621ea68ec54b1a3918460ed861081c3073c0704d298e7a0d8c92e4cc78e720da43f447fb86ae1fec3fc871d119a331a692c7d103751dc62b0847d10de1c0644e86a48cef1c14380911d0cee1dc2691c4710766113a68fc5550e76064442c48bd8de222f41ee4d1d83ba42da3f0c1cd0fc1232e2018547119534562018c629a2712c41ca850f0df613b2261c73d098534460e7819526bd341e68389d10ca627da687c5990b22189c121862299d3167c2c88ce90cbe34361c983970a9a032c24f843a9a174d0c462485189e221423a7c5470e9d341e32a8651139533a62a68ce89a0b04f46d94d03919a367c3a24d0187260e5c8e84cff872e0e5424980e908c133f61c983970a92127421c4cfb87260e542cc85910a0a128c1fa83f70126188a658c6e120e920d66588835046208f47c04cf9893a)) (q (ReplayFast.packedGroup 6 0xe02a5ac4ff21e6323aa59d12b149d52c60aa833d030950fe6198a5f186a151c0ec86f1027a4c6c5cd86e1073617f48b653d58bfa405a42dc44f10b545b627a916ca20b083c13748498de243649ec91050eb1113e20a8849089e286291bc505091615d284ac70706ea49fa227c41510924f5468e8aef246e2c44a58832915a611e42fb84ff0aaa0644a1f8707212a2c0c1ba844ea12b3474577839b162211e40ee841309264252a1fcd1d15de2c4423c870b0efe2aeca1f54b1873611e42fb84ff0ca60b149f586a50996228441183d2a46f212420a93d50a8651e458c81dd0a9615540c8923708064f2458151a78972213430488211156469aa45d0d91a51521e1b0867b230e0e0a424c8491a3a4f5420a86e1290e2844a4594af1429522e68e854b2916286c91ec3692479521e20a88491a3a14142a393d50a96122c2ba94b12172285432786e10a8e06441b0944f25fe1f2c2009487037552c637084f50e161dfc50d86f125c22334467860910c612e438783990be20d52a57c64f0806151c97f54a78de60ca48e852e186d248a2681c3691a05267e13b83589093151c20a94a70c9e267c424949115d21b84a41499f89ea151c506839b0dc217dc23c92e1133d2126424854b0e16077455d90af0efd52b61d99232a957230443188bb219e52a638784cd1b2d529e424841515d6524627f90f29093151c9ea8415109213d4a538a0d14220e6c3709490a94f51e432a94a69093151c9ea84150a9642e427a94a9143628341cd86e106d22122a54c54b03ba4f22424d229109212e2a53c547294e0da439c9229224e2332a53c4f50a8e50c437094a5a1da1d1aa51c6dd0cf54fee99692aca7ab10545059255882a2b8c2a3854b1a3a077456b93fb15be193c2fb93d5215e495456d53d59a3a2b5c27f8ae315ca1bc439c86e127a94fee20a8d1d15ae13fc571854728f24fec57254a18bee34eaa4fca4d150e29ac37991d0a93b12dc7a2549b8dc2290aa4cc64b0e8d525e03687c0a92b0cbc52353e78de24f9a20ad45f0829524e7ac8f39067618a2a48c46b080612e4426882f0caa108aa46c70706ea1dd2a42c5f70d49501e383837526454f2607493c8a67b083c19d826aa4ff1dec9914415828a140c20a920b18822074532510581a219a484c481d8a86104c68e81dd28f2305461c839b08f217dc84a84931856100c1d983d3103a20ac3298422a12b3d3c8828f58882b1054a4694070a96522c0a281910a8e2984370944f0c9e1f2c97f81b70802100c068909514b91d1639d854724fe1b84423884b1a3e2304201874514ba193c53090b98ef619fc248933d217215d2a03c503073e2314427927f8a8e29643709162882b0774a0384152909267e41688c124fd1056197832328f2077468e85470826198c32a839f1176433c68f8d3108060d74a488f53082a10647ad8df70926030c06481af179a267c4d09426a9230ea402480412855501e68e9406a7f71b849fd839b21d9501e2a381450a06482c1cf8c17118a1b841cd9406a91b0514a46548f90ae1f2aa46d20b14cd52162a58d1d28f2140c37086552909522e3bd9154a9131d149ea88c50996208c1ec548781a24252a42d0af2903151c3a388c110c61c64a40948388064bfaa40cc270bee3032a3fc70706ea1dcaa3ec12d19e551ee253877ea8f31dec8a754778f261ef409954758de60ca4389546586524562310c5bb0c415036194814d20a9216e42d8add28c251d458581910e760e7c45d88c7219e1fb43fb880906b20d5c13b82d3281a2b343798329029a0c1492b8381037e080c58382bf01a21a0415b540d86ea5034191833328ca0c5aa06c37524ae0e0458382bf05821a04a068abca8eb216c56e8b0d1a5223346cf839f161551ce2019356a8d70da41b28bfc90b7517c42d541f85820e22a0cc6e10e91473e2a391cea81f200428e9126a39f0e0ca07905490b730cc42d832f179e0cdc5cd8323036a1c2c107888d186a0dd418b91cf03c20dd420982e5283219543c3941ea39f30cc4468c3506ea1c1c385946b0a8e473ca38cd1f117551bea3192291869216e619885b179e1bcc2a385030caa51b6370936490b730cc4468c350e0e0dd442d517f8ede45fc3ba485b9866223461a873b0a8e1c2c8e788c510b651ac52f485b8322155442d546b8802100c612868901d21dcca088786a81f200428e940e8f2b1e543f15469841e0b241595467891e346291bc73d246e34a2a32c20f1579518e1b0836f1869504633f9410a8330b2c3409418a8c30d8456e545f866a46223a7c64f0e9d0bfe17f821aa8bb16442cc8622a8b716642d1870923fd486e0f6921a99eb168c2cf839719e951662c885990c41458609e931b22c1515e2c9859b0c4551562c9859b03da07ac310826ca8a7096c0d35451818645a2a27c55503221cec20b52138122484aa25c55528962a1aa26c3a9074e439c02085bf04e9512e0c8873d080648dc92e4d7d813e35f228fc8270a3d5126378873d06de46c2a23c65327d551161f88628a88716342c78742a8833e9c1438e48a87f2c64577928d160550f605d8538885718f413c4427884e144c21552efa1024bbc95647018e02230a906c3e5241950ee23493daa87308541904ba79a3a124c5d3445988b214e2a1bc4d709b20c6aa1ac6d50e8550ce02e80969a071ce468154318736) (q (ReplayFast.packedGroup 6 0x13ec19488a687f71bcc9f543b790b6016c284854b03b615dc308870b076e0fec8bc877f269e1244226836f0aaa064439e8755119a513c9ab8719880630aa226c4a714cd0fee1db885b00b614242a581db0aee1844385947b07f6016c42d81db027a142422683230306050c905444d87f61c641db805b10b645e40ed854b0a1215dc308870b0efe0da42a184f50aaa12443a7944b293e1b8497a87391b42113469f474f86d21bc42a184f514924744a2543fb8e320edc02d885b22f206d40ed837b027a104c1b0874f07f60c8c199832902fe2f845c9808907360ea47a2474f83b6152c28485770c221c2ca3d43fb876e016c42d91790e3213d452b86f307f62a7238cc85b00b6076c2a583b70a121c2c9af463b873618ea1fdd1d114e90ede42d805b0a12152c0ed85770c22104c385877b076e04f48bc83fb064605fc38c84a32636020c331862b07521d14329874f073617dc832474f97920cb45ca474597a20cb45ce471987f6216c02d854b22f20edc308877b09ea29945308a470dc2193c19688330e890fee42d805b03b6152c8bc813d076e18443bd84f50a1215dc23487190946124c98d83fb0e9e1b8440e474f8ca613d4350948118290fee3a783fa8e33150c27a8a6514c2291c370864f0bb90fee608935117390ede02d885b03b61c641fd86e1027a0edc1918333065205fc5c8808f14a90ede42d805b03b6152c28485770c221dec38c83fb027a1b8427a8469076e1d3c45a8493058a23dc3798365029a22e447cc5f7288d23de27a8bdf17e60e6c2fb83b306c2495c8df83d2916b216c02d81db0a12152c2bb86110ef61c641fd813d076e1d3c37084f514e60d8452a85f70de61c5c449c94511691d3e37084f50e1615546008a9518b21bcc0a68493263631fc86183b30bfa4bda1dbc85b00b6076c2a586110ef61c641fd86e109ea42dc8f4874f152a0d8454386f3029a0eda1fdc71900b6216c308877b0a12152c0ed857708d2224c350813d07f60c8c194817f0e9e25fc4c0923114911d3e2a190b723d24c121fdc85b00b6076c2a5813d0a1215dc23488930d421c642a184f50e9e23dc32783fb11f24c6c9168a4891ef1d3c42d805b03b6152c284857708d2224c350871909ea2f7c53986f306ca053424988b9876e31323a7c85b00b6076c2a588930e3218443bd854309ea42dc95c91e9260a0d843798713115622d46cf88090e9e4fcc1c048938e32016c42d86110ef6076c09e889306460ca40bf8a51131a262c918489390b6016c0ed854b027a1c64308877b0a8613d4284857711ee224c51b931b21e62f6c45c8baa946f13d48798a6e9127076c2a590b7257229441b08893147d23de54a84a3263623da47cc85b00b614242a581db0aee28dca578ba687f70b1c2fc83fa91ef31649a88bbe9067076c2a58543257247a4a418b988d43150c1cd85f70d411c6602d917910b518ee27a8543097112b63e9883287f7466438c43718c961b3a181d0cf029a06441b58d1f037e1004a0440d3858e17e419987c880b70dc452f805b147a0ccc54786e10a8e521a02dc371151e1b8427a854710b618ec28683c314be034c0b18555082602548f98a4f0de60ca41b2814d0e26460c45488ab07321fb44298609060a0c0c1d883f707f61874256844500b522e61b28893829a1bcc199867b1176230446387ed10c62024182871104560e02402c5c5074d1a8627f91a68c770dc45368a5f151e18ec51e83330dc24d4231dc371151e29b427f8a5f01a6216c8f994a7149d0ede0c8846f0aaa495c16287ff100a433c429889d037e1134350437190b60edc1b8863b064604f496f463b90b604f442d80910a1a07640c0815509ea4c6c45c8bb917f60b0431d880310c646942f885f91126321a45cc6e109ea216c28681d9012206040aa836111721bcc389944f115522e69d2865527dd0dc61db885b03b20dc41918333082e04f4961441789ea2ea48798bb886e3216c09e84f510b6076420b86e12636314c5dc839b05820dc4401863b86c20e021b8c5fd10c646f48d2871717f6132c19e83708c27461c1c0441789ea105a2eec6f326c9105e42d81d92636177420b8c528bbb43cc5d483610caa0b049f744178a8643cc1cd93d517710ede42d81d9186604f498d8b9b076e143496f913d06462f3c379873b09ea1b842ee43b7827a151c60784f50bfa1b841cd84b922da405c42684cb064620841b8c3d700da05fa1aac2c12385063e694818d8c76495a069c0d3031a0d545478a911516151c370818e86ab216ca5a818d247a143409e80d30e161e040da841303b24b7c95c913d0cc64ecca3582e906f6416c728828d1f5d063e3278d02831b034c385878110b606d42098c3314be30d4a1f8ce7027a303c32792df067a198c5e7837106f6416a069c85b02c61554a5a94bf247a14343098a8f11ee23e454885470de21ce497084f50dc2233446788d111a6340c304841710c620ec38e84b9097a06340c7870f073200dc20d81330be21ee41aa87891506052c1db80d31171184e09e850d0826076404884a51b0e184c1fb8045297548f6629923d18a953061bd8f4ca97f26944d38a5f181e0764048850d297b04f4960920129770b3490954b590b652d4a1f54b9919a52de6cf879d8a8e1e72a5ac85b027a0d84a5a8d2911aa202494f8a8f03b24c6c5dc82c10666) (ReplayFast.packedGroup 6 0x1c52182c39d0b963cfc2e58715073a0c141c3d21717210c163e485cb0e2a0da4378839d060a0e1c46490bf0ffe05342fe85f921b24f646008bdf0eb212844248bf30892364c52a43058f920e7438a83690b9645f418285090abe1d4438581b506f63d343bf9191242e1fc61db8be8860b1bc4569814d20f61fc4182886304564b423e4c5cb0e2a0e743e48333073a1c542e587c906d20b041c388c90ffe201c263814d21b244445fd87efa6a649723e4cb9122ae2ee22e5c39d0b960ccc19a8ac322f20e742e583330f921c522e5c5cb27be1c522e5c39d0b961fbc199833522f22b0a3f7c5cb22f2172c38a839d2416131c0a2931d28922b0c94385fd15dd172e38a839d0b960ccc3e4cbb90a7a222a2e5c71506d21c2c3a887811e9a0e747a1833d06123bf42e5917d04562c2c27d94488b972ee42e58ac28e2b0e740da819106c23aac3e48c090e2a0dec194814d0a2210dc8ba93b30f9a0d1c43187ef178e4e9418247c992ee49fc284880b0f920d841c287ff219e365c0a192a68f933aac1ce87c91e7f0ccc1948b908f93202c755819112ee0e743e49175172217e42fe8c0117be1dec9aa480b92ee49fc2848eab073a202c191833306522e4409f93d5058a3002405d27f1d560d840c88977073a4b0c1a38f431e6a1dec3b3880b1e7d4b4627a871690170e0c82a8803098e13340a6886310163002961c97724fe0e74308877b263949fe75586669e974b4421d4eab92ee0e7493f83351d5645e458c4eab92ee45e493f833506660c8c1b0839d15863aac383836103220dd4107831f028606e2755c323057e0dd4107831705ca0b9c1718eab1e964e841359385293949fe4bb839d24fe45e49d9527f86c24b0c1b08977073a4f843e493e5028a1c1c1ba8f3524fe0cec99a53f3858a2c429f0c70706c225dc1ce83751e6a49fc19d931ca7ab1dec8c8935517d22f7c1d49320827f022409f817ea79b194c78f53a5845613d48d2517586ca05348ba5335962217e4561531d858a0b045df52ed88e6524a4bbc39d12ee4bb4a328bfaa5db0e744bb8c8f25da0ccc19a8bb923e62c2a976c39d12ee323c1b0918916164b0e19e92ec92ef25dc333839d26a20c8c1998329172204f49618a54a47b14f444f4667873a1d541b0866717670d840c885111a622b4a4bbc39d0e164e9419e89770f023d0c1998bc7027a4c6c54e45ed86ea4abc2f68737175b0b4c1ab4977827a0e7498e833306c21c2c39a850d067a055438393b123e60dd49578977175a4ed491e92d9266a2eca98ec33d26394e961ce93a52767517c58c53a5873a4d441998335158606441b0853d20fe227c43490cf037603441c282bf058a2c449afc20f27994d461b081910a7a4d3e44f8382a63b0d84976439d926e0e72982cd9f123f15143a7c6e10cf5105e24f843c873b247c09e84171246247c1ce874f06460ccc194817f1716023c52744179246247c1ce870b067a105c3c08f4306662eec4f789ed067a04f41db815902fe31ac044807f25a9105e48f813d123e248c1ce874f0666105a96ac02321524b5220bc7350a1a0cf40aa870727621c2c8f992af082e25cc91e8baea5db0dd479a52d58a9a4bb2957c70706ea45fa48fd45f123d48f61ba870702b24ed406380cd284e361401182df2871247e1ce891f124713ec5418875101221ac6cf88690fee15040c883612479247e491891f28c2064427a85450dc219ec45d88c5219e347c4278d970376505425c8149029602a401b9476a52b127c08d528186c249c6162838497571944638439d873a142437085450cf6521c45d88c50646433c4278d971756505291ec73b06b20e14916c27f0e9546462a4849b0aed42e63dc813292770b041628a3e8e6b0cf439a439d873a24de2a286e125291f461db8a0e873b1f4444d90b926721deca2f84f5127624dc57885450dc206441b0867b117623148678d1f109e365c0dd80a9282a12e40a4814b073a51da85cd0b90fa1460ea2f8a1aa173517c85c84f50a8a1b8450a889b0cf622ec4608a0d219e218c2fb94a8a173152427a849d019642be37091829fbf46441c44c4d8a9242ba3e8c7d111ee517c57d47d191ee1f443bd8c4d06c23682626c74f06520cd456447d191ee1d3c19a8af50e763f7c57384ff0bee15143708c4c8e9f06441b0874f20aa200c43186e112fd1db6893880083731f440dc467fa17219fc24885230a4a117c273876ca11311ac96a4b99841e1c1c1ba831e8b9713ec1b486f1028a4f842e58869173242228e2c4fb1505469e2a491a6a37f1514a0a51a7a72a15dc24d877ea3331bcc19492f69ab71b842a283b309fe466438883230306061c096806d282a356c1ec51998a8a13fc45588b10c122084a0a919b025a01b40c051838a8a19ec45d88c51a3e45b642790f388024c72832c4ff0bee405e1d992f6988b42f43884bb18a8a19ea5d2cba5188a17f45d84fdf9a3a283a5d2c5f90bee2e926d0c3751e9934fe39d93ed0e91340e2a484871fbe457a626d4ab0e912eae0a191c49753121c2bb4ba7a50221b25ccc5170ac92a0e2a085648f371a8c3cd845494db1dec99c4a37941a11cc508497f898e49c24a2c2c50c9123de2af83b69173151c3a58519084522d644e88c2914f0ec4957485b858e0e22419c4a70ef615f240ec4790d411d56194833515a51d3e1b08382889b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8427a8d1d18161f0460e85f7103a2f2c0a686f30e1e22a486c885322760ec41d98c231832124c7dd481d983a17dc28481552432142423484931ab630623e0c509094e4862102c347027e08148534719876611ac1ea40df81be48fa260c8f700b5052e2fb84032959049e0a4814b024e30cc38c87c1226213642608323065e0cdc5ea8b99174113060a4814b024e30cc38c889b182a4d643e0877b187217dc281870b032230e444d8c15093a1fc409681410982446c1b58c2b25da2f523e0c14b0292500c6204719829605240b181271866495461045c588e6466a0b7c5c50cbd052e0a5805b093a032c37085450a0605140c8873b19ce04b43e0917b00da211c90a811682970524093814b0e32016c28181630e7605bc23484a30a8a1b84977888b103a495460585f70ca233cc0b4948882df22340a4805b02c61b84977888b10a205bc611488ba4aa2f2a428c14900b6058c40e8323066e222c2a588510aed222e92a8b96903b0524093814b0e32207419d86630ca23cf240ec14b00b6058c68e86e102921c2c3149255174a3d941768f3a8e330edc60e44158a060cbc37992f68297052c02d8a6d028a052420a8337111a29b425385030e162e8c06586670a8a1b84167812d292e047a20ac05b0e16199c09688148297016c0a4888d28f2052a0b7c16324a9052e20a8c22824f1c2c2af888b0f0e05240938c390e32032c0b1814b17aa0cbc3798f43229a0d3c60a809309320b2408f414b824e05240a2920b18821c2c2af888b0f0e30e438c85030e0e052c0b787bf225a433c4368d3105ae0d7423a87730d1230aa0a5c127029205149058c410e16157c44587870e320c8c19b8ba11b421c1c065835d0ede4ed4107814a82df032c40e816e91171c6424f80cb263206440a281b701a2462a38cc127029230849fa8869219e21ac29f855f028a05243858555255a34c40c8888b17aa0d740db8c410e0e03448bf87370a66398c3c3877310b21a2438c4e638a7e5044615840310ad049e2af8126878f0dac43d405b8292049c02d83c70e16306c4d289a709ea1b842a280cb027a47c47df85351cc642fc3c345958b2a197a296c0cb0a9a47c40bf8fbf0a6a020c2c9852c9f7f43ac8f8420589d24eba093d0a5078e032c2a6854109f61c2c09e91f119d214d40cc81970dc242fc3c38e6302fe020c03c9169024e164c0f585a50409398e17682e91cc63efc146828120ee4024862c63d210d42fe065854d093e34e421d864b07325292852c3c70292150427d813d26361b849fb899b133a2e5c39d8749118a230488888630ac647542348bcb067a44f40ac92df02fe1354605916908e2103c60c507b8a9a14d48fd90a89ee717dc3884bdf8c9632d4142828b1fc9214626c8b989093024c30e875b059e43121e3c3c7029221249fb805a878f0f1c5ef885090f715048994851865e0524385912f18362f3c39d80cb0a8a1b843a488bb118a4364427946f237e2076096881c891b1b143c343c7878e0524246884995ba2b6439d84fb20f62b5c370854109f621443a4812d118a339c88884691e4112361e3814900b613ec2a3887b0dc2429456b43c782922f7c24688490a0605142aa915718362f3c607873b0dc20f1c09690be90932f7c2468503028a0524385854126ee432c434886b10da04b48678d9f225a05cc03691a72946032c8f8818b036e034408b849f0f0e1b847b9448d829221242818c1b21da1cec2a286e1181e42fc09691bf091a211c304864b1a3e22ac20087111a7217dc61750bf8dc21514673849f185e506c3a448498a0605140a4870b0a824ddc865886b10da04b46cf8863225a05cca5190bf0dc234f43888f73079e21243c051a7a63e2f2a8abd12f18362f3c24c873b0de61514370929b025a339a897c54126ee21ac6cf874ea0f72b7456c873b0a8212643708ce7025a2142673c0cb0a9a41ec8f8487b80b6151c370944f115621ac389939d0de211ec2368ae519ce2b6c32a887b08024bfa876d0bf025a432c60d854d0196126439d85450dc246fc24688470c96347c200843ea197150489750bf9d56306c2a680cb23e2126439d85450dc241ee29a843b0e920e648764eab8e761f7637087dc9b270e648654bdfa802016a4bbd1e106b1222619d8b989093302c065881da76a4aba06ec11b023e037402e80228fe344c426b849d019634742a5866723e24ed4a3c8535087610fc2e2865f075a18dc0208775023e1f2614e81168e2b13d499846679a3a152c065849d26b247c43bf85351a7210ec32d86bf075a010408f45cb8dc22072227c4ff23a110de92c922e873b13fc96443058a9a04f41a3817f027e01fc85481b302564962102c6eb05e9052e1728316829308142af8149060a1c543a8839d0e1606d41bd844f068e052c21b87f0889f0524333420582921c2c38a87510f0206d41b494c08293113c8bc8148829714248d341498e161c543a88781060a0da41078efd089e055419d82f7043a0644905873d0292052c3fd820505a61f7c18e90d525ae07a417986d31ee5113e2e587c9066a0c1419d871506d20e740c8920b0e7a050c3fd82d3041e0c7426b8a19066a0e74898844f15f11f2638a87c906d2202e8b8925e8f930e742e5833516161c541b482bf09f61bc492f88d31112222c88880d10a7e0b5c57c84691432032c08d45cba2ee) (ReplayFast.packedGroup 6 0x644956930d1a6206dc5ea8c4106ba034495787370a660d6c5d087c3182a496c96e8c2a86b70874164935f06b544be191831a8bdb06d42af81e1022244bc1b0819109f61c2c2af917b22fe14fc2b28869219e1fdc95685ed228d45fe4918a7ea2f744bc4918a7f0a7e4c3454e512f9d56299288dca830aca14fc61045d3866a0e221e2c4b1264904462e98111078a1c2c2af911b03220d84897511ba236044449183610322517c8a68b10a267051419a93e4a237174c08883c50e16157c0c88361223644be83f88690fee17b288dc1110ba60f14491907f222b0d840c8886910ea433c4048d3103760e0c1c280d106660afc9af8ac2a19734e429992aea183202493845d38222174c0ec90c112462a72860d07f1a7b522c43443bba0fe05141dd45d3a0fe21a40888d3d21b2433c88585d29a7b248c088476f8ede29625d9c5f70d390d060aa83410b511dbe23e8a608d0f15041ee41119d5604440ec8a64874721ac6cf8b94822341fc1e281b50abe0784088886910da218c8968d3d07462b8c86c940503221fdc8678145233a34c40db835d01a21a34385855f18820d6e383878717422ecc3b7833b28d20c5c39b827705a60d6a1d1cd3d15c634f443490d9280a433c1e281b50abe0784088868d019615343858d3106ba1e1c60a89b51366310424c87070ee64abc3438533223a0e8c21d4d3d90d6367c5ca81109767083c5d04b958a821d52244c0e90912190e2048462822341fc1e281b50abe0784065854d0e1621a443690cf21b2218c8968b9507860644a028bb315be30ec0a28d31233a06dc1ae8b9d01a20cec107946905920aec321827901761a1c0068f4b022243025d9c49f17652e5643583c5036a157c0f080cb09f62e5424c90cb176721a486c940510d6032c27d8d3d032221b48968869219e2b8c0a281b701a22ecc1668337222a0462865cc391a7b367c3708d3d0732526421e4bb398822e84166935e972b21b48968869219e304456b849f03224a640a281b7182e0344166935f02322e54036833702e50f161e2844d078a13ec9878a8321950f1689781d9078a13ec88d913325021ffc40390cf22222a0c5d951578f8a1d2a8a6d23d24e144be1e2912f228f248c52a513392463002897c4fb22372f545e88541150643b643590eb9b3e1d5639d86510e950f161e2875503b243ac569844d15c543ae49184fb150621a486792ad158d1d567558a65089a29521e2c163078a1bcc7558bd50eaa4622871ca830e1f4c1443543c582c60f1438790cba6222f52387c75526a10f160a2868d082615541e243f58c3a0fd21e2c4fb150621b4431886b0c1221a4370870f0e260cdc1e243b18cd20ec495b45d3a80a2c621e2c54109f645ec69e8853006e16b42e983c50c060e84407888082b304e40ac50bf8812121497250a58e0e083c15d8fd985520ad25d3c471174e4aca6ddcdbb1f62088c7ec413f868e04fa845c4df02a6451a804c13d02fd3efe2fc91a49e87053c09b818087b702fc1ed4e6385920f6a6d0cd0d1359356e01585b503ed339e19483351599312e036827295cf422c0384a6d851a3c7a459c89f070922a62e683ac91171ff43f24877a5d6201a438c6f123611fc6244911a8fdf01bc84744a389f6128a39ad0e320fd128e3ff880721b244443f7440f83e207b419043db822a047c068846908a10eee0478868840b0edc573412784524e8a06fc2c505822ed2047d0cf1b2d01f61dd8fba80d701f40af806a80b70524093805b136a26cc57187351872081460a85f707b64e442848c2108f2037c5d0808f068e4c6c09f8187025a04dc274815310e2008c1d98c2b0926103a06fc1270292016c57183db0a121cd461c8205182a17dc06f8bd50de6053427a870b0aaa0cb497b83b1076630ac2498fbb243d0f6e0a4805b0e6a30e41028c150bee037c5ea86f3029a13d40938ae30e16155461987870a7a158423e886910da214c43191bd07661c5c615832307b630842448f5e840b052402d812715c6024428687f12722128c43b8205174121de38587350fe24d6c3bf90b70a4a128c093814900b62b8c9c8850d012230e406f8bd50de6053427a8555065a17e497b83b107ee4ebc024804525b6045c08f82a110a30a743ba47f180b60524619805b029214f40938ae30a1a024439a8c3901be2f540a684f5136626d409e92b925822e8490085f9234a22a445990cf222206441b581bf0ac6034423481168e6b052402d80df17aa13d40938ae30e6a30543f88ba1103b04f498d47f18de605342aa832d0bfa4bdc1d883b318561f0607488768e6b049c0a4805b15c6143404889b3136a52f206fc05b0292049c57187f12722142461080df18721f0460a934726861cd206fc509265e2e849c88c21136626d425385770a46207460a85fd268e1cd4036808300f204b409b80231896037c2358c2a903b02449a347f1824e052402d87f115c50f6e27a923908ee0e6c096931b02fe2e8403683da8fe330cc3e08c150a7a13d44d989b5027a0cf498d8fbf02fe2e84610806d0bfa11dc1cd92890ac51f06048850d268d13061db8c2080b713043e0805a8ccf1cec2a2932880b7049c0a4866715be130402d870b0fe21cec328947c8ccf13d437085450982049c0a4870b00b651e45728667025a4d148bd47c1a722016a260c1270292155402d84c115b2)) (q (ReplayFast.packedGroup 6 0x17840fa81e3061a0b8416f8ce4861b12d42598ce3060e0b72170c7290e4e17942dc806683c7179487f8f2f19d633b418681e31ea60b849d645e185d2333c6668e9f1d4e3a8418385e500ce18ac39490ff1d650a5603482e9052a3a7c750862b1d66178487f46bb8d2220ca315c28f05063a8a14ac59d09ce01a417482950c561aec39085e50b7a188c36287089067112423f46bb8c5620cc14786ba906718ac39085e5052e0a3c419828319ba336c18681e3096e3c12186c4d9061a019a419ced906a23b42390c7270e130a3c9ca46bb9dca0a0c787462b8c5616ec14b86ba8c57179431587090c461b147b6470999da33ac2f2872900ce0c2435dcf47051e0d44785462b8d76198c9e885e50d76189424c829903da197c2cf80cb022e0184043916e852b1674034829503eb3bdc31585bb0d7616540fa42958b3a01a41748ecf0c560a5477c82831dd20a346f48efd0d8a18a41688293021a519c7358ef30d22112463e805b16d646d4941834e8c571c9c77e42958bbe0a522f0c7271d6d16e61838f3280d316e43938f2480cf01a410d806709d916e67528eeb0bca338466f84e70b3a16e410d834f00ce47540f186270b7a3a9478c84b71e4516e62f28ce119be0c340f18f19096e0bb479144e789ce4d442ce830f0e42135c2758181069d139e2ce8eeb0b7218ac2f0872103ea3bdc27384d70c52188c2e085bf1d9e0fdc1468de90c6b0434168429583ea3bdc35782950c463ba42e082831d9d16e62ce8eeb0b720b44775862b8d8a3bf22dcc7210bc207d477b81071bd232ec1468ece83eb1aec0fa4269853a0a7c134459d84ca0954775452787da4c921f4d3c103ed09a618593510e421784134834f02f60ba4293883307d218a431181f5215a0fc41f6858d0b3a0a44018843d2749167616882b687d320cc134872126a20c2c1a7817902f60ba417682df0c560fc41f6859d056e4f449a9938304d20adc9e887091dce00dc1c683e90b72456c7b58f2f1e163bdc7b48e710da6048c02b85db0c6a029c908515b85063c42384c7091d3d1676148915b0b3a1b3a384c2b71d464f449c3462b86161c8413482ed05d20d3c0bd81790bc24efc31393250b1e16ec38487650c5600c49c193af1d463acc1418e9ea75f4e549d6c4b71ed54e5678882831dcd4e0e76d92899ea60a0c782462b8c5637cc76d828d1ea518ae6fd862b05224a2425b8f6b051a3b92944cea3050a3aca315c62b1e4920ce134872126a20c2c1a7817b05d217840489383277e189c15b85bb0b3a00c47928dfb0c570a1c94445278bc2135c29380910c4e18a42c788330e11149e9c284d7272a0adc8ad852707e24efc314862b006246449d2cf251dce3db47ab8efd1bf6108410f8a38a72b139c26b9353272a15f4291854907e21b1c23384aaa6a717843b286c526a54e0e04882cd0c51149e27584d70afa15dc3b2852703860dea2cec4eb0eca4e0c1bd859d210e070a9d1c013001a026a8adc1ef09d616ec31e8279210e007c0e1915b06f54d56009800d012d4d4e9c1858f0c454d461878cb8a69350cc02e920301ed4d1e0be83f3013d4d0e36981e88b6f16dc01a81f6a0bb0bec9485057844207da7a4d0571e9215cc82e53358a6e072a998c327247d4cbe1939348a653075c9ad53258b7e189a212c82b0c12109298fc1cf1ee94c3e0ae80f525ef06540e54fa189263e82973c18325ce05fa97ac37324054bbe0918132a5db100ca47528196562c9c3278b208daf13ec36b5269a4d24a02948c5e70f8e082c2c181e89e4f3cd478183511e4d10961cd8f8125221092972c191029a0dac0df529581964a52969c02700e94b462d585d507a21a6430152c98b5a13941d0880f0fbd0e3e1c7827884df0ba413752c38c8a09e2960c46919414ade2ae8195078934f669e92a0a25f21a443a87f710120d5c1c182d3225d4a8627d82d688a705d486c8452a5370da439c87570312472a389c503066a1c4a2bac5070a9615d2949c50f0e5d4a26769927f1dc108ae7ca8fa504563de2940ced31dae090476f41c7832a071a93fc28b1bcd49a6934823704663cea934cf1d04763c52841cee51d3e12dc76d4485890a420a92fc5510a7e4b7222ad43115f5114e22a8453099649a27d0c0e71f42075c291852708c213a40e1525b83a24a1a92cc1d120f949561e783a0a48f0d9c8b88d36a47f0d7c1c1521f894e491a90ac5070ef215e28fdc6fb0eee4b4a0ddc19106c206ea8f7c1550dfe0d149d8460d8c2a183488e51ad83221cf48d682d6a3c70dbc1b08c2c9f43075c7d04f8189e63e028f0c0f92759475628692c0a3a3150c949514189e64502663c541198d46c62a992f482df05bc21d51a7a5421dca1d1c3a320fd46961d182d6998b064486c90cf0e7a33128c5c1d914c545fe9c28041075a1724398517b8d861adc21e4cc38d022c8a3acc61b0e65147686790d90eae1d6428e8cc28ee317ec3b85147872e0e4c220511b8e721d2a88ac6890911426e8888a828f870b343e14923a1360a8485f489f90fa142c8f147c3810a0462247c145037901f6247807c8bdb4eec15d435b873647ba088c5ed06b611343e181d9022213ec4918af915a614fc0c88361261a159444f8b19222a4fcc1c24923a8be0d6a3e1c92306b717b40ec8eab15c605140888c210a7e13ec88d88690fee433c385855f0aaa) (q (ReplayFast.packedGroup 6 0x164c8544763808209540ed8509027a06040a8854b036606640a98e710ab6157c75b86110ef645e47a192db1fe2050c0bf832305d215a402683e51e3a1d8c3b383b7147217e453d4767943a17e451547638a12076c09e80410302054475b8a2d03b60104284813d030205442a58255036606640a98e710ab6157c75b86110ef645e47a192db1fe2050c0bf832305d215a42458a93009a0e640c584690aaa29f454c8a850a8e100c32992fb084515a63318629043201341d3858b00ce08d45d28816843318a41d78ca321660aec2f482190469095602081db027a14240c086110ab609543b0856903d6010c3b192ea8ad3156c0ed8041027a3fc4452855b03b6010409e8ff10a96184412a8761015e45e4284818102a21d9c0a98f430ef63adc7388c4719ee15a431493bb0916337a67bcc47019a121c10c8cdf81ee0ada2b4c1db1ce245e402085091e8604f40c081530c2209543b3854b02a2156c7f88761015e311c0bf832302861dec75b8569095603dc9b68cc9008a4c92623c0fd0192086415b45698abe122c24986630ad2328c15d90b2974b2e9415d8f1c8ad315a440bc5e9165115a62b48ca28bd34f945cf456986ba33dc1c088011b3e2a4c2fd8c471b1e317212ac1db0082142409e818102a2054c7f8817f22f218443bd8eb71ce2157c2ad930f114a0ba417688171f2215a466f81ed043609542cc85e924020ae4056900701ee03342458ca321660aec67bcc130bf630da66fceb703b61844020813d02fe0bb440b855b1fe22294738877b261e0ba47c88569034a152c11a8cdf0c51205e02081db027a156c7f888a5034a14240c0815322f2152c308877b1d6e39c440b86292776337e44d84570569205e02081db027a156c7f888a51ce2142430881a5030205440a9854b102e4e4424380c7085a03dc9df8538902f01040ed813d02fe0bb4174855b1fe2229473885090c221dec98781a5030205440a9854b1d6e115c15c80ad01fa03dc2458817194642cc1b08d9d047a3e5a651cf9b1fda40c240bcf912186205c1b08ba5a1664a0481844578ab61d7c05784570a71205e80e90210d1e407a3b1c59104011c1640b87a900e511662ad8ca2832f06544a48947215101060ed8e71275a04b4020808b275e226c308877b0cc633da020c1db1ce2065c080804108b117ae2fd8a7088b7054c6df42bb876e2e920cbd3ad025a076c3b1854b036606540c593b51ce23adc308877b288a37b478e90b3008239bc02e80b50136116ca46803f1da6065c3ba870504360ad48628a6c832f39bc1ae82ab1a4a3bac1128a348083076c9d6812d0a961d8c0d981970332184475b80d1057645e402085eb27490aee9d6812d03b61d8c9da86111d6e0aec3ba854b036614c42ad80411ffa4e2492442bb81a20aea3b1c1db1ce21844284803b0212478404d815300c601842ad8cdf26a613b215dc7650e0e1d8c15d53b386f241f29d7c10100ba152c04d889b091602d40d980ad262d02d605a819501ed4eb60ed813d1d4933de0ed8e711d6e1844284854b008204f42ad93af036604249d68cf707c2226c067941301664ecc9dc926527831d849dfc75f057133de08493a325ce026c067817705d2018c2168cf6a76705dc1748cf799ee20f27f6c2831fd94eb69d7854b03b604f40d98cdf1e3e02c49d653af83b63adc2a580410ab614dc0d28ffd0bd649229d6c2831dfd49269248ed2a74b1d9c15b8d2b043117ae29b8531027a45e42a5855b2712421c2f5859f26493ff609e81db0a1207ac1748201030616449754041827a010401f803b03663ff4769537f850a3e127fed37f1e3e0a341418e331c3a421ca168ffca6ff431492445958b161652924ceff050237b28a5d42d249117ae284861126fe076c738855b262a48c415d876509da0f848a542bb8eea0aec2f593caa6ff156c00c859923fe086c9a9c7650ec60aea992c6110ab64c94975876726294d46a2e945725d54c960a7815303b64bac9e981ed05654bae2a581db02a64bac917531583da07bc15b530f886a198a975c14f2115115e8558457082111660ed8e6e8383070422c425584aa4eea3f9c3390fe64d0a8a1c17521b2450c2658752a4bf152c0ee8576a4a7055418d4ba98a922ea290cd09b118948468ef874ca35b13e423b839f22b71f149bf512f8e7a06441b787faa1ff13ec92950c190ee0e12856c4c525d53cce43490cf03220d846cb8143225d3cbe36e82f49dfb0cc48c44643890e190a77cc54b03a215e2591c78d0e7e2c8a77bc54109fa21dc998467986ea19e21a6c34d21ed3ade3bc86109d670de49014e718a124862676c15119cb04f4671c34b21e1338614e82b10da1114e2298868999f04440a44ccd89f6436c6944ba782ba4962251c363094649c2419c373261d1dce86088d48e5b0c9c89147298de20cd46de4721a35a1c2666288688c57057444445e1a62a1dd22d3c33522ed14761b4851d2381167632d85a68b1313e41d98ba68afb1ba42dd872c89cf11b49bf925f10d112ce1c68588861b1bec3b942958b7e0eb20f1c41b079a0e82034c59d09ce01a4174829503c612cc186857d27760a3c2f091d5069d178631486c51dce0a0c2dcc2df1e0115f61838ed5051e15f2186c30d0bca1c9c394828f19e2019c1838ed50afb0a0c78044b385be3bb2170c3e5074d07d6284857c83c7) (ReplayFast.packedGroup 6 0x6546c581b287fb142c1fe484d83e207b418b482f8b5a49523bac64f0d3d1d8e3b18f7b046236ea3b1c1f3047a36ea2f5c1cd1ee916be10493970c01122e08883b688cf0de407a87750a6614dc23384e90395113e2a286e122cd0d1e39c917124b904de0a7813719c50c0e107935f0d023f620e0c349260103b61949122808303b4308877b0082070428481db105d03b675b81c101da3acc5168eb70c221dec02081c101da076c738834722f213a454c8a9314fa294c2f58d8f0a8e12ac45d868906050d1e09e81db0a120b44953813f25c6053c4808903086d03be3b0853881db03bc0e080ed008218443bd81db1d6e3acc0a49179057e1d8c2278b650dc20d1a227c13d057e076c7388509090e0b44953813f00ce4b8c0a7806d089e16bc245896112c610da2d7c25512b210da245c4ff0bee16bc21b848b12a116be4a9848b8ca2207a227c94d129610da1a3cb6116662d3c1af83290bee3112077c84d03b639c4227848b0c22157c1db8413038203b402084690ef614242a58eb722f204f42b48eb30d420ca445c821d254e04fc033825104b60d1c27484eb0cc619543448fa71fa23b14825904f01de16bc01a83e9262e3a5429b88509173070402086110ef60b42426c55f076e07047598a2e905f4a9c1684799832a34ba227c1db0c221dec02081c10826113a3b1c1db0bd5113e73885eb095507060768041057e076c73884690c221dec284810502264e4468e849307f607040a181550ec6016c3cc86a106521bcc22746a196622cec59b86e10d41113e02d882f16aa113c5be482f80b613d42a1882f16b2193ca36482f89ea23e23cccb4f16ba2d8459984ff0bee0ecc2a891988ec73adc28481db0c221dec2a58e7108d20104076811327223474249810507f607040aa810d057e1d8c6368b6318e62f9c1b285450f320e0440bd1870ea91d8e3b18799864640223b1c155027a0afc0d9818b0ec61e646408c5d1702301420184f307360ecc2a1836507021ffc400880302ea20ac8de908908461a3c1e94799857e1d9c5b68bf106ca184c6c747678a8e1d962a8840325f222ec6c7476398fa32445bd83610806151c68f9120838304f40c040ed80820afc0ed8e7108d218443bd85091d6e157c076810502264e4468e849303820fee0a8931e838304f40bf8181064605540e08c37187a307c6148b49058f151c6c7840328e1070602d82c703822d045a58b2f09fe17dc32783fa81db03b409e9179008218443bd81db1d6e0b441a392b900ce09442b4876303e2164c2d08997135626cc4bd865f0bee194481e904b05f63f723b1c1db008218443bd82d100ce01b428492a7029e13a409e92e3027e4ae475980ed057e39c42af876309561a24077802312920edc4ce476383b639c42438437136a26b44cc89a109e6194466940ed827a45e40ed854b008218443bd85091d6e39c42ad89af136203b416892a7027e0c140a792eb0e7e0b72076c9af0bd62f4c61e8c1f0a8e12ac0768b4905a20e7c34492a7117613a418145eba5720b422b4c62904ca099c0bf42c798160edc59f41c38a8e13cc1cd84b9109a212c41788c11171070660e80f3876e2d1a076c55b032a480c0a881c301da1d943b081c101e647fc25a813b004606cc01d81808577052450f425592b605244f94041808218443bd850903b6152c75b855b027a09540d993b5032a0aec2b482c7068e4ae409f92e328aa42a416288fe8ad304f40ed931b058a0b045de8149164d0aee09e81db0abe0aec9c8931b0ad20b0c60e8b470bd30edc61b45698ad22c7215dc13d03b6142415d834725724a9c09f945511da4baa12ac13d008218443bd850903b63adc738825523aa4b8c0a98181021247847ba82bb058f076c16385e914390956308877b03b617ac9c88e710a12152c020825522f203240848f43075e04f47f8931b034a115c62345eb8a12076c3088e710a961dec0208255027a45e475b855b078a0d1c95c92a7027e019c9dc9455029e008c2c885a30b3e0e5c37582dd00620bd40d2824b0a721d843af82b48bd3076c162814917790b1e1638a93029228aa2b4cb9f076e2e5a12ac0c304aa4ae41e2c93b057728d41618a6084ab02b406180c70332007c00e801b001a04f42ad84ab0576427c3af8457211609547f842bb827a13a46c38255a54e4e8a020c6110ef614240ed854b1d6e39c40208255027a0d1c98d92b9254e04fc97193b909d2053c15d848722c2115c98b80ad213d0aee1a394550ab612ac15d80c7075e008c0d293c107890aee05680fd1d6603da12ac0410c221dec75b8255012a022403f821d0a96076c0b19179027a0d1c0d994550a6a4dbc91785910b46167c1c994590dd6197c17a84410496341c7e590351d8640c4805901502461c3417d87f284ab01040ed8066843328841db8a5a80cf04f497440418c221dec0ed8eb71ce2010409e817f05da019c24b93910c523c8c78e821929364fc42fe8a6e84332a4c2f58a4080cf01040ed813d02fe0954174854b036606641918509030205440a981431fe24b6c7a191790c221dec75b855f0ab6198c2b48d1d0c52086402683a70b1616340339087046a328c85982bb0bd115a602081db027a05fc12a82e90a9606cc0cc93b5064614240c0815102a6050c7f892db1e8645e4308877b1d6e157c2ad85690ec64d449b68cc90f32)))) (q (q (ReplayFast.packedGroup 6 0x3bfc784869b0e1a181c1778881110e3a8c3dd87a7005205a46ce412b80563b44323821d07d20f0c02983ed1d4600a40b480770f3e04ac271c12320b90fb601582ef1da10fa60158ed103e6438478241f380563b4417782f11d4612dc787412b85c63c02015c64b19b60a242da8283051a337477f8deb0056359c01d810703e6098c16883f30256026c04f91e1009e018c030817902fa13b47748d25006a09a467b82250baa138c10442698d5e09a2095c03b1dfe041c13183f305a21a3466e8cdb07860fb406781a5035e248c09583071dd239b41f48f09268e0f8a1f9c05f02ee025a183c29d269104ae131803b03da0184270817702fa0bfc183830f025647fc01143ed87863bfc131810705a21a3466e8cdb002602b49aa8e6d02ee05e40be83e319ee0fa4774833d05fd0f8e35783e300d213b4101826984d20af21f4c2250baa015c9cd41f385060a346f581f3006a33420f9c283051a37ac66881f31b1a0a0c0158d67051a37ac1448eff0b6a192c09683f30faa1f5c3ec87db0bce1ef487a886107d233dc11d83ed07862f6c1e182830056359c2da864b0ca61a641d08f0707ce4a221f6c10700760fb41288ee90baa15a404c804f041115a61288ee90baa00ec0b1807f0ad202b49d38e6c8ad34bbc0998f010242001c0f880232412168c17b82dc87db041c01d809b009e01849cf8ee887d316d414182891dfe0a346f5802b1ace07cc6c683f30fb243d4083803b0c96099c2dc83ed0136478497380611cda143c774856904420fa43578f0c87db0a0c0158d670b6a07cc32583c307da0fc49c18f0708360e822dcc03b013e4d541e183ed019e4e0c2d7c41307410fce083803b03ee415c10e823b1dd23c2465c806109c2055404d83f30305094e02b85ae805707cc6758d8d0472192c2dc938300560a0c1468deb05123bfc2da8d5b0faa1f5c3ec87bd21ea1e9c0f18f071b760e8441783c31e121b1c66884b71e1e16f41738f01024641747748253229136ee11c802b035e34940b48133000e0e6c03b4ceb8c9607cc2dc938305da0bac67584b71a492f6e30185d50ba23ba414d8f0c8b730a0c1468deb0512192c6dd8bdb035e34940b48f030b720bb478745b985120a0c325828d1bd636ec5ed81af1a4a05a478185b90c960a24141828d1bd636ec0d78d250b6e1f6c43087d70f221f543e38bdb02d23c0c77f812326860bdc6df93bd0ca23c447378f0904ca1b143938bbc9cdf011430383c307a20ea42188f069b7f192c1448283051a37ac6dd81af1a4a16dc3ea85e71dfe2f6c0b48f0302c61c2c1a78265049e33dc2728ee89b7706bc6dd4bdb85060a346f58cd105060a346f585b50c9601140158bdb03ed36ee11e823904463c240348f0297b71f5c3ec87bd0f4e36741e18295075233dc2188bda9b3b01dc00381329b1b3b5c1418f029b17203c43083a10ca6180a675cf0f05063daa66dccdb050633aa692d3871d4533de78482831ec1337e2df942299a306bc7514beb807e33425edc3d11e0d2eae2f384e493a74a145f589d315f60c9c0e781f918ea2eac635921f18e231dc2a2835f102e495a5d5c9d315f63bdc63b49d3839e06540fc8c7513aa274c2878d8b17561f845ed8c6a975707e463a854b13aa274c5d5813b027a06ca624c1df00b525fe0eb8c4483f307e463b4895a59a22520fcc6e103f231ac83f866710d507e60fc8afb03b605245b38509027a2eac3f041f98e160cd428186e10a8a33dc5b38bb11a4a23144608c6b03f2213c4318cdf097225fc3888c49079e0c526c3cef717d5349683f886b1b3e31d448f8c76975731dc1918d2518d62eac5b3918922b22bec19e8bea9a4b0c8c2a2873b20fe43a4435835f1b3e2fac3a4833f0dc231d25d5c323175645145f54bab8e76151491f88011b3e1d243a586e10a96074463a9097175533de0a48a81022207746354cdf8a0a496c3bf8ef899a7076c7384cc9919a1f2c39e84c91b2d328e19a93de98fb498404c803b0365211e4238f80988f34bc29b9276988b03949414c0b83b2016a600c369068d2ffe1b48cc523812fde0c881b897df0d84194917325590f6e1d9840307b642825f2c74b11061d5a229c45327392f6e191920306ba43a25e8d1e103652e960a881cd01ca3dd25cbc329247d2e362ae928528b52d760ca855d166f12c467a4847908e05d48444acfa6c2469a528c50f069606124d7c3b301a220dc228499786fe1994885498d8222016a4c5c0e5263d23e60e68cec919323e46004641828a0cd446444118c8210424a8c1d9103923e652888f917a207640e781dd159e2cdc5fb819106c221ea47cca5112a22cdc47c894b86ba344247cc8f917fe15145e8873b12a22cdc6768acf09ee29444a58bf70aca21ac6cf874b10ea20240ca83850caa0a241458be5019647c41778de6929706542a2898b131a252a4a8c8f917fe29442a28bd10e7615540c8836112a22b3c885887b0f962fdc42b854b0a0e15dc89884931b1925465e88ce5103a050c5c682c10371252e2a58507216e3e842bb913117b62fbc234810b17ca06cc201812d0caa48ea480d22b259a3dd247cc73b0e1623e456788b90fba2fda47ccbd102922cdc19a86e11762231c4048bd107060d746888a50917318440c3c0410efd04ee28780c30192061c03c91690276053c8784187a00e061a428c0cb0a9a) (ReplayFast.packedGroup 6 0x14434c806980d23b8c2249085034e0352034cd631cd20f44034829b1d9d02ce3598ee680d317541188603272e434201bc633006e0ba47698de71dbe3b6c13285bf03e63b74175806900a602cc07d8e69014e09a41248ee30bbe188c393939484931a4412442698d1a1abc77182498bb6112406a8671034f1ff43db40b381660b42027c04521de4992003c12b050a09fc0158007034e013c174802d0b663b4c6f38edf04ca07cc76e841b079a078c408884301660b4407d8e690d763b8c14f8ed906a20b7c76a41f38d8e18d2027c1a7025600ac0f98d8d009e0922133c051005a16cc1e6870503c5092674f816904fe3b4c016838d04920b9c76a8123217208261048e6905323b3c116905c84930e64841404f805607cc0958285009d08260f380a700a21e220f9c00702560a141048df5035e0bc40f98f64841304ac142827f05de0e84177852905e209742b441a7800e04ac142827f034e08246b48d45195235d2104ccbb05e23d9417781f3896e3ac20d3c02b1ac600ac0038edf025609fc76982851bce099c08382d1000e00ac76f812b04fe3b4c059c6c51dcd00de1748cd519ae3b4c6f38d631dbe098c01d810707e64d1c1688307006e027c04d806104d2116a01bc2eb07c5001e095828504fe00ac00383c3079e0f2c059803700130ba466a8cd71da6379c6b18edd0012098c01d82d1013e4e8c04d91e107e61ad40be80cf00c2018c2f582bd08b610b421981a5061502ce177804f835e379a01bc007079e0f0c095828504fe00ac01b8e9f1abe3aa46ed8ea504b600fca298107013e026c97382e31d6a4b5c03081530a1e3a9c3868ea1063a08bc17d8b8e806f001c1e583cf07860e641c6812b050a09fc015803701663b4c6f38d8d0012013c76a82e72105013e6b1803b03ce048c0d392ef02c6027c04c821d07fe013c02e85d51cd243440538794834f048c6b1803b03ce1ee43de812f013647840278e69014e1e4a097c5e7043a0ffc2ea82fb21b902ce01b8007079e0f0c1c6812b050a09fc0f382f105c612dc7918d7b1e6237e412d803f020e026c8f08123013e013c7398163014e47649774009820e04346b94007825609fc01580071da60bc41778568800f001c095863303ce02cc1f48043034e080417782e305d2162c0048307025e080c12485d500ae07cc75a8f311e8200dc17d822f041208320f9c5b3071a12dc7538ea90da61c340f94203820e0184270821b013605548b241f38baa08bc92640098166001c1f482e905c60bbc0d380091ada07cc6bd40098166001c1f482ef034e002410182488013001c05983e9034e0bbc17182e900123ad40f98ea88013001c05983e9034e0bbc1748299025e014409580a705360a5c01682e30b660e340f383ed1e623d047b78123048a1a3c2e8800887db02cc17482e305de07cc79343e9825602cc14282ef07430bc46ed84b71bf107ce25b8d5f1d4e1b4c0f942499d4212dc77d412f9ce612dc73240b3800e04ac142802b1bce02cc767812f053239a414d8ee30492106c76e810d04b30b443648ee6849316cc1d085d10d1e18cc40690f510be221c33790850bfe3b9c3a884490e161dfc3648edc816700ac0598d63040708c41f440b384921754015812b050a379c00385f1020e096476b8107060e39a4168803b07e6080c66b8cd50b6606c40d281af1eea3a7c1f684130836033c76e80b327461ad41f783e1057a13b4185c30b0ed20dea1f6c057014e080c1c681e7074220342f3878921a2048c16f938a860f00ec08380ad23c20a8418390bf019d09661428de7007617542f88399064608bc10490d11cd202b48f0805d2866033c28681af0fc2121407b4249805604ac1428de7025f00dc3ec400782560a140158007005a00dc3ed812f050a096c1f6412f850a09fc2da4007825609fc01580070b0617540978ed31dd6092412582f11e2a35a40f98f22825f001c2ea858300560ffc0978259048e3bbc17881f31df504be01580070baa174434d400782560a1413f802b0b6a04bc003821d0b6604ac1428791048e16e46f48e6b0c0a010c05680fb1102033c40785ae8f2300ac09780071cd21b9614c8ece825f0874104838d02560a1413f81e70056029c86886e510fe221c3d3879107fe014403b8789025e1f5412387db9bce1f660d78e9e8fab37a40d78ea08f230874095827f00563b4c775824b278a35a2372c21d0b661814301868f0dca3b4c775824905e23c543868f228dcb16e434dcecf05363b8a2dcc259048e3bbc38682f11df50ffe1ff8d65048e358a1ffc25104b63b3a104c5b30fbe362c3f24007843a0fa42d9812b050a09fc01583ed0b6a096c13183ff1bce363420983a1035e203440990f51d3e179c3de8887041243743028007065e04ca2daced31bda0bc40d785699e4612dc75243ff84b6379c734803b020e4a2a1f6cd631a8a0bc40d78d7b096e357a1f4c5d5079e00b42d992c909ca194c9cc41f38e1a16cc016824503e60e8432a86530dca228c30341f3902643d43c888870dca1944303412b825607cc782412b87d20f0c0158ed10b9a191c10e83ed1e0604ac6b38cbb17d6092c7848eff1dd216ac34d85d50c0621fc17882e30bce1f1c7878f010da60ffa095c3ed1e0600ac768812b05e23c3a1f6c02b05d23b42095c02b1da2191c10e83e9078604ac7748247049a)) (q (ReplayFast.packedGroup 6 0xc2c61f8ba30a0e49ca185c64f08de104c3468307173e298c164866327c50c1e28387790e550bfe1d9839b11950be61d983b50f2d0a867178e0304f6387a14fd2d9008606ca14dc3b30736100c38c919f08a10a5654184c5244d09a62a8810788d60ecc2a1839b1032214c267882b103620ec08342658cd63dc2131c279057109861198fcc84bb11d4335845284b303d425542538442404a127c39b205507d637f834303e9092e0ee805a848f051c3798d3b241e101a11bc3791a2108263bd867e80574a9c01542038eee501a073c0e7263d07d6283877d0eb106c6237864f0e72446c33581a7a28622ea099c1510bd504be9bd88b8825713d437085dc82530a8414f81c6824345c43ab41078e3201b41ed40fb83ae487a07bc15d0dfe49aa059c377284102be021924b02fd01de0f681eb04d9007600b801d01ee4c52039c6fd0c161cca034c39b201d018600c802102c247fa027cfcf046e3f12024c0650395010e02483a8806f077c90f402b82a207347ba819517a2060200dc06d211d00560ef81f4801316ec353865e800f50d43a186d905e90016015812b050a00dc6f380071db600246c6827f1da6010c76e8005020e03ec6b18e6900a206bc0658e9f02d200a400a807100e609141e18edf0b7e4a5a00ac1af1d3e00a40b487a10f521eec43092ef1daa0b9c7728cdf1dbe1a6438683d1048a181a002c02b02560a1401b8de7000e3b6c0048d8d04fe3b4c0028cd719aa06c40d2804f002a3b7c385804519be3b9c246889b05290056385870d1dca172436a86ea800b00dc015812b04fe3b4c1428de7001236340038edb00863b740228cd719aa001476a80151dbe16ac34c81b1034a06bc0278e9f05ea1b540308ee30ba2006c1e88169005204bc2ff406199ae335485587430ebe3b9a00dcd630ba2006c7348307043a01a200dc5d11ac6006c1ff8ecf278e0184448809b0fce0f0c2ff401b8baa08bc1294015805604ac00480371b1a001c76d827f1da60a146f380051daa06bc17a8015270a358a00ace9f02460a146f3804504fe3b4c0368169005205fc97787b9041224cc49686510e461c6c494887d052900160218edd008a0e4c66b8cd503e20b9474f80051dbe16fc0d881a5270a013c6b1817f0db205a433e8ee30d223b9c36282d1161e187c14a400580863b7434c82e71dca16c41728e9f03e201141c98cd719aa18cc0f381b1034a013c29986d9002a01dc002887f02c605a42f38d6309c23b3c2ea90d11cd202b402e9433019e008c04c812911360fac1ef8ee7107a0b2c3c1401599ae335410e8245045e358c76780610406138404d82170a1a0b7409482fe800b1a642d88e9f00ee220444288650f761fd419c82f705ba005400d8121019e04cc20980050052195c36f885d0b9e17541ff821b1d9d01de303860107a2173c2ea8d6307fe080c7674043808a335c66a810d086248340678edf036206bc00d80ad015e3a7c1d48e6907860f9c6b181690052091402880770f421e943dd87f525de3b54a1286d91dca43ec16e40378012001c095828504fe02cc78c8df31e6e0bc47aa8ca91ea21c3401b8f4f021a06bc75682e31e52048c0218f570d920b4410e825b0fe605a46b8404385f20bec7a282971de100de1428df3035e09fc78c82851be632a47a8869900860bc47aa8f370e1a16c4756803704020b8c2c58f290da6048c0d38d7104063bc42ea822f04b1069e12281a6806f0a146f9827f1e3232a47a8821d04b6091c6b880371de102ce004812b050a09fc015804b0c8e0bbc178821d05c602cc6f68f151e463a94789824f1e36092c78e8261049a35a477581690052138c029879f00ee0f0c454424b82461b4c2d8821d0d321c340d38d6904963bac2ea825985f618040f490d51101069e38681a6849f012c21892b4816717341718647043a0bc4177828517d6097412380b304c6093c6a28df11bea37e46ed8def04b237a2131cf591e723cac7ae8d831d5e3bcc12cc2fb0e1a05a409187f2849f10c4a1140b38c8e091c12e85cd17d60b8c10e82ef01663ac47968d751e763bd40b4802909c6014c0f9c79f00e102ce32382470b9a2fac171821d05e20bbc34c80b307fe16e47508eed1dde069e1e8860702d200a4097c12311021eec09940b38d3216ac10e85d5006e35b46bd8d6b0e1a01a609792c4806f09949684009800e04ac142827f00560ba401b85ab19aa3b4c6f38edb008a069c0348edd086206c40d2800904b208741278ecf0baa13943f2886107520f0c30186050d1a1a3c3858ee71dc6115c3bf40099dba358c1f3800880d3069c0228cd719aa01a46b1826307e602cc767806109c2026c0be83df09da0c3c17f40b384c60c1c73482d1008a0fcc34c846919ae33542d585f10c66192c0f987b910fe09a41e1809f2746026c0be80cf00c6116c0d881a51ce210bc05986cb107a1c7c3c0426980ae1754134820d0fca1ff49e380b31dc509a62ea85ff0e16098c0f382f7069e058c0bc82ed05be3a7c7728ed50da63b9c3598ee3089242144488879000a4bba0f9ce6900ae17542f3885f041a07cc9e38ee283e71a0414f8ed903920db41b5835f169901a634c85ab07a201a473481f305323b3c13482a11dc509a62e8860304cb2eac43f41f384621b92034c06d01a2029c0288068834f16ac08380fb021a358c7348edd014e) (q (ReplayFast.packedGroup 6 0x1f2c3fc8d9f07d348b41ac43e3879603dc1f6890d03220f8c39d8541198e24f437d83e910d210c48678511122110c61ba8f3287c703dc49a43cb81ee0fb41f183cb126a15041e586fb07d221ac6cf8b95090a24aa1f4d2b3273a245c2348475195e24aa1f1c0f707da167c2d183e30e7615043a188f9127a0d8c0ca92b70a9a246c278846d0806505c9a6933310d22444265837302ea162a1f1c55d01ee167c2d18a03126a1d0c6528993235e234c88883e30a764ada1f1c3ed2566270c2b3846908ea0e2c65e8a9487970544689438b87da11c42348caf138505862508cae81ef0f8c1f6843301ee0fa41b1873b0e5a058437f8431098a0c8c198838b03221fec662929b10f60b4c45d866b12e6083c18e89e309b2186c23787308717131419883230e761cb40b083630e160e2c46b8957128213f45419151033a21a44368875099a1bdc37a86dd21b246f4896880921f21d5c2298385129a19b44ad82bf0796083c30d8c4a898b0d8c39d9189070636f44ab8807098a426a218c4b108660f8c2ab83ed0a9633d40c5850701ee0fa439d85510862100c2a381b10b56256c3be84e08b570d8c42b8cc8886310cc1f180f708620fa20b0c0110042007c00c816112861bb48c244318a8a16ac4a7918908620cc44e581f512d916ae28385690b5616be283877d227116ae2a288dd086223fa2b4c1dd22610fa639d896706c2442c0c8918910f61f2c193833113de367c4ca897903ea15144fd874b1b1e192c4ea8cfd121103de2d183e30b3e10cc3a183ed256e14ec2a5854d01ee27bc4ea8ef7132a0fa42858569138a3264874923902d2162207bc3e30b46167c2198743256e152c39d80f70e5a26240d692848b03129465740f786c6168c2cf8743256e13dc2a68a831dee21ac6cf80f7073e260a07bc87510120e0c198887510120e0c191837301ee344446f443387da0f8c2cf85a30866160439e836312c61d0c0ca92b70a76152c2a684f713d6274483f846d080621a49a6933302ea264c26583730b1711440ae927487970ecc23883cb02e60f542d68331249d160e0a392f3235d16061f18a028ad30d74688890886870d0c07b44538e7a19ac3ab4433a216433c434843320fe27aa219c3ed07c6280c88587d311aa0d8439e87570cd6141c4fb877d08650f8e229873b07c614ae0a28361221606445fb83eb8f961fe46cf83590a8a48b21f1c3e308a60fac4ab87790a0e138643988dc87d71bec0b084fd0a822a0c4358d9f0cf61b7419f83eb231a1ddc3aa895a87d71bec0b083930a8213f4541886b1b3e19ec19f886d225a156c008801923fe142c4a68b9912824e4c198806f1b5612dc0b5416182c60044010801f003205841f584e112863bdc4ab44e186c206448c4887b064e2622229c3e312c605146cb90cf10d241fc4f585070ef210ce439890687c7114c1f189932226241a1f1c59f0b22123432f845308661bec1bc8d11091a0f8c462911109ee2a0c47d43e38a8a1cec3a587551a0e232425483e3095f142c25744cf91fe363c47944a987260e5c2a68438891b1bec2424453864e10cc2298ef70a8a1bec91f88011b3e1d544f184858eee441a229c35f064e10cc87489ea8867141c3bc8ef8885b0cc442d43ed87da10cc4ef842d08a6276c3bc85570a0e1bec1f5814313423be44a980611b2e1f2c4ee8d9f067e4654237c6dd1761114e21989df085a0fb448e89a1066a114c4a981d113ba1e644c284578de610ba229c3ed123a517c4d0443388662772222c6ff07d510ce21683ed123a268422284531176230446390d910c6202469b8433130a276c37f850707c6254c1b4838288a715141ee911b0dc2276c21685070ca227643be887311e911161f6891d134210b419a89db0a0e0c9c4c286ff07c6254c198896f03ea27642a28431998a2ffc0c888bb25361a4c88d442d87da24744d088d90716167c2d189d709fa10b44ef89dd0a822a0c39c886910d621b443a90d91b3e218c8de88091a6e261421889530866276c37f83e30e86142c1b1867b137645443ab8383070a446c37186df09961bdc198862f0d26217495b88810a9a18044e38cbf232510ce19a86f10e2910c621689df13ba0fb448e89d709fa1c24541442d93ae0fb448e89a1085a254c4ee8ef7130a444c47a442d87da24744d0819106c221ec4ee43ed87da26142188953085a485c4ef43ed87da45e44eb4431885a0fb44eb85090aae07540a891ff0862261437f8b8c886310b41f689d703aa14240a8855705ee33b4a2d442f8e2a1b8433388aa885b0fb402089d687db27741f689db13421b846678953039a480c1ae842d21fe277a216c9a1199e254c3cc89850e761bcc19488ac87db268425883950a1e0fb44ef8d1308b205444c2895307ff0d941f9c191240d0fb64ee89a107da26141f7c10f19490fb627889a106ce4da21f5c5570a0e47fa1f4c6ff07c715740ae91fe87bf14bc29584ec879713e48e44087810e047a1dac3b5050e0a047f343b59c6209ec71043a1841e0b4219cce031c3e0a0c724430f8ce6160433a42498c5e0922185c639222d059627b864f0a8e100c23784130aa2111434683b3073648ec17f85cb084648cc334866b105220b441585f10bf61a5c0ba91bd109621ac2b0845107aa12e4068816502d21b7442986ed0616297c2548c3117360b241a490108617) (ReplayFast.packedGroup 6 0xfb423884f905ae21ac6cf886902ea1a042a682b901a2318c28c8513120e1d2c32581ab228d0f2e1ae83750706240c19488e684c71b2435f84a881df0fb423884f905ae21ac6cf886902ea001413180ef01a2318c28c85130e96241a077c6810ab615341cb84b1079612a48a386c901dd0f2e340855b0a9a0e4c1cb84b10d7a1afc21d80ef857206940774263800a3d7c7888f6d0d8210d4792827d1bf5041e2cf801f04f215341c9839709621e040878cf5034a0684220843b1bf63c44360827d1e4903de2388d0d13a21cec2a08f2110d6367c3a486e11399025e04b83ef1391025e01b83ed11f616642c880f70c4e25cc4f385fd08d613fc1d98097107246f48c9409793ce17f423584030766114406883b712ae073c98f8f671eb21b2404b40f7859e279c1db8957039e262c04bc9e709fe15440a1815d13121bcc0834093812e0fda00ac8ed012600dc07b89a704c600544a4824b136100564b589b107da075c00a877b135a33ec62285f9133225f427f83b308e60e74458882123360f4c03789152722326a00ac1d712d626c41c980110b32164400c801526524d6448a89990c4e027464d85fd00de36d2131c037136203dc4d389b704c6167c2d183e284c71bc44a48c49230a245207bc03713620fb407b841307ea0f2c131441388ea11b422243cb8a7e26740ca83ca84c726c44db86f10e7a13ec2cf801f2666158c1ae886921b203943a986690cd626b4166826281ef00dc4d884fb012625ac1f68431135a11d422c80f70ac621b44318fbf082510c62188459929226344d844318d1a11644cc8d0f122a26c46d09113133a25f4236843088b325ac4d88471136a3c844368863073a104e889897c812700dc4d888ed01262454605894903a6207200ad391133a077c00a935b08d2129c4cc89b5234626b2049c8ed006e0fb41c98093135a1d6c4cc8459134e111425389b10726168c2c8841308d626d464d86eb0dc2418a22cc9ad1b4226741c9875b133246b44da44459b422672049c037136211144be832f028e1bcc049850311da0fb42a88459202e266222cc68d006e26c41f68cfb134e11d407b86d6888b23b401b89b12212252402d8949022207744d340938d1a23b401b89b107da0e4c2f885f7133233ec04989a726da0fe423a8499133a14f420184c3136e10c4444897c88634e74436886323ae26d21fac98d12910ed63a48d9f2399065e1c983950a0a12841fa4165a7023be207bc541136901861bb82d502ba4cd201bc19700c223b44db8ce9006e01844d3899d0a7e0fb420183b5133211c407b89150aa226d439d816512920644902935710d505961da86fb090a01844da899d07da266407b891502ca26b21dac0f700c2245401b89a709fa0fb42c089ad08ea46944da438b87260e5c2a68cd8832f03dc01b80610e7a269c48a88ed09fa0e2c4a4910912fa1be41b68949134e1d441f680110032065c1e5899d0a7e4dc44d68581197e0ed21e5c55d0962153467a438b81ee018448a80370716269a1dac53f26650e2e1b7819109fa21ec8e590cf0fa621a446a83ed08a60e2c16b434d876a3e5c7c4827d1c0903de07b806111d903de01b806107da26d407b8ce9133903de4d381d909e21cec273819119da252201bc06107da167c2cc85910aae03dc65288ed272200dc4ce89ad0cba26d43278041086226dc345894906f60dbc335905881ef018407b8431129105860eb913081ef01841f6816101ed0bfe33582fe82c326d42a881910806245447681610f96141c94c89b70ef221ca0b0c73b26ad03de030899d0a0e15a4476406181ee058449a806102c20d342ab8ca5132501860b0834d08b20f2c07b80610082485c501406185ee141c2ab80610df6485c49e4161869a141c2ab84590796064407b83ed09c2058448880610df644ac49e41618a0e058448d856911b50586201854702c224aca388d8e82c3236c1b08191088a050c00880190efa05840fa84a7122e243c04e846b17ee415411f8dc289c30d341f684e10aae329430880410efa23244ca85450362239c9c8898289c30d342ab8ca508b20f2c0c883ed0b3e1664288861100821df41bd868b0a3644ac270451b8962155c2a5804119ea18443be83610b3e1644328865f20b20694335914713a9144639d81910aa2100c9ab87cb0a2113863bc877d13f513162a185aa87df343447d434d869a03dc492845907960fbc4c4814d03220d8482a832512e6254447d446f8e7a1cec5014459869a03dc47c89250863141c2ae84b10a96065477c877919e90f8e3a1854b256d0f2e1f6834d12ae03dc48683cb12b6006400f80110042155c652894306be167c2cc8cd3008211a44b3868b06f619ac7a443cb8efa18421a6c3ed07960f8c1a6843112c510ce1b1845288630fb41e583e3069a10c45018d1302864c646cb443186c20fb41e583e3069a1c8423a838b871627da1a6c73b0a820d34219836103221fa4218814d07de2652219c34d0022008400f80190866259c43490d9235e0fbc4a1434d9a26050c1ca84b10a1e116437d85410e7615440088021003e0064218894306be10cc434886b10ea1fdc0ba8d9f10121d2c33d838507061b741918325252625043bb834d12b6253434984f10766348c429851b05fa0d5a219c5412566159c4a68469197a2372218c5410e760d840c88d9717ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc1208f7c844b087c1128252801b07bc9b1800d075e0064078815a840f18f4103400d83de003400f80b702b50fbe2c6800d04f10fb66bf83ed0d261a5c7b043ed9e3e1a3c78e439396ee1b845ba438b96961b845a442d78d12119a132c3790d1203d456784670eba17820b0c59f0b220582123c6e10e21090e37091d30e29058632f8cfc81271ffc9384067800a3c7a01bc50702c100862fd919a80370e4c1cb849d0a9210ea00ac24300ce024c1238021002a00dc1f6859f0b320b5c00d838b12ae23ec88981cf0d1627bc3c28264871733ec8a288dc80370e4c1ca83b70716141467d88f31136125c0ed83f70036236a121c0670126091c0108015006e090c1db838b19f65194473438b91f60e2c4e4424380ce024c01080370486262467d88e6848700dc00a80210126019c16b824312ae33ec46e4243848620046cf83ef11f6074444d84cf120d0fbe67d838b1392363c4f542d791fe33ec4f1424386be49c2033c093048e008400a803707da13ec121806707de0fec28683f505ae21a446e90cf255a239a1fdc3ef09f60fec16b40678486091c27d80150126008401b83ed0716019c1fd92a1282e11d44e543fb90d6367c29e874f126a264c19a83e386be43a2033c09103b2019c687424387c6090a1f7c47511fd090e121890687c7090c123898d07c6073c4b143e387da0054010824707160fec4c6824307c6444c4b143e3a50a259a1c5c0cb0715090e755824681270fb400a8021048e0f8c04982431d56241a121cd0d04860fec1f79113131a253c27d853f282e21ac6cf874f12c50fbe68684fb07de07e4a0b8869219e442c884896687f713ec1b186f11a7a454423689d087df041c49e846d1a79024e1f1824700420fbc049892507f634344e4841313de444c1db895688271bc48c2910912ad0fee01083ef012623ea1f7c3fb00410f8e1238021002a0f8c1f783fba6f6090c47d43f58aba0544901837928b50fbe049898919ce27ac3798b971006218c38a40939a3a024a1f1c247002a0fb427d83cb07c60b5c4358d9f132615043a743e388da239c686898287971cd45cb4263a22241fa0cbc6e10769024e1c98011072a006428281970942024a04bc1d302a2025a12ac1d302a2429a123c037002a091c4f383ed00420954497907f10d2433c885895f21b2098c4ff873d2146263c1b98d111205098e01b8015048e279c1f6802104aa24bc83f8869219e442c4af89fd1dee263c889890284ab143412a89f30486240a12ac9e7072e12c41ca8475273a21a443590d91b3e10cc4ff8cc1131e0ffc4af819502a2480c4fe87691b1e15344e64247806e008468e8902833f1cf41b1866b0241025e1bc935c8043025c01b802107da067c12389e7138214f44fe847521da3c82123c5a30b22025c01b80210f0e1baca2c824710ce32c44f542478b46164404b83ed006e00540108787033e1baca2c839308ea091c4e185f7273a419c83a886d096e3b2c09e8935066a4cfa123c3ed006e008404b819f08ea13d48d2419f937e27cc4f189f708e21c3c9ce4165828e105204bc5570962152c04b8165032a33d20b2c0970abe008400a803702ca256c4f989fb1a520edc46989cb0e3a4a64495939111fd059604b8015006e0fb40b289c113fe257c21988d111a620ec38e910f253227344979391120505962cf80210b32025c345803728b20fb40b2894d12ce11cc2fb866b251a41bc4a7849d11b9059600a859f0042166404b868b006e51640b284ff0bee092c0cf8335289224220cfc3ed11b617dc0ed8f630cd624220b2c55f076e27144dc8d2911a61c7494c8917272223ba04bc015006e025c02089171382140c4e1945f0dc22ec44a688c103a21e6443194751301025e01b8021002a0fb41d9809703ba059412a8473033e33f4123805b0bee258c90e894e848f15444fe895f139a1cec2a392f11b1d067e2a58393072e167c2c8865d0cc233e20b2c54b256e03940b2409787da0ecc02080370aa2025c0e8928506f249640a188db120623fc47385f7082905960e88f75038e13643b08ef8812f010401b819e8043005401b83ed012e091c01081650082067e46d890328be23720b2c77b02c900862a580370b3e168c3a192b7033e240c1e5854b0b46167c3a192b70abe0044010801f0032098c4e883b72595098e2a585a30b3e1d0c95b83e304c6253a1f1c55f076e05240ed891a833f152c2d1859f0e864adc258855719ea0e4c1cb849b0876334c0cf83e3125e052448643e392060f2ea2f896301ee259a123d4790aae154425882470806152c0ee8cf508de062c0ca83cb13fe13144af43cb80b6258c131d29f12cd091e2ab84b10a9634340ee8cf5139a016c0ca894e820f343448d40f786c6113a077c8832235025e04b89bd006e270475589c2812f025c07783ed09f2505c43481751a2a0344867853f0806005401b80f7020e091c4c7835f04c64aac4af426387f624bc77b89fc848f091c4af815d263d091e68f89fc820f13e4a0b886902ea3454068886d225a218c4358d9f0a7e1544083931f07f605743a784f9126a091c4c9410784c6016c08342638916041e6b0896281ef025c07791ad120d03be1f68097006e03dc47983ed006e005404b80f7020e167c00f827907da11c427c803705ae21d440483cb01de0afc1318385280e0d7c47340ef81de) (ReplayFast.packedGroup 6 0x9c7ce86470c3a439a013c23b05463f2c11193aa804b1b1435586b70d8607a402380011d2240b481984491c6e0294346835d073210748bd802519763e7411d82a31f9602ec02b846301aa30643d987b708ba21149d58481044243a2012ce37205a10747489033089204646d18a77079a34645344001808e1b1435586b70d8607a4000902f1d1e38d4142828d1fd63e6415180bb19760bbc0178fc708c6009408c8ec1004e014c8bd9025084229dc019821d04be4eac10d901080670ba451c822d2021000602386c50d561adc36181e900023744142828d1d0e39e41518cbb1d0204646ac80251d1a45ec053822d05d23a2a012c5c10065000602386c50d561a340008e39051a3e7c2e08cbb1b4a009481480338c8e012c30e83ac804b029420f85b3079a1eb2000c0710002384c1518e1d050638042e08cbb049a191c1008d4d1c6600941054001889218bc2f8835d083e029400087b30f621edc03a8865077221143fe88cd119e120423f81270ce20c3c8de854f0afe16142c385d90bae195c2a08739104e215c02a81250f1e00cc01383d68003029420f844901aa035c000805900aa028c060888e8147107c3178671061e175c0518127108203063c580c0824f120427c847e8147155442a88250fa6234c93340758c5e1ec43db88650ffa19c4187857f0bae489c32b4071889218bc02b85db03ca19c4448845d1022083417b8249043a01c42e08cbb0c8e08046a68e33004a078a038ccab195a08747008221044638bc6a68727069e05f40bc817705da178c6ef8e3b0a4e12dc71940478d8a1aac35b86c303d217c434680470546074c051828900e208ac6e58e0d1bfa18bc22480570bb602ec0f2867108c60b041148225112229746a3872708ba046c614820d02f609c456d40718d861aac65d8075005e396c70b822900a6049c17787e31bc21e9c014807102d20ba4722407599761aac0f98dcd1a863764177822900a6049c6e487df0fc600a440787a703c601d46e983c321c107ce36286c31976046435581f31c36355417782291bca0bec30e825f1c9605a413390e11ca90bee355864722f6395420d8a3883e732ec2e0862f03e608743238201004a0bec114822705d2353a17dcd491c2a082e20d846683e7112436286c319760464355868d03ca352405d84631476187453583cd21c238520f2c5db2756222c33840a39cb2397c70c8dd70892015c2ed81e51976354c051812683cb176c02b8e0b043e4eac051c7e30fca1ed43fe80d50ce2028c316827883a7011c15186c50d561adc36181e90d1a0a1c14581e51efe39fc7d98fb900ae176c05284490176035423187b30f6e11743fe93ab041a0c3c10e82c1044a0bdc3a88a5d0e4e0d3c1bd81d3023507961778cbb0b820a8c36186b70d560794100821d04be07cc01382fb00a2082c76490711fb641249d5821b82d2086a17dce951d0a399c74e816900a6049c10dc30100e1082e01380510416413c7f08ecd02d20b8c038903f09c61e7a105c051014a112406a87b308ba1e8c09384351d7205a47e841f38006371c6c88d5d014a015c22481e783ce4eaa0f2c6c50d8632ec08c82a30d6e1aac025917b03ca000c6e38db71aba10742248a770176118a0f2c1e5047e08a41748fd083cb012c01281f31d323b2483090711fb6029402b93ab05c60e340f287df2076048c22141f3814e41a47eb8e97024e014c052844903cf1f8c3da80d4814f0f3420e8a390c3a29a2023c6c50d561adc36181e9056e13142f285c11976093408c8647040245ec0058025008e086c184831109c2029c145827d1fd240046cc841d047e28e2053c4e7047e07cc0b480a704fe373c71282671c45029e7138e531bae38fc0f380a7071a01440918ae683e713142888de283d30a9c15581e9098a32ec0f982fb09ce082c28882ef1bc5144613f82ef1bb9139e6a5827f1aa5082e114820a85f7384413f8e18841700a42628053041609fc71481270fc61e9c038816905d22f7a105c0530052131472f81270fc61e9c038816905d232d20f9c1e9098a32ec145827d200236647e19005004e014c093822905de1f8c75e87a725a601c41e681691fd2138412f864683d307a471b8fcb04763e7465d82ef1b463b0c02980291c6e08ec7ce82e305d207cc80541e983d208ec1428f851f8232ec1778d951d7600a402982e305d23f8c0f9c4cf05f6048c1168169252207ca0f4ce391c3a384c14185db1c0232ec1778d4d1bbe0b8c17882e91c5a38ec26782fb02461b4c116820b21ae07a2270cbdf196a09f47fb44cf97be4052262c4c5050e0a2c13e8f8c898b130c705827b1c4d130e13f82891bfd07e60fc8c2289630ccc1948b1a895313cc8b144a18a9a3d2a0fcc1f918e912161cd8c1488df3afc6cd81691ff1092602b824888cf078c1e6881110861aea124c0a504910a8615084671f2a09f47c34467850e0a047f244598a964cda228c6e10c7511161a5913e86b711e41ad4435804e4f0a0f1c5b303c50c1e37d8306801318dc004443199fe005220accb30029104e65b801487f7340400a435b89ea0d6a1fbc1cf26e9077e0ef923087eb28dc50a42538a8648ea120c1910a8222ca11dc28d05023fba117c28924fd08ae7cc828b1c0d08961138fa70516380a027c04f044a08ac113822f1f35013e120804f046608ec7e442419ef2)) (q (ReplayFast.packedGroup 6 0x2ec21c843f008a0eb42c680308b1f163c87246578c8a1d0a0cbc6f10e72065a294cc3d00b62d2a21ec6470a5210f231ecd17168107ce5a481f3065b2c741968b2e83e71ce40f98b488c6b1cf417b88cd04e118ce6c7862d998a22ea313c6e115c1188e328865518c9187621e843b0a6a159a305c60b1622195457a460b8ca2194c57c4607a3ba1142301c6030ca2194c61046039872195460e460198220e6c60e45ffa21e454c13845ed946a01bc52c45eb8a0219ac1d9928e8bcf1b842fe83b48bc72e145bf8b670b962d6a2f0cc370c9e307a2efc28b1c9907260ae83770e0e07222eec6f306521c5a2edc2c516fd1766370852c8baf112c57e45d585a616a22e7c2c5152d17368f98a548b933efc85d91968b4711cca42452d865242f4a3a4321881a3d2a0e4c3210391130e194842e872f247c5174295870642ec389424186c209020d8c5470361031606285a2808f1ba4023420b872e0a52016c02d04150e5e14584c285530a9c1544395872a0e5a02cc37300b1028e3bc80a287b711ac1ed44258a8610921c8c1d90a590be61c882f886070dd4181412b8a8a04aa09dc1d90275171e03687628b830dbc66445bf839a21422dec149140916e685987108b6b0ca419a8aa083cb11240f245b3810a0ae2254c2c1095106260c482708b5716a45e145a3893e434a1fec40307f9167e19291748b230bbc02943978b22168c1cb459d962a0c9c602411982321a12109c3610371057e0af821306390ff623592508123024430c92bd07f90ab603b82fb055a4c2228cc69d246a226428c91268b330dd4a46884d0885162e3968a4e8b0f0d8c2c2d15d08a515fe198941e8af71bfc19f87308adf0c9c1988b8a8acf18e432f429b89e611ac14d454f8cd6211a29dc27f223514c634184e68a4f154496e424f815e093a1fec091094a0ff221ac66508690e5e17d8397264e005228ac61b0a29146e1608bba8a2b1aac2f645118dfe494a27cc34307890b663fb9136842b0dcc18d831f05b2085444a40d98f5e036219cc3270671139e243915e89cb0d7c8cb44e3a42e2fea25ed3450979138633182c52799133e55883311655131e36e8db089530b145de448187362d5a21ac2c1086911fe1af8a5288cf121c8f5446186be43021becf2506fa3d32190c2df064107263838377193d056e1bc81c926c600540ad41c986f20b5c07a84eb0391117e960841488bb36a45414099802e07b400781eb213a09b4167809888871a2400a9102886b0c941bf408f898e023a1b2c365029a06e2213c74115710b5616a85371a5d10863aa841da30e49c2108c211223900862398020883723241f7c32723724cba1efc33f0cf10f5e2348462879b200c26691c680cb22ec88d404986ee0574383855b092e01246978c47039214c429b806505aa15b4276404986ee057438384970ae615bc16a80b30a6e01241ef43c781d202ec15c43bd88e62eca1dcd0eb11990eae27d85410e760e044008803100e367c43191110e961c5c34c8562868b0d1437f92928753001489343a7843e013a1c6c6590b390d3e27584d90692186c398433986ce13f41c1872d0a2a21da189c54b03a215ea188c29d1e490c3e85182b5864e470a138c36f08a50086280806f0041075628481d502a20602130c5a10b261eaa11fc11d0076046a0bec17d1fee0ce41408fa684670324048850d077a4802113c39704e1088617d82b4843f089c1198cb90442406c10f8fd28443088413042279f523e8c11f82271b1232e47c1423984663ea47d1823f1b1108ce11c8daf0466369a11cc23926050c2607c93148603150c2544271872a09c400a42fb8d0600542e342f78aa251ca138c49508c1056e966815a84bf097c138428788f20e6c213422f85ee08bc77082871bed0bde7698a6d1bd9086e262821a85c31384267427b84f63e8a10dc21b052b0a54146937e852b38041418e1c84e309c47cb42898e7a06441b79367253109ee7f982811c7909c680f82831fcd099e0c889772559097e12f8fad04f63fea12fc27f26d50936201825284930afc7de8289050e3982121c54b0af5036e0e7819501c2036c8c081b2847715dc2bd85070efd08aea5c8d368453100422f422586ce4d3210dc4c51f3a3fbc1408e36841b151439c833503e71bc412141ef870a1ffc40381e9a1b2444414a41e7858229020f1c36106be2ce20e9d087287905ee0bd81d31f120a1470241d3851a0a0c710417b9c9e3eb41408ffa82df05bc863817a82fb0ce4142828d1f0d05ee198832515a105e60c88361269d05de0ae8373259d05ce7ef817282df05bc55b90c7158105be0b78b87065e2e7a0b7c327218e2e3a093c87d0a160bb43954053800a37dc78582811dc100a602984e507a200a4189412589ea13c427b8b0882331cfc3a0910326f1035e0f681ef056903568f78986818311ec8ad8d8e814f06441e340a5a3de2642051c6fb0a0e34cc2de873280eb05440ea81c480e305bc331405982ba03940e540578c9e1c046c740558e7a0d8c1c18dbd215a201a025c3a907de0e9a023c3491b0100ce2df82e0805f0f9c92540278fd64d0a012c4d12839000636186b70d561b140f48047000238dc819902d1d2202942248025204e009c0178f9d047602ec2a6843e805f32ec3238da3043a093402881e71f95009e05283ab1b46014406a87b308ba) (ReplayFast.packedGroup 6 0xfe650c83f91435118ea2f8a3087f324dc50241bd866a28bc54e814527cd00b63be81bd005a0b3453141038a96036c26c925e805b00b436483f902050b3e2278a6484472b942278ae2832f48a444181e482071b2466981bd005a1dec3be8463059e040c68e925f0a52016c2778b1d169a088c0cb4477969a0edc61144658ce22a8a231c6c919a606f422dc77b046111268c28b4a847b15141da41d58a12075417592b0837b00b4364877b0efa08f40de83f9853a0a3a0deccd301a20afc16582cd037a2f1458b8efd170506f654c8739037a0fe419893d716510fe60de83890ffe433c1b1848f145906f65578369070a1ffc86790d9099206f214bc44f14320cd49ee423d8ef60afc364802d05960a7414782cd04790a3e2a581d124b213642bb423d99a608f41478a1b226628c2147c363068d08f654e8a2f148645f450c402d859600b20f2c545283105ce2a581d1244615da028c503066a05140b9402d8d921b1435f86b3057e1dec3be802d047a334c02881d103ca0a3c5e28bff16510a3e1478b2d19462a7a147c29728be2b120f2c2cd19a601440e882bf051e07941fc8643142e2a6454d8a2d14fa0cc40a28369239d079602881d1059a0afc1998389100644b44318cd303ca288c8ce8a0483cb0ccc1c48803225a1ffc86c81e4851f01440e88cd3059a426414782bf07f3000c5168a9b06d214741c287ff219e2a1450b8449091d0a3e02881d119a60b3415f833307121ffc40190d9225a0ccc0f29177146107960f28a1b028a0c520f2d17d25c22862028c54b19a61a3494380510aee13647ba845b07f2000c6bc8d771aae18bc00281e5051e359222dc0031af235dc6ab844919062db40028369052235ba1fcc0031af235d46ab84490bfa313c574917d16a10916518820d145d01460288464847b1b243be877b059a179c166925b14c6334c118ca6514ce28844468a0a844717f436b833715ad036602d85fd154a2d6c1068b5880a3118c26a85230aed00b636486c50d7e1acc15f877b0efa091402882cd0462191c1fc8cd30446036419982e90059036666982230bfa03640e88a7314ea300451140d999a6088c2a5857709b23dd406c422394e201bc50b40d98bfa29d42de820d14e500b6823904d1d26412c016904480a3091436486c50d7e1acc15f877b0efa0364166823108b606ac02886eb1f61014622d81d119a60afc346855f04461b2c23b823d00a2190c03784838cde281223bd0990dc9116e2a58cd3250e15dc26a84650da608f6111845b089220d48398fb7051e1aea06cc2450d920afc3bd877d01b20b34118c23d03a208c214bcc010c822b0a11ec54b0aee13647ba8231948629045228c011439036612286c90d8a1afc35982bf0ef61df411e82cd01b20f441188835051e0a5c7c78477090629cc5388a75035630048808a22890706ac94340d9859a08f436486c50ef6171c36c82971f56120c06c823d1db9120e36486bf250e06ac36a4231859a08f411882450d921afc35982bf0ef61df4346855f07a21bf40288e75052e39ec73480d999a60744322405180a211245398a7114ea120c60080d9107d1bf615f90990dca39fc73a828f1cee4a1c0d582851b951b962248a85150e2a2492d8c01144d091636486c50ef61df4122864707f20b342f341978a8a065a36bcc171826305420fc5450dc213d445e4245859a091436486c50d7e1dec3be841f146a088c37286d3a0da3ec42e38283051e3ffa111ce7d1d36088c1418e83051e3a2220fc77d0ef61acc35f86c50d92091420f8a35047a1b4c0d58e688da708f436981ab1db9107e36b841f0dd61b946ea828d1d351bae836828d1cad1b962248a5d1b5a179a20fce7d1f6238247da8449083e29743218a5a8daf28d411e82310dae1b643698e77051e39d236ccf8b051e171a36bc6d50da6372c1428e7e8dab381c1428fb28da711241e88a5d1b5a2962122c2cd04891b2e8398fb7051a397223bc47705060a0472f42458d921b143bd877d048a191c1fc85e7946a298c5328a6714b21bc439c84f30a8a179a122c77d0ef61acc35f86c5146a298c5328a67106a498c378828f119e218c12290731f6e1aee1419002848b091438a44779f720a14706446d8d7611dc2368c0c8d832b741978bce8027004c99546bb981e11ac61246b58a4a1c92357c52524f51a9e01d93fe857b04cc1bd82bc8d3b4db4255469ba3c62d0a34cd22b1ee91a5e6c2831c8d274384220469189ce135469a468f83ba4d622f7c4d509ae17bc989468b8a0e21ca22dca3b142201bc53543c98136027c287845a84d313cc13441d783ae03941bc83c88d0b0d8c1af8bfc8cff0c9c8c44205840a2bb233ec2c1147919e619291588ceb26944d388ae8ce7149c45d839e84671294119921284270644109448189022d8a2f4c5e9183919c656c83b715c119be3e88a168cdb288c51685f71455199e5b3839b16b519961cd8b5886331b8418c46619b1e4cb488544278e7e109a32cc54722351916322865906c628c232cc5ed154519161b085ed06de2b92311c36316cd15ae2b5836f06c230ea2f1c36f06c2308a2b5cb4706c62dfa0c1c547198a01920a7c623190e194c63440b78a12155c9dc92d702fe060c22d814f016d02e6328865518e102de2ab821b01760ebc05b80b9023615ac29c8645000d10e62f18b828063))) (q (q (ReplayFast.packedGroup 6 0x52458746d58812121c5d48d0304761d7c012436798e22d843bc814918d90ad669b836705691b4e32786588d97076c84646bf949a06c452546b38b82367c6c78a0e8ce307ac10d45ff9a522ce2049c09303b600b495288b887a30e0c66287fe82bf4624516409382be17fc1e8867101261de4219c2371531024e2a581950aae2cdc01681d104761a3468e8fa11296024c5008c61021614040d9812d07de1afa049c6b30126436421946bfa28a302235dc6530cc64f6c9f186b786920b42359c73d0e5a45145f9468d953a060639e872d030119c60af85ff07a200b46488779192a1cf43968641a28a23220afc5ff07a2057c32087790cdf19945c044db89b6457a320c3d10bfe057c320866517091906016877f0a0e0f442ff815f0a96190411d862d1a3a15a4249858586c619945ac8b650b0a2dba332c1450c8b0b14109464187a217fc0af81dd0c5b0b140258a2e8c0f4624517415f805a2df46488779192a27dc4fa918523122ffc90b912f0dda0c8c19882bf11920b4c5df815902be2a5499e81dd23ca0bbc0fd922e8bff0f440168b150ef2171e58c85071622171c0e885ff15f2181c468883b143234747d08aef221e2c0a303d1af250a2b4a2ffc5070ad228622e3cab1143234742b4925f15de2be424985ff1605109694288c887a30f44385802d0efe181c3168d1d0496109416284c90a060cd411b84cb96ca2d6432985f708f21a949f588a10996208c33283d28993157c11b84c8884b34742a5855f162231bc2e38c590a0606543cc8fa1119231fc37981470aa20ecc201846b084a2062316c02d07a2181c385877f152a2864214879909821e640ca854b0a0a47a42bb8469066a140c1628a7f14aa2a1c32986f3028e0d7c2a893eb24ae17c43ff880110a6229c8e8460783ba074421445c796fa0edc63744c995f20edc558418f86c6063a22dc36310150f461e8802d08b6074444d82370f32286454a84c1866a29cc52a94a106be224a22dc3d10e1600b422d889b0852016c065849d022e2df45588b59023e034416285f7189a2dbc2a88473076605943cd8b3b0cd25234164800305324ed43148b2b05de171a22dc1dd0853132451743d1805a1c2c3bf411d9462012e0a28212805b012c08e877d09820474025877d08b62d2492d8c13187a00b42148c1f032a07442a5829f07a110a60e8849b0851116e3be804b023a116c5708cd30983129c531445b8efa012c3bd811d187e30f4016845b183e123e316839e88b730f424d854b0a8a0754214d16b14c507560c8836f0aa61ce40d591cb198a1f2c45d88572252446a08ec54b00961dec3be855f023a07545728cd3025e076c234849b0922305c23b8c23185a0654099840301a219021fec8c1123d075662081d5169a074437085450cf623044319081250a2f5a0eac24b14cd0476025811d19a6076c24d84a703aa157c10c422989822d2a08ec04b005a1df411484a703ba347408f811d019603941fcc05b0a522cfc2148b408453012c11483f924b60ff452c8a5b08531954303865887fb012c53243f989360a3c167c35d059d08a622d804b8ef61df4025822907f200b41fe928718be2a6c253811f01964b6463a83d1873619547a78d711ea60f4435b8f5087fb1dec3be81dd153508a61fc804b0efa1914943822919a6126c253849119a60f6e234873914e22a1453e84030a8e1e7432a88c510620e6c21142298c8a00b411483db0452012c3be8a1707f21ce4025877d0e5a451452942298c8a0fe4025802d0efa18bc9438739094e497c08f811d09a2135405f80cb01a21514337848f16c612045ab879d0caa22ec462817521b220c41b183fd0eae10a41148b6c891f15142ab8369091e1f2c6cf911b114a0012337c5450e722abc57b8aed06d20e6c3ce8655117623140ba90d910620ff43ab8429160208a633482288c8b0fe4025877d03a20774317c739145a0da429dc54517fe17040c887f91b3e14ec1ac43f980961df431783f919a519061fe8425106d18be025877d0ef609cc2d583f902e6039454c45ab85120fe62538a9885132c545c08c970a9615dc26b84d917fe462414482c10646167416985aa84e7077454c404b87f2012c0ea804b07f24a1c016877b0efa09cc317864103f2191419a866f094e190a337c645066a152c2bb84d91316190a322d49115e1190624d919109de190419a916b0c8710bc8a2934a8c83247c37088c110c651d48a28ad48c5f09cc025862f0936129c106929f141d18be14785e786ba113a139c04b0ef609cc54e85a7894e12f692f84d9131509ce02583f9005a09cc1edc4a7236509ce025819507f24a1c2a5802d04e611a424d849114e629fc5438d2908061094466427382e60a3c27a826f86ba286414b83350e7a0b044388a430be20aac13782728303451452a404b87f24a1c016877b07b6334c284813d227a3d0c24d84910d7a06040bf8ff106f6370400a815305d2097c2ab88a5009601349e943db87f24a1c016877b0efa0f6c0a484bd094e047c06580f716b652440fc44bd87f21dec0a48a3107f21dec01683db041a16f21edd287097a1474253805b023e2d640658d2916ca233446886650a8620ac41d83db24822dba28ec4c90b4e2ac2264d45f143112f65c2805b15390fe62b98cd307f1118e27a86e10a8a12f21fcc1d103ba1dec1fc85a708c5) (ReplayFast.packedGroup 6 0x50417782f3001a05f418587308d430db4563469583660bbc0be45a38b4607740298a670ccf28845328659998a15143288064848f091c6848bd68b870c2c2e185668b47014c32c8b4d005a168c3bf866717ae0dac79a4667988215142a5823b08d2141c15f86cb15ca194433387548cb300b43bf85a300a63cd42a5823b08d2141c15f82470d96179432c86510a8a446c333c8c3113a1a942f8857b05e60b9ca1783170cc612741d042c795c62a8c56c82c715b519661b78b4a848f0dbc12345a38a96014c016877f04764a942d1849d0cc6180c80a9041060250bc2f28ae4860306bc18045e586de2a8a2d1ca6714420dbc79a43e58aa2419213ac27504d60f942f290cc86030bbca20418983124a62123c36d165d08b67c08c1283731bcc8f3411785d60b9418d40938ca20b1493881b90a2e503a029c093005a014c123877f060222e468e81dd058a194432c849d0196313411b8117023e199c116824b154a2aa42d188b5123d08b65768aaf16020d842a284730eaa231c00182c905320a744048ac11faa08b492b466783ba1274065811701a2047c2b484ef0ca234742a586670e761514370891f19e62314096884f23e2364c25c4667858a4f5c5ab8b6d0a8a1d544628823059200845944659846e115633182c5117234740ee84550b720e7c45d86230cb2092c31cc639154919661cf88c3113a23144188651058a2bb4557828708f20d8405f902d00ae25143e486948c47151c39d88b91a3a11a42498057216a092c0c88527160116e657b824b154d11563318651058a34740ee845524be135c26c8591073e198446088c710c62024311833524ae0d741af863916621b8493685b88c7317dc23c80568c472d5c23c8f5a8b2315143aa88bb1182433c431910b16c62d3c19a86e11ee5115639d8651058a11a424984550a8e0e7c3308057118a231c85988311012164419a925706be33cc350812d0e0916465b6848123d9115632882c50a8a1d5445d88c3219e227488586a516c617dc5a74301812600b412388b90efe014c0ee8301093a032c08f82370dae0afc0258b7b066a0d9e9f4891e860300b412388b90efe014c0ee8301046e1b5a180c02d048e1dfc0298237005a024c02981dd048e1dfc3a88d1d06ce0e7c45d88c5219e213c8858b7b08a22d52123c053012600b43bc82470a96077411d849308d2141c2b492a51a3a0b142c881b10d76188a0d8c73b0ca20b142a3839f00ae22ec46285f121b220c442781b108aa47b458241b18362428c5748acb06021b742bd462395f62ffc55345918ca20b143318623032a3c7c082810d038e06cc14885908c4715143aa88bb219e442c27b8651058a11a42108f1f0c460d8c086863916e2199c36c42478a96077411d849308d2141c2b492a51a3a1bac589860b15d62bd457f86590a8a091a375cd1d0a0e15a40ee873b0dca1bac2a2874b118e20244bf933111911bae39d80b912fe1cb446446e58ad61cec33186eb070a0e0c15f82c106460fac5b08b55164e19541cd944d1ea50fae0c883eb1a61091e1cd84030dc9014e049802d00a61dfc45c86fd048e07443908a17140a0b14069821317de281c0a1888914111c860e8871b858a19442de8335071220046cf86e10e8d16f60258a2c848f1bf4049802d00a622e43bf8247142e16f432881951a5e1c5e5048715865204aa389c1410365091e37e8093005a014c3bf8247032a34bc2e9c2c50a8a1d5446388090ba611fe529847f0e230c9c92b470f8a8a19b61af8420848f1bf40298093005a1c3c44d85450eaa22ec46090cf10c6442c516866d066a091a387c73b0cc619442a284f70eaa22ec46090cf10c6442c51686e119e651d46a0812d05762874382c33b285d1bf6016805311722854049802d00a61dfc549833528be28ac0e881951a5e190622b88c880a7152c049802d0ef2014c32087050ae6076c0d581d10342136c37e470d8a8a0d8c210463980962d6a26dc5570812119c038863709b618e2382c507254a2ea4382870d14361514384470d8a8a1c243aa88c71012451452b832706be495a384c3b906c61ce48518453228a2932382d2a50dfb048450d86fd1409048609082c5023904861b182c50e722ffc090866b144d1c062a287548c83014c3bc8093005a19042b981db142a19040e8854b152e28ac359c54503a919069528a150e7614ec8a288c90e5a2a5a29dc73b0ad62a5c29d8a2a80a71de4049802d0c82014c0ed81d10d661c04162811d0da60d8c9f6441d86d2188a029d2a500a61acc35d8a1b0da60d8c20e46bb95f60b14923914515911ace50d86b31409014e2a5823b08d21c14384864f0cc60b1435d8f1f285606bc0a082ef00a60a4400647098e0a2a0439c872d228a292a382c7010c9e152c11d84690cc60b1435d8f1f285606bc1778053052204741b18f468e032a0451286fd858a2ffa320c779012600b432081d114f61bb639d8a9714561e746cf85c08c834a9450a86ed0dfa0c9c32046fd8e76198c37e86550f3a231c4048f3d07120d241e246fd98e2448c32046ed8ad61bac1c28383057e0f14191832711921bb430f90f905e24412376c663289a29ec537865524411bae39d87ff1002367c3ce8c71198a2d82126cbe1049a2fd2372d1df08451b6620183b30a8e108c91988290bf605d47318b2c8b7b16f450b46d7955a)) (q (ReplayFast.packedGroup 6 0xb400186630c0601943bc8507254a08ec2348493034605f4a1580bf025a0bcc138873b047a15144c5874b09d6230c398889d0be21a9415f922484e3310460a8c2b0a9e308211ec73b0a8a13dc3a588c5109e08f431e84ba847b151427b87551176231486c8d1f109e12ec20c822d984609c460c41a395ca2b8c56c8ad705fe2b6a032c053005a003402180030c06198c0ee88b90efe0194a15812d046e34740ee85290616363c462884f0306092c1164183967e172c5a441178a8e092c0c887651851019668e855f08ca2b84889823c800734740ee854b093a15a49c884b3047613bc28382bf189a08dc0d1852900061cec328824b16862cfc67985f702d2207a021c04300a600b453040438086074402980650ef2045c2af82c6822f01943bc80430ae6014c0e881ab03b6152c5108a0b14ca298c3288503021b1cec2a286e103ca4bfc8b688c480cb0434016804303a2014c30180651442299c0c18a6480cb308c5a08065184104360168043034207440d585730a96014c26d8a6714ca01d63288074808700340298043022e1de4191810d0f32282ca4a8a62822f010c08b8053005a299c5308a5b034f299436988bb21b246bc8a28a4682fb0c8c3018663285e06bc6fb404380a600b4530811700a6157c0218779058d010e08b854b001a014c016823b0efe05f48f492a50cc6180c1918a5914b60c041cd80431ea505f62348a6514ce297452d87390cd6069c3694117822e1de4029802d0a0e2ea444d92a502fa0c5c56f8c3b1822309c27b83b3084a0cde2a98582862f4a942a5823b08d2282c5328a6714b2297439d85450bd61d5452388bb02ba4aa20bec17d14c109d6002911a82fb152c11d8a65052205f45334117805a014c530802d117215b444d80531416299408b85950c42452c52c86e10bee3d9208bc053005a15b43bf85a314ca194400683370e0e0dd4191884d07f6152ca1781af02820bbc1728117286e0c5c6c285770742103422082751469168e01680530ada168c006423d89ea2b8c56b8627158e1cec2fb86f30479168e45c85a286330c6456f45a3a92a282a2b6c05314c512ce24e916a880b159c2204319865e2322164d3f9062d0aae551805b15c109ae8d78ac6846b05545cc410d8a124ac2078d21716f90036029802d001a1de408680f1187230dc1258b4722261902078c10d001a1de4029802d046e34740ee80410a52194439d81a301e22d2460981910a8a1d5445d80030616198c23c85271852124c7ad40039a3a077424e80cb189a000c08f40f19a3a092c0788b3e8007304c61484730592000c0378b9e83472b841258aa2821b00343bc8053005a04340e88799034630e43208c368347043400681d10f321de40298a6514c6291c098c65102550436029802d14c200343bc8053021a06ac0d1410d801a1de4029802d046a15cc0d080410a96157c5328a2111d2298c50582c70ca20edc26d873b14ba043439d850307861514370881503ca011497f9365026223142f985f5080a1bbc42784b3097104360868a62846b00343bc80530347157c5328a63058e1cec44d810d94b203c62fb804586320792006c053005a00344d680f1008a068c029802d01e206540e8854b036601143bf80371a22198c175826a81e3014c016800d0efe141c022856924be30742498c271872151c61d8739168e019e0c88672808b00b4006805314c100362a58053005a00342b681d10b2e1c9c11d80450862195c086810b03da07ac9be85a2808b00b42b68597001a1c9c02986570d6e07442a5823b261e06bc0ca855706920b7c1748b37033601141e28f7509be2294033404583a2152c11d8045055608d451a404581ea03c405692591b8a008c06680450d39195e2b681d10a9600340ca82eb03650a8e15182a5038d168e11a89688b2f00b43bf447788ee30fa2b6c00d00a600b43bf856d03ba299419f86510b4515b6006802d0efe0cfc01680530a9608ec148800d0efe165c987856d048e3d1a2d1ca2114ce2994523913b01df15140774597805a00343bf80530a9608ec2b6833f06920ba41758291048e06cc7a38663218a1274168834c8adb0cfc1bd42918c0619442b641a3818603247d081d101ca05cc34c810d243500360d1800d00a600b43bf81d10a0e4ac42a5823b16ba0d74148826b035e0c0401b810b0c0650bc489430194ca282c328942e8523192c3318037090e299c5328a5d0e7215143358be484d707440ca854b0366141c2ab869505de0bcc05d82a71eea137c27585390e62510c32b830105460a442cb860304d6226c312430b983e092c5a042c78432298a0d1c05303462d3416381dd14cd0b1e0c88053005a31042a5823b14ce124c24e8c2d0ece308a0d1c053034607743334065998a151403241a3801a0dec016877f0a96014c11d81a30d96152c1638ae30ada198c3018301035e50ba163c6cb0a9619440be8663060206bca178a0b09260b1a180c1b30d2a0c041489014834700b42a5823b001a0dec3bf805303461b2c1858ae30ada198c301942e8adb1274532430b8ca250ec331817d890e127403aca2114ba15140778270801b168c92c84eb09be0a3c2b6819500ea07442a58053005a155c3bf817d18822b940068651035e4c3ca17417da4b213ac26f81d1038e2e9c147854b0aae003407e8f3506da291a006c1950366) (q (ReplayFast.packedGroup 6 0x13dc0a3832706be194c92b852d1002200c8e8912d096e05c2032c0650032074401787991192152c00180410026226c3bc8a7b015a2a5432a871480cb00640e8802f0f3223243bc8a9515260d7c27a85d880bf023c45d403984b204ca017c01900061dfc0178cd303b623e48bc813d011233946e0837b002a017c01c84ab012a022c1f8802c807300643bf802f11f2022405a402f8006001c00c877f005e026c01c854500c900e62a5823b08d21c2c00983c311360f9c1f886630172173c7a98f6127c616b4168825b025208747708f69007217440fb93730c09026e017854503a200bc00c800700cb28c41b08421152d00be0038a9c80331dec3be80070032076c284919103f2000c669802f0d7a129c097801722f22a741bd8dc100ca414c62f4065829228c200cc09b094e497c27781dd1a3a00643bd877d000e152c00b806504962c5c39d852a80cb2e0c5ad86e1123e231442780650c7607e2061c54b03a2496c009409b800e1df43bd801714622a6c3bd918280331dec3be8007192e2c64a2f8019170900ae5ab8b6d0b0e2d8a012cb5916de2d942c38b7c800f1d4404d8007086207742a580030efe08ec0898109093a198c0128083027a0d2c0ef81eb016d0096015800701361d442a581dd0476124c24e83630cc6000c0898d1d004a0dec06180d907a2485c46440d987a223245b08aad16aa2dac37c814704d1030e012809b000e1d442a581dd04761274249877f005634742e3858501e22322012c0070ea2000c3bf85070dfe0cfc067800701361d442a581dd04761274331800302120602003c09b059a026c0ee854b27921d44015800706f603643be809b094e497c26881dd19a60a2439c8d1d0a96000c2ab802501f222942a280c3119a367c13a40c386c644d43ab4025802a0d8c39c806d02360344012829b214623346dc8d9f064e1e7457b4025823601740cc803d02720bbc19083af0699001e06c802b0efa026c253925f03ba334c3a882891a3a152c0018557279205641b184d909ae134439c8751002a03ec01d81af034a032c06188a5031619a420890ab0eae00946dc94430e860c8c2d2800700f608020c5c261276234ac01140fb802a05641b1811b01a2017407d8199036615140c582510ffe22ec88d864b07060c8c9d88085007e08ba130c33b1a560272128c7390aa6433c86c9227099a06fc42c8b6d08062d8a0ccd1f10a6a41ec00784a081f74e3417282eb0b5100ae0ca809b03ba152c001802b0ea203ec11d810903660bbc01b86630303044c117417b99a6040409940ef8e7a0d62056c2c51525026e3a880ef03020cdc12880898aae000c2a5850903b61dfc8f4913d06f637045d48ce5027a04dc1a5866309be13a4275805f015a06cc0cc80cf02f60ebc04482d10135033e17882608137026c49d803f1c62407c1468f96815b00ec0679265015a427c31f9435000e098665d873084a303bc09e80ef19a6000c19b825109560fc4040808b012a00543a8877f0302076c6d98dc106f600b60ed850919ca04dc1a5866305a213ac9e9802d0e6109463a88337030203bc05ac1db113600543bf85090a96000c2ab8ce522f204f409b834b09be13ac02f837b22fe02d401d81a5018e229421b8d2d0b3607b485882bc816b1dfc672805f026e04f400a81b30a6a066405a84410856163c16e82b305a20944182826105790ace00a8dc505720acc18293ce87a30b14328901e866f03643be80ef26f6334c24d849107b62a6209ac151096a04d4276871f0fc10606077875103021d443be801685372f9c5ee829b17e1060647c877e81df0f4419b818101de0fec5ff82c5142906860d581a109b50fee3868aac87d3151421043d1866e1ce40c080ef06c615141e8819107cb012c66285c111761fe41f443d1884228aa19bc1810ea21dfc2e380ef04e718b454a418181de09cc0c0406388120c5c21d806324f10c5e23386a909cd09ce3be80d90c5d06063be80d90ea209cc2d540ef8302000c2a581d100264a1c8f4889b066e0c5c30580ef1a6d0cde0c087390006152c0e88013250e47a444d872d062f4a1435f88c8830307442a5800300261d44943877f0302171a06cc7510e160364669947b01b2076c28483170e161d448bc877f1b82464422787511b82157c51783b707a20ca45f440d981ee036218cc1390109036618c87510e161dfc253925f09de136426b81dd0496347418b854b15622d64694873d06c60cd446a8871101217c406c838116560afc9e48b6f07660cdc59d833b27420f3617185a886330c5c07b851c862f1c2c015c751002d00662d381d10e16152c0018013250e1dfa009c1950026006463e4017832a07442a580030aae1dfc59b92870b4e004c2848151027a00aa009c19518fa004c005801700ba1a62180c503066a247c21788c5099a4c1a129d1b704a50bfe56f877d15c10a3e86c92ba84e31bcc1f2425387060f346de423d88e645020beca210c66296a05fc6e30dbe13cc17c91b080cb032c2a291bf097204b41cc91fc80a745041fe4043838e0404147402d85e2097a006c1910c69000e0168053001a010c00180650ef2010461b824b0632444c5a3406580863474029802d000630440ee854b001a165c283823b0ad211a42498c1d184e100c60e92a50cc62b7c301942904a5000e0218d1d03ba152c006832300a6) (ReplayFast.packedGroup 6 0x164c081807b16920cb4046407580c600642a581dd01b208ec2498003022601d468e800700da151492581010cc61cec0da86030e9622ec46287f721b220c44118191025204bc3b28c2d181a1a6c077839b050e09dc7f4412f9822309c27b86010e3104a61168c1c8203006403a854500c6152c0ee80d90476124c68e80070e76180c3a588bb02ea04045a38b41169a2d0c8878b3e82030364031854b03ba08ec03a866300060424089819503660bbc11740d980ea018c68e81dd0032001c2af877d01b20c2c23b848f018503662d38062818711dc1fc8b4880eb018c68e81dd0032001c2a580030ad2032c24e801b09aa135c26c84ef0a0e002c11d8317007a0b941908075049630fc6098c29076604e417591b100ca2f4a03ac54b0032018c0ee849d0476032c2b484d5062e141c68e80070b4e1cec0808b4c80c70064031800700ea030c3bc80d9036a29840be8a6681b3001c061877900c601d45308a6714b6069c51040c38032018c3bf8075000e157c5308a63058e07443cc8a47065e04c203ac00302c600bc0318019000e030c3bc8507006e298403a8a66806f00dc5d440c3800e298c06180630032001c001806d02520364234805394c2014c52c40d9818604a4281801900c60364003854b000601b45308a590ca21cec08681e5034a230436a823d14b90366281800700c600642a580d88253140c00380630032152c44d849701b306ac53086510219030e003800302c600bc51040638006058c061877d000e157c163877b0032001c39d800302c6030c3be8a6700c64a1c8c884d50a6204044468a6280c7001c00c877d0ef6000c0b180c30936299c39d854b0ae206ac06c80630d6604062a98b49167e2d0c28186f108c6107c0f283b302ce4bf206cc73b0d66154c5a4838b0a061bc4231841f0a8a07940b383b51176231442985f1109e4912028c49320c1006600380d9184200640288d1d182a077400186632496180c91040d98032001c001805103ba34742b480cb093a006c0058507007a1fc468e81dd0a9630e411d8c15187a14a461583b30bee444c2a8816517a901460038a64806f121c2a581a0805f152c0e8889b00250066003855f0efa1dec61e8019002e08a200cc0070efa26cc4da849b0032077406581030a510066003877b18821df461e86f102c6000c0618448800f00dc0178d1d03ba0064003854b000601443bc8507086208ec89884690226124c331810101b204a4097917906f637041e8412f83622bea094c1dd0a0e44c468e817b03621aea06ccb1914020362080c431162627e406cc13d03bd0146001802f006e347400c855f11721dfc06c8663249603ec08080510b721944162839f1176188c094938f040904a631c8aae8203006445c8037005e077402886d681f7132458a40d980321dfc45c8003005e00dc68e81dd0a9601b42ab8569019612740b080d90016313426884d709b213bc36b803d02720bac17782e509420c8407880650176164c03d82c502de03ec328808d04962bb45808ac10bf6207a07dcab104962c52078c3ad0c39023631490b31fea391c1408fa480cb4ec49d4869680a300643bf8237005d00de001802f003207742a58065011a1de411d811308d2141c898803700a2001c07886610bc60fa2078c66316ce176c32793e2811b019400c877f006e01440178003011a03c433181dd0ca234749258f530902198407ccd1d0b2103c668e81dd0a9601b42b480cb093a058462684ef001604b401e8139064203c40a2816d0f7e433c88540f196ae25745b6807b08e618a48598f588017032c8f881990a6a002c2504037805e08dc01b40d9805e3e8400a80e1032a34740ee80190006032c24e91f102e6040c9c682eb01fe515201bc003005e07747d081950032001c2a5877f047600dc084810113a606cc98f815d025a0144032864f003200bc0ee854b047611a468e800705d6198c126832727b50146032802f1a3a077400c80070a96000c02887790a0e316c11d91310a02042408086e503ba152c0ca8043263e06cc1ae815d025a106a028c065005e0064001877f00a2023405ccb7b23121cec025910b06c20644191832709521f2c46487f906ea2eb4892408d80ca000c036830080a334740ee854b032a010c7d0805122260d7400a89f118ae232445b850123ee0fba032c02f03ba0064003854b0006019404687790a0e08ec898811309c231da046c0b9011a000c0038019005e19bc03240b9805e34740ee8019000e152c001819500860d7405c87790476318408481010a0206cc98f812d02ba0fbc60440b9811a10cc00b408d8006001c00c802f00ca0cd42818051005e092c3858d1d03ba0064001806d0efe2d642fb82c509960e24626880316de46f42e2406580ca32443bc8c9480cb092c5be8051866a07742a5806d032a010c1ae8383100644b40b58315025a050c0d980f91ee900be017804100ca02340288a1901372814047c36107d101460468065005e1de402882c50b790146001806d005e1de4032808d06022a6451782c500a1023600c8065005e01043bc8089942a28aca2f8a9280cb01940e8854b000600bc02080130a0a15dc234889b0f3206543bc806d011219440468717142d02362a28651058a1d5446188c7113a2024352847f0bf20cd409588e3146602340ad4089858a286452a8a9914fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9c5b08591168100e62a580390af1018e4e78b650216036a029c003001a005c2a5857909b24ecc512404183ba003400b80030082014c283801b14b623cc4788a7f06c201242a2842114f5014e3088a5b14fa517c5074049917e1e3417682df21bd010600b81d1144900ae5d0832b17a900360068507000621cc015403b80de094a00ec6c70d5a0072015c03b0056003428380030c223be40208a19142a026c5054041800600343088a191436282c2a380030c22141c77c8a0506d2152c8aa8579035615d40209217141101162a39211084500ee01d802a80870b0450e403b80060034283854b0af206ac77c85750076299c54e811d14620d8439d83ea8077005c01d804314ca05f4530404384e60d8c2a384210dd900ee0019155007629942478a208077058c00683630a86010402187390e5a00ec50f404394aa0c9c30340418a0e000c37f833f03ea1ccc397809f0d721b1c36e82f10472290c1248d3e805700ac0068507002e000c3088ef9141e2a0452d841d0e72289401dc3eb17fd00ae00b8a7e80270b14792400d8026005c001855f0c220104021803b1a3a453c55d81dd0cc600ac23b8c29186e2d240068c1e805700ac0228b16805700ac0228af71602003436b40459eda1944372402b80562dea01dc003002e010401d40438006184454c8b81162a30f48a78665192101062a585571df207440ca84d90a0a2cdc83e8f75054e01240ca829f14fa4c84538402586e2446a009c013004a000c00b855f007634748a781dd00b610e407b80c28077000c30880170abe00ec0218482804b004c00b80030c220094214803a804b453c55d8d1d0abe092c11480251709004e00980031df213644c581d11df2136483e835d0c2200ec22780411435004e02280170006155c2a58ef903a2065426c84ef0a0a2cdc83e8f75054e01240098a9c8093074477c84d91eea0c4c2a5914f020a03f4331867101b5004e1ae8a6500260a5c15f826e808b000c30840178006184400b40198aaa053437990c92559005e001868f0032282c00180170a0e3be4510909314b215d42438a5d076615442d78a610312299c00185071df228840c88a650e760514530857508d2140447688eb00360f7c2f88a4705221514956836b0f961f343fc8d9f237a44b441383570e9a0f4c17e84b7223d005e00c8a631416000c532803b0006005c52e909314b2012453084730ca2296453085f70e76014c022816919e501260018049144206442aa873b21262964280854909364ce489c81ab09ae151437080a11a621f2c30490f310ad01268498a590626012424d8487148e298452e8147065e09c201dca6314ce08c477c81d1032a136416781c4803300ec2d780191432000c2838ef9007b28140478a14803300ec01e80030a0e15d42438ef908d216bc849801b0be20054139854500a219945118a2708420ecc328835d00321462028ca2b11fa46241918327014600b4464403d800600ec2838ef90aea121c2d78273024214ea01dc003212600ec5068a17143200f450280511436005c508819106c20ecca068a09212a51fc1fa8a150cd217dc32884210a2648d2028c937143100f601d8a171432000c8498a0d06263be40e88195093613640e28a1506ba1cec2fb844f008a286c1948049141100ee01d803d00a2000c031871b0111018e849913909de018c0af8327212a294a031d45f00c31b8419a854514460e5c39d8301118a011442783cf097101462148a98807700ec01ec03d0087010c028945f0c5e2a6a028c2451459010e0de8a98807b000c189849b007a121c34685450e122a6c020c3350c8500f654b8a93041a2a5201dc0031df2074401cc19509b24682017c2110bdd00b61ba811880371bec2838003060e0bb439940198cd20c3200bc0030d121a42003c0b300c20abc0e440038006001c00d8017003200b466984a7022604240178083008214240ee813d19ca0d2c33184eb019e02da017c0170036000c0038019005a334c2538186805b34740ee854b005a1c2c90f877905fe08ec24981a2805b07742af846515c2010c1ae82370445005e00d8019000e152c001855f002e1de40208465122607440ca815b00764a7200bc02f19a6076c284801b000e005c3be802d007244f4123837b0cc6180c7a3402d8aae000c003801b005e142466981db002e1df404a808b0a9647a41f883e1007a00540409179027a0dec123802c807b00540999203026a0ac414e92cd0b2616844d5865d07d900de91492bb17a5005e00d80070abe005c163402f8032001c505401b8032001c00d81dd272215a424e8507097a0aaa00dc019000e006c0208a0a803700bc0da801b000e00643bf8507006e02d4505402f8032001c001802f008200f2017c02f154500f600d800700061dfc51088f9005d006e00380190936334c5054019800e006c03a877900c600f40da830b0abe1dec2f48d1d0496304c23c80190bc2000c331924b022e0e6c028403d803601d43bc877b00c6347400c8007011a0c2c0c18b46803701d43bc877b00c634740ee8019000e000c065849d0036002c01e84a1080201941258c370a8a155439d8191221a1d52046c063046e01d2032c0630196127468e81dd0006006c005803d0942102c299854b06420b942b484d909ae134403a87790ef6001c2ab813905d60bbc07881d300ca) (ReplayFast.packedGroup 6 0x1c058c0031519028e003800303c2020404580938126078c04ac5410e760254120819110f62b4404dd11904ce1f2c6cf922c812b2abc77b8b388127001c040808b0006024c0928a82812721ac6cf8869219e001c040808b0a82000c39d8755073e1d2c325808d219602e4587408d96c6442c57b408b80062c245ba918900960cc419382bf058a2edc5fc8c8501131c1c1814081800630c45a48ae10a824ddc39d80a710d62f4c6cf92af0eaa0e7c3a58533186e307c3258d3880c3151442b4045827a0cf40bf913d09aa055438393b1255e02249da801502123eea003ceab000e3acc0018045000e01840a4895712aa02044a88b250666022c044c13d255e056419e93b528a205fa040c003008a018403ac1491451018e09e92af227a1c1c0aa833d06ea47cc9da850d02fe1a9c18f406180062d14001805b14bd011600381d9006601d400391f3000628f4199808080830e2415f84c505d20b82003ceab000d00f60ca8265002a0de400192af0e0e05640ae81c9081e072c152821705324b3488e81ff0415001e02282370006284c02282370082000c19a800701120e7c463880907120184160862b1479001e0208007008a08dc001803d00c5022611b800314f1001e022804100061e1c0018237000e018a03ac00300c7018c030cb97149d014e166854d0196014a022ceab00c20104001804502922aac19a80750d020b34044808b88ae2cd2044c00312aa255c957815906ea00e4292852f0a6e2c94160808903660bac17983932031022606480b10b650116030807508260b340d58041000602245558921076e06441b08af3281a127c56692af008a196c35a408980c201d416686810082000c19a945f01122c9401c8b3506be1bcc1c9829481130cd4040c2c106cd01d6020800300ea2aac583819106c2034c049940d157a050c4448acc80eb000c19a945f16e60196162836680c74c1440040618082000c0f0814900ae471443a880900c216d41c1835f05750186020800303c2052402b91c510d6367c957873703c9015e0018a2880474794389802280a7127c94a811f01c641ec0d98141063101462a08b9508ea342a01ec19504ca00541bc870702ba103c01e4049800a02ec325854d19de22946fd844105160a347928ee70596191a020ceab0066000c56e8503046e2d141db805b183606ac0d68041093e42ba022c681255e0dd439f8741223a085c1c782208083000c0198237168a016c0d681ab076e306c56e85030f0e30bc3288041179e1b04095404180064454612873b28fe19a40f2810d1186126444e83bd181d00f60ca8003255e05643cc81c902ee1cfc0d58217071a44741d286ae80730dd485240338006297a00ecb950a82006e3e29376803319448ab91c4802f0b6c221400d809e25c2001c0410036000c55d914f0d1600340eb8019002e2d2461e8117186d005e00c8003002e00340eb81dd048611a48a7866315764d6c3458611267603ec6408c9118ba2e042a184030ca60e6c88584ad084500660018017001a075c0ee824308d221cc2778abb229e4d6c345855f0032180c00e804901e500762428c15185630e42a1814a8033000c00b800d03ae07741218469229e198c43984ef09b22aec9ad868b0c22006432a801d08aa0b140899036803b05245aa804516d5006607d83350032092c16284ca80332df462c8c7f0fde0ecc5df80191112232200dc01d0a96010400680030072195401e8a610036116490a8a590b96298a00dc73b0006005c331854b001a157c0e88a2103220864531801b0aea00cc234805120d62962028c5f111d629844768547246e187c3068a5d078a4afc2938669112e1dd2024c3b7030500f601c8655002e198c2a580030c22003401e824308b24854234804900a6285c54982d50ba50126370907705da41440e18335141900f601c80030c2200340e8804900a6006c2f8857508d200f402882c500ad014647f805080a702245168661142d01260e880030c22005c2af870b01121c6c241403994ca152c0068039242a000c22c86110abe2a6454a8a19076e28bc16a84c0807329940e880030c22003401c8a2f120a241c54c8a951432006c2ba8653058a0d8488585f108d21f3c867889d0ffe1a7c1bf866906624afc2138a42807307442af83b7145d0076001854b0082007400692150072012453186550006007412184690a964554006820914b22974022c6e107360112024c5470a9648541048611009215540a48062809319542a5857909de13641218469242a45541048049145a29c4542839b032a3dd420191d1135d01262a5857909de455437093fd118a2304427886308a251d451182d5149100e6020801d0a96003490a8039145e23dc54c4039800600e400ec00d0412005400181d100a6141c00d8575003a0122022c73b08060112029c0610aaa014c2a38003001a0824308848b14c6018e5428a1703221cec976910a80c3000c308854b22aa07440298a23145a13fc51080611409014e0e880030a9645540068209145e014c5438a9909e60ecc00c909514a9014e2458c5c807300e40064041801a005c00180410c22152c121921500a606d403184a700ca0c2c0da814915ee03e46364065849631ca031c54b242a296c0a48a7c80a7000c2a5857909b2003490a84590486184400b8053094e124c00a80630072)) (q (ReplayFast.packedGroup 6 0xbbc067817e812b3acc00d40818a1e1cc4016c6dd0055008629e865122ae41fa00dc0290006006c0108c310406000c0108095168a2b744d38c33005230c400d802d0152151427b80c1185e2e6c1618c3315ba303c0408a5e812b006c01680708043006c00382030041024e2a0845c805715040494021804213c40154021805a006c0388007012a26d45d08b4b032214f40548021182a0306285807d0af500860a28c3908fa4814434886d10de433c8de889d036e034401040a9867e0dd442686e905ce0b24031407d867e0dd4426807c804330e416184fd00de11f42fd80210ee20f643518c2b0762180a04ac00700e21cec2a0833f06ea213427e8a8310d221ac43690cf1b3e46f489687550cf61d2c1cf8b9d135a2d1c36e86e30dbe193430181450322347c0db80a9012a26a427e8c1100de0be40b684b70b120f5461391150edd01c6003833f0e0e156c001837702ba0724889879924fa065497b82d1035a06ac17182a5055e086c93b852f0a661d042e1807105ae12ba04ac50b0af601f630a860d00c70cfc04a401b805a000c00386fb003630cc56e8063168a297c03e8777017243f429987770a8a064439d868101460b340698c250ce6306a03ec003179e2d145cd8003185e0b0c52f8c330a8a030403e8c250eaa22ec46190cf1a3e2274972844708961922060cc2f058630cc27b8545181e020603785fb0ca21d5440f88bb1186309468f889d0d1203a420083d70d49018e001801b00c5014606681b28037001c37d801b15c613c40158777017243f42998a0b15ae1a0416680d3235a2b62015cae315be03040288ad91416445456d401b805a001c37d808100361ddc05c84fd018600ac5d08bd5169630540a380c88187001c37d808100361ddc87e873f018625ec4be8b2f0f1a05140c893230d020d7465084690ab21b42061c0070df600b4040801b0eee43f439f80b90186000c2f681e11af9030e34082cd0185034e2098777093e032c36884a1001e2c8a061c4130eee029c4a38b3f0f1a46b4368849f1681006e00d8bd518722d2c0a3819106d62994650847b08ea308488a8c2a80371504061801b1191032684892ac8187029c00e8b46811319548ed84228103001c04484fd010102e630c8126808f07c40f582f4805b011c0168007012f0cec383888906ea449426c82e70e6100b6023833b0052000c0168c31134a269c3078617223a02562cc86e70db500b6023833b000e185c30d80b9012e025401640b986ea213204bc0070e46186c30b860f008e0cec04a911d0db6166204ac915136a00744d64047808e000c6198bcf0a8a025c36e80950cf5025e0018c33005230c42a28045185e1d5404ac8bb219e02549568b44812b000c031c23714bd011e031809517a9008e07081950a9a47c4065812d0272036c25d802309b2137c1cc840d008e101204ac53d15c613f42b28869219e4ab45a58089846e2992031c063000d006e00d8b9480c71504031891309e2025446291110ac611a404b86e70dd2110c05c8adf0596022205cc0c100a22b64505848915b5025e37d834921ee011456b847d15bd02562a08b950cf62b7c36e804480c7150427e80630dba024e90c867a8113186c3bb86d081031bec11b848d05ae29840288a5c80c7011427e8a8310d6367c5ca88c9014e2d1c11b8a60808b1ddc0e0403da36a0bac12a40298e1600a2003c03d046e00a40038b810052001c0c88003187a00f403181d912a201145e18c050582167a031cb150096462433282bf058216746488089178500f60148007153100a60148063007a001c0018097010213ec60581d912a225844b180451e7e2cac59d82c106be0e042e4880316fa218c1668053073a08cc5ac4081812e000c6058b768053018c01e8007010208dc4c68ab1066a13ec04982bf058a0b045be8b2b01122cec1af83ef07061ffc40188070fda218c89691110372177420380292541024e04d8ab08103018c01e8007046e0202031c0931d66001c01e8093012a018c1608a2f148611342e6406380c60f2c27d8b3b06c202de29e90c080c7000c03191f302222cac19985208127001c50c8095000e00f4049833501360b04521862b07c6295204dc3350a4102560038003151d024e01e8007085102060018b0b28be2dda01ec081046e00f2040c007000630cc5a581110a5200f6532800781023acc0408237010200f4003873b00060de483e81c709d60aa45468541000a1d2c4629111150613f450b408b827a257c4ae913d067a14340bf8b5700f2020c8d6916f16c5020604a809312a20204045803d000e000c04d8b29058202d402281e2816b150427890c0813702540498951011602042a0803d000e000c12080b3058201145c74093812a022c04080070125025604a808b010200f4003800300c6026a04ac08b0102001c5168361048202d404a4081800e2d240458541007a000c0598bd314c6011404040b38e764ab41b582670f9609dc1d4408b8006001c5ba8c31007a022c09e80b3263601145db867917f1028e8d48533248500f600380a3039a06ac0e780b70172150450b84fd1dee1cec2b28a5310d6367c01e874a8173028c0e780b2816f028c0e7800714c5028e00380a303b2462c0598007016e026e0f18a2d0e761504120809b14a502de0598007016a090451640b5857e02b404481e68167) (q (ReplayFast.packedGroup 6 0x2322008c4fd000e2a0c007c86910d643646cf91af172a30ea003c0230006005c007800713d227ac00f88af1616006c008802996ee3bf45dc401f802e003c00189eb000e00a4585850f027a007c00b800f0006001c0148b0b11f22ddc5fd814d001e000c00b8007003600a458588f916ee19146434029801e000c00b801b190e0b14011804b16ed008e00b800f000608dc547401f9a0a52c40ec81ab02aa0d2c28780c2801f001c00b801b004600a4001802b00221ddc37d8cc304064c8c39f835d005e0114287834b027a003c9498d1b10fa4b9c17881ab00be007c45780d50142255200fc01f1312105496183250d8e0a8202fc97112e61e32022c00315562af40508acc805f1ddc37d932306ba330c29982030d02000c01580110e76036405182cd15562af405c8acd15fa034c0c8854505820c945798527224100ae00887770df6000c10193230ade0d74015867d132e28a2015c003040615bc3bb86fb0172330c299868101460b340698545005e3bf45a98b6900562d7a01cc4031aa21c62017d189164900463bb86fb069247ec022861b00fa21f4178801108260b2c951402b89ee01bc1cd846b0766100c0444029800e1234011c007002e006c0118029000600ac5b9802f01be064439d836500722322017c003160e2544545402b8e7600bc162802b00730cfc37d837500720d840c88213070a050c16c87fe80730dd419f86fb0006255c01c8aaa805f00ac00191f3124a2484031402b80061c3c0478b348053008c00380170036000c014802b16e63bf45da402b858a1cec001804b164a19442a2876d0afd00a6001802913c62dcc4f080630cfe2322014c02b0052000c162804b12aa018a015c0030cca255a014c2c50006012c3878b3480471cec00380170036000c01188f9160e19442a2874b118e202404a8029159a139455e4029800e000c011801711f2151400d8b0712422494031866d1599008e011873b002e006c0018029176a037c03884f70a8a0cc4464835f070220046cf874b029e065400183ef025a2a2c0e791f08053008c00d8017046e0de41688071058a1cec014835f064e49c42108f17201a1ffc28b81ab05d21fdc4cf834c8053000c5c58545102e10b2011c62b002e006c001802900460fa44644023800e1bec00b801b0ab6000c1938383100218246cf802b13c627841cf84f70a8a319454581cf004500ae00d832707061ffc3fb80070692065439d855b06f23cd469381a9035a0b1421086510a2e4fbc82083570dba159c16981fd05e900a61af8237149d005e00d80070052005c015805f06c2064404c802f23f602a445789750cf20292054cd130286117a017c931126a00bc561867904062b4a050c4352231026600d83bb00bd01f63bb86fb0692186c017887d0131017e00d80070052005c01587770df625844b184f1005e22bc59582c104062ac459584cf167602e41af814716b20dfc03791ba805f1ddc37d8349008a186c017402b8a821ddc37d807d014205e419180a925261b7433d805f005502a62a08179064602a412082c104060ffc55a40a9808a186c36e80c9258d028603e80a901b60b043bb86fb014202d206dca9f127e250445740a98eee1bec1a491fb008a186c486890b005f43f437492c70cee1dac017407d8a8213f477b8565005621a443a86dd219e2024022910b0afe080c58d40398a1e04f40aa807d2279005e01c801b002e0d840c8923d0709005e00b803901b600a400386fb003625844b18ab109e214f4287834b027a43041ae835f01522cea03ec07d2961036e01480070036058c27e804b12c2258c29e907f218221d41af880916760e2403184ce8073005c014800700364c741628b7d13ee27d41ff80388153055489e94b100c601f618f81d903560e8403e403980c6232200bc01b0052001c00b8038812f287496f8b1e8073090401c86fb0ab6025c287834b027a02d41ae835f01b605542888ca5063e0b9c89e94b10e6207640d582570151036e1d188c8812f0e8c556401780720afc16282c1002e28fc5938abf03b20ffc287913d1191005e04b88c923e60d244938375002d025e04b895107fe28aa04bc3ff155900e62a084fd1dee1594434886b10ea433c6cf8809221600e41c483310eaa256c4ac88c9164e018e04b860f0c2e447403140398a8213f42b28869219e442c4358d9f1dee0afc3aa82c112b223241ba8b27067e005e04b91250072185c00b4029800e123401480db046e2a5206dc02900360b1400388f9012a036c56984f10a7a118206dc4fd046e00a400d82c50a7a43041af8a548053006c00388f900520256315807080530e8c46482371dee285200dc01b0052000c04a80db0cea30c206dc0950036001c37d877721fa14bc37d834b0eee21f400788f923f6143c09e855b264603641ae83c9030a050c06d88eb115d036e20a894908d2329a06cc681027a104c0ec82cd115e4a9418493b4801f003c00888ae819313bc0154095803602540aa833d0ab604f4003850f194a339452881d90356030e11a80a985a201f638380cf06ea02a418f8731042e01f431293a30b1a16ec13c821a812b025400180c3012a006c003834b027a03245ea8c39169605340c8836b194211f453292df1829032604a80c90746033698888c881930e8c5a340c3986630bc5e78b450a8a4fec3aa40c18a1e) (ReplayFast.packedGroup 6 0x15ec26884d3114a1a4c117404999e20122028d30d16820d8c2bf872900aa02341a98b2106461bfc169834f0b5101360158541001e00fc87f930d15462abc0f7819d0dfe0cfc15f82c10dba2a7c023c20f0c364c2c1a782e3063900fe1b185e48057056439d8541001e001c001819502ba00ac27e928506e620cc0d481ad03564bdc00a8a83012600bc43586dd0f02367c88d803f050a0134728403f8c9603ac2ae803f05d2092402380bb05264b0c6908538808f38ac1468f92807f03ac1b9815d0aba011c025803f259901361a88283050a39041718e0e809702ec15292c309ba0c7a01fce2b08de0a3401f8f92804f09fc37a86f701de0d4c1e08193004d00ae0ca855d0a82003c003928500b206b459b802b005f05741b992f7250a06ac0d4819500b21bfc19f834327620c7c18d8215054a085c14c82e705c60b6c8fc821b013e0e34402804c8057282c6668a16804705042a680508043129404340138d060f1c921400f8006003c0098c87000e323c39e8c3306c60b14010802b00462fec3b990a28057000c0e68bff16ed008e001800f002630cc0ac802102aa0cf409e8007190e27ac4f48c8f19ca44f40bf8c8b0a1a01b4694818f18a6233c19991bd17720d6c09f807f25aa31a2010c0130006003c6198007191e0d8c39e8c87161600845fd8327031a428a010c0130006003c0038c33190e0b14585804b16ee323c0178c8b0f0600aa009c0070006003c0098c89004230d41628023191a017c5bc920306ba1b8427a852d25ea2ff202fc00318162a42011c00311f2023c5bc4021800e000c007801319122c343c18c350042323419a80648043000c61a8c890a8a1d5445d88c7219e20248858b7900422ff434287108043000c61a8c8902ba49c41ae91f50045004e00780070006004c3c1802116e630bc02f8c8528be05240318b0680bf000c2a28045160e017c031c1d91515017e6828445098e2322022c19106d21ce41f24021801e004c32c80030e1a2d1200fc14d032213cc1d988270a3e1f3422592e48027003c0018013003e23e490185e71909007e009800f11f20734099928501ea151400183b9235e2fe49378bec80271ce4007800700061e0c0098c2f160e0d8c00f87291909007e0018c2f032a1ce4396801f1191004e001800f0042004c00182c5008a067c22d883318f1011600182c5008a2c2415a8bf8808b339c0c74013832a004c02c8a5e805f0cd40c740218006001c3c1800f0e1a0082015c195003d00860ca80030026007e1b980590045004e3808bcf11760db4147400f800e003c009801f192a2e1462083610322453200fc013001e007c9db8b7c803f004c007801d06c61cd4938401da76e2d2a009c003000e1e0c0078013192a3104162801d1632073409983112405007600780070026310464a82c5003a026c64b401d89fa003c00380131882325416280030f0614f4860835d12960d7c0118c088027003c0098c3913ee27d439e8363003a2c440a888f919221bc427d853d26662a5401e80e70b7e310a00ec1950672232402c8a948027000c0038783001e00740e681332406034414e80f50026007a00ec00f0e7a0074010802b14ca128c1628363162a0c3c602402b801e0074010883314ca128c162819f1901007e12e8c2a803b003c00180070f06008400e801f06e6008a00fcbd506c6007a011c19502ba1bfc19f92850686072c18f831b03560f1416882a505c609ea010c1cf250a34441ae801d003f2f5456982c509fa02da00cc4692665003e00380030a82003c00c801f0f06008c010802a8047000c0038783001e007c00c8541004600ae015856b21fe4c345bd402b80561504666836303de4424056402b8e721f7461b40238a821bfc19f80230ad600ac0f7819d0dba1cbc8c684ef150621a443588750fee367c404911b070600ac2b5930d155a0cc413f8b270baa0d4a015d30d168d008e011836303de4a140e784f88047502c942401f803e0062010c33d068a1b74173819d06ba144200fc73900410066007800700060e8c3c18c3b003e13c401180191625008e83f886910ea433c404910b0afe2dfc1a18bc0803f001c1d18c3b001e324c6678b7f003e004497a8b12803f44242e7401189f60cd40084019805a0d12008d18f1505003e003800f00220064464801da35e006e13188d28033003c003801106c61504210401180220e8c4648ef7162623e41ff8b7e802300444648c931806130a008c0111b822e5416288c7048220245c1838106522cf2008c73b0a82004400c8c06802300440a8898b1536005e9a584c280233bdc1af8b1706521bcc16283aa801f004400380030f06003c1bd8247002e006c0668b468037150400d8b950ca20d2c45d88c520b6436488886630afa197c8d784530ac218dc5e690bf1791005e1238bd707e62d32007c007002223e400b801b1192003c83f401b972a22ec86c801d04d5005e61d801d15c900460088007048e005c01b88cd1b3e2e5487f8c36802f30fc5a6898d14cd00460038011002e23245638bd7172a480c45d835d21b200da00bc01b002e30ec61b87450df210ba00bcb951176230486c8863235e30fc00b8ba28037003c39d8541003630ec56f8c3706da1be40e68951257213ec3b79332803715045ca8561117643648d78ae5182e073495c401789f63efa008c011003a)))) (q (q (ReplayFast.packedGroup 6 0xb04309879c8077151460d8b4500ce309201bd46306c62d1201ac00315ba2aac55e82c117fd00ae5a9802b1649002e68680cb093e4a5408f805d271a002a015c3310075007e1b787390a8a007a012c4950f8203a4920823f077e027200fc14d0df2154c00f84be8033186c01382cb002f0bc49d0401190660054017400588d217c467040018e76001c0008005002207340ec80171536044401b40178a8200d2008c007000600143c080010022009400b837b003237047a6401782a2262c5338a9b002e295a012c13d0e760cf489e817f09de143497a8025005600dc0a48a9a806f1f745c1402ba1c630fa012c13d12a201e4041802b131a30fc5e282c1048100460038003000a1e04012801106f600641b18f4c8033001c1bd80030f02091c7a64011804a00640038003000a1e04000873b0a82003c099920306ba0a74158803709e2113c52991af044a004446640378a8200dc46688d31b3e444488d864b0d9e11a49ce4025803200142a08025006b00d41b1930d089e28b201ac541261a2882012d2f5000100660038003000a1e04000854100322e941bd930d12a204f40b18541007e0d8c763802506460ba416f82ed1f5e40e482f803502464bbc3dc87bd0f8e1f5c9a185b706aa46ba012c17f208601e42588025064a2ce201fc95103e500662a08c45261a04f419e817f010601e40aa92d727624b7c4a8808b004a00641b18d2906660d5200cc94922de0fe2002c001027a003c00388f9000a07640d58019007e28c40c88a671b82481c52b403f801e000409e88f9000a07640d580190a1e0d2c00386ff2962033c5188a6704820afc1608a45005b186c9d040198a824c3400c8a1f06da013200cc50f06961bfca58803f003213c4016872e807f1504986836303de067402186dd0c3615ea00cc541261a13c483f808110d64e148bd8d9f073e2d02002c0010a1e23e4003913d000a006451885410166295a00cc005000204f46718153000e23e41a5817f001e020c048802b00320afc07f8113044e0e44120803f182d00660038001027a23e46718153000a0d2c0bf8083001e0244015850f25ae2544060913d008201cc00c80468083001c000813d11f2338c0a98005069605fc041800f012200ac4a8850f227a0104023cba307fe2e4a020c007000204f447c8ce302a60d2c0bf8083001e4b5c060850f227a0dec09b8013002a00c4934403fa35a308a015c96512ce2d6c8b791ad16cd0016000834b027a4b5c060800711f2143c89e837b0a82003c002802b261a287a015c13d06964b5c287854106da46bc46687f91b3e1a1c88d86dd0c96111439882f505a60d4c362827704bd00162a0930d0002003c00388f90a1e44f41bd82cd027a23e41a58ce302a6254401292d70182143c89e802b043e0012015c8f9027a0d2c2788ce302a62544012817f01064b5c06081370a1e44f40098015006200ac02740318d56145406b80848057020c287854103da32e409d80850e62046c36e84691a161a1a012c17f0106025c49f8941235a45bc5904019874e4f2c11c401188d2367c01240059a3646ac17992d68003001c00080050032004401584fd150621a4867910b014e2f5a015cb4d1dee2cf2008c0070002001400c84fd0e7615040078a83012621a443586dd219e367c1cf874b0c9600440c88145221621ec0db8c2306ba03445338d39059a032c05d8417043651a43234011800e13f454188751012003c0018b4d16ce15fc596833b004e1e045c18049066a00440d585de804f003c165833b0dfe011a00cc00500021cec2a0800f000e2b945598241199e0afc1608179162e2b14191861b09e20ffc0498ad50dba1bfc9d0834f07990016003800f0002001427e8a8310d6367c1cf80190a821cec3a5864b10ea20240ca855d14ce2424540857f1dee15345228a57067605749428373005e4bdc0d58a9b01d6012c19a8040803306540e7805901ca0b3494a8d8718450016003800f0002286c49e8939039e0394166805307ee2bec25291ad15e1000639d8541001e0004002930d003213f4541886910d643646cf91af22360e7c5978b3306c617fc0f7854d0eae287c15f8669093e032c01540198a824c3401f804d15410016000873b0a82003c00284fd1506024c434886b10ea1b743fb90d91b3e20248d7911b073e16c4326801900620d8c0f7915111ca23840134031801e150439d8001000a13f404986dd150621d4404886921b246bc4358d9f073e0064523402b8c9610fc36680bb0c3610f4105401989fa073c4c580e51a220b3400c929506ba15fc3948be7069e2e2200cc0e51a220b34113929506ba2f2c4cd86f900320fda002c0010e7615040078031000a0e7c0158a09009b13c49b4402b839e00aa018c3630d4100ae0728d11059a041c94a835d1592246437c83f709e20062002c8bb03d22312000c73b0a82003c00181590056013427e930d1506024c434886b10ea1b7486787f721b2367c404911b073e192c00281ad03560784166803106c607bc3ab828b04fe19a40288d39093e02ec36786cd00023882018c2cd0c96251c4a48b411a72127c20b80c50176082c32381fb00f61f0a002c541009a13f4001800f00562a0c4358d9f2236192c1cf8875101221a43fb90cf0e76024c36e8007000a09dc05d80510a9a01243c086ff067e227c01886c90d86) (ReplayFast.packedGroup 6 0x4e166895103b225844b18b2b1702014c39e8363066613ec11988710bfa2d62006c95103b204f41a58d0519ca4b7c6e0837b09d20b343e0800d1e2e0b041c3400d96762d642788b6f0e7a14f42388224800b002c0008009001e001c00188f90266480c3c08ba525ea13c41ae8a9914aa1cf429e8329044a0014438400b80020074000873d001223e49018c3d06ba1bc427d853d266629940a88001136626d4001803d01ce16fc2368c2080130004004800b0672003400993b71675004e006800b00020024009873d06c61ca49db8b808027003400480010026005600c800e802714f498684cf00a90036004800b06720004006873d06c61ca460290e9066229540128b90801b0654004800b0002043c0078007250a01640d68b37005e1cf41b187291531002e000800b276e2ac2005c00900021cf40058ad30036428a005c1950002016450c400980022b8c0048bd509fa14f486d91ae8013000400e800106e605748fa8a648003002c0008003000e0024007800d152204f44f689ef03b20b344a880531776146c635823318aa0e6c0088bfd174a1a141928b7906f60524806834b1919004619e8db3015e1e04815400d8012001c001800100162c34006833500224d0421740118006517c5bc819500b22a42006c0090006001c0008c8d15220024001800700022c3400584f70a8a27b44f7800f059a0034008834905d60b7c5dd8efd16f2073c07080e50336007c1fb91e518d611a42528495022a195462a8c7b00da0e6c01c40118016001c001800900022ff4193800f059a1cec0088c6b002a2de41bd910b0322004c3e582f718f500560008003000e00240058c6b0caa003c16689ed13de039401283f70a36129480a8c55100a01a2008c00b000e000c004800117fa0c9c342873b13da27bc00780cb00a6073c5bc837b04ce265c13e8e42801b003c0048003000e000458682cd001627bc0178b791dfa2eec30d8017004d002e0048001000e000c61a400980060004003800b001a0024008800f0f0203dc1b18a8d13ce27940ec8951176e0b041668053204608cc633837b18a20cf41274011801a001c001800b000200dc0084009801a000c0058001002a008400481e100e9002600780010016001c001800d002a1ce40108363245223346cf879d11a61c743fc86f10f020b3401181ab01da36f43948347159a0c8c1998aab157a083c0c881bb241644bc07780d102860b4c13b827f04fa0adc18e91251cc2002438182ac8047016c4ab895500a62d7a010c00316ea01045844015800630c45a2888d15b90036006920306ba113c000800b000600345d28a8c80231ce4001819718610036000800b0006003400880b10e720d8c3948a128023008c006c00300160004007800d00224424673841e8023073c39c800313ca279c8848bf9235e014c46694b718cd00360ca80031862000c20f80590d81002e00580010022008400681d900060052006c007002200841bd800b0006000401b800f027a0d2c96b80030056003400ac057032252ca006c13d06964b5c28792a5019e33940a98137059a254496f8013010645fc00a800d06fa410a006d2df059a4b5c287800300620034398916f010a04ec36e85450d6236c41038bd920a62f8a015c7390aa6000c4d18bcf168a46bc0c88545119a1fe46cf806101de0e7c3a583dd113e18c405580bf181d008637f800b0696143c09e94b1019e34140ec8003000200440108a2900062ffc89782d3068219f2010c003168a44bc662854505a622ec79783dc802323e4005c0110016000401580210e72000c2c5402b8016008e0008032803f0654011854d05d60b7c0d9819b018e2402008c00b001e000400f80110042000c0208a288043000c509401f8002002c00780070006269c56e802f0a8a078401b8b4503224a643e587f91b3e03bc13b82748017002c39c8001001e001c00182cd004200941bd8013003e00ac39680411669007e00a82cd0692186c03b800315ba2d145e78c2509ee007c6078849006a014a012c00f059a0d2430d8077131606540e780e101ca0e540ab834f23ca0bcc1788115036609b403d8523054602f2010c00f001600040018021004a00ac2b79189166a2c9416082b480572b3490b8aaa804b003c000800b00421ce40018add006a003c0008003059a001c1bd8013002a00ea010c2cd0006262c0e780e11a2203940a184e902ae0d7411392950f82009401080030ade1ce40158d37056a23341608d9f073e2eba015c003171600fc5f14021859a26945e78c1b184a479437c82690042303a012c73915ba2b341158af280170094178800f059a00b400780012212009436e8003000e00dc17886e90dce056419f802b059a000c0058581094a1864035800d05f64794366864b00421d1c01a88bb118e3314404857f1649008625282cd00420372006c1ed001900ee4d280530075002e39c800b008600d60d68003168a011c2a2849f03a900ae39c855300062aac5d881910a8a22ec42c8c9d219e436420084cd037e1d5c92185d6804b003c0009109004e001c0018037067e1bfc8fc8035001600942a287390006011c022802a808f306c2478b44804b0cfc37f91f9093e1ce40128043805601062a280448057000c0154025835a000c3598b4480170b3439c8003001600942a2803b008a2c945af8331007f)) (q (ReplayFast.packedGroup 3 0x146198b0b000e323c39e872c8013000c6198c8f0e52322a002c001000e001454e8001000e00140058009170a280c500800f00060b34006813d03b225440298bc718ee08cc33c82c118c230241cd8010801b003c0038005000200245c2800b06c206445018a011632442c77e90cf178e21a49fa8c7700a6044464b8015240e3022005c007000a00046204009800a00040038a9d000e00140008c41032a280c500800f039e2e9458c8059059a03940298c0907ee31dc193814708d2042c29f8ccb20f10016000800500124edc5174009800a002c0008009001e001c00181d912a200343c082cd0026016c79282c11785) (q (ReplayFast.packedGroup 2 0x14647800900162ddc007800d09c5003e0018c8b18162a3a006c0090002000c002800b16ee30cc09e8007191e36cc00a81d90cfa2ffa005c0090002000c0038005191e30cc39e88f925ea322c0768bfa801300040018007000a323c61983630e7a27ac0078b0b0012002c5fd802f002a00a2005c0030002) (ReplayFast.packedGroup 0 0x180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34426 : (runProg 6 (evenMask 217) (s34426,get4 s34426 0) p34426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h42 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s34426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7619,(R u1 Z3 1)⟩,⟨(R Z932 u86 86),(R Z4730 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1890,(R Z5703 u126 126),Z1890,Z1890⟩,⟨Z2650,Z6934,Z2650,Z2650⟩⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,⟨(R u22 Z1101 22),(R Z4882 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2073 u8 8),(R Z5850 u126 126),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R u87 Z2822 87),Z7083,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z386,(R Z4038 u8 8),Z386,Z386⟩,⟨Z1371,Z5039,Z1371,Z1371⟩,⟨(R u43 Z2251 43),Z6332,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),(R Z7321 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z613,Z4480,Z613,Z613⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5310 u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z6781,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3313 u96 96) u126 126),Z7408,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7664,(R u65 Z32 65)⟩,⟨Z991,(R (R Z4774 u8 8) u96 96),Z991,Z991⟩,⟨Z1962,(R (R Z5766 u96 96) u126 126),Z1962,Z1962⟩,⟨Z2675,Z6963,Z2675,Z2675⟩⟩,⟨⟨Z193,Z3831,Z193,Z193⟩,⟨(R u87 Z1184 87),Z4925,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,(R Z6028 u64 64),Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R Z7174 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨Z1412,Z5200,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6490 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,(R Z7340 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4564 u96 96),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1754,(R (R Z5380 u96 96) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7744,(R u65 Z65 65)⟩,⟨Z1007,(R Z4796 u8 8),Z1007,Z1007⟩,⟨Z1994,(R (R Z5788 u96 96) u126 126),Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z6991 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3876,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1212 22),Z4949,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2211 43),Z6112,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2882,Z7232,Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4192,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1447,(R Z5269 u96 96),Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z6712 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),(R Z7360 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z764,Z4612,Z764,Z764⟩,⟨Z1833,Z5414,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6872,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,Z7489,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7819,(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4864 u8 8) u96 96),Z1031,Z1031⟩,⟨Z2044,(R Z5816 u126 126),Z2044,Z2044⟩,⟨(R Z2783 u86 86),(R Z7033 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z331,(R Z4001 u8 8),Z331,Z331⟩,⟨(R u90 Z1337 90),(R Z5018 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2235 107),(R Z6248 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u42 Z2958 42),(R Z7303 u16 16),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z559,(R Z4246 u126 126),Z559,Z559⟩,⟨(R u29 Z1575 29),Z5288,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2456 u64 64),Z6758,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3241,(R Z7388 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R Z828 u96 96),Z4694,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1870,Z5679,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6911,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,Z7561,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7632 u64 64),(R u1 Z18 1)⟩,⟨(R Z959 u23 23),(R Z4739 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1918 109),(R Z5707 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,Z6941,Z2654,Z2654⟩⟩,⟨⟨Z181,Z3800,Z181,Z181⟩,⟨(R u22 Z1108 22),(R Z4888 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2079,Z5865,Z2079,Z2079⟩,⟨(R u87 Z2833 87),Z7102,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z392,(R Z4048 u8 8),Z392,Z392⟩,⟨Z1391,Z5048,Z1391,Z1391⟩,⟨(R u107 Z2275 107),Z6372,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3047,(R Z7327 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z617,Z4496,Z617,Z617⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5355,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6792 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7670,(R u1 Z37 1)⟩,⟨Z995,(R Z4779 u8 8),Z995,Z995⟩,⟨Z1968,(R Z5771 u96 96),Z1968,Z1968⟩,⟨Z2679,Z6968,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1190 87),Z4930,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2096,Z6052,Z2096,Z2096⟩,⟨Z2868,(R Z7178 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,Z5205,Z1420,Z1420⟩,⟨(R u109 Z2319 109),Z6540,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3098,(R Z7346 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4573 u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R Z1779 u106 106),Z5385,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2522,Z6833,Z2522,Z2522⟩,⟨Z3359,(R Z7452 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z7755,(R u65 Z70 65)⟩,⟨Z1017,(R Z4840 u8 8),Z1017,Z1017⟩,⟨Z2006,Z5795,Z2006,Z2006⟩,⟨Z2731,Z6997,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z284 78),Z3880,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),Z4994,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2221 43),Z6156,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2886,Z7279,Z2886,Z2886⟩⟩,⟨⟨(R u43 Z525 43),(R Z4216 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1454 90),(R Z5274 u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2357 109),Z6717,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7374 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z775,Z4632,Z775,Z775⟩,⟨Z1847,(R Z5663 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6884,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7507,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7827,(R u65 Z130 65)⟩,⟨Z1035,(R Z4868 u8 8),Z1035,Z1035⟩,⟨Z2049,(R Z5830 u126 126),Z2049,Z2049⟩,⟨Z2787,(R Z7053 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4009 u8 8) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5022,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2239 107),(R Z6264 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2987 90),(R Z7307 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z579,(R Z4274 u96 96),Z579,Z579⟩,⟨Z1582,Z5293,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6767 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3250,(R Z7392 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4702 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R Z5685 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R Z6918 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3555,Z7571,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7646,(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R Z4744 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1939,(R Z5757 u96 96),Z1939,Z1939⟩,⟨Z2665,Z6946,Z2665,Z2665⟩⟩,⟨⟨Z185,Z3821,Z185,Z185⟩,⟨(R u87 Z1176 87),(R Z4897 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2083,(R Z5869 u126 126),Z2083,Z2083⟩,⟨Z2843,Z7114,Z2843,Z2843⟩⟩,⟨⟨Z397,Z4076,Z397,Z397⟩,⟨Z1397,(R Z5052 u126 126),Z1397,Z1397⟩,⟨(R u45 Z2297 45),(R Z6448 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3074 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4506 u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5361 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),Z6802,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3322,Z7421,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7678,(R u1 Z41 1)⟩,⟨Z999,(R Z4783 u8 8),Z999,Z999⟩,⟨Z1982,(R Z5780 u96 96),Z1982,Z1982⟩,⟨(R u49 Z2687 49),Z6974,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),(R Z4935 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6070,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2874,(R Z7183 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u42 Z474 42),(R Z4114 u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1430,Z5249,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R Z6568 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3102,(R Z7351 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4580 u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1784,Z5393,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3384,Z7474,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R Z7765 u64 64),(R u1 Z89 1)⟩,⟨Z1021,(R Z4845 u8 8),Z1021,Z1021⟩,⟨Z2018,Z5808,Z2018,Z2018⟩,⟨(R u22 Z2749 22),(R Z7015 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R (R Z1253 u86 86) u96 96),Z4999,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2226 107),Z6188,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2891,(R Z7294 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z545 107),Z4226,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1477 29),Z5278,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6725,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7378 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z807 78),(R Z4644 u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1856,(R Z5668 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6889,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,Z7527,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,Z7837,(R Z162 u8 8)⟩,⟨Z1039,(R Z4873 u8 8),Z1039,Z1039⟩,⟨Z2054,Z5834,Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R Z7064 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4018 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5028,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6292 u16 16) u64 64),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R u43 Z3005 43),(R Z7313 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z589,Z4294,Z589,Z589⟩,⟨Z1591,Z5297,Z1591,Z1591⟩,⟨Z2480,(R Z6772 u16 16),Z2480,Z2480⟩,⟨Z3261,(R (R Z7396 u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4710,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,Z5690,Z1882,Z1882⟩,⟨Z2628,(R Z6922 u16 16),Z2628,Z2628⟩,⟨Z3578,Z7576,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7650,(R u65 Z27 65)⟩,⟨(R u87 Z981 87),(R (R Z4749 u8 8) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1950,(R Z5761 u96 96),Z1950,Z1950⟩,⟨Z2671,Z6955,Z2671,Z2671⟩⟩,⟨⟨Z189,Z3827,Z189,Z189⟩,⟨(R u87 Z1180 87),(R (R Z4901 u8 8) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2088,(R Z5968 u16 16),Z2088,Z2088⟩,⟨Z2852,Z7159,Z2852,Z2852⟩⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,⟨Z1408,(R Z5056 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2309 45),Z6468,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R Z7336 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4556 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,(R Z5375 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6814,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z7428,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R Z7711 u64 64),(R u1 Z45 1)⟩,⟨Z1003,(R Z4791 u8 8),Z1003,Z1003⟩,⟨Z1990,(R (R Z5784 u96 96) u126 126),Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6979,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1198 87),Z4943,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u42 (R Z2176 u41 41) 42),Z6088,(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨Z2878,Z7211,Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4118,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1437 u26 26),Z5255,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R Z7356 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1807,(R Z5410 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2532 49),Z6867,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3412,Z7483,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,Z7812,(R u1 Z101 1)⟩,⟨Z1026,(R (R Z4859 u8 8) u96 96),Z1026,Z1026⟩,⟨Z2026,(R Z5812 u126 126),Z2026,Z2026⟩,⟨Z2763,Z7023,Z2763,Z2763⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3946,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1283 90),(R Z5013 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2230 107),(R Z6240 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z7299 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4238,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5283 u126 126),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6736,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7383 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z814 78),Z4660,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1862,Z5675,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6898,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3495,Z7552,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4878 u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2061,Z5844,Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z7070,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z380,(R Z4031 u8 8),Z380,Z380⟩,⟨Z1361,(R Z5034 u126 126),Z1361,Z1361⟩,⟨(R u43 Z2247 43),Z6304,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R Z7317 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z605,Z4312,Z605,Z605⟩,⟨(R u87 Z1618 87),Z5306,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2484,(R Z6776 u16 16),Z2484,Z2484⟩,⟨Z3296,Z7401,Z3296,Z3296⟩⟩,⟨⟨(R Z907 u26 26),Z4718,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1886,Z5699,Z1886,Z1886⟩,⟨Z2646,(R Z6930 u16 16),Z2646,Z2646⟩,⟨Z3591,(R Z7596 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7624,(R u1 Z5 1)⟩,⟨Z936,(R Z4732 u126 126),Z936,Z936⟩,⟨(R u45 Z1892 45),Z5704,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,Z6936,Z2651,Z2651⟩⟩,⟨⟨Z178,Z3795,Z178,Z178⟩,⟨(R u22 Z1102 22),(R Z4884 u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2074 u8 8),Z5851,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u87 Z2823 87),Z7090,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z387,(R Z4040 u8 8),Z387,Z387⟩,⟨Z1383,(R Z5040 u126 126),Z1383,Z1383⟩,⟨(R u43 Z2252 43),(R Z6348 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),(R Z7322 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z614,Z4484,Z614,Z614⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5311,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6787,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z7410 u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R Z7666 u64 64),(R u65 Z34 65)⟩,⟨Z992,(R Z4775 u8 8),Z992,Z992⟩,⟨Z1964,(R Z5767 u96 96),Z1964,Z1964⟩,⟨Z2676,Z6964,Z2676,Z2676⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R u87 Z1185 87),(R Z4927 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2093,Z6032,Z2093,Z2093⟩,⟨(R Z2865 u64 64),(R Z7175 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4103,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z5201,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6492 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3089,(R Z7341 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R Z4569 u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1769,(R Z5381 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6825,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,(R Z7433 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R Z7747 u64 64),(R u65 Z67 65)⟩,⟨Z1008,(R (R Z4797 u8 8) u126 126),Z1008,Z1008⟩,⟨Z1995,Z5789,Z1995,Z1995⟩,⟨(R u113 Z2720 113),Z6993,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3877,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u22 Z1214 22),(R Z4950 u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2212 43),Z6120,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,Z7234,Z2883,Z2883⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨Z1448,(R Z5270 u96 96),Z1448,Z1448⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6713,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7361 u16 16) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z772,(R Z4616 u126 126),Z772,Z772⟩,⟨Z1837,(R Z5415 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6873 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z7497,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7821,(R u65 Z118 65)⟩,⟨Z1032,(R (R Z4865 u8 8) u96 96),Z1032,Z1032⟩,⟨Z2046,Z5819,Z2046,Z2046⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7036 u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4002 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z5019 u96 96) u126 126),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2236 107),(R Z6250 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u42 Z2963 42),(R Z7304 u16 16),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z565,(R Z4248 u126 126),Z565,Z565⟩,⟨(R u29 Z1576 29),Z5289,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2457 u16 16),(R Z6764 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3242,(R Z7389 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z5682,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6913,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7639,(R u65 Z19 65)⟩,⟨Z960,(R (R Z4741 u8 8) u96 96),Z960,Z960⟩,⟨(R u109 Z1924 109),(R Z5753 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,Z6942,Z2659,Z2659⟩⟩,⟨⟨Z182,Z3811,Z182,Z182⟩,⟨(R u22 Z1111 22),(R Z4894 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2080,(R Z5866 u126 126),Z2080,Z2080⟩,⟨Z2834,Z7108,Z2834,Z2834⟩⟩,⟨⟨Z394,Z4054,Z394,Z394⟩,⟨Z1393,(R Z5049 u126 126),Z1393,Z1393⟩,⟨(R u107 Z2276 107),(R Z6400 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R Z7328 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1678,Z5358,Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,Z7417,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R Z7672 u64 64),(R u1 Z38 1)⟩,⟨Z996,(R Z4780 u8 8),Z996,Z996⟩,⟨Z1969,(R (R Z5772 u96 96) u126 126),Z1969,Z1969⟩,⟨Z2680,(R Z6970 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1191 87),Z4932,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2098,Z6054,Z2098,Z2098⟩,⟨Z2871,(R Z7180 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,⟨Z1421,(R Z5206 u126 126),Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3099,(R Z7347 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4574 u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1780,Z5386,Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6841,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z7462,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7759,(R u65 Z71 65)⟩,⟨Z1018,(R Z4841 u8 8),Z1018,Z1018⟩,⟨Z2012,Z5798,Z2012,Z2012⟩,⟨Z2734,Z6998,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z288 78),Z3881,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1234 87),Z4995,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2222 43),(R Z6168 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2887,(R Z7286 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u43 Z530 43),Z4218,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1455 90),(R (R Z5275 u96 96) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6718,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7375 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z776,Z4636,Z776,Z776⟩,⟨Z1849,(R Z5664 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6886,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,Z7508,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7829 u64 64),Z139⟩,⟨Z1036,(R Z4869 u8 8),Z1036,Z1036⟩,⟨Z2050,Z5831,Z2050,Z2050⟩,⟨Z2795,(R Z7054 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4010 u8 8) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5025,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2240 107),(R Z6278 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7308 u16 16),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4276 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1584 29),Z5294,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2475,(R Z6768 u16 16),Z2475,Z2475⟩,⟨Z3252,(R Z7393 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4704 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1878,Z5686,Z1878,Z1878⟩,⟨(R u113 Z2616 113),(R Z6919 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,Z7572,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z7647,(R u65 Z24 65)⟩,⟨Z970,(R Z4746 u8 8),Z970,Z970⟩,⟨Z1943,(R Z5758 u96 96),Z1943,Z1943⟩,⟨Z2666,Z6947,Z2666,Z2666⟩⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,⟨(R u87 Z1177 87),(R Z4898 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2084,Z5870,Z2084,Z2084⟩,⟨Z2844,Z7132,Z2844,Z2844⟩⟩,⟨⟨Z398,(R Z4082 u96 96),Z398,Z398⟩,⟨Z1400,Z5053,Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6456,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R Z7332 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4508 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5362,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,(R Z7422 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z7682,(R u1 Z42 1)⟩,⟨Z1000,(R Z4787 u8 8),Z1000,Z1000⟩,⟨Z1984,(R (R Z5781 u96 96) u126 126),Z1984,Z1984⟩,⟨(R u49 Z2688 49),Z6975,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1195 87),Z4936,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6072,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2875,(R Z7184 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4115 u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,Z5250,Z1431,Z1431⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3103,(R (R Z7352 u16 16) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4582 u96 96) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u43 Z1789 43),(R Z5395 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z7475,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7799,(R u1 Z91 1)⟩,⟨Z1022,(R Z4846 u8 8),Z1022,Z1022⟩,⟨Z2020,(R Z5809 u126 126),Z2020,Z2020⟩,⟨(R u22 Z2750 22),Z7018,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨Z1254,(R Z5000 u126 126),Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R Z6232 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R Z7295 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),Z4228,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5280,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7379 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z808,Z4646,Z808,Z808⟩,⟨Z1858,(R Z5669 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6894,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3467,(R Z7530 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,Z7843,(R Z163 u8 8)⟩,⟨Z1040,(R (R Z4874 u8 8) u126 126),Z1040,Z1040⟩,⟨Z2055,(R Z5835 u126 126),Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R Z7066 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z344,(R Z4020 u8 8),Z344,Z344⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5031,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 (R u42 Z2244 42) 43),Z6296,(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R u43 Z3009 43),(R Z7314 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4296,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),Z5303,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2481,(R Z6773 u16 16),Z2481,Z2481⟩,⟨Z3262,(R (R Z7397 u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨Z1883,(R Z5691 u126 126),Z1883,Z1883⟩,⟨Z2633,(R Z6925 u16 16),Z2633,Z2633⟩,⟨Z3581,(R Z7577 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7651 u64 64),(R u65 Z28 65)⟩,⟨Z986,(R Z4750 u8 8),Z986,Z986⟩,⟨Z1955,(R Z5763 u96 96),Z1955,Z1955⟩,⟨Z2672,Z6956,Z2672,Z2672⟩⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨(R u87 Z1181 87),(R Z4902 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2089,Z6000,Z2089,Z2089⟩,⟨Z2853,Z7163,Z2853,Z2853⟩⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,⟨Z1409,Z5196,Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6476,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,(R Z7337 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u109 Z657 109),(R Z4558 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u42 Z1742 42),(R Z5377 u96 96),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2514 113),(R Z6817 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z7429,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7719,(R u65 Z62 65)⟩,⟨Z1004,(R Z4792 u8 8),Z1004,Z1004⟩,⟨Z1991,(R Z5785 u96 96),Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z6980,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),Z4945,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u42 (R Z2177 u41 41) 42),Z6092,(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨Z2879,Z7215,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),Z4119,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1441 90),(R Z5256 u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7357 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),Z5411,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,Z7484,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7814 u64 64),(R u1 Z104 1)⟩,⟨Z1027,(R (R Z4860 u8 8) u96 96),Z1027,Z1027⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨Z2772,Z7024,Z2772,Z2772⟩⟩,⟨⟨Z328,(R Z3976 u8 8),Z328,Z328⟩,⟨(R u90 Z1284 90),(R Z5014 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2232 107),(R Z6242 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7300 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5284,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6742,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R Z7384 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z816 78),Z4664,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1863,Z5676,Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z6901 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,Z7553,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,Z3773,Z173,Z173⟩,⟨(R u22 Z1096 22),(R Z4879 u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2063,Z5846,Z2063,Z2063⟩,⟨Z2818,Z7074,Z2818,Z2818⟩⟩,⟨⟨Z382,(R Z4032 u8 8),Z382,Z382⟩,⟨Z1362,Z5035,Z1362,Z1362⟩,⟨(R u43 Z2248 43),Z6312,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),(R Z7318 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z608,(R Z4474 u96 96),Z608,Z608⟩,⟨(R (R Z1621 u93 93) u96 96),Z5307,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2485,(R Z6777 u16 16),Z2485,Z2485⟩,⟨Z3298,Z7405,Z3298,Z3298⟩⟩,⟨⟨(R u90 Z923 90),Z4720,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1887,(R Z5700 u126 126),Z1887,Z1887⟩,⟨Z2647,(R (R Z6931 u16 16) u64 64),Z2647,Z2647⟩,⟨Z3595,Z7608,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7627,(R u1 Z7 1)⟩,⟨(R Z957 u23 23),(R Z4734 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 Z1904 45),(R Z5705 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2652,Z6938,Z2652,Z2652⟩⟩,⟨⟨Z179,Z3797,Z179,Z179⟩,⟨(R u22 Z1105 22),(R Z4886 u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2076,Z5863,Z2076,Z2076⟩,⟨(R u87 Z2828 87),Z7091,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z389,(R (R Z4042 u8 8) u126 126),Z389,Z389⟩,⟨Z1385,Z5041,Z1385,Z1385⟩,⟨(R u107 Z2273 107),Z6356,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R Z7325 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z615,Z4488,Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5312 u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2497 49),Z6788,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u96 96),Z7411,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7667,Z35⟩,⟨Z993,(R Z4776 u8 8),Z993,Z993⟩,⟨Z1965,(R Z5769 u96 96),Z1965,Z1965⟩,⟨Z2677,Z6965,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1186 87),Z4928,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2094,(R Z6040 u16 16),Z2094,Z2094⟩,⟨(R Z2866 u64 64),(R Z7176 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1418,Z5203,Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R Z6532 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3095,(R (R Z7342 u16 16) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4570 u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1776,Z5382,Z1776,Z1776⟩,⟨(R u113 Z2519 113),Z6826,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3355,Z7448,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7749,(R u65 Z68 65)⟩,⟨Z1009,(R Z4798 u8 8),Z1009,Z1009⟩,⟨Z1996,Z5792,Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z6995,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨(R u22 Z1216 22),Z4951,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2213 43),Z6124,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,Z7253,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z519 43),Z4208,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,(R Z5272 u96 96),Z1449,Z1449⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z6715 u16 16),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R Z3179 u64 64),(R Z7370 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨Z1840,Z5416,Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6875,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,Z7502,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7823,(R u65 Z127 65)⟩,⟨Z1033,(R (R (R Z4866 u8 8) u96 96) u126 126),Z1033,Z1033⟩,⟨Z2047,Z5828,Z2047,Z2047⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7037 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4003 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5020 u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2237 107),(R Z6252 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u26 26),(R Z7305 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z567,Z4250,Z567,Z567⟩,⟨Z1578,(R Z5290 u126 126),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6765 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3244,(R Z7390 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4698,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,Z5683,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6914,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7568,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7644,(R u65 Z20 65)⟩,⟨(R Z962 u23 23),(R Z4742 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1925 109),(R Z5754 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,Z6943,Z2662,Z2662⟩⟩,⟨⟨Z183,Z3818,Z183,Z183⟩,⟨(R u22 Z1114 22),(R Z4895 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2081,Z5867,Z2081,Z2081⟩,⟨Z2840,Z7111,Z2840,Z2840⟩⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨(R u107 Z2277 107),Z6404,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3067,(R Z7329 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z631 45),Z4500,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5359,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z6800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,Z7419,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,Z7674,(R u1 Z39 1)⟩,⟨Z997,(R Z4781 u8 8),Z997,Z997⟩,⟨Z1973,(R Z5773 u96 96),Z1973,Z1973⟩,⟨Z2681,Z6971,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1192 87),Z4933,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2099,Z6056,Z2099,Z2099⟩,⟨Z2872,(R Z7181 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,⟨Z1422,Z5207,Z1422,Z1422⟩,⟨(R u109 Z2321 109),Z6552,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3100,(R Z7348 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R Z4576 u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R Z1781 u106 106),(R Z5388 u126 126),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,Z7464,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3712,Z7760,Z87⟩,⟨Z1019,(R Z4842 u8 8),Z1019,Z1019⟩,⟨Z2015,(R Z5800 u126 126),Z2015,Z2015⟩,⟨(R u22 Z2743 22),(R Z7000 u64 64),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u78 Z291 78),Z3882,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1237 87),Z4997,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2224 43),(R Z6170 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,Z7287,Z2889,Z2889⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1459,(R Z5276 u96 96),Z1459,Z1459⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6719,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3183 u30 30),(R (R Z7376 u16 16) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z804 78),Z4640,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1850,(R Z5665 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6887,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,(R Z7511 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7833,Z141⟩,⟨Z1037,(R Z4871 u8 8),Z1037,Z1037⟩,⟨Z2051,Z5832,Z2051,Z2051⟩,⟨Z2801,(R Z7055 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z341,(R (R Z4012 u8 8) u96 96),Z341,Z341⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5026,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2241 107),(R Z6280 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z7309 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),Z4284,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1585 29),Z5295,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2478,(R Z6769 u16 16),Z2478,Z2478⟩,⟨Z3258,(R (R Z7394 u16 16) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4706,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,Z5688,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6920 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,Z7573,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7648,(R u65 Z25 65)⟩,⟨(R u87 Z979 87),(R Z4747 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1944,(R (R Z5759 u96 96) u126 126),Z1944,Z1944⟩,⟨Z2668,Z6952,Z2668,Z2668⟩⟩,⟨⟨Z187,Z3825,Z187,Z187⟩,⟨(R u87 Z1178 87),(R (R Z4899 u8 8) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2085,(R Z5871 u126 126),Z2085,Z2085⟩,⟨Z2846,Z7133,Z2846,Z2846⟩⟩,⟨⟨Z400,(R Z4084 u96 96),Z400,Z400⟩,⟨Z1401,(R Z5054 u126 126),Z1401,Z1401⟩,⟨(R u45 Z2300 45),Z6464,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,(R Z7333 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4512,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7424,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7683,(R u1 Z43 1)⟩,⟨Z1001,(R (R Z4789 u8 8) u96 96),Z1001,Z1001⟩,⟨Z1985,(R Z5782 u96 96),Z1985,Z1985⟩,⟨(R u49 Z2694 49),Z6976,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),Z4940,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6080,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R Z7186 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),(R Z4116 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,Z5253,Z1432,Z1432⟩,⟨(R u109 Z2326 109),(R Z6628 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3104,(R Z7354 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z724,(R (R Z4584 u96 96) u126 126),Z724,Z724⟩,⟨(R u43 Z1792 43),Z5408,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),Z6864,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,Z7804,(R u1 Z99 1)⟩,⟨Z1024,(R (R Z4847 u8 8) u126 126),Z1024,Z1024⟩,⟨Z2021,Z5810,Z2021,Z2021⟩,⟨(R u22 Z2754 22),Z7019,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3886,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u29 Z1266 29),Z5001,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2228 107),(R Z6234 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2924 113),(R Z7296 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4234,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5281,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6728,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7381 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z810,Z4648,Z810,Z810⟩,⟨Z1859,(R (R Z5670 u96 96) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6896,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,Z7540,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,(R Z7848 u64 64),(R Z164 u8 8)⟩,⟨Z1041,(R Z4875 u8 8),Z1041,Z1041⟩,⟨Z2057,Z5836,Z2057,Z2057⟩,⟨(R Z2812 u23 23),Z7068,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4024 u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1357 90),Z5032,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 (R u42 Z2245 42) 43),Z6300,(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R u43 Z3011 43),(R Z7315 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4306 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1616 87),Z5304,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2482,(R Z6774 u16 16),Z2482,Z2482⟩,⟨Z3263,Z7398,Z3263,Z3263⟩⟩,⟨⟨(R u22 Z895 22),(R Z4714 u126 126),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1884,Z5692,Z1884,Z1884⟩,⟨Z2639,(R Z6927 u16 16),Z2639,Z2639⟩,⟨Z3585,Z7592,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,Z7662,(R u65 Z29 65)⟩,⟨Z989,(R Z4768 u8 8),Z989,Z989⟩,⟨Z1956,(R Z5764 u96 96),Z1956,Z1956⟩,⟨Z2673,Z6959,Z2673,Z2673⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨(R u87 Z1182 87),(R (R Z4903 u8 8) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2090,Z6006,Z2090,Z2090⟩,⟨(R Z2861 u64 64),Z7167,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,⟨Z1410,(R Z5198 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2311 45),Z6480,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3083,(R Z7338 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R u109 Z659 109),(R Z4560 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u42 Z1746 42),(R Z5378 u96 96),(R u42 Z1746 42),(R u42 Z1746 42)⟩,⟨(R u113 Z2515 113),Z6821,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7430,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7723,(R u65 Z63 65)⟩,⟨Z1005,(R Z4794 u8 8),Z1005,Z1005⟩,⟨Z1992,(R (R Z5786 u96 96) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2714 113),(R Z6981 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u87 Z1200 87),Z4947,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u42 (R Z2178 u41 41) 42),(R Z6100 u64 64),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨Z2880,Z7223,Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4120,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1442 90),Z5257,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z6700 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7358 u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4604,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z5412,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6870,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,(R Z7485 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7816 u64 64),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4861 u8 8) u96 96),Z1028,Z1028⟩,⟨Z2041,(R Z5814 u126 126),Z2041,Z2041⟩,⟨(R Z2781 u126 126),Z7028,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z329 87),(R Z3984 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1306 u93 93),(R Z5016 u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2233 107),(R Z6244 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z7301 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z557 107),Z4242,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,Z5285,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6744,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3238,(R Z7386 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z818 78),(R Z4668 u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1866,Z5677,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6904,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,Z7557,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3774,Z174,Z174⟩,⟨(R u22 Z1098 22),(R Z4880 u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2066,Z5847,Z2066,Z2066⟩,⟨(R u87 Z2820 87),Z7077,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z383,(R Z4034 u8 8),Z383,Z383⟩,⟨Z1364,Z5037,Z1364,Z1364⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3033 107),(R (R Z7319 u16 16) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z611,(R Z4476 u96 96),Z611,Z611⟩,⟨Z1630,(R Z5308 u126 126),Z1630,Z1630⟩,⟨Z2486,(R (R Z6778 u16 16) u64 64),Z2486,Z2486⟩,⟨Z3307,Z7406,Z3307,Z3307⟩⟩,⟨⟨(R u90 Z924 90),(R Z4724 u126 126),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1888,Z5701,Z1888,Z1888⟩,⟨Z2648,Z6932,Z2648,Z2648⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,Z7628,(R u1 Z9 1)⟩,⟨(R Z958 u23 23),(R Z4735 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1913,Z5706,Z1913,Z1913⟩,⟨Z2653,Z6940,Z2653,Z2653⟩⟩,⟨⟨Z180,Z3799,Z180,Z180⟩,⟨(R u22 Z1107 22),(R (R Z4887 u8 8) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2077,(R Z5864 u126 126),Z2077,Z2077⟩,⟨(R u87 Z2831 87),Z7095,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z391,(R (R Z4044 u8 8) u126 126),Z391,Z391⟩,⟨Z1388,Z5047,Z1388,Z1388⟩,⟨(R u107 Z2274 107),Z6364,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3044 107),(R Z7326 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z616,Z4494,Z616,Z616⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5353 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6790,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7413,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7669,(R u1 Z36 1)⟩,⟨Z994,(R Z4777 u8 8),Z994,Z994⟩,⟨Z1966,(R Z5770 u96 96),Z1966,Z1966⟩,⟨Z2678,Z6967,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1188 87),Z4929,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2095,Z6044,Z2095,Z2095⟩,⟨Z2867,(R Z7177 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z5204,Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6538,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3096,(R Z7343 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z708 78),(R Z4572 u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1778 u106 106),Z5383,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2521 113),(R Z6828 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7449,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,Z7754,(R u65 Z69 65)⟩,⟨Z1016,(R (R Z4839 u8 8) u96 96),Z1016,Z1016⟩,⟨Z2000,Z5793,Z2000,Z2000⟩,⟨(R u113 Z2726 113),Z6996,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3879,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,(R Z4992 u96 96),Z1219,Z1219⟩,⟨(R u43 Z2214 43),Z6140,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z7271 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z522 43),(R Z4214 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1453 90),(R Z5273 u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2337 45),Z6716,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7373 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨Z1841,(R Z5417 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6878,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z7506,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7826 u64 64),(R u65 Z128 65)⟩,⟨Z1034,(R (R Z4867 u8 8) u96 96),Z1034,Z1034⟩,⟨Z2048,Z5829,Z2048,Z2048⟩,⟨(R (R Z2786 u86 86) u126 126),Z7049,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z335,(R Z4004 u8 8),Z335,Z335⟩,⟨(R u94 (R u90 Z1340 90) 94),Z5021,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2238 107),(R Z6256 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2976 90),(R (R Z7306 u16 16) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z568,Z4252,Z568,Z568⟩,⟨Z1579,Z5291,Z1579,Z1579⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6766 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3246,(R (R Z7391 u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4700,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,Z5684,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R Z6917 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,Z7570,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7645,(R u65 Z22 65)⟩,⟨(R u87 Z967 87),(R Z4743 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1931 109),(R Z5756 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,(R Z6945 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z184,Z3820,Z184,Z184⟩,⟨(R u87 Z1175 87),(R (R Z4896 u8 8) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2082,(R Z5868 u126 126),Z2082,Z2082⟩,⟨Z2841,Z7112,Z2841,Z2841⟩⟩,⟨⟨Z396,Z4060,Z396,Z396⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨(R u107 Z2278 107),Z6420,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),(R Z7330 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4504,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5360,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z6801,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7420,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7675,(R u1 Z40 1)⟩,⟨Z998,(R (R Z4782 u8 8) u126 126),Z998,Z998⟩,⟨Z1976,(R Z5779 u96 96),Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6972,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),Z4934,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2100,Z6064,Z2100,Z2100⟩,⟨Z2873,(R Z7182 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u42 Z463 42),Z4112,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1423,(R Z5248 u96 96),Z1423,Z1423⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3101,(R Z7349 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R Z4578 u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R Z1782 u106 106),Z5392,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2526 49),(R Z6847 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R Z7467 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z7763,Z88⟩,⟨Z1020,(R Z4844 u8 8),Z1020,Z1020⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨Z2748,Z7012,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u86 86),Z3883,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1246,Z4998,Z1246,Z1246⟩,⟨(R u43 (R Z2225 u41 41) 43),(R Z6172 u16 16),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨Z2890,(R Z7293 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1464 u96 96),Z5277,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6721,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7377 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4642 u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1853,(R Z5667 u96 96),Z1853,Z1853⟩,⟨Z2575,Z6888,Z2575,Z2575⟩,⟨Z3464,Z7526,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,Z3761,Z7834,Z161⟩,⟨Z1038,(R Z4872 u8 8),Z1038,Z1038⟩,⟨Z2052,(R Z5833 u126 126),Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R Z7056 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4016 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5027 u126 126),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2242,(R (R Z6290 u16 16) u64 64),Z2242,Z2242⟩,⟨(R u43 Z3002 43),(R Z7310 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4288,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1588 29),(R Z5296 u126 126),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2479,(R Z6771 u16 16),Z2479,Z2479⟩,⟨Z3260,(R Z7395 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1881,Z5689,Z1881,Z1881⟩,⟨Z2626,(R Z6921 u16 16),Z2626,Z2626⟩,⟨Z3575,Z7574,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7649,(R u65 Z26 65)⟩,⟨(R u87 Z980 87),(R Z4748 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1949,(R Z5760 u96 96),Z1949,Z1949⟩,⟨Z2669,Z6953,Z2669,Z2669⟩⟩,⟨⟨Z188,Z3826,Z188,Z188⟩,⟨(R u87 Z1179 87),(R Z4900 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2086,(R Z5872 u126 126),Z2086,Z2086⟩,⟨Z2847,Z7154,Z2847,Z2847⟩⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,⟨Z1407,Z5055,Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z6466,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R Z7335 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4554 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5374 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,Z7426,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7684 u64 64),(R u1 Z44 1)⟩,⟨Z1002,(R Z4790 u8 8),Z1002,Z1002⟩,⟨Z1988,(R Z5783 u96 96),Z1988,Z1988⟩,⟨(R u113 Z2708 113),Z6978,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),(R Z4942 u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u42 Z2175 42),Z6084,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2877,(R (R Z7187 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u90 Z488 90),Z4117,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1433,Z5254,Z1433,Z1433⟩,⟨(R u109 Z2327 109),Z6648,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R Z7355 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),(R Z4588 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1802 43),Z5409,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),Z6865,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3390,Z7480,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z7805,(R u1 Z100 1)⟩,⟨Z1025,(R Z4848 u8 8),Z1025,Z1025⟩,⟨Z2025,Z5811,Z2025,Z2025⟩,⟨Z2755,Z7022,Z2755,Z2755⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3906,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),(R Z5012 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2229 107),(R Z6236 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7297 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4236,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5282,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z812,Z4656,Z812,Z812⟩,⟨Z1861,(R Z5671 u96 96),Z1861,Z1861⟩,⟨(R u49 Z2586 49),Z6897,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3493,Z7548,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3767,(R Z7851 u64 64),Z165⟩,⟨Z1042,(R Z4876 u8 8),Z1042,Z1042⟩,⟨Z2060,(R Z5837 u126 126),Z2060,Z2060⟩,⟨Z2815,Z7069,Z2815,Z2815⟩⟩,⟨⟨Z348,(R Z4029 u8 8),Z348,Z348⟩,⟨Z1360,Z5033,Z1360,Z1360⟩,⟨(R u43 (R u42 Z2246 42) 43),Z6302,(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u43 Z3016 43),(R Z7316 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z599,(R Z4308 u126 126),Z599,Z599⟩,⟨Z1617,(R Z5305 u126 126),Z1617,Z1617⟩,⟨Z2483,(R Z6775 u16 16),Z2483,Z2483⟩,⟨Z3295,Z7399,Z3295,Z3295⟩⟩,⟨⟨(R u22 Z896 22),(R Z4716 u126 126),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1885,Z5698,Z1885,Z1885⟩,⟨Z2645,(R Z6928 u16 16),Z2645,Z2645⟩,⟨Z3589,Z7593,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,Z7663,(R u65 Z30 65)⟩,⟨Z990,(R Z4772 u8 8),Z990,Z990⟩,⟨Z1959,(R Z5765 u96 96),Z1959,Z1959⟩,⟨Z2674,Z6961,Z2674,Z2674⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨(R u87 Z1183 87),Z4921,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2091,Z6008,Z2091,Z2091⟩,⟨Z2863,(R Z7173 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,⟨Z1411,Z5199,Z1411,Z1411⟩,⟨(R u45 (R Z2312 u41 41) 45),Z6488,(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨Z3085,(R Z7339 u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z699 78),(R Z4562 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u42 Z1749 42),(R Z5379 u96 96),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,Z7431,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,Z7727,(R u65 Z64 65)⟩,⟨Z1006,(R Z4795 u8 8),Z1006,Z1006⟩,⟨Z1993,(R Z5787 u96 96),Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z6988,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1201,Z4948,Z1201,Z1201⟩,⟨(R u42 (R Z2179 u41 41) 42),(R Z6108 u16 16),(R u42 (R Z2179 u41 41) 42),(R u42 (R Z2179 u41 41) 42)⟩,⟨Z2881,(R Z7226 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z499 90),Z4190,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1443 90),(R Z5268 u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2331 45),(R Z6708 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),(R Z7359 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,Z4608,Z750,Z750⟩,⟨(R u107 Z1828 107),(R Z5413 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6871,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,(R Z7488 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7817 u64 64),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z4863 u8 8) u96 96),Z1030,Z1030⟩,⟨Z2043,Z5815,Z2043,Z2043⟩,⟨(R (R Z2782 u86 86) u126 126),Z7031,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z330,(R Z3988 u8 8),Z330,Z330⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5017 u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2234 107),(R Z6246 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u42 Z2952 42),(R Z7302 u16 16),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u107 Z558 107),Z4244,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1573 29),Z5287,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2435,(R Z6748 u16 16),Z2435,Z2435⟩,⟨Z3239,(R (R Z7387 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z821,Z4672,Z821,Z821⟩,⟨Z1867,(R Z5678 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6905,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,Z7558,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3793,Z175,Z175⟩,⟨(R u22 Z1099 22),(R (R Z4881 u8 8) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z2072 u8 8),(R Z5848 u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2821,Z7078,Z2821,Z2821⟩⟩,⟨⟨Z385,(R Z4036 u8 8),Z385,Z385⟩,⟨Z1365,Z5038,Z1365,Z1365⟩,⟨(R u43 Z2250 43),Z6324,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3035 107),(R Z7320 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z612,Z4478,Z612,Z612⟩,⟨(R (R Z1646 u16 16) u30 30),Z5309,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2490 49),Z6779,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7407,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R u90 Z929 90),Z4728,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1889,Z5702,Z1889,Z1889⟩,⟨Z2649,Z6933,Z2649,Z2649⟩,⟨Z3614,Z7618,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34426 ok34426)
