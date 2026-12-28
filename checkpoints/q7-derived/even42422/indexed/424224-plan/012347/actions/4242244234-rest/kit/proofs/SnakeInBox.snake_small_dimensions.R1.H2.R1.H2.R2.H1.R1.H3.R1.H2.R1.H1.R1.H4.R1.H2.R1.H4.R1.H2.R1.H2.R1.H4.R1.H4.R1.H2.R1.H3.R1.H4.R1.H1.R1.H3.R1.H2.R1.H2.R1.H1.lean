import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33377 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 221525) (lf 5637) (lf 5637)) (node (lf 31321313959) (lf 7473268886903872) (lf 31321313959) (lf 31321313959)) (node (lf 5912387943877872708) (lf 9019863536267284) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 62248619)) (node (node (lf 27015844485) (lf 50366016) (lf 27015844485) (lf 27015844485)) (node (lf 32123999887) (lf 17622161227818) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252632262) (lf 25544916006) (lf 8389164252632262) (lf 8389164252632262)) (lf 15195757137)) (node (node (lf 21242377) (lf 7470652178059288) (lf 21242377) (lf 21242377)) (node (lf 14970409) (lf 27952979976) (lf 14970409) (lf 14970409)) (node (lf 108183) (lf 34409611326) (lf 108183) (lf 108183)) (lf 67490489)) (node (node (lf 57768084) (lf 7050091124785192) (lf 57768084) (lf 57768084)) (node (lf 50159263) (lf 17617452562444) (lf 50159263) (lf 50159263)) (node (lf 100003) (lf 8599305704218684) (lf 100003) (lf 100003)) (lf 203021))) (node (node (node (lf 99987) (lf 203117) (lf 99987) (lf 99987)) (node (lf 10492233063875594) (lf 28506630216) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8177644761352328) (lf 6696735035905060) (lf 8177644761352328) (lf 8177644761352328)) (lf 6561611630829410348)) (node (node (lf 53288587) (lf 83580) (lf 53288587) (lf 53288587)) (node (lf 16020019) (lf 67217024) (lf 16020019) (lf 16020019)) (node (lf 28105874121) (lf 8598478117701670) (lf 28105874121) (lf 28105874121)) (lf 32409244369)) (node (node (lf 40184467) (lf 8950045084254232) (lf 40184467) (lf 40184467)) (node (lf 48583321) (lf 6909211901459464) (lf 48583321) (lf 48583321)) (node (lf 56988313) (lf 32811051116) (lf 56988313) (lf 56988313)) (lf 17346917949)) (node (node (lf 26147) (lf 23398997036) (lf 26147) (lf 26147)) (node (lf 25954187961) (lf 25270188046) (lf 25954187961) (lf 25954187961)) (node (lf 64342725) (lf 8319482677219408) (lf 64342725) (lf 64342725)) (lf 208167))) (node (node (node (lf 51718789) (lf 212349) (lf 51718789) (lf 51718789)) (node (lf 14645746213) (lf 34146942036) (lf 14645746213) (lf 14645746213)) (node (lf 14651005453) (lf 6908391025828900) (lf 14651005453) (lf 14651005453)) (lf 17075330607)) (node (node (lf 4866635141830415366) (lf 7189176125509648) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16009749) (lf 17620554285112) (lf 16009749) (lf 16009749)) (node (lf 58963) (lf 9023439901874218) (lf 58963) (lf 58963)) (lf 65922739)) (node (node (lf 41758355) (lf 22590017566) (lf 41758355) (lf 41758355)) (node (lf 17070637) (lf 13078728558604) (lf 17070637) (lf 17070637)) (node (lf 128715) (lf 8317829383233586) (lf 128715) (lf 128715)) (lf 6886012573489609790)) (node (node (lf 85543) (lf 25815449646) (lf 85543) (lf 85543)) (node (lf 10353936901) (lf 7331837491841038) (lf 10353936901) (lf 10353936901)) (lf 60657319) (lf 210231))) (node (node (node (lf 6977933276680327) (lf 42810398) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14910510631) (lf 15348377084964) (lf 14910510631) (lf 14910510631)) (node (lf 16247379040964) (lf 9020140561659940) (lf 16247379040964) (lf 16247379040964)) (lf 32409231023)) (node (node (lf 27829026447) (lf 8950593766330384) (lf 27829026447) (lf 27829026447)) (node (lf 33200369331) (lf 19094576136) (lf 33200369331) (lf 33200369331)) (node (lf 8600134121530516) (lf 31992110136) (lf 8600134121530516) (lf 8600134121530516)) (lf 66973415)) (node (node (lf 29173822101) (lf 8458289310373918) (lf 29173822101) (lf 29173822101)) (node (lf 17062194735) (lf 51415052) (lf 17062194735) (lf 17062194735)) (node (lf 54885) (lf 8598480533620792) (lf 54885) (lf 54885)) (lf 67501809)) (node (node (lf 8104935922943110) (lf 13218599698486) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 101959) (lf 23929578516) (lf 101959) (lf 101959)) (lf 63296229) (lf 211273)))) (node (node (node (node (lf 71301) (lf 218455) (lf 71301) (lf 71301)) (node (lf 31317117577) (lf 8951012525644864) (lf 31317117577) (lf 31317117577)) (node (lf 28104298121) (lf 8316588406111252) (lf 28104298121) (lf 28104298121)) (lf 65918635)) (node (node (lf 27022140041) (lf 53516355) (lf 27022140041) (lf 27022140041)) (node (lf 32128196239) (lf 55408700) (lf 32128196239) (lf 32128196239)) (node (lf 8389164117101710) (lf 31718955046) (lf 8389164117101710) (lf 8389164117101710)) (lf 15195230801)) (node (node (lf 27955371144) (lf 23125317656) (lf 27955371144) (lf 27955371144)) (node (lf 7664849433) (lf 32784836616) (lf 7664849433) (lf 7664849433)) (node (lf 126663) (lf 31995255876) (lf 126663) (lf 126663)) (lf 17625267687608)) (node (node (lf 25677344399) (lf 13216720650280) (lf 25677344399) (lf 25677344399)) (node (lf 34275684015) (lf 17620136927244) (lf 34275684015) (lf 34275684015)) (node (lf 27576901) (lf 9023442317793340) (lf 27576901) (lf 27576901)) (lf 213273))) (node (node (node (lf 5509637) (lf 211313) (lf 5509637) (lf 5509637)) (node (lf 61692587) (lf 27702369356) (lf 61692587) (lf 61692587)) (node (lf 20748875) (lf 23933772836) (lf 20748875) (lf 20748875)) (lf 32408718029)) (node (node (lf 10346570253) (lf 32263436400) (lf 10346570253) (lf 10346570253)) (node (lf 16016933) (lf 15352407302194) (lf 16016933) (lf 16016933)) (node (lf 28105872017) (lf 25277528106) (lf 28105872017) (lf 28105872017)) (lf 34557254353)) (node (node (lf 28628560517) (lf 27420301336) (lf 28628560517) (lf 28628560517)) (node (lf 65896125) (lf 8177086256685064) (lf 65896125) (lf 65896125)) (node (lf 63051) (lf 34423767156) (lf 63051) (lf 63051)) (lf 17346902589)) (node (node (lf 91811) (lf 27425544236) (lf 91811) (lf 91811)) (node (lf 25953925304) (lf 32786409486) (lf 25953925304) (lf 25953925304)) (node (lf 118375) (lf 9023582441102416) (lf 118375) (lf 118375)) (lf 216365))) (node (node (node (lf 3936775) (lf 219517) (lf 3936775) (lf 3936775)) (node (lf 31855040165) (lf 66649212) (lf 31855040165) (lf 31855040165)) (node (lf 28105348805) (lf 6627328363884580) (lf 28105348805) (lf 28105348805)) (lf 17074802255)) (node (node (lf 21378702983) (lf 11564231970832) (lf 21378702983) (lf 21378702983)) (node (lf 10844766130430996) (lf 17620555333692) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 108179) (lf 27963990066) (lf 108179) (lf 108179)) (lf 32828005)) (node (node (lf 48049799) (lf 6415534129699870) (lf 48049799) (lf 48049799)) (node (lf 50690733) (lf 43535372) (lf 50690733) (lf 50690733)) (node (lf 32815701) (lf 9023990731434034) (lf 32815701) (lf 32815701)) (lf 34560925375)) (node (node (lf 5299825134215644166) (lf 26889195566) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336935760900) (lf 6274108103346196) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 12674084653025352) (lf 219447))) (node (node (node (lf 9808650761) (lf 51204136) (lf 9808650761) (lf 9808650761)) (node (lf 14914706983) (lf 15349987703844) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732878) (lf 9020690317477924) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288291535)) (node (node (lf 7259959083474570) (lf 32250060816) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 24878337687) (lf 6624850704607240) (lf 24878337687) (lf 24878337687)) (node (lf 61017) (lf 26355992636) (lf 61017) (lf 61017)) (lf 64875241)) (node (node (lf 14868143221908) (lf 32253730846) (lf 14868143221908) (lf 14868143221908)) (node (lf 50691759) (lf 62446604) (lf 50691759) (lf 50691759)) (node (lf 124645) (lf 8601229312710712) (lf 124645) (lf 124645)) (lf 197891)) (node (node (lf 14103629349) (lf 27696602166) (lf 14103629349) (lf 14103629349)) (node (lf 60658375) (lf 27956125716) (lf 60658375) (lf 60658375)) (lf 61196969) (lf 212301)))) (node (node (node (node (lf 71303) (lf 200035) (lf 71303) (lf 71303)) (node (lf 15965644998792) (lf 32262643776) (lf 15965644998792) (lf 15965644998792)) (node (lf 28104297097) (lf 9023986704902164) (lf 28104297097) (lf 28104297097)) (lf 16806894187)) (node (node (lf 7048438653193348) (lf 54085198) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16380782793870) (lf 55412804) (lf 16380782793870) (lf 16380782793870)) (node (lf 10892384785) (lf 8597653483974694) (lf 10892384785) (lf 10892384785)) (lf 12956660217206888)) (node (node (lf 75283) (lf 23393754136) (lf 75283) (lf 75283)) (node (lf 25952612009) (lf 6908799584595976) (lf 25952612009) (lf 25952612009)) (node (lf 111193) (lf 31729965136) (lf 111193) (lf 111193)) (lf 17624996098232)) (node (node (lf 15281266961550) (lf 13766476468264) (lf 15281266961550) (lf 15281266961550)) (node (lf 98881) (lf 5851894829828110) (lf 98881) (lf 98881)) (node (lf 26511909) (lf 8601230118017086) (lf 26511909) (lf 26511909)) (lf 218399))) (node (node (node (lf 9705989) (lf 219505) (lf 9705989) (lf 9705989)) (node (lf 88621) (lf 53540940) (lf 88621) (lf 88621)) (node (lf 61710027) (lf 26349701156) (lf 61710027) (lf 61710027)) (lf 16524545476812)) (node (node (lf 9434640309819914) (lf 20438855696) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 30696997) (lf 17620552712242) (lf 30696997) (lf 30696997)) (node (lf 32401365649) (lf 31183130666) (lf 32401365649) (lf 32401365649)) (lf 17624595028176)) (node (node (lf 8139287) (lf 14588962711576) (lf 8139287) (lf 8139287)) (node (lf 50161323) (lf 9023435338471432) (lf 50161323) (lf 50161323)) (node (lf 114397) (lf 8597655094587442) (lf 114397) (lf 114397)) (lf 6849983639570135100)) (node (node (lf 23264053893) (lf 32257400876) (lf 23264053893) (lf 23264053893)) (node (lf 34410429624) (lf 8316175283941390) (lf 34410429624) (lf 34410429624)) (lf 62771943) (lf 216367))) (node (node (node (lf 39654023) (lf 213375) (lf 39654023) (lf 39654023)) (node (lf 16243074880676) (lf 114188) (lf 16243074880676) (lf 16243074880676)) (node (lf 31864494789) (lf 8316178236731428) (lf 31864494789) (lf 31864494789)) (lf 34288819947)) (node (node (lf 27824824975) (lf 23391656976) (lf 27824824975) (lf 27824824975)) (node (lf 8470160935) (lf 17624993693812) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 32795846706) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 32946899156)) (node (node (lf 7656974857) (lf 24469072926) (lf 7656974857) (lf 7656974857)) (node (lf 97855) (lf 13491852301324) (lf 97855) (lf 97855)) (node (lf 113357) (lf 8316455798995000) (lf 113357) (lf 113357)) (lf 9024756338244798)) (node (node (lf 24606232199) (lf 32257925166) (lf 24606232199) (lf 24606232199)) (node (lf 28641168005) (lf 7329639273875476) (lf 28641168005) (lf 28641168005)) (lf 12674084653010984) (lf 213313))) (node (node (node (lf 20573393543) (lf 16518892019756) (lf 20573393543) (lf 20573393543)) (node (lf 10633247847109670) (lf 16247770109988) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 28105873039) (lf 9023164218658852) (lf 28105873039) (lf 28105873039)) (lf 8953355324476590)) (node (node (lf 2285640201) (lf 8953342545420304) (lf 2285640201) (lf 2285640201)) (node (lf 6697699689188502) (lf 22315813896) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 6165082517612825622) (lf 31993158716) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64869049)) (node (node (lf 8140307) (lf 23129511976) (lf 8140307) (lf 8140307)) (node (lf 25954184863) (lf 16791473513484) (lf 25954184863) (lf 25954184863)) (node (lf 124647) (lf 9020281221839932) (lf 124647) (lf 124647)) (lf 206083)) (node (node (lf 7661177353) (lf 34139077686) (lf 7661177353) (lf 7661177353)) (node (lf 60657287) (lf 32787982356) (lf 60657287) (lf 60657287)) (lf 61182633) (lf 216399)))) (node (node (node (node (lf 75403) (lf 201065) (lf 75403) (lf 75403)) (node (lf 87595) (lf 8953348987871296) (lf 87595) (lf 87595)) (node (lf 31327621769) (lf 6907566392101924) (lf 31327621769) (lf 31327621769)) (lf 15195216429)) (node (node (lf 71179) (lf 62971939) (lf 71179) (lf 71179)) (node (lf 48064147) (lf 61974124) (lf 48064147) (lf 48064147)) (node (lf 15187876425) (lf 9020140830095398) (lf 15187876425) (lf 15187876425)) (lf 12956660216680528)) (node (node (lf 47001235) (lf 7050088977301528) (lf 47001235) (lf 47001235)) (node (lf 48590505) (lf 8175711867140104) (lf 48590505) (lf 48590505)) (node (lf 56994505) (lf 31736256616) (lf 56994505) (lf 56994505)) (lf 66975467)) (node (node (lf 17052177) (lf 28498241576) (lf 17052177) (lf 17052177)) (node (lf 17070649) (lf 22317386766) (lf 17070649) (lf 17070649)) (node (lf 61196965) (lf 8599306777960516) (lf 61196965) (lf 61196965)) (lf 208165))) (node (node (node (lf 39129733) (lf 215971) (lf 39129733) (lf 39129733)) (node (lf 8199099917) (lf 54065230) (lf 8199099917) (lf 8199099917)) (node (lf 105037) (lf 32792176676) (lf 105037) (lf 105037)) (lf 16317982808236)) (node (node (lf 6316368399) (lf 8947707548285968) (lf 6316368399) (lf 6316368399)) (node (lf 30702137) (lf 15349992946744) (lf 30702137) (lf 30702137)) (node (lf 16520780028048) (lf 6697697913892906) (lf 16520780028048) (lf 16520780028048)) (lf 6669628066400871474)) (node (node (lf 40185491) (lf 6133646834028574) (lf 40185491) (lf 40185491)) (node (lf 33604335786) (lf 38807564) (lf 33604335786) (lf 33604335786)) (node (lf 114379) (lf 8386823738390578) (lf 114379) (lf 114379)) (lf 130687)) (node (node (lf 15691170269858) (lf 24473267246) (lf 15691170269858) (lf 15691170269858)) (node (lf 102083) (lf 8386818906552334) (lf 102083) (lf 102083)) (lf 64872167) (lf 214325))) (node (node (node (lf 43851399) (lf 221567) (lf 43851399) (lf 43851399)) (node (lf 31724755620) (lf 17622155460628) (lf 31724755620) (lf 31724755620)) (node (lf 15146256012484) (lf 6909078220601380) (lf 15146256012484) (lf 15146256012484)) (lf 32409243343)) (node (node (lf 27829018251) (lf 8457462797598736) (lf 27829018251) (lf 27829018251)) (node (lf 5588619561984085014) (lf 12937530972168) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32941386437) (lf 26354944056) (lf 32941386437) (lf 32941386437)) (lf 126695)) (node (node (lf 24870465173) (lf 8457464676646942) (lf 24870465173) (lf 24870465173)) (node (lf 8740691487) (lf 46687244) (lf 8740691487) (lf 8740691487)) (node (lf 114383) (lf 8316593237949496) (lf 114383) (lf 114383)) (lf 17347443313)) (node (node (lf 6415535501558918) (lf 8953346571952174) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 7473132551373956) (lf 22318959636) (lf 7473132551373956) (lf 7473132551373956)) (lf 32407670441) (lf 198981))) (node (node (node (lf 27017941639) (lf 47793718) (lf 27017941639) (lf 27017941639)) (node (lf 23533014671) (lf 17622159654948) (lf 23533014671) (lf 23533014671)) (node (lf 32132404935) (lf 22860551206) (lf 32132404935) (lf 32132404935)) (lf 8953285932850350)) (node (node (lf 10876100105) (lf 10878110940184) (lf 10876100105) (lf 10876100105)) (node (lf 8668436978551958) (lf 24731742216) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 27967135806) (lf 126681) (lf 126681)) (lf 64344793)) (node (node (lf 112788) (lf 8948810281147432) (lf 112788) (lf 112788)) (node (lf 34276212383) (lf 13494268229644) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 8598481070491708) (lf 120515) (lf 120515)) (lf 200969)) (node (node (lf 24874667685) (lf 27430787136) (lf 24874667685) (lf 24874667685)) (node (lf 14114132549) (lf 8597238751192084) (lf 14114132549) (lf 14114132549)) (lf 29152811) (lf 212309))))) (node (node (node (node (node (lf 5639) (lf 210263) (lf 5639) (lf 5639)) (node (lf 31317118601) (lf 27699223616) (lf 31317118601) (lf 31317118601)) (node (lf 5911824443228325896) (lf 6909076073117716) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 65920747)) (node (node (lf 27022135941) (lf 51216448) (lf 27022135941) (lf 27022135941)) (node (lf 25681546895) (lf 58549298) (lf 25681546895) (lf 25681546895)) (node (lf 7825252091006094) (lf 26350225446) (lf 7825252091006094) (lf 7825252091006094)) (lf 17343766121)) (node (node (lf 28089589385) (lf 22588444696) (lf 28089589385) (lf 28089589385)) (node (lf 14970393) (lf 31174217736) (lf 14970393) (lf 14970393)) (node (lf 114375) (lf 27968708676) (lf 114375) (lf 114375)) (lf 67482297)) (node (node (lf 81439) (lf 7190828614189096) (lf 81439) (lf 81439)) (node (lf 66944687) (lf 16243326221324) (lf 66944687) (lf 66944687)) (node (lf 8530729332999330) (lf 9021518172430396) (lf 8530729332999330) (lf 8530729332999330)) (lf 206093))) (node (node (node (lf 6836920372497540) (lf 207213) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 45963947) (lf 32264740936) (lf 45963947) (lf 45963947)) (node (lf 8177645701663880) (lf 7330053738222628) (lf 8177645701663880) (lf 8177645701663880)) (lf 6561611630827837484)) (node (node (lf 53302923) (lf 99964) (lf 53302923) (lf 53302923)) (node (lf 14968357) (lf 67223168) (lf 14968357) (lf 14968357)) (node (lf 32401366733) (lf 8599302751428646) (lf 32401366733) (lf 32401366733)) (lf 34557255377)) (node (node (lf 55913107) (lf 7472851201331224) (lf 55913107) (lf 55913107)) (node (lf 13219017609368) (lf 7331836686534664) (lf 13219017609368) (lf 13219017609368)) (node (lf 111257) (lf 34421669996) (lf 111257) (lf 111257)) (lf 17346914925)) (node (node (lf 84643) (lf 24472742956) (lf 84643) (lf 84643)) (node (lf 34544647869) (lf 25538624526) (lf 34544647869) (lf 34544647869)) (node (lf 64342693) (lf 8600957656027216) (lf 64342693) (lf 64342693)) (lf 197931))) (node (node (node (lf 51726981) (lf 213919) (lf 51726981) (lf 51726981)) (node (lf 14641547789) (lf 16521161138260) (lf 14641547789) (lf 14641547789)) (node (lf 14649952781) (lf 8386134664569892) (lf 14649952781) (lf 14649952781)) (lf 15195741743)) (node (node (lf 21378702987) (lf 7259544870211600) (lf 21378702987) (lf 21378702987)) (node (lf 30702117) (lf 17622164897848) (lf 30702117) (lf 30702117)) (node (lf 109267) (lf 24742752306) (lf 109267) (lf 109267)) (lf 8813030826419378)) (node (node (lf 48049811) (lf 11566111019038) (lf 48049811) (lf 48049811)) (node (lf 32801341) (lf 14315683858444) (lf 32801341) (lf 32801341)) (node (lf 17209723299018) (lf 9021516830253106) (lf 17209723299018) (lf 17209723299018)) (lf 6885977045520137278)) (node (node (lf 7394316839) (lf 8457466824130606) (lf 7394316839) (lf 7394316839)) (node (lf 11428727301) (lf 8601223675566094) (lf 11428727301) (lf 11428727301)) (lf 8671741968485542) (lf 213303))) (node (node (node (lf 70153) (lf 51199006) (lf 70153) (lf 70153)) (node (lf 14914706987) (lf 14524548673572) (lf 14914706987) (lf 14914706987)) (node (lf 14919441935) (lf 6909215659555876) (lf 14919441935) (lf 14919441935)) (lf 34288293583)) (node (node (lf 6132957785691270) (lf 27418204176) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25684176551) (lf 6624438387743752) (lf 25684176551) (lf 25684176551)) (node (lf 8599858840176788) (lf 32797419576) (lf 8599858840176788) (lf 8599858840176788)) (lf 66973367)) (node (node (lf 29173822089) (lf 14040012199966) (lf 29173822089) (lf 29173822089)) (node (lf 17062194719) (lf 54566924) (lf 17062194719) (lf 17062194719)) (node (lf 6381115388755739682) (lf 8388198933241912) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 67501761)) (node (node (lf 86569) (lf 8950049110786102) (lf 86569) (lf 86569)) (node (lf 20746823) (lf 24734887956) (lf 20746823) (lf 20746823)) (lf 32407669449) (lf 213321)))) (node (node (node (node (lf 75397) (lf 218459) (lf 75397) (lf 75397)) (node (lf 31321313929) (lf 28504533056) (lf 31321313929) (lf 31321313929)) (node (lf 31325523593) (lf 9020275853130772) (lf 31325523593) (lf 31325523593)) (lf 61707947)) (node (node (lf 27022144137) (lf 53577292) (lf 27022144137) (lf 27022144137)) (node (lf 13080233331854) (lf 58554428) (lf 13080233331854) (lf 13080233331854)) (node (lf 107089) (lf 32792700966) (lf 107089) (lf 107089)) (lf 17343765073)) (node (node (lf 54600334) (lf 6767377047903256) (lf 54600334) (lf 54600334)) (node (lf 17068585) (lf 34395455496) (lf 17068585) (lf 17068585)) (node (lf 102039) (lf 32800565316) (lf 102039) (lf 102039)) (lf 17625267679416)) (node (node (lf 29838093454) (lf 8950047231737896) (lf 29838093454) (lf 29838093454)) (node (lf 34275683999) (lf 17623895037964) (lf 34275683999) (lf 34275683999)) (node (lf 27576869) (lf 9023992073611324) (lf 27576869) (lf 27576869)) (lf 218393))) (node (node (node (lf 9703941) (lf 213361) (lf 9703941) (lf 9703941)) (node (lf 45962891) (lf 8951014136257612) (lf 45962891) (lf 45962891)) (node (lf 54368971) (lf 24739082276) (lf 54368971) (lf 54368971)) (lf 32408717997)) (node (node (lf 9432437527680004) (lf 6132545443344400) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 16016917) (lf 16247773780018) (lf 16016917) (lf 16016917)) (node (lf 32401366673) (lf 25545964586) (lf 32401366673) (lf 32401366673)) (lf 34557252305)) (node (node (lf 55913093) (lf 14039206893592) (lf 55913093) (lf 55913093)) (node (lf 49637035) (lf 8317823746088968) (lf 49637035) (lf 49637035)) (node (lf 38427) (lf 6627330242932786) (lf 38427) (lf 38427)) (lf 16807942717)) (node (node (lf 84517) (lf 27693980716) (lf 84517) (lf 84517)) (node (lf 17618139969720) (lf 34397028366) (lf 17618139969720) (lf 17618139969720)) (node (lf 29151847) (lf 9023994757965904) (lf 29151847) (lf 29151847)) (lf 210223))) (node (node (node (lf 10228231) (lf 221565) (lf 10228231) (lf 10228231)) (node (lf 31859235499) (lf 58527752) (lf 31859235499) (lf 31859235499)) (node (lf 31864494795) (lf 6697697108586532) (lf 31864494795) (lf 31864494795)) (lf 14925209135)) (node (node (lf 23526186631) (lf 8948394743058448) (lf 23526186631) (lf 23526186631)) (node (lf 10844766130423828) (lf 16799283079276) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 109141) (lf 31185227826) (lf 109141) (lf 109141)) (lf 32827989)) (node (node (lf 6414433838244998) (lf 7471065300229150) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 99005) (lf 44585996) (lf 99005) (lf 99005)) (node (lf 32815693) (lf 6697974670850104) (lf 32815693) (lf 32815693)) (lf 34291441343)) (node (node (lf 5299825683971458054) (lf 27426068526) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28642218693) (lf 6485214337452052) (lf 28642218693) (lf 28642218693)) (lf 12674084653025320) (lf 220471))) (node (node (node (lf 9808654857) (lf 14044990838828) (lf 9808654857) (lf 9808654857)) (node (lf 14910508559) (lf 15350793013284) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485730830) (lf 8177090014781476) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288291503)) (node (node (lf 7259959083474566) (lf 37812240) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 33200369319) (lf 22047377416) (lf 33200369319) (lf 33200369319)) (node (lf 45591) (lf 27966611516) (lf 45591) (lf 45591)) (lf 64875193)) (node (node (lf 7612489329617032) (lf 41482270) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 50691743) (lf 64022540) (lf 50691743) (lf 50691743)) (node (lf 117443) (lf 9023991536740408) (lf 117443) (lf 117443)) (lf 199555)) (node (node (lf 7661178377) (lf 28501911606) (lf 7661178377) (lf 7661178377)) (node (lf 52792967) (lf 31177363476) (lf 52792967) (lf 52792967)) (lf 63296201) (lf 216397)))) (node (node (node (node (lf 75399) (lf 202083) (lf 75399) (lf 75399)) (node (lf 8175441434724488) (lf 50395200) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 29178038921) (lf 22323153956) (lf 29178038921) (lf 29178038921)) (lf 16806894181)) (node (node (lf 7048439726935172) (lf 54101582) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16380782791822) (lf 58558532) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187877449) (lf 6909078489036838) (lf 15187877449) (lf 15187877449)) (lf 12955629021876304)) (node (node (lf 13380115) (lf 11977622576152) (lf 13380115) (lf 13380115)) (node (lf 25952611993) (lf 8175436989231112) (lf 25952611993) (lf 25952611993)) (node (lf 23374409) (lf 31998401616) (lf 23374409) (lf 23374409)) (lf 128635)) (node (node (lf 8139281) (lf 8950596987555880) (lf 8139281) (lf 8139281)) (node (lf 17071677) (lf 22048950286) (lf 17071677) (lf 17071677)) (node (lf 62247653) (lf 9023580025183294) (lf 62247653) (lf 62247653)) (lf 198949))) (node (node (node (lf 18094597) (lf 212339) (lf 18094597) (lf 18094597)) (node (lf 8199099941) (lf 34144844876) (lf 8199099941) (lf 8199099941)) (node (lf 54367883) (lf 27960320036) (lf 54367883) (lf 54367883)) (lf 16524545476780)) (node (node (lf 9434640309031940) (lf 10464720334864) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 30696981) (lf 17622163324978) (lf 30696981) (lf 30696981)) (node (lf 32401363601) (lf 31720003626) (lf 32401363601) (lf 32401363601)) (lf 17624595026128)) (node (node (lf 14430743) (lf 32252157976) (lf 14430743) (lf 14430743)) (node (lf 65896107) (lf 9023985094289416) (lf 65896107) (lf 65896107)) (node (lf 113363) (lf 9019867562799154) (lf 113363) (lf 113363)) (lf 6849983639568037948)) (node (node (lf 30781297317) (lf 45152300) (lf 30781297317) (lf 30781297317)) (node (lf 34410428600) (lf 8386544028643342) (lf 34410428600) (lf 34410428600)) (lf 64869095) (lf 219439))) (node (node (node (lf 43848327) (lf 215423) (lf 43848327) (lf 43848327)) (node (lf 31720821924) (lf 34418262028) (lf 31720821924) (lf 31720821924)) (node (lf 31867642573) (lf 8386546981433380) (lf 31867642573) (lf 31867642573)) (lf 32409245391)) (node (node (lf 27829019279) (lf 24465402896) (lf 27829019279) (lf 27829019279)) (node (lf 5586648824694721558) (lf 11288257239048) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6128983214411523092) (lf 34406465586) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33353271)) (node (node (lf 14955017) (lf 8949358694788126) (lf 14955017) (lf 14955017)) (node (lf 8740695599) (lf 14316489167884) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 8386824543696952) (lf 48719) (lf 48719)) (lf 9024755801373886)) (node (node (lf 31052354215) (lf 45676590) (lf 31052354215) (lf 31052354215)) (node (lf 30791801541) (lf 8174064210298900) (lf 30791801541) (lf 30791801541)) (lf 12674084652486696) (lf 217409))) (node (node (node (lf 22720877191) (lf 26217609260) (lf 22720877191) (lf 22720877191)) (node (lf 10633247847109646) (lf 16795915315236) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 32132931271) (lf 8601226628356132) (lf 32132931271) (lf 32132931271)) (lf 8460704723606702)) (node (node (lf 4464141) (lf 17474107537424) (lf 4464141) (lf 4464141)) (node (lf 8668436978558118) (lf 6626087655197704) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111315) (lf 32798468156) (lf 111315) (lf 111315)) (lf 67496681)) (node (node (lf 8140299) (lf 6415535471877160) (lf 8140299) (lf 8140299)) (node (lf 34276212407) (lf 12943973445644) (lf 34276212407) (lf 34276212407)) (node (lf 118467) (lf 7331843665856572) (lf 118467) (lf 118467)) (lf 220075)) (node (node (lf 14107824677) (lf 26893914176) (lf 14107824677) (lf 14107824677)) (node (lf 8106588688450694) (lf 34398601236) (lf 8106588688450694) (lf 8106588688450694)) (lf 8460291869348008) (lf 218447)))) (node (node (node (node (lf 83595) (lf 202089) (lf 83595) (lf 83595)) (node (lf 6320051723) (lf 17480549988416) (lf 6320051723) (lf 6320051723)) (node (lf 8177645701663940) (lf 9018628733160484) (lf 8177645701663940) (lf 8177645701663940)) (lf 16805841485)) (node (node (lf 3938827) (lf 62998128) (lf 3938827) (lf 3938827)) (node (lf 63794867) (lf 62504558) (lf 63794867) (lf 63794867)) (node (lf 10891858449) (lf 6909215927991334) (lf 10891858449) (lf 10891858449)) (lf 32409246441)) (node (node (lf 14455020267667) (lf 7472301445513240) (lf 14455020267667) (lf 14455020267667)) (node (lf 48590489) (lf 8316449356544008) (lf 48590489) (lf 48590489)) (node (lf 111317) (lf 32004693096) (lf 111317) (lf 111317)) (lf 130811)) (node (node (lf 18979) (lf 32256352296) (lf 18979) (lf 18979)) (node (lf 33849917) (lf 8385307078052878) (lf 33849917) (lf 33849917)) (node (lf 64346853) (lf 9021519246172228) (lf 64346853) (lf 64346853)) (lf 197927))) (node (node (node (lf 43324037) (lf 199555) (lf 43324037) (lf 43324037)) (node (lf 14645746219) (lf 34145369166) (lf 14645746219) (lf 14645746219)) (node (lf 14649955909) (lf 34402795556) (lf 14649955909) (lf 14649955909)) (lf 16524543891628)) (node (node (lf 10611335695) (lf 6133644954980368) (lf 10611335695) (lf 10611335695)) (node (lf 14961173) (lf 15352408875064) (lf 14961173) (lf 14961173)) (node (lf 16520780026000) (lf 8316453919946794) (lf 16520780026000) (lf 16520780026000)) (lf 65923827)) (node (node (lf 41759383) (lf 6415121812836382) (lf 41759383) (lf 41759383)) (node (lf 33603806378) (lf 11704333781004) (lf 33603806378) (lf 33603806378)) (node (lf 128735) (lf 8597929972496434) (lf 128735) (lf 128735)) (lf 6886012574028586078)) (node (node (lf 8033879178167428) (lf 7190829419495470) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 104131) (lf 8597925140658190) (lf 104131) (lf 104131)) (lf 62770887) (lf 217397))) (node (node (node (lf 52240007) (lf 51191824) (lf 52240007) (lf 52240007)) (node (lf 89647) (lf 55396388) (lf 89647) (lf 89647)) (node (lf 16245767640260) (lf 8316453114640420) (lf 16245767640260) (lf 16245767640260)) (lf 32409243311)) (node (node (lf 23529856647) (lf 8950044010512400) (lf 23529856647) (lf 23529856647)) (node (lf 25684176563) (lf 14311925749768) (lf 25684176563) (lf 25684176563)) (node (lf 32939281045) (lf 27965562936) (lf 32939281045) (lf 32939281045)) (lf 126647)) (node (node (lf 24870465161) (lf 13215378472990) (lf 24870465161) (lf 24870465161)) (node (lf 17062723119) (lf 48263180) (lf 17062723119) (lf 17062723119)) (node (lf 130783) (lf 8386961982651448) (lf 130783) (lf 130783)) (lf 17347443265)) (node (node (lf 8104935923207842) (lf 7190830493237302) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8036082504795268) (lf 6626089265810452) (lf 8036082504795268) (lf 8036082504795268)) (lf 61198025) (lf 200005))) (node (node (node (lf 27022135943) (lf 51211318) (lf 27022135943) (lf 27022135943)) (node (lf 32123999911) (lf 58543142) (lf 32123999911) (lf 32123999911)) (node (lf 27836386959) (lf 23934297126) (lf 27836386959) (lf 27836386959)) (lf 123505)) (node (node (lf 4463113) (lf 6133646028722200) (lf 4463113) (lf 4463113)) (node (lf 8668436843023510) (lf 25268615176) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 31188373566) (lf 111255) (lf 111255)) (lf 64344761)) (node (node (lf 57768084) (lf 6767928951204904) (lf 57768084) (lf 57768084)) (node (lf 50163375) (lf 15968178829324) (lf 50163375) (lf 50163375)) (node (lf 120483) (lf 9020693538703420) (lf 120483) (lf 120483)) (lf 206089)) (node (node (lf 22726658697) (lf 8458293873776704) (lf 22726658697) (lf 22726658697)) (node (lf 10890807817) (lf 9019451219403796) (lf 10890807817) (lf 10890807817)) (lf 62773995) (lf 214357))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214359) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24874666633) (lf 8458431312731200) (lf 24874666633) (lf 24874666633)) (node (lf 5912387943877871624) (lf 8175713477752852) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 62772939)) (node (node (lf 22722978441) (lf 52528712) (lf 22722978441) (lf 22722978441)) (node (lf 32128196263) (lf 55406648) (lf 32128196263) (lf 32128196263)) (node (lf 8389164252632206) (lf 27960844326) (lf 8389164252632206) (lf 8389164252632206)) (lf 15195755089)) (node (node (lf 38083720) (lf 11565305712664) (lf 38083720) (lf 38083720)) (node (lf 8739122729) (lf 31711090696) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 31189946436) (lf 126687) (lf 126687)) (lf 61190841)) (node (node (lf 16530959) (lf 7472303592996904) (lf 16530959) (lf 16530959)) (node (lf 66944671) (lf 17618526308364) (lf 66944671) (lf 66944671)) (node (lf 28627557) (lf 9023167439884348) (lf 28627557) (lf 28627557)) (lf 200975))) (node (node (node (lf 68101) (lf 197999) (lf 68101) (lf 68101)) (node (lf 23533541003) (lf 52492360) (lf 23533541003) (lf 23533541003)) (node (lf 8177645701662856) (lf 8315216164049956) (lf 8177645701662856) (lf 8177645701662856)) (lf 32408721101)) (node (node (lf 27156618379) (lf 66668158) (lf 27156618379) (lf 27156618379)) (node (lf 14968341) (lf 14524552343602) (lf 14968341) (lf 14968341)) (node (lf 28105874065) (lf 23935345706) (lf 28105874065) (lf 28105874065)) (lf 34557254377)) (node (node (lf 40184453) (lf 26883428376) (lf 40184453) (lf 40184453)) (node (lf 50166451) (lf 8598474091169800) (lf 50166451) (lf 50166451)) (node (lf 63069) (lf 32811575406) (lf 63069) (lf 63069)) (lf 17346914877)) (node (node (lf 85667) (lf 25814925356) (lf 85667) (lf 85667)) (node (lf 34544647865) (lf 26343933966) (lf 34544647865) (lf 34544647865)) (node (lf 60132005) (lf 8601232533936208) (lf 60132005) (lf 60132005)) (lf 199979))) (node (node (node (lf 13491068014725) (lf 215421) (lf 13491068014725) (lf 13491068014725)) (node (lf 14645746189) (lf 62978160) (lf 14645746189) (lf 14645746189)) (node (lf 5984586550283113540) (lf 8597240898675748) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 17074804303)) (node (node (lf 23526186635) (lf 7470651104317456) (lf 23526186635) (lf 23526186635)) (node (lf 30702101) (lf 14525360274492) (lf 30702101) (lf 30702101)) (node (lf 108227) (lf 25279625266) (lf 108227) (lf 108227)) (lf 125557)) (node (node (lf 41758343) (lf 8948396622106654) (lf 41758343) (lf 41758343)) (node (lf 16794286637) (lf 16239836547084) (lf 16794286637) (lf 16794286637)) (node (lf 113245) (lf 8601228507404338) (lf 113245) (lf 113245)) (lf 34560931575)) (node (node (lf 7394315783) (lf 13217525956654) (lf 7394315783) (lf 7394315783)) (node (lf 5840188786643076100) (lf 9023573582732302) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 119401) (lf 214327))) (node (node (node (lf 5509489161) (lf 21918971934) (lf 5509489161) (lf 5509489161)) (node (lf 14910510607) (lf 15349182394404) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732934) (lf 8316590553594916) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288293551)) (node (node (lf 7258857692533894) (lf 27686640656) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25684176535) (lf 7328125834763272) (lf 25684176535) (lf 25684176535)) (node (lf 8600133718083732) (lf 34408038456) (lf 8600133718083732) (lf 8600133718083732)) (lf 64868023)) (node (node (lf 12664958429320) (lf 27690310686) (lf 12664958429320) (lf 12664958429320)) (node (lf 17062190623) (lf 60870668) (lf 17062190623) (lf 17062190623)) (node (lf 118501) (lf 8599305167347768) (lf 118501) (lf 118501)) (lf 67494593)) (node (node (lf 7661178405) (lf 26891292726) (lf 7661178405) (lf 7661178405)) (node (lf 20745735) (lf 25271760916) (lf 20745735) (lf 20745735)) (lf 32407669417) (lf 216393)))) (node (node (node (node (lf 83589) (lf 207763) (lf 83589) (lf 83589)) (node (lf 12667110115464) (lf 8458843629594688) (lf 12667110115464) (lf 12667110115464)) (node (lf 29180138181) (lf 9021512803721236) (lf 29180138181) (lf 29180138181)) (lf 8812479994762410)) (node (node (lf 5921439234722948) (lf 16520106008652) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16380782793894) (lf 55409726) (lf 16380782793894) (lf 16380782793894)) (node (lf 10892384841) (lf 34403319846) (lf 10892384841) (lf 10892384841)) (lf 17343763025)) (node (node (lf 27955371144) (lf 7048852026711064) (lf 27955371144) (lf 27955371144)) (node (lf 17068569) (lf 6486174799520776) (lf 17068569) (lf 17068569)) (node (lf 126615) (lf 34411184196) (lf 126615) (lf 126615)) (lf 16937801330872)) (node (node (lf 29846224534) (lf 7472853348814888) (lf 29846224534) (lf 29846224534)) (node (lf 34275679903) (lf 5780426573490190) (lf 34275679903) (lf 34275679903)) (node (lf 28625477) (lf 7331843934292030) (lf 28625477) (lf 28625477)) (lf 220441))) (node (node (node (lf 18092549) (lf 216433) (lf 18092549) (lf 18092549)) (node (lf 61693611) (lf 28507678796) (lf 61693611) (lf 61693611)) (node (lf 61709003) (lf 25275955236) (lf 61709003) (lf 61709003)) (lf 32408705709)) (node (node (lf 9434636550935556) (lf 6765864145661968) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 30702131) (lf 16795918985266) (lf 30702131) (lf 30702131)) (node (lf 32401365705) (lf 26351274026) (lf 32401365705) (lf 32401365705)) (lf 17624595028200)) (node (node (lf 14588969297028) (lf 27688737816) (lf 14588969297028) (lf 14588969297028)) (node (lf 65895091) (lf 9021511193108488) (lf 65895091) (lf 65895091)) (node (lf 63003) (lf 7331017689952306) (lf 63003) (lf 63003)) (lf 6849983639570143324)) (node (node (lf 11817509) (lf 28499290156) (lf 11817509) (lf 11817509)) (node (lf 17618139969720) (lf 8386131711779854) (lf 17618139969720) (lf 17618139969720)) (node (lf 27577895) (lf 9023586199198828) (lf 27577895) (lf 27577895)) (lf 213295))) (node (node (node (lf 10231303) (lf 210303) (lf 10231303) (lf 10231303)) (node (lf 31859235493) (lf 15348369744904) (lf 31859235493) (lf 31859235493)) (node (lf 31863445189) (lf 6908803342692388) (lf 31863445189) (lf 31863445189)) (lf 17074789935)) (node (node (lf 27821153927) (lf 23123220496) (lf 27821153927) (lf 27821153927)) (node (lf 93751) (lf 16799286225004) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 31722100786) (lf 15725791765) (lf 15725791765)) (lf 64349909)) (node (node (lf 78361) (lf 23395327006) (lf 78361) (lf 78361)) (node (lf 96941) (lf 12942094390284) (lf 96941) (lf 96941)) (node (lf 58043085) (lf 6909080904955960) (lf 58043085) (lf 58043085)) (lf 9024756340350174)) (node (node (lf 24607806119) (lf 27694505006) (lf 24607806119) (lf 24607806119)) (node (lf 30789702341) (lf 6625951826855956) (lf 30789702341) (lf 30789702341)) (lf 6489131342348980264) (lf 209815))) (node (node (node (lf 4758337232222555140) (lf 45172268) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14914706959) (lf 14527769911332) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853350202382) (lf 8317827504185380) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 34288279215)) (node (node (lf 7259959083209862) (lf 34129116176) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 33201942195) (lf 6485212726839304) (lf 33201942195) (lf 33201942195)) (node (lf 60999) (lf 31187849276) (lf 60999) (lf 60999)) (lf 67497705)) (node (node (lf 14868143221896) (lf 34132786206) (lf 14868143221896) (lf 14868143221896)) (node (lf 66945727) (lf 67174412) (lf 66945727) (lf 66945727)) (node (lf 117411) (lf 6909218880781372) (lf 117411) (lf 117411)) (lf 199939)) (node (node (lf 14107824679) (lf 32260022326) (lf 14107824679) (lf 14107824679)) (node (lf 60661447) (lf 31714236436) (lf 60661447) (lf 60661447)) (lf 63296169) (lf 210255)))) (node (node (node (node (lf 83591) (lf 207203) (lf 83591) (lf 83591)) (node (lf 15967659052168) (lf 34141699136) (lf 15967659052168) (lf 15967659052168)) (node (lf 31325522569) (lf 6485353923890212) (lf 31325522569) (lf 31325522569)) (lf 16806894157)) (node (node (lf 7048439728771718) (lf 55658068) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 91699) (lf 58564688) (lf 91699) (lf 91699)) (node (lf 10892382737) (lf 8175715893671974) (lf 10892382737) (lf 10892382737)) (lf 12956660217206864)) (node (node (lf 39660179) (lf 6767926803721240) (lf 39660179) (lf 39660179)) (node (lf 50688695) (lf 6909074462504968) (lf 50688695) (lf 50688695)) (node (lf 23374361) (lf 32803711056) (lf 23374361) (lf 23374361)) (lf 33356411)) (node (node (lf 17055257) (lf 27424495656) (lf 17055257) (lf 17055257)) (node (lf 17071673) (lf 6907426000357390) (lf 17071673) (lf 17071673)) (node (lf 64344805) (lf 9023992342046782) (lf 64344805) (lf 64344805)) (lf 202021))) (node (node (node (lf 18098693) (lf 214387) (lf 18098693) (lf 18098693)) (node (lf 6051088909) (lf 28508203086) (lf 6051088909) (lf 6051088909)) (node (lf 61707915) (lf 31181557796) (lf 61707915) (lf 61707915)) (lf 8460567284127916)) (node (node (lf 9434640309819908) (lf 5921851526102032) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 16020005) (lf 14525090789432) (lf 16020005) (lf 16020005)) (node (lf 16520780028104) (lf 32793749546) (lf 16520780028104) (lf 16520780028104)) (lf 17624594501840)) (node (node (lf 14433815) (lf 39909400) (lf 14433815) (lf 14433815)) (node (lf 25550742698) (lf 37231628) (lf 25550742698) (lf 25550742698)) (node (lf 113355) (lf 6909080099649586) (lf 113355) (lf 113355)) (lf 6849877879488034876)) (node (node (lf 30780246661) (lf 34136456236) (lf 30780246661) (lf 30780246661)) (node (lf 35395) (lf 8597650262749198) (lf 35395) (lf 35395)) (lf 61198023) (lf 220463))) (node (node (node (lf 52236935) (lf 217471) (lf 52236935) (lf 52236935)) (node (lf 31724755626) (lf 58530830) (lf 31724755626) (lf 31724755626)) (node (lf 31867640517) (lf 8597653215539236) (lf 31867640517) (lf 31867640517)) (lf 32409245359)) (node (node (lf 23529856651) (lf 7050087903559696) (lf 23529856651) (lf 23529856651)) (node (lf 5588619561984091174) (lf 35657736) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6128983214008076308) (lf 25281198136) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 126707)) (node (node (lf 5047131659050690568) (lf 7190827272011806) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740695583) (lf 16240641856524) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 8597930777802808) (lf 65119) (lf 65119)) (lf 8989227831901374)) (node (node (lf 24607805063) (lf 34136980526) (lf 24607805063) (lf 24607805063)) (node (lf 30789700229) (lf 8596276678510612) (lf 30789700229) (lf 30789700229)) (lf 63296231) (lf 220481))) (node (node (node (lf 27015844487) (lf 45696558) (lf 27015844487) (lf 27015844487)) (node (lf 10633247847107598) (lf 16797525927972) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 28105870991) (lf 9023439096567844) (lf 28105870991) (lf 28105870991)) (lf 8953355324464302)) (node (node (lf 10876100109) (lf 6766277536267288) (lf 10876100109) (lf 10876100109)) (node (lf 8668436978558102) (lf 22852686856) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114393) (lf 34409087036) (lf 114393) (lf 114393)) (lf 67496665)) (node (node (lf 58030741) (lf 7048854174194728) (lf 58030741) (lf 58030741)) (node (lf 25954180767) (lf 13081412923404) (lf 25954180767) (lf 25954180767)) (node (lf 118435) (lf 8176268602279996) (lf 118435) (lf 118435)) (lf 222127)) (node (node (lf 14103628297) (lf 8458018995867712) (lf 14103628297) (lf 14103628297)) (node (lf 102985) (lf 6486176410133524) (lf 102985) (lf 102985)) (lf 29153899) (lf 221519)))) (node (node (node (node (lf 99979) (lf 207209) (lf 99979) (lf 99979)) (node (lf 14373640747) (lf 27432884296) (lf 14373640747) (lf 14373640747)) (node (lf 7614145052117128) (lf 22860026916) (lf 7614145052117128) (lf 7614145052117128)) (lf 16805829165)) (node (node (lf 11278859) (lf 62971971) (lf 11278859) (lf 11278859)) (node (lf 63792787) (lf 64071284) (lf 63792787) (lf 63792787)) (node (lf 15187876369) (lf 8386959566732326) (lf 15187876369) (lf 15187876369)) (lf 34557255405)) (node (node (lf 76309) (lf 25809682456) (lf 76309) (lf 76309)) (node (lf 50688681) (lf 8597924335351816) (lf 50688681) (lf 50688681)) (node (lf 56994457) (lf 34420621416) (lf 56994457) (lf 56994457)) (lf 128755)) (node (node (lf 20003) (lf 44103720) (lf 20003) (lf 20003)) (node (lf 33849913) (lf 8596413312158734) (lf 33849913) (lf 33849913)) (node (lf 62245573) (lf 8601230923323460) (lf 62245573) (lf 62245573)) (lf 200999))) (node (node (node (lf 51712645) (lf 201607) (lf 51712645) (lf 51712645)) (node (lf 14641550861) (lf 32267886676) (lf 14641550861) (lf 14641550861)) (node (lf 14651005509) (lf 6486178557617188) (lf 14651005509) (lf 14651005509)) (lf 122479)) (node (node (lf 10615529999) (lf 6766963657297936) (lf 10615529999) (lf 10615529999)) (node (lf 30700069) (lf 16795920558136) (lf 30700069) (lf 30700069)) (node (lf 16520779501712) (lf 8316591358901290) (lf 16520779501712) (lf 16520779501712)) (lf 64349875)) (node (node (lf 40185479) (lf 6766965536346142) (lf 40185479) (lf 40185479)) (node (lf 33604330666) (lf 43010060) (lf 33604330666) (lf 33604330666)) (node (lf 108235) (lf 9020279879662642) (lf 108235) (lf 108235)) (lf 6886012574028577854)) (node (node (lf 15690632610948) (lf 7261198164197422) (lf 15690632610948) (lf 15690632610948)) (node (lf 100933) (lf 9020137608869902) (lf 100933) (lf 100933)) (lf 62770855) (lf 219445))) (node (node (node (lf 43855495) (lf 42807320) (lf 43855495) (lf 43855495)) (node (lf 8468059687) (lf 58542116) (lf 8468059687) (lf 8468059687)) (node (lf 16247379040970) (lf 8386821859342372) (lf 16247379040970) (lf 16247379040970)) (lf 34288819919)) (node (node (lf 27824823943) (lf 7472850127589392) (lf 27824823943) (lf 27824823943)) (node (lf 24878343847) (lf 16785836349448) (lf 24878343847) (lf 24878343847)) (node (lf 8600134121530564) (lf 31186800696) (lf 8600134121530564) (lf 8600134121530564)) (lf 66973427)) (node (node (lf 24870464137) (lf 26885001246) (lf 24870464137) (lf 24870464137)) (node (lf 17062723103) (lf 49313804) (lf 17062723103) (lf 17062723103)) (node (lf 114335) (lf 8598068216757304) (lf 114335) (lf 114335)) (lf 17347437121)) (node (node (lf 8104385361822854) (lf 7472305472045110) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8036632260609156) (lf 22855832596) (lf 8036632260609156) (lf 8036632260609156)) (lf 61197993) (lf 202053))) (node (node (node (lf 20573393541) (lf 50364451) (lf 20573393541) (lf 20573393541)) (node (lf 25681548943) (lf 55399466) (lf 25681548943) (lf 25681548943)) (node (lf 32132404879) (lf 24739606566) (lf 32132404879) (lf 32132404879)) (lf 15195757161)) (node (node (lf 10876099081) (lf 6415121007530008) (lf 10876099081) (lf 10876099081)) (node (lf 94777) (lf 25537051656) (lf 94777) (lf 94777)) (node (lf 108231) (lf 31725246526) (lf 108231) (lf 108231)) (lf 64336569)) (node (node (lf 112828) (lf 24471694376) (lf 112828) (lf 112828)) (node (lf 50163359) (lf 16243057784844) (lf 50163359) (lf 50163359)) (node (lf 124611) (lf 8177093236006972) (lf 124611) (lf 124611)) (lf 198925)) (node (node (lf 31317118629) (lf 14044575602752) (lf 31317118629) (lf 31317118629)) (node (lf 14112033289) (lf 6627326216400916) (lf 14112033289) (lf 14112033289)) (lf 65919723) (lf 217429))))) (node (node (node (node (node (lf 69253) (lf 217431) (lf 69253) (lf 69253)) (node (lf 31321313957) (lf 14182014557248) (lf 31321313957) (lf 31321313957)) (node (lf 27030030985) (lf 8597925945964564) (lf 27030030985) (lf 27030030985)) (lf 62772907)) (node (node (lf 27017945737) (lf 53560908) (lf 27017945737) (lf 27017945737)) (node (lf 32123997839) (lf 58552376) (lf 32123997839) (lf 32123997839)) (node (lf 8389164252630158) (lf 31182082086) (lf 8389164252630158) (lf 8389164252630158)) (lf 17343765097)) (node (node (lf 27955371144) (lf 8948395816800280) (lf 27955371144) (lf 27955371144)) (node (lf 8739122713) (lf 31979527176) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 31726819396) (lf 114327) (lf 114327)) (lf 17625267687640)) (node (node (lf 5155429569463331854) (lf 25813876776) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25683648159) (lf 16245742149644) (lf 25683648159) (lf 25683648159)) (node (lf 30724709) (lf 8601229849581628) (lf 30724709) (lf 30724709)) (lf 211225))) (node (node (node (lf 3412485) (lf 209263) (lf 3412485) (lf 3412485)) (node (lf 45438603) (lf 34143796296) (lf 45438603) (lf 45438603)) (node (lf 104011) (lf 9018903611069476) (lf 104011) (lf 104011)) (lf 32408721069)) (node (node (lf 10339228171) (lf 66684542) (lf 10339228171) (lf 10339228171)) (node (lf 30700083) (lf 15349186064434) (lf 30700083) (lf 30700083)) (node (lf 32401366729) (lf 24740655146) (lf 32401366729) (lf 32401366729)) (lf 32408720081)) (node (node (lf 55915157) (lf 8950594840072216) (lf 55915157) (lf 55915157)) (node (lf 50166443) (lf 9020686559381512) (lf 50166443) (lf 50166443)) (node (lf 47643) (lf 34422194286) (lf 47643) (lf 47643)) (lf 17346910781)) (node (node (lf 87715) (lf 26888671276) (lf 87715) (lf 87715)) (node (lf 34544646841) (lf 31712663566) (lf 34544646841) (lf 34544646841)) (node (lf 8601235784829092) (lf 9023445002147920) (lf 8601235784829092) (lf 8601235784829092)) (lf 203051))) (node (node (node (lf 69127) (lf 217469) (lf 69127) (lf 69127)) (node (lf 10562741395018788) (lf 34154282096) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 5984586550283110412) (lf 9019453366887460) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 14926257711)) (node (node (lf 27821153931) (lf 22586347536) (lf 27821153931) (lf 27821153931)) (node (lf 30689813) (lf 16795921606716) (lf 30689813) (lf 30689813)) (node (lf 124627) (lf 26353371186) (lf 124627) (lf 124627)) (lf 32828019)) (node (node (lf 48053911) (lf 23126890526) (lf 48053911) (lf 48053911)) (node (lf 32799277) (lf 17614231324684) (lf 32799277) (lf 32799277)) (node (lf 24422989) (lf 9023440975616050) (lf 24422989) (lf 24422989)) (lf 34560931567)) (node (node (lf 13838868007) (lf 8950048037044270) (lf 13838868007) (lf 13838868007)) (node (lf 5840189336398889988) (lf 22050523156) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 15194165801) (lf 217399))) (node (node (node (lf 9804456457) (lf 44123688) (lf 9804456457) (lf 9804456457)) (node (lf 8468057615) (lf 14525353983012) (lf 8468057615) (lf 8468057615)) (node (lf 6020121941324106766) (lf 9020278000614436) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32139746991)) (node (node (lf 7259957204161670) (lf 28491950096) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 33201943223) (lf 19899885576) (lf 33201943223) (lf 33201943223)) (node (lf 45639) (lf 25550683196) (lf 45639) (lf 45639)) (lf 67497717)) (node (node (lf 14863981684872) (lf 28495620126) (lf 14863981684872) (lf 14863981684872)) (node (lf 50691767) (lf 61921292) (lf 50691767) (lf 50691767)) (node (lf 120549) (lf 9021517635559480) (lf 120549) (lf 120549)) (lf 34560663744)) (node (node (lf 5513169417) (lf 27428165686) (lf 5513169417) (lf 5513169417)) (node (lf 54366919) (lf 26345506836) (lf 54366919) (lf 54366919)) (lf 61197001) (lf 211277)))) (node (node (node (node (lf 99973) (lf 220075) (lf 99973) (lf 99973)) (node (lf 15967659052196) (lf 14594331420736) (lf 15967659052196) (lf 15967659052196)) (node (lf 31327621829) (lf 9023436949084180) (lf 31327621829) (lf 31327621829)) (lf 121453)) (node (node (lf 7047339141565572) (lf 27431598156) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16378768215182) (lf 58555454) (lf 16378768215182) (lf 16378768215182)) (node (lf 15187877453) (lf 8316178505166886) (lf 15187877453) (lf 15187877453)) (lf 6633810031209926736)) (node (node (lf 54600328) (lf 7189589516114968) (lf 54600328) (lf 54600328)) (node (lf 14963225) (lf 8315762161771528) (lf 14963225) (lf 14963225)) (node (lf 8670640303869078) (lf 31193092176) (lf 8670640303869078) (lf 8670640303869078)) (lf 17625264533688)) (node (node (lf 29846224526) (lf 26887622696) (lf 29846224526) (lf 29846224526)) (node (lf 8950050333482142) (lf 19901458446) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 30722629) (lf 8390123883911230) (lf 30722629) (lf 30722629)) (lf 210207))) (node (node (node (lf 5511685) (lf 218023) (lf 5511685) (lf 5511685)) (node (lf 8245123388097674) (lf 32265789516) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 53843595) (lf 25544391716) (lf 53843595) (lf 53843595)) (lf 31869737645)) (node (node (lf 4830535838627795972) (lf 7469551592681488) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 13388309) (lf 16797529598002) (lf 13388309) (lf 13388309)) (node (lf 28105347729) (lf 27961892906) (lf 28105347729) (lf 28105347729)) (lf 16593399697616)) (node (node (lf 77335) (lf 28494047256) (lf 77335) (lf 77335)) (node (lf 65895083) (lf 8601222870259720) (lf 65895083) (lf 65895083)) (node (lf 6237280849675981850) (lf 8386548860481586) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 6849983639570143292)) (node (node (lf 5263725831013024772) (lf 8458840945240108) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34410429628) (lf 6627325411094542) (lf 34410429628) (lf 34410429628)) (node (lf 29150759) (lf 9023998516062316) (lf 29150759) (lf 29150759)) (lf 215343))) (node (node (node (lf 37556871) (lf 211867) (lf 37556871) (lf 37556871)) (node (lf 25278370980) (lf 108044) (lf 25278370980) (lf 25278370980)) (node (lf 29717011141) (lf 7331015810904100) (lf 29717011141) (lf 29717011141)) (lf 6597710796861000750)) (node (node (lf 23529857679) (lf 7048850952969232) (lf 23529857679) (lf 23529857679)) (node (lf 7664854567) (lf 17624990548084) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523140) (lf 31990537266) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 64342741)) (node (node (lf 6564361) (lf 8948808938970142) (lf 6564361) (lf 6564361)) (node (lf 50690733) (lf 13079533868044) (lf 50690733) (lf 50690733)) (node (lf 113365) (lf 8175718309591096) (lf 113365) (lf 113365)) (lf 9024756340341950)) (node (node (lf 31050257063) (lf 28499814446) (lf 31050257063) (lf 31050257063)) (node (lf 27567426181) (lf 6907426805663764) (lf 27567426181) (lf 27567426181)) (lf 12673603213496360) (lf 211265))) (node (node (node (lf 4758337233296296964) (lf 51206188) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10629947297647630) (lf 15352403632164) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 32132931275) (lf 9021514951204900) (lf 32132931275) (lf 32132931275)) (lf 8953355324476622)) (node (node (lf 74257) (lf 16512034332688) (lf 74257) (lf 74257)) (node (lf 25683644055) (lf 9018487536109576) (lf 25683644055) (lf 25683644055)) (node (lf 60951) (lf 31724722236) (lf 60951) (lf 60951)) (lf 67497657)) (node (node (lf 14868143220872) (lf 16513913380894) (lf 14868143220872) (lf 14868143220872)) (node (lf 25954184879) (lf 14317562913804) (lf 25954184879) (lf 25954184879)) (node (lf 120551) (lf 8598068753628220) (lf 120551) (lf 120551)) (lf 203659)) (node (node (lf 14103629321) (lf 47773750) (lf 14103629321) (lf 14103629321)) (node (lf 54365831) (lf 31982672916) (lf 54365831) (lf 54365831)) (lf 32407655081) (lf 213327)))) (node (node (node (node (lf 99975) (lf 199017) (lf 99975) (lf 99975)) (node (lf 15967659051144) (lf 16518476783680) (lf 15967659051144) (lf 15967659051144)) (node (lf 31329723081) (lf 6696460157996068) (lf 31329723081) (lf 31329723081)) (lf 16806894125)) (node (node (lf 7048439728771716) (lf 55674452) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 30174771) (lf 60931688) (lf 30174771) (lf 30174771)) (node (lf 15187877393) (lf 8597928361883686) (lf 15187877393) (lf 15187877393)) (lf 12956660217204816)) (node (node (lf 47000211) (lf 24467500056) (lf 47000211) (lf 47000211)) (node (lf 24878338713) (lf 7331286930716680) (lf 24878338713) (lf 24878338713)) (node (lf 23368217) (lf 34414329936) (lf 23368217) (lf 23368217)) (lf 66975475)) (node (node (lf 17055249) (lf 27692932136) (lf 17055249) (lf 17055249)) (node (lf 33849919) (lf 8314800894396430) (lf 33849919) (lf 33849919)) (node (lf 61196997) (lf 8317831799152708) (lf 61196997) (lf 61196997)) (lf 207141))) (node (node (node (lf 18106885) (lf 203659) (lf 18106885) (lf 18106885)) (node (lf 14641550885) (lf 32266313806) (lf 14641550885) (lf 14641550885)) (node (lf 8247326714725514) (lf 31718430756) (lf 8247326714725514) (lf 8247326714725514)) (lf 16524545464492)) (node (node (lf 73231) (lf 21244165136) (lf 73231) (lf 73231)) (node (lf 16019989) (lf 14525359225912) (lf 16019989) (lf 16019989)) (node (lf 14390073069712) (lf 34404368426) (lf 14390073069712) (lf 14390073069712)) (lf 124531)) (node (node (lf 14429703) (lf 34131213336) (lf 14429703) (lf 14429703)) (node (lf 33604335794) (lf 12938336279564) (lf 33604335794) (lf 33604335794)) (node (lf 128733) (lf 7331292567861298) (lf 128733) (lf 128733)) (lf 6849983638762731580)) (node (node (lf 11842341913732) (lf 6767929756511278) (lf 11842341913732) (lf 11842341913732)) (node (lf 101059) (lf 8175712672446478) (lf 101059) (lf 101059)) (lf 61197991) (lf 212277))) (node (node (node (lf 39657095) (lf 219519) (lf 39657095) (lf 39657095)) (node (lf 16243074880676) (lf 16247764342798) (lf 16243074880676) (lf 16243074880676)) (node (lf 8318658068976836) (lf 9019865683750948) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288819943)) (node (node (lf 27824823947) (lf 25807585296) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984091158) (lf 12250333583368) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32940337861) (lf 25549634616) (lf 32940337861) (lf 32940337861)) (lf 130807)) (node (node (lf 20574972553) (lf 25811255326) (lf 20574972553) (lf 20574972553)) (node (lf 17062723127) (lf 17615036634124) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 9020143246014520) (lf 48671) (lf 48671)) (lf 131713)) (node (node (lf 31052357287) (lf 16516060864558) (lf 31052357287) (lf 31052357287)) (node (lf 8036632798268098) (lf 9018489146722324) (lf 8036632798268098) (lf 8036632798268098)) (lf 32407670473) (lf 222127))) (node (node (node (lf 22722974343) (lf 51207214) (lf 22722974343) (lf 22722974343)) (node (lf 25681548967) (lf 17620549042212) (lf 25681548967) (lf 25681548967)) (node (lf 32132931215) (lf 9023988852385828) (lf 32132931215) (lf 32132931215)) (lf 8953355323415726)) (node (node (lf 4464137) (lf 21246262296) (lf 4464137) (lf 4464137)) (node (lf 8668024526163094) (lf 23926432776) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111303) (lf 26356516926) (lf 111303) (lf 111303)) (lf 67496633)) (node (node (lf 96404) (lf 23397948456) (lf 96404) (lf 96404)) (node (lf 34276212399) (lf 16792278822924) (lf 34276212399) (lf 34276212399)) (node (lf 124651) (lf 8387374836385852) (lf 124651) (lf 124651)) (lf 198921)) (node (node (lf 14107824649) (lf 13769697693760) (lf 14107824649) (lf 14107824649)) (node (lf 10890808841) (lf 6626913899537428) (lf 10890808841) (lf 10890808841)) (lf 28628523) (lf 211285)))) (node (node (node (node (lf 83603) (lf 209257) (lf 83603) (lf 83603)) (node (lf 5372023466279846922) (lf 27701320776) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177095005538440) (lf 6626366291203108) (lf 8177095005538440) (lf 8177095005538440)) (lf 6561611630829422668)) (node (node (lf 44899979) (lf 63014512) (lf 44899979) (lf 44899979)) (node (lf 16654588003474) (lf 64077428) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187874321) (lf 8598065800838182) (lf 15187874321) (lf 15187874321)) (lf 32409246417)) (node (node (lf 22295061) (lf 13214573166616) (lf 22295061) (lf 22295061)) (node (lf 50688665) (lf 9020136803563528) (lf 50688665) (lf 50688665)) (node (lf 111305) (lf 32005741676) (lf 111305) (lf 111305)) (lf 128747)) (node (node (lf 22051) (lf 34135407656) (lf 22051) (lf 22051)) (node (lf 11267803901884472) (lf 24733315086) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 62245541) (lf 9023443391535172) (lf 62245541) (lf 62245541)) (lf 207143))) (node (node (node (lf 43330181) (lf 211325) (lf 43330181) (lf 43330181)) (node (lf 8199096845) (lf 55638100) (lf 8199096845) (lf 8199096845)) (node (lf 10891856397) (lf 6626916047021092) (lf 10891856397) (lf 10891856397)) (lf 17075330639)) (node (node (lf 10615537167) (lf 7048438636105744) (lf 10615537167) (lf 10615537167)) (node (lf 30700053) (lf 16797531170872) (lf 30700053) (lf 30700053)) (node (lf 43603) (lf 8317828309491754) (lf 43603) (lf 43603)) (lf 64874163)) (node (node (lf 48050839) (lf 7470652983365662) (lf 48050839) (lf 48050839)) (node (lf 96829) (lf 12941289080844) (lf 96829) (lf 96829)) (node (lf 128723) (lf 8598479728314418) (lf 128723) (lf 128723)) (lf 6886012574026480702)) (node (node (lf 15691169481860) (lf 7472304398303278) (lf 15691169481860) (lf 15691169481860)) (node (lf 11428729413) (lf 8316587600804878) (lf 11428729413) (lf 11428729413)) (lf 64868007) (lf 220469))) (node (node (node (lf 52252295) (lf 51195928) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 14523743364132) (lf 6319525391) (lf 6319525391)) (node (lf 16247378252996) (lf 8597928093448228) (lf 16247378252996) (lf 16247378252996)) (lf 34288819887)) (node (node (lf 27829018247) (lf 26881331216) (lf 27829018247) (lf 27829018247)) (node (lf 24878343831) (lf 17610473216008) (lf 24878343831) (lf 24878343831)) (node (lf 7755433910044820) (lf 31723673656) (lf 7755433910044820) (lf 7755433910044820)) (lf 64874167)) (node (node (lf 29165431433) (lf 27421874206) (lf 29165431433) (lf 29165431433)) (node (lf 8470158879) (lf 49839116) (lf 8470158879) (lf 8470158879)) (node (lf 52837) (lf 9020280684969016) (lf 52837) (lf 52837)) (lf 17346912833)) (node (node (lf 8104935117636742) (lf 25817546806) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8036632797480068) (lf 8315214016566292) (lf 8036632797480068) (lf 8036632797480068)) (lf 31333388969) (lf 209221))) (node (node (node (lf 22720877189) (lf 50415168) (lf 22720877189) (lf 22720877189)) (node (lf 32128196267) (lf 58545194) (lf 32128196267) (lf 32128196267)) (node (lf 32132402831) (lf 25276479526) (lf 32132402831) (lf 32132402831)) (lf 17343766125)) (node (node (lf 21242381) (lf 6766964731039768) (lf 21242381) (lf 21242381)) (node (lf 17068599) (lf 26342361096) (lf 17068599) (lf 17068599)) (node (lf 126675) (lf 32798992446) (lf 126675) (lf 126675)) (lf 67490521)) (node (node (lf 57768084) (lf 8949360036965416) (lf 57768084) (lf 57768084)) (node (lf 66944695) (lf 16792815695884) (lf 66944695) (lf 66944695)) (node (lf 124579) (lf 8388199470112828) (lf 124579) (lf 124579)) (lf 199949)) (node (node (lf 24874667657) (lf 8950875086690368) (lf 24874667657) (lf 24874667657)) (node (lf 14114132489) (lf 8597651068055572) (lf 14114132489) (lf 14114132489)) (lf 62248651) (lf 218453))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc5e1f1f389522115e1b01c8126785c0260965e1321588b9783cbd63835e0b0679e071c0831f2ae831d0c6cab60a387160c65e032a782560bc5dff28682d177ecab21f38a1d77dc57e1639891746caba74648172058a1d410c6fa0a385e93eed0423ee5df33ff9091200cff2200419306181920115def259810e0b38a162115deb3ea873d779d09a1cf5de309d810e0b35ddf2469351776cdb618d8e1d775cfda3f049a325f89a13b8cdae385400b002901a3b85dd32c98b05725cab67255dcf28582cd3ffd01e3ff4fdb4278fd9744c34e7445dcb1b09dad771dd0e4145dc33839d4a73049d727589d216c49bb26189b93cdc9863cd479b1e688b5416d05e4165dbf27d8a1a3855dbb36c8baa3835cab1c28ab672a5db72ae9ca976ccaba0c64cef64383ee33b4f6b3eb8f6976bc38616c5dab42a8f634178f61769d0823e85da32ae828e0c85d9f2158a85179c81228745e31788a1a1795d9b093827e28e82d1765ca6e19b5cdf2ae9cdd725c6fe7255d9323b81d1736ca627365d8f03e80e20115bc72619bc5762c97e1df899d761ce2a73e4f834278f8173fca9e73f5d833329d7d401d09e40189e175fcdba3708b056f0c9866f04fab3eb8fa975ed0aa3f8d05e3f85d77284884174dcaba74d5d1f2aa86ca7475d731b39d6f1a5875175ac98e2a15d6706a8045758c2767565d5f255890d756caba1b58319755c5ae3e2d0723e25d5336c8daa2c15cb709180453c3c9e23c3909e401509b72d90991bccab61bc8319753ce3238b8b05752c98e38b8d856f5c9866f544cb13299e1751cab638d870a3aa49c326189c126ec79626e5d432a8894a21588b174fcb263195d3b26189b974dc70a0c6412f2ad871a32f8ea504ac12a003812d730cbc27305c2f2d88b2670b5d333328cd62c15d2f25f823e2695d2b18f8765749cca232b8b05748ca460b45d1f3208e7d1b8caba1b89cd972fca4672f5baf0a29bad746c1860c54f973eb8f9572cc68672c5d1728f8bd63875d13300845d743d09e4265d0b2aa8da61ab8e79741caba0c6866e0a0828e14f5d0308e82ed73fc24e0bd5cfb2aa8da61b18e7973dcbd63595cf336986ae7355cef09282420115ceb1f38845420d0864204ff73fd8e6241c9089739c80a3fccff24218fc5738d0723fd5cdf1be9cdb0a38319735caaa38a8eb672c8e7a734d08242190a1733cff24218f11732ce3636b8ab63b186da3a75cc709d82d1730cdae2ad8baa2c18e323288e9972fc27e0b45cbb2618d9e3018b053c8d01e3c85cb74278f9d72cceb672bce2a3985cab09d8319729c86a2a15ca328d8e150d7c06e0d75c9f28c8a9e26f4f372a6879626f4eef0368f3641d8eed726cc0e3385c9738d8dc63a75c2b0d28b8270a5c6f0d29c961758a1e2e09c6d725c34a0ed9b9b36c9b99724caf62b780a60ee4f174078f15723c4623195c832db9c81722cb3631c5bcb2de8c0e6f283c1721caee3195c8302c83c16e1c27e6e15c7f2918dae3865c7b07180ae2875c772d88ce171cca3e2f88e1971bc0be0ee5c6b0969c672a782f9718c76a2218791717c35235e853d716c352360853d715cb263185c536fe8f25713ca6a0be5c4b0d48ad214f5c472b48aee31c5c432d98b0570fc7d6011478f1da899a1e35c3b0d4802614f5c3733d8c6170cca322875c2f34d8be570ac0be0ef5b9b2e08a1d41bc0826e64e231a684a9384ce1227c8e2140dd06e40d5c272fd8c653bfd07a3bf5c231b98ce13b4ced20025c1f13c80b21178ade0f04edb3b68009706cb3e3195c170c481c5410d06e4105b6b0d19b693c6c8aa2268a853baceea3c65c132a088b90dec3462cc8379703cb3e702c3460de47bf1db87bd701c0be2875c0302c83b96ffcb460dcc3460dc5bfb41d8f356fdc3460218b4a0de4ed73b58f356fcc77202d88fe2dd87e56fbcc626facbfa2ff8a856f9c2ea2a14ed73b5902e2e54f4b3ce907a3d2437f0d1837d6f8c76e0218b4a1ed5bdf1db80862d287b96f6c3462cc83716f5ca9e2724f4741d8f456f4cc0231a5bcf28e82d96f2c02211748c327d85f122dc8c229a88b5411c85e22e4f07411901a3c15bc728c9bc32a789c1409cf023cad06e3ee436f0d1836d3c7c3460218b4a0dd4edf41b8f2931dcede4098ac531bcc6e2b38c75075d09e3c741d307480220755bbf0258b5a0e444c757a95fa131960d6eec9ea2799bb70518a856ecc1422a14fcb4178fc96ebc1920c55b932ac9b916eac4f66e9cc0e3394c13304845d6e8c6766e7ce3e38e8b05212c7d21f583c120fc84a27b883d6e6c76e26d8b421ef5b970d18b4a0df4c073028c062a14ba729082d92e8d0863fc4abf2e98abe2e84fe721989113b9cee63f949432ac87ce21589422415b931f3890d6e3ce363a85b8b21588ad33bd5e257c83da5814ceb33b8ade33a5b8718d9b8329182d96dfc45e30482df3058a850b2c2de27d82c96dec2820c85b7714383c16dcc26608f82a96dbcaf62b39b6b01f837d6d9c22e14f5b630cd835d) (ReplayFast.packedGroup 6 0x821d6d611a99696a1db566a185626374edf3b78f01820cc3a399607f81fa082654847e5a56083119846a5ae607f616967a11c983981ec22a0a55e170039e1581dc07e81ccb460df606f49b92da0c991d981ac01200c8259819c4fe356606302087bd2daca8e2694b672da8b66287605f28a8a264926053499a0524b4605b119996d815d22e4a883264694f973e59001814c326474604f08b8259812c77e268604777c9cad810cd7e6d9603f35e9b6580ec66e304866980dc0121176033111867180bcaa20be602b1148b05809cf9642c4f7b3ff8f79755cda675590a5808c7ce2538845727c11618b827e2e947a31e88256727601f32f8ea5806ca3e2f58835805c962084601314d8da1803c012047600b1b787557a7ca267a760073208e81800c13e011504b04f90497ffc9066e95ffb30384f61175c1b3009c197fdccbe6e35ff33b29d157fbccba2405feb2d89d4d7f9ca1a0c85fe37538e997f7c39a1075fdb2cd9fd72fd8b057f4c39a10a5fcf3b18ee17ebcdc63349fad7f2ce3619b5fc72a882fd7f0c50e3395fbf40987897eecbe23875fb711686717eccaa22a15faf1b99d4e3a74fbf3ef8f317eacbda3845fa73348cc62c15fa32ce87b57e7c1ae0c55e9b1f98a1d223c99e7a6888d7e6cb421eb5f9721788bd7e4c27a0485f8f0939e757e2ce363aa5f871f389017e0c27e0b65f7f1409ba57dec10e0b25f7725888b97dccdaa3615f6f27c8a1a0b35f6b291864277f9f597d9cb421ee5f6338d8e997d7c7c67985f5b2918bda1908e1d7d5c19a0115f532f686423845f4f2a89d422159f4b1ee8b3a22e5f4706a81b60114faf02c8fad6e2c9466e25f433b08dae3875f3f1fc87fa5805f3b190810a0b25f3709d9d1a6eb9ced7cccdae3a65f2f14d8d857cacda639e5f272f48b057c8cb4a1ef5f1f09d83157c6ca1a0b65f1709d82d97c4db9e2a15e3b09e9e397c3c7ce25c5f0b2848911739c77e2a39ce62685f0709986060aa5f0377c8e597bfc1ba0c55efb2869db17bdc0820bc5e6f2a4823e79b5ef32a088bd7bbc3a63728b857bacdb63875ee701e811d7b8c09e0475edf1c29edb38d8e9d7a5ce367a55ed73208e7d7b4c8427b3ca123875ecb2948e757b1c86232989013fcc072047480b2028ff22674f273b48f257b0cc0623e886d7afc7ce2415ebb21788b17adc7c6233500f2e5900e40c5eb301e87b17abcb363195eab2168a856ddc2926dd5cb708780e603f9cb57a9c1120875cb72158aa275088ba08582f2314818e72d87b97a8c11228f8be278748cb75e88c97a7c77e268888a7a6cfd63fe5e973a688de2a15e932359d7a39f48032a3877e20089a1418cee64185e8f0a0804539ece2a39e5e8b30a8d29797de5e2105e872d087b57a0c8562405e7f32188d579ecb166d85e772a782f179cc28208d5e6f36589a579acc063395e670028ac56e5c0866e55e6321488c9797ca123865e5b2948e65795c0821ed5e5332086c23a05e4f2258a85792ce2a7475e472cb87ad77dcdb63865def1f38835772c12601c807a2715d5f01c807a26f5cc30a49cbb02a8a1d718c7a674e5c1f3778a1d6f2cb362ce8e0e6efca1220d5b7f01f89c56ddc2860115b7322288ca3f68fcd427cd9a72e50870d39b7d41eca4277b50773699dc941ccec2730506b0c99239419ca2a6dc505f1629df5413cab2757435f2c8835d412c34e707503f2c69c6140ac34e6f2501f0f79bbd3ebc34a6dd43930ce839110fc33e10f44430cf84411e2c76a1e247931da8791233caa623349a725f89a5267c97e26749ab25f89a939ecaaa39e430f2ab830d39fcaaa39f4e772aa8e753a1caaa3a148db2a988d9235caa623548cb2a988c9234caa62344f7f3eb8f7d297d01e29750134079011403d07a4034edb41e8ed93edd07a3ed4fd74178fd53d4d05e3d44d7341c8d71402d0724024f7341c8f71405d0864054fd34218fd13dbd0863db4f574278f553e6cf9a413501b3e6903d3efcf9a3ef4ef74068ef53b4d0763b4502341d904935cd06a35c50174198d712b1d02a2b1500f4088ac5297d01629749e340389e1402d00a278501340489e1790cb5a0e5c33a0e549bb28c8a9a26e4e832aa8e81776ca467765de32909de172fc63672f5c9f2619c9d720c34a7205c030d29c016ebcaba6eb484b0d288496eacb7a6ea4c130d38c116e3cab66e34fe72ac8fe51ebc76e1eb47bb1db87b9361c98e361423726482350ddc3460dd43bf0d283bd0f0c34a0f043bb0d283b90edc34a0ed43b30d283b1272c98627249bf26189bd271c986271486f1dd886d1ecc76e1ec47b71db87b5241cab224147e71dc87e5117c34e117490b2ac8909240cab2240490f2ac890d244cab22444eab2ad8ea93a6cab63a64ea32ad8ea114fc35214f5b670d49b650c5caba0c54e9f2ad8e9d3a9cab63a95e3f1be9da1752cdba7525b7b2ae9b7978ec04673b82720b35e37043821d78cca3e2f58e1978bc23a0bc5e2b257821d0c8caba0c85e271f48a1d788caa2)) (q (ReplayFast.packedGroup 6 0x5b990e26a650e71db9a6e2be8ad636890e6447857266150e7156854243951531db9af25bf90e26c3511f1db9a7e5b890e26a250e71db9a6e2be8ad63689ad26b096ee438d0e2221911d435d0d6439911e30c9151555dad2639856a6c354e355594e215895998bbc10a2f962eb1db87762a8896222c4ff73658ff6269511b28da12d438e2e64458c2a44f50d74358c2a30e90e1435d11a30b90d58b9caa28b562e31b6875169bca9e69b62df2bc8ad63188aa2319a2db1a782f98b5c76e1dd88bd8b4c95e22c62cf5fc97fe15197a98b2cce224462c705b80c608262c32f684298afc35659f8482119488f24d888d8aec63a1d95a6f28e9a6d8adc9568ac507b29090798acc7761dc9fed8abc01e00b81268aac966046597765d960661a83ce643601b1db877280662a728da2a32a789bd8a6ca3626f5a73291898a1dc8db609f8a1d697cb068a691063af914562ec32a43158a736d8ea5621d88662e98a61549aa562ec54615098b9621d886697856a69c629b8a68b058a7c6d21d7629b4518eb2732914d8a5c18e21989058a4cec27cc628f8618c622fe8e997c0ca927c089a57a2c93a7a25def2539ded8a2cc7a2e28d598a1c39a1bd85f18a0c9b61ee5f273ad9d0939bc7067b64e5f2ee9f25292ce5e2928e6d89fcc2e34a619f04f8c0e867627b3ab876549ed31649e86c64bd627746b93f224d93e589cccb632a8b0589bc00e00481d989ac3520d38675899cd862c1501f0ce901d898c0a6046625f28389ea0b3625b2b7845d895cf322e555030ca928d529d50211a94a5894c32a484624f3528e19892c5c6891cb6e0ed624352894ba11f951588fd0d24339d8d88ecbda3b362372cc841201d837588ac40688a5023408902d88ccef63cb552f2de83bd525d4ba52583ea54b622f2db83bd543c0a6027851d53dd50e52e83ca53d622b2dba22702983bd888d38a50d8c9a503621f2de83b5886c0b20ec53b34ec8eb24e8536f1ae86c64db62173ad93a9884c07204861fb2dba1f9881d4ba54383ca0f883c616a94f68819495883c0a60ee620b02983b1881c0a654acb6e0ee52ff52e952e0f494f54a2d52a354954549dd2764a286be4bf52771b286c249d55371fa896952ad53652a951d880cede05561ff2ad8ecd87ec3ba00b8b05872c4f287261e3025a1e152ac4b613684d252aa1ca53d61f72de83b987cceba3af949187bcab22aea1eb02781d9879cb622ac8ab62fd8d3633761e32d78391877ccf686161db2e6901a3d061d702781c9874d282481832646361cf2de9c01872cab22ae813e871c0b207645ab16a950d870ca4638749df15b857662f45ab54b83e652e45a716a89de16961bf0fa95f186eca3e291812586dc2ae81e61b304f84f211761af019878a40981597f0cbf62de8d3e23b9fc186ac0626d861a76f887b601e842d868c8226f8619f140845d5fae19e5fa858261e619f15585525e5619b1baa091865cc9a39f61932868e9a3a78b7a14285de0f0618f15d854a614618b247892650e61872fd8c61860c0a20ab969922bccb21f689011e9ca9a215894631487a622b617f20a8b2e01e87b9797ca3e797507b043907a0b38bc628587be20e488f289888d85ecb262cd8e0d85dd6ba6168486677617301e8b2e20a87b5856cc022cf849231a5a83124a15169bc24e26f597765d83ea0f495e165de15a575584b61d847e5b6583f61c847e5b556fb67696ca11f98695aaccba25b8d695a6c072049567f5aa96fa5a6846e59f56fb11e983d5aad6fa62d846a65d4467119847211f9849119d6aa11996895b7da6e5b7848a6a0616f0f4985985ac4f60ed583f121983d859d9a6672854e152854669497e681d9875858d0023df8595857c5626085abf6af854663345a364385a267d615b0f798255fce15a5fc988a15f97915fcc57a15d97f1856da625fa858e61e61575ac846a61461532cf83713ebcb7a3eb614f20d841620e60232f7a02106ec1ba06b8045852cd6a23b8d59851c34a0d18421850c07e02189bd84fcae62bc8ce584ecace33961370f08dc22de8ea984cc0fe087612f2a79d3984accba849c95635961232a7a089847c0721085d678329e7676c831e095828a759611b29b8671845c39e2e161132599be1843c7ce23b8845842db9a0f061076de8322285828a241a103219804583fca160c84f3728c8f3583ecbfe21b60f71178c0e3008d610c0ca9e0958301232cc9a1f188522328e85064e0ca06460f357a829e5ee60ef2c98421064c1920c760eb75f8ea5839c18a0658045838c0fe0398045837dd4e760ce9e7608ea1836c6961d760d704482193ccd01a3cc60d30f08421833c9f62858841714cb166d89c520e460cb0a09db1831c55a16b60c33ef878982fc96608760bb0a09d5982dc44612a60b312197d982bcb9a036a0ab3bd9039829c85223460a30d99d7d827c44619a609b2a08ea17a3c28a7a360971b586921d76093067831d823c86e2a1608b1a582f5223ca8e1df888d3dec9a63de8591) (ReplayFast.packedGroup 6 0x3129d69952c1721b28c82139654731e8d29950cfb640c653f2ac88ae75a5a8b2a088ba2568a826a282fd75acb066e79d691b9cdc61b98ea57fbc8562519fed08dc53208d653b839820994dc18a73b65330d698ad94bc24e0b2652b7529d257c6c9f27c64ea33a88e9d949cb3a1ef49cb0db9bf609589c990fc39a90f65231df925d6a2c8be3e6c0826a249c33e68f4126fc9be7a189c1947c07e0db5f4f2529f4d946c9520766517371899208b9dfa93f4293082821e05b891623340c303a829203065130d4834e19a650f01fa379942c32a49265070698cc2413650331684b17c4cab221587a71e988ae7c464ff37186fe7e285f66ea867993ec7c6246880593dc0b20ef5daf09a86be76b64f32ce8b3674e506305f8c8641864ef2ce8c6593acade31964e71a5a02d938ca923fd64df1b98761936d6b611e994d79fc7c679f64bb1a3a4b9914ca9291464d703f8209934c216087818a0278045933ca422578845932c9620875f4b7d288b1931c96222d64c3258821592fc85625288b992ecc2e29264b702c81c592cca123a65f5f2469f5d92bc32a49a64ab7858ff1929c9fa2a164a31e58a3270f80ea20e649f30b9a41926cc5a22e645f32fa45d418cd2e41888d5925c8e62876493336a45d923ca963998a52222648b2598d69921d6da58581e25d542d775782d5920c69a0bf647f37186fe7e2647b2ce87ad91dc69a0bb60831bda2fd633ca961a2a081605da7a605855e633490b330890991adbe291a87b591ccc1621b646f16f8a1d7fdc7067fd5c3f1dc9c3d91acb3a128632f1a2a32d919c93a8c764632ce8b2620d4ef33bf8ef1917cdc61c48ea9916cdc61c4a01d915cdc63a6645308f8ff56eddbb6421644f1ae86aa4f84eef40780963bb644b29b82fd911c6ba1ac93a9910c6b21aa937190fc6f6149643b247817e8c664373f88ff990cc32a48b632b32ea32990bc21e23b820990ae2524d264270ca9265908c32a49b641f6aa858262a57eb5fa9892695855e5fe641b6e683bd8f2caca8f264171dd886673b5c831069c8210b62cb2b987722bc87768b264134f886be4ea640f09f85f1902c09e07164071bba01d82fc10e82f520353c94b21579565457d202034915d900c822207842e7c8c0867c863ff1ec80820bb63fb1ec87ae6f8807a2cb842d8fdcd3e3a663f301f9c098fbc11210a63eb01fa3998f9c3b20ed80ba6e663e330c81525b347d71f596fd8f7c3460d3849d8f6d9aa15599858f5ce3619c63d32ce8bfe31863cf3008c618f2cade31863c701f82598f0c9f227d85e98efc7d603d88418eec17623363b702781198ecc9ea2a163af2b48aee31863ab326817a82963a71f588458e8c09e062a30d8e7dc5e19d639b2cf837d8e5c63a10a5f570639f558e4c1a6085638f11386718e2cc3a1a38a498e1c32646863836fd883d8dfc07e2b29c098decb46702637735482158cac9562425bc76f1a3298dcc7de244636f2a78a858dac326475636733081a624263632ac87ce5bf635f11185198d6c6da1d7635741f9d0e76163531a782ed8d3cc4e2c156ab5aa8d598d2c6da7b65de37cd9de18d1c1a20c55f0f2109f0e20f63430eb8b858cfcb3a81862971f3a2958cec1a6149633724289121f389798cccab638d9bb619c632f30e8a498cadbe22725f7728e9f75188c62275c632727c89f68a163231a682f9769c73e7698a498c7cc868c6906234a631b321a0a58c5c00e00481c58c4dd0e73e630f0918256011630b2219a058c1cbb22f29d4d8c0c70638da2ff1a6a031823c032264a08d8becc3234a5e3b69b8a3a7a19f750eac9f678e40c306583aa03062f75b5899a59c595b683847a65662f309c823577fc9f277f62df29b82f18b0c86605262830d4834a17b61fb67499e626697c9773c9ee77361bf672873267a61b786d87321ca99cd86dd9ae1c999a9030c7d60306193211883a2cb87bd85ad1ce0cb92cd840c93a24791c9835ce8275ea0a5812c62e0b65f770939bc17c9c70276c5ebf06989527af4dbb3718dba14f470f0a3870e76c5ec3259a0d57aeca8e8125e6f47b832e4585e5306580e60825e4b0d2a1f95b8ca6a5b85ce72899ce5200ca262005bcb2c99bc970cc63a8b0536f1b2936d6dcc3e686f5b0f3699e516b0c2820c549df15f89dd6a8ceb27924d732a89f75260c98235c5017260901541ac32e41a50671819065555cab65555a8b2d0a28169fce2a7c958e72dea16962dc0ba86458a3028a1b540fcaa27ae435f28a9e6d0cdc3360d7502b019903d360c4f640a4d7f35f8aee2b88ce63608ea9243c90e24287de8404ea33708dba7539d263a856ff2619c315bbca865b8c1427b0559b2149b71555c98a1dc8a4636b8a1d454daa25b988866a650e31a590e2447ceca1d950e31a5a02e438876e69b801e2b59c0a2be8da22bc8c6212c90d6439d556439857216198a1439daa26c3857a62d50e31a5876e69b8afa2b58da2010810a6e1876614f8eca0be8aa28b790e6454998a1539aa2))) (q (q (ReplayFast.packedGroup 6 0x24ac10a08248d71f1892a235678727589a57a4cc9a7a4555709d95559e0c6420b65dc336b9dc13faca4636b8ec241c8e0d3dacf6a3fa66372a7824e28ea6359dfc0c629182cd9decfee3f69f5d9ddcdae7b667733838e163978645826cdae7b75f0b8269f099dbcbe29d2676b3268e857f3c6ee18f8a467f367673668d9e74c67631df9a053fdca922898ff5302cc0a21b675f28f8e1d9d6caca2d88da2383675728f9df99d4caa28b65d2309c9d210eac3aa0b6674f2a89f360bc674b28f88459d1c8ee33a67432a8a321178c3520d285e19cfceb24ce65ff2c4a5fd99fce361c286715e0cb5e2fc84c299f4ed73b58391572d5ca1fe978183fc71a0708eaa2a0a0fe244623b728a23a386673b36d86362919dda3858b2a9754ba70458ba59cdcc8613a67337d184fa8325eff09e9efd9cbca96289877e2678ffa73882ee3f5908a19fa48d884c0a6884672b09282f19c9c71a76d672305081cd9c7d6d607d9611059d026059671b07b81e656a67171fea1ad9c4c27a72e670f0ef82b66e6670b221a1ad9c1c47a60e64eb2b2a4e99c0ca1e9bfc81202a87e59bed5c207d96699bdca361ee66f32899f01907cb622fd9a5d5feceb24e9505f5fe905e907587b1619879695c55a6225893624854e15e987d624d8921589a559bbc6ce6d9480b24d877e20261631a1861a08fa1620d763832598bd68e099759bac0e204382b67a666e729186427ee5e631979bb571be3e61749c6d39dcfda7439e622768e754d7cc3a30a935d9b8c27e17a66df1899d719b6caca2dba6d73688e199b4c60276b66cf1ba875d9b2c6ea1d45fcf3b18ea67f38e9e3878cd62ca9d4d7b5ce2a7b565870e69fde96184299b1c2767c966c327688d99afdeaa2c166bb02f83b941cd07238ba29171cc64271c66b77caa6b342c8faa9abc68617f873d9aac6fa76d66a709e80f22e955435468e925505fe77f98ea99a8cc522c1669f75789bd9a6cb2638452470a39db146ec6d2117518b508942a3ac9425457d15e46280d603291b9457d15e49166972cb87b99a4cade2f944432fb84419a3cc5a22d668b70a83be02e8a1d9a1d3e624a94059a0c2ba0bb56770088012046446759f8466122847659d6233016a232036667f0e4800610f64a325787a23cd879640f8246928a30d99eceb27a2667730aa31d7e4c2d27e482c9848c24e848580360085761579a65600d80215197f599cc3ce646666f4d28332466666b79b9239999d63e1fe9af5998c7d2210665f28f8979996c02600c81cd995c012995660b1b4a609995c13e96c623388c8335994c42e10780a60f0664f1c29eda6e38a1a8678321992dc0e12a836d1bcc2761bc664701d8379987da3a3429a2d926caa221589469265a77024804e07880d9698cb12407878a3ed8f39120c48298758bf5bb9fe5622d8be6229a7615a9a6162fe64662f85466aa6647150855262a66430b68a022838a8598fe58a558663b09282ed75ecfda7439d7998dddb60bd874273166330e184e998bc0220ee662b2918e15989e29a368405f0178155988c13605761775e5856662a448312096ce11fa175120c48212196b9987d86e59e848a85d661b6e69e99985c02e00a802600381be839896d984cda616c660f89c8d59982c6921d46607261a6058d8ddfa8d8a6072638da1801c6b680165f71a582f97b2cdc63aa5d7b23588d22769ec964ece8275e88d963dc6c20e199395ecc58216185525ec991680f98f53b6c5c697d414f1da8f3a3cf8fb63b68ef61e2814e03666030138b0a221a5ff1fe878997ec4928e665f714183f20ec57ff02b80b628782c228d9e155fed7fa5ff85865e565f318fa1c197bcdae3b09f5997aca92979cd96978cff62749cd5977cc1611765db09f8db618da28193bc0ae81e5c633678a36718631b247a3196f2ca3e6f25f2f36f9f2d8f4c89a8f45ebb2899eb972dc94a72d5e972ac9e9588fc10a88f48cb24688c9202ca262025d079449d05230c8c238748b393b88b1901cdae3b1a4057c2df0a3a965d735e8da17b3c9ee7b3600b18aa009974c66e19d84fa1c765cf85f807a1ee8b423865fc71a69fc5388cc5a1118e21972c35a52e65c718686064f065c31c19f8996fccbe8a465bb2d18da196dc63238665b312a9c0e12765af36c8e1d96acd9692e65a7010801e096531b08ba3c5462d18a0339319968cb326da659f0e78429966c64a17c65972cd8da1964ce5a15c8e65963ce2a399658b264898e14f658701da0711e6c95e1e665833b08dae3b88e0e95fcbda191657b3b09c957f4cbda7f465773788a1d95cce2a39f656f1158149184c61241d656b2528211959cbd620f55235488a85929c6ca865629738f8ca62ac8856251a4a67a04bc7254a2952ebcbc62eb645f38da45d958c9f617d4baf2eb8b05957c47265b655b22f88b62158975955d84e63a847a5a363f7354a3f58a1c62e8a165532d088bd953c85625188b91e9c9862ac885625187a5767cab27675b8b2ac885625188ae6e28c52) (ReplayFast.packedGroup 6 0x5d9a87a4415b5b3b2875d63dd76644186964498c7e326913e43b8eca8a7575b2be80422b9802e43d853e5d6576723290c6449976645186ba1db98f644b9a6ea1158f738a8eb62a48d968b39cb242f907e63d9d0e86590ed5d9d0c61db90f60ca832e42f90b669ba2e644b91165d991466adc686a0d58f736d86f669ca28618da83a55c48cb23298f6a1490bd63dc8ca42d83324419cca45386d6232912600e802e0c781ce6ad98f631f9b596adc6d67328af22b9a87a33758f71b5831e05b9cde732914e42d98f64379ab66d6d13e1a5a6cd6adcaf22be8b022b98ad624b9a5e75e905289f914563dcae600ba60aa19a35d232d1262bc8ae600b88ca4419d621b59cca1b8a19a42f914e43d90ee33c83c232686c263d90d218e86066ad48cb449a13ea1f8e722bc8ae67379e0a43d90ee33c8da61ab8c9a21c8e721c88af22b591463ad8e2a232910a806913e3188ece6d6687f8b9911584fd14e782a13da1ececa83668771b49d6da1ccdae3b09f61a1bca3e20d686b28f8841a19c63a0ef66cf3b2a6cda18cdae3b08e6da17ca9a8a6685b36b8e6d84fcdaea15a13e751685736b8ec27b762e72bc8ad68baa2e69d08c657ecce362ad87762629fb1a14c03a00b9f1e9b181cda13c53e19e684b0e198f1a11c32a42f668f4359a45660d8ea5c5846a66062d3258a68d85dc6a276d5da31c59da162ac6e24f6575b0f097595fcd8aa5fc854e158a1758afc76e1dd8aa28b457672a591455d6d75a5d9859e5cd44678af8465655d956617587b622a84661e9891a11d88a15c9891a10ceca7d6683f0cb90b5a0ec61643468373659cf1a0cc60a1cf682f0738315806c9668065fd318c9fd18b3ca2a1a1a45162ad7f28b3854a15798a9a0ac412991682708e9cbd29fca7e29d8a1d2d9ca622998b65a08c10208759575af846a655681f300a1b1a06c69619a54135048c864e368170d69855a04cad62bc8c618d3cc568d3680f6fa9d3d775cb4697552eb102a379486cc6e2fd8c662b28b3a7508ce547dca267339eb93f0e37a38348cf1f1877e214a4fa77588cd2a9caa647d80ce4ba4aa703280d248649e33b29d290a4caa61f1897e1df90062788fc23f8829180ee03a1178aee14f680b35f853d39dcc7e39d68072f68d69a00d0aa3f89f5d9ffc84620f879e70f67fb0f299b99fdcdb62f6863238767f325782159fbcdbe14d85e99f9c6267e060230418a3e80867e328d9bc19ecc1169e067af1c6a0919b0c1c27815b5b30a9b590a4e4fa0318291986e14281c58b762d9c07701a61997fc73a66a642b36d8a1d0b7c2de19e640725589017beca927be634b09e82d98cacdb22ea8e1d1b7c6de883616336c8daa3b960ab66d98660f299093b9cd6a7f68d65184c266184412f04ba7ae4d28ee63ab9feb1a5876504bc12e4d94a57016a5fd04bcee63ab8a56384812e2f6a7e57f3ca3638755030c9928d295cdae3b98eae2958aca2b88da228d8e1e2d89f61295dfce04be7e24b89502484861e04b93423aba7b236b8e367cc8e9e725870a31e8cba1a88a557f3d502484812e3b98eae732934a9ec8bda7d08a364d69fce725a6517f3cd8a0d5a1617beca2626955039f98a4604ba5ee4b893423b98eae7259346413838618098f922ec95e22e46ef36b9b8e7fa8e9d04bc12e3b98eae43690de1bb8cbe1d8cdae41ca1c11bbd0de436a7b24d28dae7f3412f3b98eae04ba7b24d286ee1d8412f04b95024a3412f3ab871a7be812d540e40690a4ee73aba32a36b8e6e3b944bf63f974212f99513b9cee618d862a4d292128ca831a5404ee73b99341413cab6887a3e63d9ca7e7cc4ee78ca8dae82a92e217e8eae9fb86a28d29f621c2934a31ea7b232e8a574d1928e4d5838609a904e13a8f663d78f223b98f8a0c385b2295a6c19fbe32a9faceae9dd67e79eca7e373293499f7ca6e0be67db142a21d9f5c07209667d302087b18cae32a9eb93499f3c2ba41b88419f2c6d683647a72a687a58cad3664daa0aa3aba32a92cc6968a7632b18a934618f921209992e24d086123e18ba20d7935a2a7a5f5413c16e05c817e466935632ea32a4138a8292c67c70b082b228767c32539f85202ca8e2025ccf73382a99efc1d25d049cb6ff89c99eec32a4d267b34d98ebe4d860ab3aba0aa9eca77582ae7ae82a67b7326a7799ecc63a4d286429eb921218e934a1c295019ebd3663ad9369876c23e9de5ddf777934d82ac63a4d24b932c98d3631942a302487fa036a0aa2af40df9508b91014c2a201480dd1e3c3de2d687fa0168b1a698901e30ca1d901ac06a1e343970258b5a0f783953eec0a20ad811930fcfba30f4ed72d68ed59eac07a7e867a72bb8b363688a9e6fa4a132848e0d9e8cdaa14f679f9508abd26bdb6a81c8da298989ae850679b1fa811d9e5c10a9e0679330b9da5109c116109628709fa28578ede3a1ec5ed328f9ed17eeca3e36d86327ee4fbf3ef83359e3cff20bc677b9de9eb99e2de8e2876783291a7810a4c7c62148291)) (q (ReplayFast.packedGroup 6 0x5f163db8f6a96ba5a856e1529989a5ad7ca15097c1a59c36e01d8209a58c95624146df1b785eda57c0768e6695b7d1831da55c07688da07238469535f097e215397c5a39d67211e97d9986e39a9365d3b9869d399c1d87665b846a5b65c772fd8d3671d5843610a8e6121a705a39d67a11b9695600d802a3997ada53c1162f8842d863e18ea5397c61579985a53c57615197c1863d856863978d52fc54e52f579708f861e5e5694b0fe9bd9a51c0760db69432149e9d370ccd6370a5c19d7cdae9d7693f6e6a20da4ec26647d6937943a82a3845c5b19a9c5a19c52e736b8e9d49dcc826c39dc67a2527349d92724b9693303e82c9a4bd9ba0f89869a4ac17a7a4690f780819199aca3677d597b09d82cd632ce3619e584361b996611a96cd5c1c54615398ed5a7e66aa43969e0c992ad5a7e66a0cca90d5a0d7065a7984211e96815a7c48611b969d5c1d706632846a65e58bf27f98bda47e91ea49e926668854661c692715e854e61469235ac854e5b5691f67198561589985783ca3e36b8ec2783691b185873da45c9fe3019d51a44c63a3978e11a43e66a46b832a45b690b1c29fc9a41cb1a0198789a40c13e07367fb1919d153bccb160fa9b61057c15e3bca7f9a3fc3de1308eeda3ed4461df9479a3dd4663ad9461a3ccab62ac8ce93bbc04e3bb68ef9818e0d899d3824e88ebe4e960eb0d386628994e9728d8a1d2cbcb622fd8ce23a5a1e62cb8f1a8615c1702b9c155c4d71207d9659837ca3e20e597f65f970e11a98d959fc8ca339a0de337449b2cf849a6da44a3128967e04b563b13c820938cce2e38c9d3283a563758e963e3919635749ce2e38c9d2683a68eb97690f1a39d8ae152988da2ee50ea2e68e330a9421a37c9f6a349dbda36c01604850232c28bea2e5902232768d7127a07e04b68d32ca8e1da33cb4675368cb76382cda31e76637b98a5a30cb761f968bf28a8f79a2edbf62d1a625a2dc07e0de60ef2cfa0eda2cc61666a48b322c8c6da2bd5f60f799d9a2ac68617f9da5a29c6861cf52f37799f2949cd2f21b19271774c8227ac498b0d3898e2628c0277468a31718506886689f2de850a0f05fdb263898a7f6689b0fda20da25c98e261a5b9a24e5422e6688f1038379a22cb46386688701ea525a20cb160f48b5a2e6687f1fa8129a1ecb263538be57f5cb627f568672618992a14c2ba9f55a631fe9a617f5c98e2628b267f5683b2fd8ce58ecca660be4477279a3b111cc472a0e969611d96b9a0ec48a11e995111cd6ce659847267764db93699bd8dbdbe29439d39762ca2a7c05b572cda6056cfcaca2b38ce1695c9868db58932899d89622caa27d2571750e893a46f570b5c5970a6cd88826cf48f72ac89fa23d8a85603dace6c185726d557176039b4e21f9715603c87a2219711417c13e07149df417a83a277979a15e980d61ed87a624988961eda5661e68479568979a0ed05e277856a15c97a9878c7ea7e84f4b36d8dae1c7443f2fc84c204ea1e23d2843da0dc6662a167fb01381fa0365c4336f9c418bde2f65b0594f5ad985611a994d977e5de68d8d0e68f65df33f8d0668c65170d69335698c05a6985fe701b9fe55dac2025da64a33b2a2b9801ceba80162bf8afa4a11e4cb221e45c1b1249c192e4cbf62e4406b2c78069892c40289262cb8b288c95b8ca7a5b852eb01d92e991cc14691c64ff051a5dd718ca9a71862b38ac88c98ade2b623262eb08aa51541ec96641e5cb78ba9cb58c7ce3693f5faf247a31d1b9dfae1b964673afa27d900c17a919635f900a3f97a7ca8e7a7479301b87911b7cb6e10186de88a62fb36c8b6e87062cf2b28ae236c8bba873dfce368613f0eb85f17cbce3a7cb60ff5ee846a59c60c32a88a9e1ef5fe72c8a0c20cd5fb3143a1cd33bc55e15998ed0f6c3da33b98fa0f6c3da57c83de66e43db0f683d65815f0b7ec9f0a61583da61a5fb360998fa0f9990d7c2c3d29fe5ed72ae8a862809db175ecc027225b1f2bb8ace3685ab704f831d63dd8ea607855e6a34c3f2c68c3e1e4578b59c855e5ac576b07d96c5135d91268f84d65d35767068831d5d6cebe1ad9ed53a2c71a33681c27c2a0fe3a29fe55cecc9a1ad8e815cddd462869d35449d1ce434ca926ad48cb232912600e8ae600b9736453975a1c186fe43b81da0f090c643d817e732910638d8ab61dd898a2a18a9e44b91462be8ad60ca90be36885fe365973a5da838619090d15d6d7364539cca4418dae4498af22b9a7767e28eae3b08c7a339913e4518e362ad87762629fb28bf8a8644590de2a7891e44ba2fa4159082365a32d5cdc8ca4318af22b98ad639c976644191461a598f65cd913e337975a93987524458c6218a8c2a43d86c66c7575b2be8b022b58af22b9973644f9a5e39c8cde63d976644188ca431912600e802e1b486ce43b81da05f978a1d297595cdd8f65d991061a58e7223290c64498af200e8ae600b8eca75e86d21b390ee0768cf243d83c205f97360e1a2ba4345d7b) (ReplayFast.packedGroup 6 0x7216b0330b8c3a5176aff93caa89abece2a914539b31f9399abde9460db807e0b26af3881a6b9abbe88a6da5bd31189bd184fdcd27ca4dcb372a13dabac6c27ca6ae7ab98c2e30c93f9ab9d42e30e93f54fad3ea1df93f56f4c48281fa4f26f467e73699b0e809a6d11b7c63e09f8db69f9aa369ce86de776540b2949e9d4e1cd9662451ab4e1917a03591a94e1c0ce03293014ded3863208c7e4de53875028c9a4e169076e7a905410d0a63e2907536fcdbe14d9041835cc9a248817a835593b3269939ab8ceca1d56adf1219a45ab6c7fe6756a77911aa764b64c9f88382112f2c3662f24bf357d99d61fd99d12d7d9a61579875270c8ca068a9628b243932fc80962d784c20e489c23276ad77e884b1ab4c7ba22f6a1b004aa193e3cf623e36acf2219b11ab2c39e0f86ac72cfa185a86c85e7d2600780186b6779690780a8671483c0ce034920d99dc91e99d5a8b3169a89243e982243518b87c9189a37ce36a864ef30158ef175ec886a4156e3286a8dd125c49675e4edb02c8ed929cca725b86ac332b8ca232e88ca2c1414f013814d9b6cae29b663830f1a38199dcebe99d67cf0b0a7cd1d8cec21d85a8b29b9a89770cec27705e631a69e61907cb2690762eb38da2e926bcb4626b67330d3a731914ca2a9146abf2179d69a32c71a38c48d732688d5329de72a32486332984522186a4723a8a1d772c85277268cb09d9d1aa325d837538ea94a9c7721dda64d38cce3276042df6e782de2c1529fa9192a64a76abb353821daadc8ca255a9817adca363678bc23835dcb2469eb5730c9867309dc9aa1cbd6aa15487763a5394d7d4864d79365aacd4823ad947daabc4f633c5b7b9969b79aaacfda7ad6aa71909339a85cc9aa855d4b7529d31aa8ccba8a466bf6e7a6bd7aacdb27549b9e7aa623b36d8a3618ca239aa7dea251c6803326a8028656a9b5178ebe5186a9751e8ebe51f6a934f693a20e19335aa3c9062325b7f6e59b7daa2dbea31948cf289891a23360e7232a0e5aa1c10e259a749aa0ceb64b56a7f8d3a60d17ac64e19585e9a9ecdb236aa34da9dc6b61ae9299a91c6b6a916a731ab86ba4a86a6f17f86164be6a6b37d9975a99d3e24cf83864ea6a632f59deda97c9f62868e0da96cbd628f9deda95c6327ea6a534f88eb64f7509b1cf909a5ce6a4f0e1950b542a3e663e6a4b1ad8eba6c385fe77952a71ac86a64a96a471c886ae4db92919b8cdb69b86a4309e80e20b66a3f082814a03faa3b7a383158a1cdb68a166bb2879b9a9ae60331c0a0319e1cf9e3e88f822e8a785a8ce04626943a70e9841d87ce1f2a8c6a3736d827e18da73a17a6a335228eb65236a2f2f7a4892f2caca2f2a651a8ac7c62468801a89d6be5b484d25a45e7f2499e7da88c45e0048375a87c09ea40695b6de853d3a2c71a3a2a0ca232a959132d7421329951a86c70a19e69af4b8812ea6b6a1705ea631a84c5fe48b4d1734599d5a81cae2a815d3333688ca74c6a0f7539f315ccc3865cc6a0b28f8e0da81caee3396a032e38d2da7fcb762de8a1e38185f1a7ed2d63af92d1a7dd3da3af93dda7ccc2a3485e5b336a5c134acc562f28d69235c17a2354c1b1c2831d234cd2a41490563f6908279688d1218c862306593f0e1993da7bcc2a8316367255a365a7ac7d233c69e730c9365521d35e30c9485a78c07612769df36ba9db85ea28d8cde33625c69d73848daa36869d38d59cad749cd0a6764ea37498ea1937c62a3b1a4dda73c63636da6298b4c962316a2d285f8d698bbc10e8bb69cb0319b850f2c3ca7c25e7f05f9e7d95bc85e062a56d9a8cc4a9a8688b2cca889a71cc0e2dd8cf1a70e2d26fda501993c912232479f1e7a0cd637c63a1d4581b993a67d603d80e6c19ace15a856e637a50e60658bf38d98bda6fda1a1fe961562fcaba1c29ede62f9b8d9c8c33247365931419c018dbc4b2127a4f28f3614391ca835831ce2a369826a1b19cfa42890a64208f8a3968e66964a0c57a4c6ca05f9e916f1c65e91c8a853efe1428dba37a6f148f702d89fa2a188f69c847933ef87914bdd2f6084807699252f70d192f5a6edf0a0f6a9b701d9c0da6cc07696c69af58f98c20fa9b094bde0e208651fb4bd861a17f91f94bdd2f618191fda6ac56666169a72f6841da68c1a2255821560fd83e67966eb5e3858a61c42c70b1a6e95c1d706699988e15e9a916b5c58e66857075c198ae1589ad5855e156652699f886a20a082699b11e999a1599a41a65e8e65ee60af0258b5a82b42a301682a1a58c776a58699329a8149a63ccb632c81d9a62c3fa2dba4f50f8e27214643cb61d83e288a99ca0f29919a61d8760f8d6160f899c9816d9ea8169875a60c7721dd8902232697f66a96b612299bda5ee27235969731dc87762328956a5c69771028765a5ce9722404a1327b8a11a5ce19e330a4fe241696f3568d8210758932a39891777ddde4d569631dca962232584b61299e989cccc2232a271a5ad5aa5a483de5b263db8f6a96a)))) (q (q (q (ReplayFast.packedGroup 6 0x830974262f99d5206eb765ae99de54584a22d88b326e9881a30f8893aa693f1206caa28b5abf5078c1e225e8d15078dbe225e99d2b0599d5014c052732805274aa3be35a99da67a8beaad799de07896baadd8c0e998abc65d08166764894e33c41676fd812a674816657d41e39288051059c136078a715014e02e20699ea2faa3beadd96ba0148dae32b8cba35a99daad79512677951605981de259ab8a6fd8fbe5d099d204d876a22180669c5815a57d8efa883807663f82ee0ce809a9438ed238482220b18259059cbea32e8dae67799da2c296aaaec87ea783abda5d09bfe021813611899d22218165206d9ea2faa3beadd8052ad7abee0f199ea2faa3beadd96ba0148cae32e99de6768b0a35a8cf6ad7881a077aa2ead19be25d099d204d888601982a205695f63c0a89a40d98fe2d68b95206d9ea2faa3beadd96ba0148dae32e8ca2ad7a0a25aa97427839d1604d92eab04a709014eb765ae8d6aad799de01487d6251abe91f5c16a023c8866fd99d1014eb7630396ba67799da2c28d6a33dab5e54583c601489462568cf22b88b522dc8b9640c8fb602388926f78a366e59dba6a29a55023d6ba67699de674a602ae795f5014c3c667799da2c28d6a33d816a22199d26f8a1a220687ea922894e01495f61f598fe0139742078a0ad014ccf60f199da1fa8abe40e8ef67ee8b7a0fd83f20f095f666a9faa7b4808e41b80525f26c1b80b8169b05d42221eaa990f3c3ce57d6c1307895f5aeed9aa63f859e662670b67799da2c299ea1288bea5aa87ea9c299d22d29f222a7abb9b03c4f614098fe5d08ed70268ed507cc1f25d044a30d1834e1286c0b37c8a1db01ccda232834e13f86ed728cd9a7286b570d1ab55a7ecab62a8a4fe11788be22e8e360048b4a69587b94ace9fa4ac675b2b88b729d66c032d29ef1afdcaa22158cd27e99d4e263abf5991c076991a37a3846bff2b8a759ae7c40aae76bfb190969dafde8363a76bf38ae9189afbccbe2a8a74293f9b9622f6beb3038cf22b2aa228fc9fc5af9e2ce3846bdb8de9e0dae2ccba36b8cbe2ad813e0bba09a0bea50e0768a665ff8e11ad1cc0e081ab45764ca3eaf680867646663303875e255ab8aade63bf67aab5e2f68bc2ade5d9328fa66201dabd91f5cc0e140a9027648cf20a2a3be2ae8b721f59f21764c5027646be397b969daf7d2ea383678b2aea789af6e37a76e6bd745391463ad9105af4de8e0c86bcf0c7969daf2cb7233c6bc79f29d91af0c02671a6bbf04f831207658bf62f9d91ad1c8ca2ad8346867813ead182ee0bea09a0d9842a29981da75f97fdaeeccba2328ab6ab08ea2263a141aeddc9636058b732e88ca32b8ca22adaac275f9d4e26398b5828c8ca0d1a19e828abb37b781d1ae2c4feadc6aafaabab75adccaca33c6b43144875daabc4fe1d768831078b7a9945eeb3038b7aaab4beb80b8be933fc6327ba4beb67aa8822fa99de6788cfead09bf6674945e22196b9898c0768986b438aeab89a3ddb7617b4c3f2218882674ab426754beb80b8d5a2f6a88235899de6788bea67a8cfead099d2a3d8b3237da3f267997ca5ae8e4630f68f71d98d62356ab42674951267783465aeab76221816a41c9f326e387769938a6eadc88c905ae8f64fc41631038765000c1620008169478c8ba3e651df36d864546cd1b24788eb647753b3103ab794ebd3b24eb6baf785a1b9aeade160466ba77cc8dae38bab9dae8c04e0366b9f3878e1228da5b9ae6c7126296b9727b89f27f8cb867f86b93462ab8f38d9f3192dc13e92d6b8b462ab879f79f31912e3f29124fbf28d8a9e3ef6b83a2d82edadfea0e4625c1704f84fa7056b7b8fc82ed30fc886019899a30f6b7712a847204b6b732ac88e2a0d61cf3849f3236b8e2e8736b6f048812a291a7115e0c9ee383532303393213d1cf465e06b272db8e0aac96883ad799e9950c4ee1d74b230ff87651e2cb2201b878a950a881adac5ba717664f1dca64d1edc7ea1ed64b713ca4b5ad9c87a6746b6307781c5ad7c48212c812dad6c4622e46b572d1a271ad4c4620db6b4f0ae96999e7e79e2956b4b142967dad1cb7a30388ee3eb9c9633c4057015a2023bc6b432079be1175c5d62876b3f1189b95acecb3e300849231c6b3704dab357efdfbe05a6b3707aa1ad059c0660598789accc07e0bb6b2f118a39986bc7f221f8b1286b67172c288869c56b2b1188c6d0c0e47a0c09fa1ac9cde29a26b234ef93820e1930da84c61aa8442932898291ac7e51e0bb6b1b2e89891ac5c8ee7df6b134fcaacf505877e4f96667913942a1b193bd7a9c9667a9618b9999b094e6daf6ab3970148ce18a50f893251451ff24c91c5467d19e3209399467d47632193a9456d15a48c80d247f517746780d645d6523494a5224926b0f03591bdac0d1620349249a76c23e28a8b69997cdae997a9d9963ca9696352ab4aa8c2a4ad69e7ac0948aa799461ac2c32a49768e3a3893f1ac1cb0a3b56b03ac0936230a9351721cad2) (ReplayFast.packedGroup 6 0x2f68d4e07e821e46343931d78c0246e813e07b41e3a358392078a976ae843930f58e7210f83910f5c3d6078843ea2ba39686a443f078a2baae0a8d50f5c052a3581e227184620f5a8ae63f995267895f610f96b90f5c052aae81e270c83d6a2b9d2a13092ed271dc3285443d7014a8d60789c322cf8d4e07e918e0f5a3f237d8e0a6fd89c687e91cd078c052a358b3e0788ef2462950ea0a8dae311840a8734c4701d8c453bce8d607880760148b3e0d18fbe36b8f66aad9072ae58ef21028fc13d9df322a08dae3d980768858412102a5ee3bca75e7b8a64d3efe8d60788052afa8fbe081a82a3594fbf027abd601d8346048a53a1028fbea9e9d167d69ee13efc07602781221028fbd94ec0762cf83460dda1baa9e8fc1048cbda2f58121078c052a3581e22cf918a36ba44b80ba28d078eb860bbabeaaf5a8d6014abdaa2ba44aad7836210a86320d181e21308bea94e819e08ba7de97441e307884c22fa41e3afa8052ad7a8d60d1abd6a9eabdaa2ba44a0d88c5a3598b3e12d81e225ba61623a81b20118b8608b9ba1078c052ad7a8d60d1abd6a9eabdaa2ba44a33d81e1afac4be1478be9ad7c052ad7a8d5912cb3e5fba44a7cc6bdb014a8d62cf83462f68d4e2f58baaa60aa0e350a1523169be22fc68afa2b98fdaf1d9d221f99d5aead9e234199d90e4d8fe65499e257d99daa2b8d060e46ba3a358052adecb3eade43d70f598fd07ed5f65ae81fa6756b9f8548051ae2cc4eadddd7e9f78e99ad9c2063596b5f2cf9b6a0bb6b474f9891a5015fe375f9fe18c1dd7e8c157fb18e841d4ebd3ae5fe93a9109c6421096ab3006803e09657835e08b85aabceb64755d2b14686d674aa1d19a6cb369a66a9b0bbaa2f01caba9a7ed1da4748eb2475550f027950e12fa265130d8fe65484c267869f763fa16f85b99d90f3c3ce63f69eb3af91d50fbd9da66a83ee57d68f361695f60fa99d9a33c6ce360440310087659e7c6ce0f042a357d974267482a2676673f67487fa67641f307c95f59c5dc963eb5c9b7259189639d8e6726662f2dea62e7fe4c4786e8fc1310ddda8be83c12b0cc422b08c451e4d85a1e499d19c2d1ba1d763078c18e998b5e2d657d41f307c99d5998c7ea25e6603049a3bf0289cb98dfc0768de62d707d96b9763cdd237c8816adb566f8bc9d8d0f5d5f60f599a90f3c3ce6165037025aba107bd03659b81ee56c60370dc836e2b3a035896ca3628f9bdd704ca6e7045ef329b9ef1895d3760e193b5885cab601dabdaadb61ab86a933569dda7644d5fc77f1933573aca3e9d29ceaa7a61ab9cf933d828e9f64ef5fc74c38ebe4ce5fa72a8a4bd7c3e50e38458e772598e57b4ce1e28f8129783dd960be5d7b36ba8f2303834e2d88bd2afd8ce574cd26a3ac926d71ecafa1dd9d329935bab8a98da16a2e78a71e5a7743f8ebe450571724f971562fc0b2a404d4335093e545dc7fa9e74ef30d18ef1455caba5a74aa72a99176455563358c9aea1ff962958cc7f21fd9631629c9364c74d172e58b5a34595b161fc2ba87057ef4ce930e3ad933d5e6d7ca61f854a5e657cb15185765fb55c708a82b2096503707981f6571502f0ed83b22b2800e0dd4fbf384a0760bb4f33aac94153bccdae7cc8e127b38b86a334ed329186453a9cb563454b972d68b162e58f3286a4e970ec83b6008a25938ce32a0f04d435128eb65134d172c583ea8958ef1332ea3a5a74c3f36d85c63874beb4e0a2164e94abf2618e951f5cf662ad98a63a989f28f944a3ab3877eaac41671f6896d037c4fe38c408f12d84f663fa16e3b54053023805267aaaae2fa408f037805267a8beaad799de12881666768d0e4628dae3358cda33287d65aeab7602384fe2a88e9eb00967d1f5d9da6778b0a3438c3d078c3c667687ea28f8abe387902e0fc840a6fe98fe40795f5059c0de01499ea2faab5e2cc918ab01ab75037c05267a8beaad799de33d8cbe0789d2a8ef99da35a8d162c296baadda66213d850263f97422d69bf605999d21fa80de75e41e30148bea67a8cbead799de0788d165aea02e1f54d1767799da2c28cf630fc4b60f1ac0eadd481b0a895f5078eb5e6778d422f6ac1a6759bf6ad940530789cca01499ea2faab5e6cfab7a8ae81e301499ea2faab5e677918a36b81e220699da34396baadd8c0e0238aa230f8a3e345a4bea7e9ba68df9fc530fce0e9439fc66ff408f0238c3d206d9ea2faab5e014918a36b88192d4ccc67e99a5e44f41e367a8beaad780524628dae67784a20f196baadd8c0e20699da3438b0a44f81e221c8aa23b481de92fa9fa6e984622d480022e590363c04ed36768c0e5ae83c636b951634587ea28f8abe3878e0e40e92ea2d18ef657dabf669da0a25d04d172a8a55a6f78a366e58e0e26d9fc5078d9da2c28d0e0f181e20778c3e221888267499d66f8a1a21fa9ea257d9baa013a0ae63f4c3faa693f5078d9da3438dae07891d21fa8a3e2af8e1e383903a4ba8b463bd95f67c39a7607e8086)) (q (ReplayFast.packedGroup 6 0x6759bde04e804e0258bf205757b72ada83559feb4e0bb562f2cf8c614bddcca10f4edf36baa092e5cbf60d18b3e59f47bf1078e1e870807628f9ee110fc43e8ae87bd250e6664ab443f0148b962cf89c6014816210f89421ef8edea2ba1a92e5c7be250843e05880523b78b953d9dafa58b87fa6b94edfad09c75250c43e250a1a92c3d9d634699d91e2c78a01449430148ede2cf89422c34edf250843e2e5e9f686a494310f80520588bf62c98b6270b8cde2508c6122bc12a8ed8a3e01e88351efc43e462478badea9f510fc78a928843d199c40a087416705996b910fc0521ef8c5a1e2816234f8d3622b8b96278821e3b7a656087875e144a1ee0278a72014a09619981da23f821e695843ea21a86d2e5c05205887be22b8c561e28d3e34da6562c3918e07e8b963b7e9b2a354b970278502071e7ca0714b0fa7da8ae271c07670248af01487be315816234f8d368ab88ae1249c0a004801601d92f6a2b81ee46348af01487be118816234d8f651efc0521efa95e1e288ae271408f5bea07e60f8b0e0239741271c0520588d3e04ba07e8678216058805234da9f604ba07e0d387be1e28bf64638b9631489c69c24b97a7d812e5ed932922bc0520588d365fe47bf1e29c3201481622fd87be2cf8c7234f8d3607ea8ae932918d1efc0520588d36a2b812e34f842281f81fa8678212463478b014816234f8d361e287be3b78c56316abd605a980a02788ae0d1a53aa9e840a745a1a657448af1e2805205887be3b7980a0278c5a05a8a72af58c561188d3e34d8cf62fda9f65fb849e8f7813ea9e88ae03f81128389bf29ea8d422648b961288a368c1a78aa638b052e5d6f264998b22e59ae922bc09e05aabd6014a90222b8b068c1a886574580b316816a34f8d362fda8ae73a97ee1089be25744edf1e28052058a19e3b757b705496b91efc78a014816234d85121408cc223297b631587be027980a0d1a53a89caa7a102a3063849dd619a580b1e28162140a8d51efc0525ed8c5a05a8c560588cc22328d3e34da8ae5fb84220d8a14689caa7a8c187be57457b7058878a14080523b7cedea57a8d53b7c1620148d3e34d8ede6e5883e2fc8d41574ebc65ae4edf014816234da8ae10897ed1e2c0520588d3e34d8bf68ab878a0d18b3e3b7849231684be05a9d522faa2728c19f2297c8a3e745abde20f4edf014878a0588bf63b78bea12f845e004a3993b7c0521e2a95e058805234d878a0d18bf634fa2ae2cf9d5289ca3063cc84b631c8872a2b97ee7d69b966da81ee805916208f97b660295d269898051e2c0520588d3e8ab8d36875841e10886428e58bea12f834e1e28c56316aa7a85382169858edd853c16a014816234f8d362fd8cf22c1a3063cca886674877e3508a3e1f3a14d985ca620be4edf0148b760d38d3e8abaa7a3b78a9e2afa482028844e8c34edf9d68a3e92a82ed1e2c0520588d3e0858052058a3962fa84be3b7887234d812e5be8bf6117a1d610786421088cf63ef98fe61687ea28f89421e28cf267487969d665f33458d418e5c162a3584fe0148d3634fa1d6085841e190abcd3b7c0520588d3e2fd816a31c8b3a2cd9bca3b7630728d8d9a38362af1dc8776aa361d7058805234da9f65fb600f0789d2b004a5f9058eb860585a832c9a305543cc020d39d7e7d851b33538215078dff674441675d081ea675416301481e20588166706416346c81625fe8162a7d816686a51b305991890e4d1b246b8eba47641670588d66078805205984922cf8c0231c88a61248b3e6da82fd059c16201481e20598c52316812e3598962256894622588a689095120e4842210788ca300834e75486423ef9d12a0d85268759d6a7c98a162e14fbf008a00d0e4c0520598c5a0588d6625188ca2568962a7d8c520788c020d397ee4639d5297c812a0e4416705984620588f6733d8ccb5aea9f663f985a2e599d9059c162059841e35980520788c0231c8b3a2cd8cca259863a05a8edf350911a345c4a26744ccb01481e23008c722cd8ad62b4816205984220d3aa56a449f523008c722cd8b3a2b58ad20d38cca04f9d1213e82ee0be9b667654ccb0bb911a01ca06a3324167058a9f63598cf65fb8ede05989e22598d161d9a3523bcc072af0ab4d345c1621188d15059c0523b78c560788462058a9f65fb8d6633d8c020d38d161d9863e8ab812aa9e8a3e0598e0e2c18d9aaa64d17a7d98fe6168d166764edf058a9f65fb80520788c0231c8b3a2cda69a18f875e0bb911a81a91b9059cb862048165271c03a59d9d5297c43cf238a471058c1e201483ce271918a0589a81271c052130cbda6a043cf80b805207883ce2c9a3cd0f5d85aaf1974267480620cd8ede98843cf078834e0148c02353a9822c983ce2ea8b06754876637d875e199866236143cf46283ce01481e235399d60f58c5a85c816a674887e5ae443f08582ee02796990f5c0523008b2680b8c710f3c43e0f3863a10643cf0f583ce86a443f46283d70f38052) (ReplayFast.packedGroup 6 0xefa0162d4cade31c41e32b28b3e0efa8d600881e1225c95e1e4808e0148c564a9834aae2882b225895e1e48162023805220a8b522e48d6625997ee8548b952d4c82a225895e1e4816202380525fb91b235989662d48b97a3c80a659f4b53014808e05887924a9895e46c834aa9e820a0298c4520ac95e1e481620148b522e48d66258ab9ea358c0220a4b9325791b20144b53225895e1e492a6058808e0d2805231697ee05aaa7a7458d422d483ee387a7aa28d8d152d4c0522578896316816a353821285c95d12cbcb6e3538c9d2c3e542a35495f1e4ab8e225918922ac0a6291a70d225c8961d9816222a808d23fcc021248b3ea8848ab18aa99d225c08e9508162ae8481badea8d51e4c16202380522de879234f821288384f6a6da8d51e4c08e058881a0148bf6a358b3e1e4889622a838b0e2918922acb7a339a20e95a4897206aac6a35481b2de84f6639479302381620148bf61d78b7a9f6850a708478b71984a110fc81a5d042236bb98b26ba8ea658a4163088816202342231e4812e088843e02380521e283f6101a07e3598c02258882b9a68c711e2c05210f8cf60f181de084a0161e24793088843ea58808e0d280523158c4e316879210181129ea876697f99d2add87bf316816aa9e9fceab3479310f80523168cf60f181de084878b353896610b9be20a8422310f8222014443f023816210f92a6afc808e0d280529a6871a2dba1cd1c6e69aa83443fafc808e014816210f45170fca8d512fc4f6a35443f2de8bf69a6a1860e28ce6252885608489061019ecd0e2cb7a0d28cdaad243374fa9419058c3fe082408f0cd843e058808e32e8cbe14584bea35aa1e014816202384be34da9f60cd843e34f81661c6838a606a35aaf8438b05880520238d3612f8cf60e244bf1458336023843e014816234fa2b22fd83462cfaac275f898e8858052058808e10f83360d18d3e8ac8b3e12f85161028bf675f8d361ef44bf01481620238d3e05984be10f451702380520588d3e34d81faa2b8516108871b0cd918d145c052058808e34f843e32f83462fda2b22cf9d7e0cd8cbaaec8515199dc6a0bb451710f8162023805234f81fa12fc33632f8516468a00e12f451712484be4684337145843e058808e32e8cbe0cd809e199871aa3546671458666a6d8051199c43e058808e32e8cbe0148d360cd8666108a8d6039871b04fa09a07646674bd8052145811203f840a8e68162014808e34d8b3e316a1a697f843e0d1aac234fa2b22fd9d7e7d09faa8c189f677585eeaee95d24ed4517023805205883d734f821d0cdc08e0148162088cd3e085408f1458162014808e70b8bf62d88b264bd83d60579a7610f86660888ce623b8b522be83361bb4667059883207b43d70f585174bd808e1e29fc50f5c162014808e70b8bf6715895e2d8843e0f58ce678a882a75043d72c98222b018212a0aa8d50cec13601543370888dae2fd8b6270b9fd63398a3e23f9dfa2cba0de7058312a35a3163eea645057d1d2a7a91ad023c43e36b8162014808e0cd82220578b0e0ce91d207e87be102a8d604f99510cec3360578b0e02381620cea8d6867838b1188cc90cec33605792f6014816210f808e0888bf62cf8c6631883620ce8ce6199abe50cecdae69d8cd22d488567a8a306622415f014816210f808e08892f636b9a762ad8bf62c98b627f58be23399bf22d48afa38b86ee0ce815ea359c16b02a0e9057c33a05880522e484622fd9c5621c92f62f8833669d83c6706841210381fa05791d10cec43e0148b264bd9a760588b622fd808e0888ce62d48afa71597fa104a42d088ccda0884337023843e01481622fd88ee0888ce68f288a60be422333585121408b96a35408f10f8dae01481622fd82220cd812e2e48c667ab8b0e2b28b3e85ea8d602389ee93f9ffd0cdc222059843e4bd8dae69d83c601481622fd84620ce91d22c3a41e2d89c560cda26633984be21584920f588aa0e2433701481622fd82224bd81660ce91d22c39c5610fa2ae2c99a762f8a41e36b8336b01a8caa35840e0d89ca29a5969e9e082ca09e903e73b433b08882150cdcb26104ac06a35422310f80520588bf608883360ce8c667ab8b3e83ba69a3b7a8d619089763ef8cda744433b088805210f92f699788a222588a621c8dae0f181622fd8462317833a89984be124838a14589763398a3e9d689961e4451769d8cd22d4438b2638e2e5ed8e9d0cec22210f92f636b816233680de14589761c6a6e65a74337014843e4bda65e22588a669d8ab60588b262d89fd62f889763368b528998afa12fa8361bb422310f80520588bf60888c6e319894a2b2a85a33942239d0820a03f810a04484624bd83c610f80520588bf6318896a9ea8b3e9a68cda18ca26682882ee71a822263f833a0e296ba5d099d261681361da806e3c98335037ccda232834e03759537b7a409602d446517891a51b57fb75ea8d50f5c3d65ae415f10f8dae05880529079ca263f995257d96ba))) (q (q (ReplayFast.packedGroup 6 0x238052a35a81e0d28206359a5fe9c599d2af587bd022c1622f6815a023a2ba07b83f218c830202242230a88169022c08e0138fae35980b20f08b7e2e08ae62b28cf60d28052a35a87262fa81e8728946253846205a808a79582ed022cd42a35813e08884a22618a366a2a30e0224303014808e013815a0588bda07b83f218c8fae35980b20f08ade2b2a2ba33d89622598c72118a87205a8302350878a08842ff9fd8e3107bc1ee8aea2d697f91ad07cd6323d941ef014808e01381622f6a69a8ae815a02c834a07b8d66aad8962259a1a697f99d207c82fe31c8a362b7a7f60f0433b124a81d0bfe69a07c8c722b7871aab3816907ce69a2f6a1ce1ef41ef023804e07b8051058c15a023805205883fe1d9918a07cab8d058c15a023804e02c8052058863a18c83c22b28b7e9129189058c1621d9a2d60574163056804e0bf9c8272581610bfc08e0fe8162af98052023804e0d281eeaea913e1c641ef7f0821d058c766462415b013808e13c81ee023804e13c8516023804e141815a058a2d686d91ad056c08e056804d058c08e01384f205881ef0fda8d5058c08e01385061439b8e05681ee058842e4628d66258896605a9be286d99d2719aacd07bc08e01384f214541630e684f2a62a8d5056c5061d7404f0bf808e056804e07ba20e2df8b822de80a654aa20a0589dda311812a28fa8d67258c3e3878bea52a951206042ff023815a01381ee058a20e2df80a654aa20a18a8c427b441ef056808e0fda8d6014808e058804e05681ee0bf92a60ce80a60ff8406310a69a0d28c020e49d527b98fbe3879d1228d9f623168f32350816a1df99d10cec3fe1d580a60ff8406af9a79d0bfc05207b8d3e023815a101804e0fd83fea209ecea359c967ba9c4e24141ef014808e013815a07c81eeae441f30ff83f61018bf62dea8827258ce107bc15a2c8808d078caca2d4415b056808e014816201382fe07b92a60d2918e46884ca30088fe545a8f22db8b2654aa246792898a71080ba9ae8df27cb415b023804e0bfa21e05880520568d3634f9dda07c81e20e29da25a741e318a83ee463415b01382fe0238b7a0ee802e88780522fd834a3398ce205681e21b942ff0bfab8e0bf81ee0f1804e0588052a7e91a233d8bda132833a744a4fe54595125d099e2676843e00484da67499ce2cea0c2a0d433b07ba9fa2f68462124974257d96ba676833a61642ff07b816202380522fda2ba0578cf634d838a100812eaeda07e2cf9b9631c88720bf440307b81628ae815e0e28dae0148d3e8ab8d360238b7a2fd834a3158c5a8d38ea28c18402a35842e198863294aa89e37e800e02fa19262d440301481620578c5a8ab808e0d283f27c8839267699d27cf91bd0e2c05234f8d362fd804e73a8d4257daada67642ff57d99da0f19176674418317485d5013c04e02381820bf838a54584020299dda29183be2b2a32a76ea60622a4403023816206082fe02984010e4e69a7549d150e2c08e058804e06082fe0e4838a46243930e480a66e38dae13b8c46a35440304680720bb439302984f654b9dda898a8d50e2c08e0bf80a6060804e80283be2df8c462c342ff060804e058805207b918eadea8f1060c052023834a05881820bf838a4a983fe2c8a69a0fda8d630084ee7549f5aaf3438b0fd84bd0bfc08e06083fe014839e0d282fe0e292a61c691890e2e69a0e242ff0238b2206042a31288d41060c08e05884028ae839a07b81826e38391060c1ee014808e01381821008d664a98cf60f184eea3583f2384879281d82a20bf88a226ca35d1e4c08e0fc8cf60f1834a0148c5aa9e8362745a46a0a84403060a2ba023839a058805234f8cbe14281f20e4d1aea9499ce1ab91d9060e2ba056c16207b815d013c0521008d364a983922c9808e2db81620d28bd601380a604aa22a0488636a738076a358c0213b8b0635ea6e1013c4020148d4e07c8d364a9808e0d2879241c8bd635083922c984b620a974267895f62fc99d65ae813623180920138f1e060a8d63c28c023bf8c7221c815920ac0521008d4e023834a34d92a641c87922f58d420e48b6e316a34ea9e898e20a95162258df638285ba1748d867018a822424897728a47a2fc482b350a22e0039fa22fc43230c8969d1e4c3920238052802a22e0038b261e48376544a8d654584eeac987551e4c392100808e0d2805234d92a6802a22e0038b6e8d3898e1e4a8d654584eeac9aae11e4dc0e0144403014808e2db8b260d284021e492a6adf4403023834a0148b262db8392802a22e00b8402a83a22a05881eea7e440388b802e2db8b262f98a3e0d28bf67f5a1e6754a6890e4cbda100882a4a9808e10180522c98b6e058834aa8381ee0e4482b100808e01487932c9838b2fd8389100c40202341e318aa699058c95e1e4816202380520788b2e359896220a88962e4a8d67258e952e4cb3e40b8c722fea455078c95e1e492a6058808e0d2805220aa45a22581e23a884eea3583760038076) (ReplayFast.packedGroup 6 0x254a26d3e4c08262d43b70eda2468f98aca36ca8ed3e1cd4e65d475f585a67261d46936288a1d16bdd7e7b644dfa78a5b1101dc7618a9c7a18a84068c88a9e2a28a6a2998a628d4869280b863a732863e13786a216b92064a092ee4ce92fa4cc933e0988aae25f8a2a0d78e2a3698fee74390066a899023a187c24cd932e31ea40516bc5ae3e591ed16bde1681ea06a08e85fa2ab85ae098875e4e993de518949251f8da6184897e28a8f863e48ba23c590127ae89a241987c2512877a0318a3e95d88411d7e99e1d793aa4dc939e70e8fee4009d0e3ba9f2a41993ae03180d68e093911d7c262a67823a17e875e4f593e228a835e3fb90027438eea6a882aa4f680c6035a3824f2475f08e85fa1d78e2a4108da6184804e3928eb23e18f8a2e890a63a1990231e8b6a51a947a255a7c2ad3821d2daca2a269475f520835e4008eea41980c6035821e082a51a51345af48b926a494925e49b922209a90763658e2a4108f863e29d322e890a64998b6a26a9902288a05e1deaa6249644df18f8692765875e08b9b663b29c6a2b4807e708440718e869217ea2da2a785ae1b686ce18f84de8748f968daa05681ba386098840641d44df137843272482ed16be2da2a7863a1a485fa765a11a14a8432732862a18f84de87485ae3e5d29a4b692d64a892ce1848f960d745af098a36a815a06e36986c616b84073e18ba20c9840570ec35e4e744df48b9206458922247b926e36983861af9dae05c8f8e13757b35ec98250ecc3b60ec8ae270e53238da92d5464d3224645ca39209c9396c807e1275c7b1b48692111a11aa06a2fe38e9b668225c779f286d61a48eca71da7de7415c779d4863a1a48ad20bba3f2708593f1af993d710c26a1b19d567615c3318486c28099f29410c26a4109d8514cc10203a9b76011853217d45d330a85d170bc53e61e5c2312784b21148c616f7c8ca0699bdd705cbf63375c07009a8d94a4ce7e7ca8c824a45bdf2b59c796dee50e8df82c9338d2f60ee4c932b98af2338a98109bcc9209b5aef9dea28aa8a5aeb25a821d4b0d2c276a99016b9ce0265d48173768815673ccfa689500b8868315322cdb278947cb6dea80909bcc8a799826e1f29009654cbd6922590336986c29da58e78f983b626192f562fe03a71658b76f8aad562cc3861b099010e7c39e13d9d8112fd73612fa67d39dc91e39d471b33d8719622cbbaaf953c73aea005408c9fe4f14b572d59021613e2ae841580b190a94d2c8c91a2c8523348c98095c5c1de5c557cb15a97c9606c0aeaef486338f8861601c4f698b57fb36aa3055edc6369b856af36a9ca158cc9fe7aa55d3303a0e956fc462859550f00daabd52acdb2a7f541b1c4a8c5504cdd285853eb0f7a0ad4f1c9e6a3b53b7282a915408ccfa40853276d5a7a54bdcdb29b652c31b0aa1523dca0623d52a70f1a9b93bbc3de3bb51b33978e193fcc1c22329f453f4ce3e7ed404f3ab804d3d9c96638ca4d13c9c32a4af4f0b255a3913bfc6c284f4ea77dda1693a5d876ab796d939acb7a3594e675ab84866134e33259a821361c32e4744d172919cc5335d7da683899a6904ccb28d8e0d327caa27679e691c5c71676d4c5f0cc9269311d26a0cc91d5310d26a0ca92d530fdf765054bf328a9d2d2e5c23e5f34b535b68b526914b231df8a8e2c84b937e69e463844b8378fa9592c3ca962c34b7f59395be22196612d4c8866864b2f39a9df20d74b231f195992c3c77e2898d96811899d058ca9205848ff23f83152b7cade823440336584022064a7330b8c3a4b049b30298125262c44a8b0495f121985d242d49e11a94b518bc27e18b82d123fc2f20a0a7d5231e61a65348ab22a802e9e348ab9e38fbe003802a027aa39225e4da102a94520ac072813481b2a59eba7a79ce2294908a39947d718193c51efde8e76c47932a48d96a2f478b9c6a6f91d5c4ee13c831d1c6d37a50446e704f84f287145d73659871174ca9683145174ad86c64f044db261aafd132d5f207d96b5131d7361c2a8de12fe19e0c744a33f49082923443f3659da5101c35e473440308ea72d0fbc706632438b27e9e810cece361c297367b58a720c743035da960207f95a90bfc27e81241ef2a59cf1058ca96516415b2a4aa31023ce2a1b2a801022d20e4c9405367a804f023804e02c80520229fb205881ee700a21a54a9c922b28ae6056a9b60bf8d66081a8d662f9dda25381290bfdfb24628c66543849d058c08e013808a7ec80b205881ee54a82fea3c97eea1c9fc50bfc08e013808a7ec80b207b952a88682fe1f585c6ae942ff0bf8052023804e0ce808a02c81ee54a9c020589fb22fa97ee76483ee3508eda1319bf69cf42ff022808e01380b207b952a0589fb27f1918a0fb8eda1f541ef023804e022805213c8819058c08e013808a056c766a28875d022c052023804e058808a0ff80b205682fe28d8a3e27c8bda31083f61d9a8d6a078c5aa2181ee3fca4b67b782226a698b215d980507bc04e)) (q (ReplayFast.packedGroup 6 0x2a89f4e788935673b87c6a86891625893622e3906295b93413f2d502466810e4d39f8e4d68a2604280c65f2934627893521df86964d293664348d964da989238d8ffa3f2905a93e97165bf57cb278950246690da437827e6e19cbe36d86367e380c604380fa038823a090935a4d39cee28997ca4d4877e7ae8ffa3f2a4fa4d59f5617aa2c15f2d0da4379502466827e7e39b860439cbe0389cee291863636da5ce278885e40f820617a8149278c2ee093935a090824a08e950246690da4378a46278827e6e18db6031810e0be934e2988a662a88a2628793521f0877e7ae8ffa3f288062459dde7d58215278d28e0bb824e4d6824a540919a4d197ca0ae810e0be810a4d38a8a2a892e24d9935278e86021df9a9a1a189e24d257cb4a393460bb824e4d682420bea02e4d98a8a36589e24d286aa1a190d2639936a5f29fca7179add278d36680b812e2789ccaa79a0c64da58e7093935a365812e17f86866ab9b16190a51e37da9ad5f2c6a24d98d9604b97ca4da9cca3b0934aa79a8a95f2d36604b90d2831934a3b2a9e5586dae61d75503540921258697ca4d1991e1b486da4d0936a4d98da6758928e848935a1a5812e2a49d8683190a63e2a6d24b8a4a2639591f758928e848935a1a5812e4d98a92732863e4da875a8318eca639e02ea7957cb54092129b7961b4d2961a540921272a936a76d86a29aa93464d2812e17f93661a192f1540c1de99b8696540936a1b6832612f928d540d5025e4c69604b86e21b5a0ba97d93667168a9e2a88e2a6ad935a11098be9b3a9e55c5eaa24d556ff4b8887204b9362a798b8e24c8d31586c32e4a355b7484a7ba1b3862a75b47a31e89c3e5bf4bc79a99f7a2f19ced209c80e2098a1d529c34e80a53af9879a4d340d2766879a323409a3549dd2763448d0a68f52776739a21465d4a653c4a3b1229a45094ca3a09450e3617983a12e982515dc57661c4c236e5a4c51a7c47a65b46132ad84d90b5db9674e408b0229195094c2520b544df0ee85f10cfde261a7833d101c3ca882a9850cfc40678a833e8d4823a10187663b18eaea1da3229399d721378a9e30892d6518948a49a94924e993de51f9b0e42890a642a8ba23e28fe27ae861290e944aaa79339308e3222a78a8a137840675ca4e6a1d87521a887663b18eae30890e249d90a22e893ae0d793d64b3a9ee51e53af0d79459438c33e8c88a9e1019d72939946652392da4f8948230a82620d784423fb900229681d63ba830e8b19065308d25247b926e499a9ee48b44df0cfa3222a78a6a9398406a1da3de1d98ec68d4a63a29190e2090aa421379cee308a6560639df225a4d1f2478e7631f905234753873669f2d4a4c016010822ea3d4c93069a0e5137e3de324821e011810a11384dd308e2ca308804549dce2a7ca8e7e4f68c824dc51ff496817e48848eb082821e23a81d9079c1e656d4c2730991be47f91d1447cbba96751135fa97ca15b85425e44f8f58685525764f6b62493c93c8c55a6614c275c5944624d945d308c44e05246c77349aa10cfc33e1019d71174c6c2835438f7409eb90cfcc260cf838e4f74443365823e762438f76b833e30893724f88e2a46992a21a7840644793da71d9d1e32090aa4169e8a9d093cd0cfcc260cf92d64759b0a101a60a0cf869e101911e5229c2276b94924b586c636991d64e98c8273fa74251f946224e838e4ce9df225e9e3a9d894490e3c1729b48f8e98c433f309869e101911e101a60a76ba74211098e60cf99220c9838d110c33e0a69dae81b433f1a784060cf911e76aa75276b844275892664589c92494927648844430cf9dae758926d0cfc69e101911e101a60a3da9dae648a742639833e0e3ce2a4a692d24af8eb24a48c8274b433f0cf93964e893ae174433f648869e101a27a1189f2a42890a62e88f8a647833e4999336517a12277c947a4e194450cfc17209a9f2a42b8f220c382e629390aa4168f624288c82952a67a13a833e444838e110591f369a6d1639d16ea7e91d217491c53daddae101926e9829dae47692da1a799224ea81729d09cfe76b948e5198c2a476893a29184065208d963da933e77c944e25ea3fa9d84f6b51993aa52383c618083863da94762ac98e66474c271a78c2578ac6d61d44c271b58c25789c69e101911d77ccbe29ec980a0459f228335daf101869e8b858fb57ca20a63e5dab1a784069b25da310792f69945d972b88bba36ca6d5764cbba96b5d83a758e1d75ec7721db8835755c0f68e95d436e7804619b853aa41501703ba3493d3cd967be4c775ab8d9ea9f4c271018751308c40698244433698e2a8318c2230984423d38c7614b8d8e4055d3338483da8df9f09322ca3e3225d2f771a679724dd32499592364886c21b19299648e4124b64f6b8c68f6a9cd591f647992271ee3ae9655c774f68eb24f85b7b2919b7a3848e1670ee82a7c65c231a7a6396c2c32649a590318f93234c89269597c04e6c25077393965d3e5c102082821e) (ReplayFast.packedGroup 6 0xc1834600d834a00a8eae69daaa244881da05f832a42e9f5a43383860d69721270ce3689a48cb1fb90fd226c686450475f17f89c243c401b1fb88ca43f914a2268ad6788914238a87ee43f8eb6443801a43481ee44a8d8a9f8401b1fb90fe45086862bf8346006834a2b6835243c8afa18c8db6368a60637b8df637e90ce2a7a29a605875e4bf89be17288252b5c6ba1ab90c273790f1226cad601087ee43f914a4508eb62328af60d38346006834a2b6802a11898429c18c6631c8dee352889a43399760ae812626eaab1226c34e0d198422b582ea1fb90fe0d28632190842243c90baaaca8661ab832a4469956430889a1948aba2a14b0333ba15e5eb4afba3a90ba914a7e244a4ae74449799270c61a97690b9232c7ee45290fe0d191423ad8ae604b88ca2708af3185a8152b9c7ee43f914a4508eb62bf83462b683522b997066008da209390ba18699c92b9c34e0d1834a2708ece7c28d4a12941ef1a181ed2b5c34e0d1a3de81f812d270c3460d290cea698ecd1fbc6961fb48cb0d383469c147ef0cf812e0d3834681f45d336985d11dccaca84e476f8c0812d119c01e190810a2919f3a405a53608241c7007834e80041238548471010c69a04b403b91d812d00bd21267a401f00b91061dc8ae62c08afa2b58af2697801e048a2e6232911642f861a010a5a644b803a08f910a5f997c628f89523809d79010c1228b991162b98b022be8ad62bc9a5e071876e44691463188c2a2d48dee66f403b42f876e969912e1df8b95007c1c644f87ee2b98b022be8ad62bc9a5e270846601088ca2ac9a7214f803a0078e861a6845e6324e8736b8466048a2e60718ad63a4869a8a3a68d007c466048a2e6071801e2bc8ad63188e861a6864e3f2812d3a1c9c231acdae7e249c32328ab269c87ee43b846619f81c644f914ea9290f51fbcb020489bde119802e8b981c62bc8ad61a68c621fb44671198122071a2e6a04446704884668b981c644f911630a9145119c46600b8776441446711982ee12c801e0108ad68fc864271a446700b81228b981c62bc8b0200e84661179bde1fbd0d63b3918a691446704b801e2b584651ddd9de1cc99bd1dcc1c644f402f07181228b98af22b5833e31a88ca00787760108b0200e802e466845e7af8c92a1d8696082863a59f41c70719106048a2e62bc8ad60cfa97231c9199071c122806910a048a2b645390b61c88772232812294190ee1ad8aaa1dc88ca048a50643baab631ea2b627089562ac876e010803a2b9802e42f90c669c9a6e8b981c643d90420f0871e44b911609a8e8625f877e28990ae64d9b1a40483861fba23e59050b71dc88ca048a5068ad89c262e41c738a9145048c1c604890bd071d0b60718332441528f1b5a119071c33e0078ad607186960df91b1466c33e04b801e2b58fcb0df9841119c37e11941c70cf88ca2bc877200e8ad600b8c723199fee4668eca0718fc9484e55e5b641232b592120cf801e0df876e69b863e2918af200b93424a39d8204892e14a3c33e2bc8ad63b28c664a353432b58afa1db9a6e368833e007837e18f8a462bc82da7c69dbe3868eca4b8dd3e4a3c69646c521348490c6a0f9105484c76e69b88ca2ac9a72555914e43d912e44190d245151b3120812d11cc47212ac4aa04b519b2328946330a981437d85261c85665e350db1cd804d156c55a67150b36618732662504343d8da64534fcb232a2ca251a2ad12bc4ae119812d278c6322784e6f2a7909e6f049e37cba32646c44c71a19aad12fe0ca3fc831d04bc4be4a389e2894934a04b9cca4da412f2789212131934618184be4a3a2524d2812e1a5a4e64d993522a5a0c6a798eca8a7a4a24d090424b844c727884be56d928d12fdcde27892124d18e6e780935a12f936a4d990d25e4934912fd36613189e24848e6e780935a08f8a2a4d186062a48d963de870a19f84bd131d5024668e6e780935a4d189e2484812e14a9e0a4d993420d78fee743aaea131936939bd0de540919a43681924d1870a1a889e2484860604b936a4d99f2a42c97923eaa8a64d249e3540919a43690de278a74e7789f367c782767e393524d3816e068935a4d5a77e23349e34d897ca4d189e24a386967e3934a4d9935a1aa85fe4348d964da8dae3f2a86239b8706a798c6e6c88dee6ac4fcb27893667e3935a5f293461a5934a434936a36585fe4a386aa4d8867e04b93423f292e297ba9e67694fcb540919a7e3935a2789366365936205897ca4d186964d285fe4a386aa4d48fca19f812e0e1a91a7698fa29e1a9e62e8823a6249dceaa1934d4d8cfca5f29346278867e4a3950246690da04b9f8e4d6a4e6788934a4d9823a1aa85fe4348a92365936a5bf93424d8a5ee4b883869e1a9194d8d3423658a9217f86aa21c9502466812e4d89da61cf8c1e3e78fa29e19fa63f68f6e2e883864d59e7e1659fe626a56ff78882422a8a72a418cc920824fcb4a3950246690da437812e04380fa038810a4d39f8e4b88fca))))) (q (q (q (ReplayFast.packedGroup 6 0x54595123b38e367679bb651ba67e05ea7bd6e8dba24995bab0ca94216dfcd864b44f7b50886824f685fe3de926650883066df93da82692f35239422522918a4bc4f7b50885fe11893a22ae86820a68f7a51e89862a78a360b5981252284da1cf8f9e743aaea5238e361c29bb65a058133aba09a4624f7b4e886a6499823e3dea476788948a31ba9e643498121c2948d3ded266186823e28a8aba52286863658a924348f7a523852a74da8dea428a020ba9e616e8c33247459474b49946508948e9aa93da4349489651d48e6519d6249959470cf812e28a823e5228d961a381595b7ca9236586ba38aa5e1120c482167c6960bb448312086d2167495f5af895e67e459f18f9d6d120c63e75b863e1d9833e04b8746093824a2919ba24f6a02e31ba97e12084726a3a0726da86624059df22b2897a30983c25b7854e16799456e8ca4636da02e31baaee1205b9f4b49d626e5d2d26e2dcaa3b35b7f6df9caa4b45b7f1c88ecd6ddc01a5525b1b38a868697a5b0f248a0d6276a9296c2d7c63865ae787e8cd6122a2f554bd676661535354b93513d1dbfa3d1466700c86656a8c04e6c45a8f80d81216a2c55e66684865ac45f336d957a17c401f007a90d39bc01e39b49e300789e1529c01e5294bc70078bc56a0c01e7504c770078c75329c01e32941bb00781b916bc01e16b453300785313d9c01e3d9439f007839d69cc01e6a05a5f0079fe10e4c01e0e45a3f0079a89673c01e9e25987007aa39660c01eaf45937007aa0d648c01e9af42df00782dd521c01e521591f007aa79639c01ea8f5633007963162ec01e94a57cb007a6a15f1c01e75453b700793b5574c01e5744ea30078ea1506c01e506541300794115efc01e8d3579b007a0e11bbc01e1bb4ee70078ee51d8c01e1d843ab00783a95e4c01e7d55757007a7655c8c01e9d357170079e8d5c1c01e9cc4feb0078fe95bfc01e770507300790715a8c01e9834baf0078bad59fc01e6e2566f0079d69590c01e94f47a700787a556dc01e8e85587007a30d55ec01e6dd4e5f0078e5d064c01e064555b0079d65555c01e7cd554b0079ced427c01e427550f0079d7d540c01e75354e70079b9d537c01e6e84b070078b05011c01e0114a9b00789622a689867c44e67660a55611b8e650e3cba20e3492b2598956258944a51c8292518476718f86960bb86961d9824298ea4e60cf812e3b28a4631baa421208472abd81c624a54db0cfab1d52fda32676848a5b2536b3a49b3d430d0c261c436f0dba26ea59421b086a22688a81e23575367525a6894d8e6ea616535388b8d593e1c3c68548f854d3c01e0ae966d46cd1b22868a0e28089f61a68c6e2a8a80e38651b32868a0e280987a2779b662b88e3a12c9dbe4d3935246c9d46721a3ae80c8c9d46cc4b246c9dbe4d48ecd4d6d9aa6718586615535328689f6893534f277934e003824a81e51b361e833e04ba07e198875112cc4b246c51fb47e8602185861e48a534f277987a08b9c6a277987a6d9822e4d3801e006827a0118aee2b88ad228393562bb8ad24d48c714d5c01e2a8950d4d4c44e127534f007801a277987a08b827a01184ae11391b14d2c7ea2f952e30078a0e28080ae6ec8045319ca9e93c86964b8a1fe1a6932631953474f9940624994214b8ca9e93c86964b8918a4d0c69a40452e32a7869a44a812d4b7cb3697552c761d99ca15199a5484d212531957a1589549484d21252f94e5484c54615e9559466d58653c854655951978f09df5453ca463865123448a951451e0ca737853ea37513f6538afaa47857e15e9b665e347bf00787bd44bddfe98a512b93c84da3198c02465512315fa9a9445c9ea2828e15444c1e21948f19442e0ca1929e711d3c74e19151070078aee006a5968c390e943fc7421d18bda62286ce9945013007a4ea3198af62fdaa0d2e5e4da652847aa484a7329c9011266d0fe65a8b9626697b943fc47a8bd50f743d994a15297b943de8e611e854a5ac50f30a7a0f211e95a943bd95a67e99125829a3212e81f63bbc7fa3bb50d7435a4d943acaee6ea50d7666854e69050cfa3997bd26fca366df480f28da2a626f880e2af50c782c9671430d6d61219a4142fca620bc50bb52e9be542dd4da5378a85410ca8611d89fea34a605404d2de30c92c53f2cfca1219a4215899993f2d6d615896b13a1ce8651b8fca248945d3f2d1d23a1e1023a1892e4714e87840945133bd3267224b9765696a12bfd9126839a6268c4afb82198712b5def622d489b007801a9dc47ef0079bae746a30d129c4a604b475f7dd91cd0d2e74204b40371ad9de65d6402b0d698e9006c7ee0d3835200688ca00aa8de430402b450889a1d7834e0d48e3689a867a1c1869a1a8812e0d2873e3e8908200a8ec244da4ba96a8d8a44a832a7dd90b900ac12e4508af60d18ada0d4802a44d8c6692e8c2e6a3856263a402b43a830600d802aaa89122076817e5d5434b38d834e0d4867a36b870643aa26a1a6812e1bf90f2) (ReplayFast.packedGroup 6 0x31ba9e694581525a246db4e8869a522817a0cf812e1a3804e21986da4b486f298d994651e46db1a6817a0cf812e522868e01386be848947a2a48d9622586daa74948d225c4826b8486708ca0521a6859a05e833e1b59d5a0c7a0ba0a298be7168012071469b1a5817908cc17a1a5817a0cf812e522868e05e833e08ca4e6a79423308c92d205e831a939945d0c6c04e522817a0cf887231b9aa23b1948e8d5a58d08cc17a522833e866a02e4e8945e31ba9e60c69aa208c8ec6523431b05e948a0cf868e04b42330138efe963417b05e812e182948e8c09422182948e08c9d364b4831a291a4250c6c60a523948a50886860c693da17f823205e812e1a69d364b493a244c913a29388e6225886651b817e5d797723808dee3258c8e5db97763658d92363947a4039f760f18645219c8e6182948e2ad948a508868622c831a4f685fe36b823205e812e1a688ba27e8e3644d87de8428b62252947a6959bc22199585225c8e6182948e2ad948a508868622c831a4f685fe36b823205e812e1a688ba38d88963a48b768f59a966e98dee23c9ade6959539239ca4e182948e2ad948a508868622c831a4f685fe36b823205e812e1a688ba27e9d364b493a238d9f625c0977a2dd817e327946e517a9de2399b122209b05293d48a508868605e812e1a68a4e0148b63508831a4f685fe522868605e812e1a68dee66a4a4f182948e2ad948a508868622c831a4f685fe36b823205e812e1a688ba27e80b68428e3644d894a51e9a566f08142561494b508831a182948e522868608c817a04b869a74d92d20cb91d2365832a64b92669e5aa9122ecabe287947a564956a3658dee5634233508948a1a1817a04b869a014817a04b869a182948e38d94220c693da17f948a1a1913608c870a4b49baa4999f8e09c827a51ea47636582b25529aaa113a39d08cc17a04b869a182948e38d8a1628089f636b831a4f6889650885fe52286862ad91367f2a38e7e29a9608c8e0237b853e6b78ad22b88d7e3658c9e51e9a5639b9f7644688de561864679580f69d2431b52294221a1860a523817a04b8e361bf869a8c0866e4e8831a4b486b222e827e16f92661869a9522ec17a04b869a182948e1bf948a50886868c093a2725831a4b486b25628e3619b85368f5a47e3718ab652a94a66e98c9e51788ba69588f22af48bb562947a3659ade2d08dea6b69dfaa3e431b182831a52348b305e812e52294221a1869a0134897182948e05e812e50886a68c093a1182ce723b39422182948a1a18051182c04205ec17a10f8896508a42622e843e118860a10f827e22c942122ec43e05e9422186861649993361c3827e4b488b39e58d85225c70e4b4460b18da516abd9855128ceae726443f508843e4b4817a1c09db68249ba110fd422909942236193da50886aa05e913610f945e2a89f8e51e868212884664cda516a0c8fa23db942217f82f2522823a365859510fc43e7e3947910fd3da508913605e84664cd860a21c86aa1188682128948aa79843d128d4221a0913605e84664cd860a1aa8eae05ea85a4bc417b1189422522817a31ba9e622584a222c92d222e8eae87c8e3636b9f32a81832a4999f8e291947aaff8d963398ace3689a4122ed3a2508948a22c92d222584a251b817e118817aa79945e1a288ba4f6a4267e39b8651e80c604388ce51148bb50886b217f9da60ca8d8a36592667dd947922cdcde3de4897118817aa798c6e50891d20cb83324b492666049b9e69144a3118817aa79945e508948a1a293a244d889622c9f8e499861a22e9da61cf8d8a3e8908228d911a9639bc21de948e09184a20ca89164b480825e4870a61348bb50891361a886b200792d122cc89605e945e522942251e8d968cb90923ff98920d79446499810e254821d225c46205ea9e631b9422522868a3ab804e604a1f29dd8e364b49c967cc88960ba832a4999f3a9f6aa9264448975088eae87c9c964f685fe118948a1a2804e38d9f329dd864e36b8ab205ea9e631b95327a596ee0848896610417b118817a22e838b2a89fa625288560e28bfa22c48bb4e8942205e88ba73792d21ac946e293948e3b3918a33a8c9a6934a4f36d8aa21188ab67258e361bfa47e3ab921aa8195426ed8c9e632968252a8b6226b89f616f8e1922ec17a2a89422522868a11893a24f685fe1a992f22ad8e363de92d236b838a51b8a4e0ca8eae4999f327e3a72a291921aaff8c9e3398a7a2b388baab4438b2a89fa62529d9e4868389293d42217f86a61cf8fa24208f9e075826a05f832a0c392662938a5a7e38e6254ecd9651e4f7b50893a24f686a63de417b508948a1a284624e891d205e953a6df948e46286b60cb9a024b4864a1bea1664f685fa4bc5b7f50893a272593da1a9832e4b498121c29a0154ec17a2a8948a3b38e366df898629e947a365953a6ece6066d5a5516dfcdae2ad8aa25089e627679b7e1c29d46a3787ca327828e52a417b11891d22a89422522868a4e88052)) (q (ReplayFast.packedGroup 6 0x67e45b30cb91d609aa56e006832a788926a090824a521429309a81d6a18949109ac1d65248e3609a82920c3cec24b9429309a81d64e9867e0cb91d65248e362ad85fe1aa92e636b8eae3aa873e31e8f9e3d5829210c84e20e1933a0ca830e49a4293075832e475949238d8ab617f832a49a9f8e0a4947d09ac26a51f9f8e92b426b09a81d6193832e475949238d8ab617fa4ae0a4d3a60a4830f006a7967ce8642280827a09c824a0ba9be6905954a4b89472217817eaca94225d842934e9859a4cea99e0d68386a1298265a49bf63db894a388847a335426b075949236b864a4e9859a0068ec20ca926a2919f5a5bf933a4138e22086c35a0e19825075c30616685fe075872239c871e0ca86aa49a8a464e9859a66b951a54786428f998b24ce41d70cb91d60ca8da609a872200681d6182821a330926a51c829295ba4c278881965524293518a0be6a09449086c722075860a0ca8da609a859a0c3801a49a9f8e119947e24a821a065818a5529e22518a0be0a49449086e4c2086851d0c3c01a49a9472119a50670a81a614741d736985fe19f826a1aa8eba1cf8f9e0758f8274385b273e8e820e08a5a31e830e05b851f147864e1495a837e3829251f596b2558cc28d98d663588bfe2f08629209cb42973a6062095947ad6984164ec5061e2592f2b29d95542c3c60e1950a54c9c6e644591f7e3a595391eb3e2664a8f2a49cad268df5e2c88fde391ab190a7ca2a2a388ce1df9dca0a7a43626858df5c0973562fd54a0bc58b732e907284a58ab0958986561998602d99cd23fc8fe08257031c2a0925c0584f330a339601cb0a2d683de2e657bf2cf9c8d5decb4637b8de610a80760df577767e991212e99655dccc0e117576f44d8e115c8d96a690847a5b55403652999a11e96b1266c99a33553eb5f18abd43fcc0e33c4d732c487fa4fa4c2319f93f2505942650a8b0e4f94b735f999a61599a5123cc186a6447ef006801e2a787466eba9a22ae82f21fb89f623c865269548f3006958691c886a2a7804221682d6610485b93c86291d1dbae0068aba78887465618186217814a1979a551d1de220069722258a9a22aea06a930821e0678072064825a5c589921d188b635ca17e2168d5e35a8e9233c8aca2dc88261ee4747788801a5c889620878072096899206486a281380c6930819e05ba06a2a8a9a21a68c4a314ab2e4bc874604490fe737a8de30888f23508f32289897e2f68d6633c8ae23688afa365949251c926a4f78aaa1f18f0f36982663c39065308df4a213869a4bcab2e314801a2ae8eae35296323088dee3818afa67387c25db8d9652494724f794024e9576f520946a4f5939e500cda664e51bb5098d96505513f5038d965004c23acba6527688ae237a913d1d1c69a78889620878072006972281aa4c206792f20648c221d19cde19191fa2314c23788801a5c889620879bae5a68c522a88aba1a59cde58ca7f923cc96246e88f29c18c5a308575f255801a2158aa27e98c4a590cc5259047a35c587a15c0c31e2d881a26328d7e451568b1a196dd118c3ae2c1438b1188389564c4626a35113118911104be08204b4f871188f85086c462086558f1189c25562c462711501311890110dbc4620db4123118812126fc46226f4cef1188ced44ac46244a498b262812d272c46227254a7529812d308c462308461311886110b5c4620b54f933e4812d55ada8204b4bcb2f2812d31dcc7604b5543827812d54edca204b54ab8e3812d0cfc33e04b548f62d812d078c462078548b11898bd136c46213648c711888c551ec462601546f118a03540bc46240b545f118a8cd511c462ac75423118a9e54f6c4627214863218812d4e8d91e04b535f118aa894cde03204b52f31189d114b4c4624d74d2b34a812d499c462a51521ba70812d474c462a5b51bb8b4812d44ec462a595137118a5a144cc462a525087118a955412c46274f500f5ef812d3dec4624864f6f118a51d3c7c4626f64eff118a81d26bc46226b4e631189c89388c4626ff4dc711891b9364c4629614d8f926812d361e5b204b4d83118a4fd327e50204b4c97118a071323c4627ab4c7382d812d31bce2204b4c5b118a3e9315e32204b4c4f118a235304c46286c4b63118a19d293c4627fe494b118a15123cc46283d48e7118a07522ec46241248b31189b69225c46236048671188f1d1d6c46230446f31189b6d0d8c36204b437f118837d124c49204b4453114812d112c44a04b437311883710ddc4620dd46eb313812d1a6cc5a04b462b1188c71117c46211743670d9812d189cc5604b449f127812d188c4624214447111812d113c44e04b42336f4a36e04b417b0c6926608c93da05e833e62a92d218aa4de52386cea1da4e618893a231ba9e64cd86ca1879ab10c6c17a1a5817a08c93da1b38626120875908cd48a05e833e04b869a08c92d21a3a02e517a9e60c646db0139aad08cc6da1a68232474817a0cf812e44d86ea12f82ee637a02e01f945e) (ReplayFast.packedGroup 6 0x1c8801a01093de0308eaea94a0a27fda77638da5eeaa89372910864a4be93d205f96fe0d68e2206281d25c9418ba9b81d67e3826a4f540c3075802a4f7818a19f80c24f8a44e0cb91a67e393d65b78a9208e9cb27ce9096a9b9de9062cd8a3659f764f540c3075804200a8e3636b80c2796aaa2910820e0c693de006867e7e3838a4f593ce365a5aa16c909217e8ffe2f18f69030cdae38d81d64f7804200a801a19f93d203086a2910830e3aa831a31e8c2e0cb91a67e384664f5aa6e4be8d962a4a5aa0d6908a0c28f722348596247823a78893cd030c1d64f7804200a80c2062820f0cb91a5062c1d60069f8e11993d6a9b8269030c1d64f48e364f7804200a801a19f937205f80c2a1c831a30ba67632193ce2a8832e4699f8e788a72a4f582423658a9216c88d2a9b89169e5810a4b8820d030c1d64f4937205f804238d93de00a832e4699f8e4f58d96030830e0c6aa063de8c2e5df9b222d8a5ba5a040c3075832e46980424f7802a291867e1938e9203090963eaa91a1cf92fa17ea5ee7ce8ee23de88e639940c30759f8e4f58d9619fa32e292a5aa4f38c1e05e9e2297b8f6e399402b00a8eae1829c969088eb692b402b00aab0a010860a06284b60c1801a0ca9e6e49a8db613aa42208da47e796817a31e925a30ba5aa423905a9198d22245891e2498b8a494924a788a56e28f80c28ba804601ca7fd13aca92365867e1ae96de72b9cd608e90922749e223ff92522678c3a94884ea481861676944eb0e686322f8a3ed062c1d690c832a062817a01084ea1bfa47e0c1922249a86b230b9e6e3de99f913ac17a908832a497922249a80421b1a5a9062e57a9088306a9d867e0ca925e488926a0cb8d962a48e2a4589cae735907e42490962749d0e3ff8faa929899ea46925a481975e7a8a52100ac02a182818a1ae86b20ca823749ba45e488418b182802a0c1801a19f832a0108a9e49a8a3695e82d649b8e2a79b861206290a242a90823d898ce49487a6231925a47f9222326a91a1cf84ea48185fa0e0a9a5062c02a182926a95e926e0c19e6e1848e2a0108722006867e39f8c7a0629222929a91a49692062ac87a6255a23a2f68cee357418b780926a010801a19f86f6231925230e98ce4238f52062a43e148920610c835a123418b065818a324958655e8235231de2295ba4c20659585184de0249a8e2a010801a3e78fa2743908263392521e99e2249682468659222324a4c1182c1d690c402b075a432261801a0108a9e0ca8a360b5802a2ada47e1bf861218297564889e621ac9681182c9862a7802a2ada47e30180420ca8a361bf86120b58db605e926a30b83060069bc2095824679b99fa1ac830a48889e232492060d6972d00ac0422a7832a28d82d605e926a30b872249b8ece1ae860a362a23a44a802a481460b92e907e743975a48886f668042936fa8b3a18a41d7010830607587220a4892a5a7832e18285fe1aa867e16c817aa1888c524ac7225a78d8a3658ea5231d1a22918e362ad859a0c18ec2aa8a5ee47281d246383b605f9731182c2921c881d60c1832e5a791da434836f7e3a1690a5de5256142930a5829207586aa0ca926e69f8eb69ac42971c8860a38d830e193aaa2a18a8720a4859a0c182960db8a360bc8476785a06a076a4c2302436f182872238d830e192aaa2a18829216683060ba88c689ba4d6191836e86348c71c88aa20ba830616685fe0a4860aa1ca86238d830e193829628f8a3619287b228d801a2318dfa62e892a2cf899aac2492b8558afa15985625e3429732b8ca238daaa23b08dae2ada58224a9e220bc8cee299829632598410a5c00e005a26e0a58a1e1f99ec29fe492b00682ea4279e1681a81da24a825a01c820924ae4c2823460b0a481d617f86aa19f817a3af85b29ab832a3658f9e4979d0e2618a9e28d82d6761926e2ad84da1828706257460b2ad9e62610429307585fe1aa801a19f8a460a48ab638d8dae182a5ee190a7960429f3a05eaa42280827209282ea6f985b255292e29058d8a217820e71c8969182cdae2ad9f8e29185fe166867e09a93320d6860a05eaa9630ba8323e9905a24aa5c24e7a99e0e1950a252982524ac17a30b933231ea27e34889162e39e36510460b0069f8e4cc835a38d8ab6291859a3b0a5be0c383b64e7864a0e196fe388982509ace3619f8d9616c817a3b0830ea1c826a192864e0068a465bf8e2232b8dae38d8ab6610994e6d5a3f60b1821d16ccebe9e44293291872207585fe1aa859a0c182924348d9616c933e0d6860a24a864e3a08f6e2528e223914e8361c801a3a08aa2788a56e9ca82425214e8352e946633b8a5b30e986d24ad33e0d6985e3db894a3889e226c88c3a519460b4cf835a16683061c793aaa99860a388902e64f460b53394d28f9982d16cc01a11986427ce871e55c956e5ba82ea6ae9e62239997211a98950a4c7220759f8e1aa8f32520a6b2761426b32eab8d075c26a07586aa52487060a485b2aca9422))) (q (ReplayFast.packedGroup 3 0x1080c200a827e18d8db607585ea72f86362918bda77d83a209f801a0ba824e239954a2e99842354a596a86958909ac02aa0980c108dc02a030a826030802a18d820e01082368a1a44656f864a680423700a80c20838636010827e36d81d6776913208d826a0c6a9ce291867e4cf933a30b96de4cc824e319981d09ae9ce7768b2a981863609f8db6075a2fa006867e7d69d164cf933a4c78e2a3fd93320939a6e2a7938609494b26489e8508dc61694c420f36d827e18d81d61c88eae7259dda01084a244c9f5a2bc97ed075e59a17b418b01da88a0df40c300a8a460758306) (ReplayFast.packedGroup 2 0x30cd4a3b3402b030802a09f863636d85ea291804208386fe6e1818a653872a655420f00a80c2010863609f8db617a8a4608d820e09aa88a0dc426b18d994d083c23600a80c2083863619f86164cf933a09a96de766933108dc72208d8ece))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18427031855117),(2,7298155903778819076),(6,163),(7,14662792461969),(10,49578527),(11,17617463607341),(13,1182883855148667400239),(14,75820),(16,96812),(17,11152187264132),(19,49349180),(20,67205180),(21,1893062500639052809),(23,9432438199556618),(26,22280832846357),(34,2346345298502241243145),(35,1182883852813819207199),(48,17695059071680),(55,9024754859204267),(72,12942122764845),(74,13766483845257),(75,33602493996),(83,713739135548108042061222406),(86,1182883855357919393812),(87,16518482035216),(88,28507699805),(89,14318921349137),(90,17482177905228),(94,122992),(96,4006810751190003367),(98,8670223680213549),(100,13078485607044),(110,7294318956584580),(113,11770663865476),(116,14179607584911),(117,8668368259075222),(120,31870261293),(121,7327705985195528),(123,4477020779348535),(124,4186672297880359484),(126,14318919776273),(134,5851883155249705),(136,4583130353958453829),(140,4331211076184144036),(148,7755223844334725),(155,18347959796963803289910040523326837102220292),(164,4277238523875133997),(165,3843235783009182346),(167,2996110820127246),(168,4583130077990263365),(177,1163827536953777647329929),(178,24736245896),(181,15147331832365),(183,1144938179531868026266786),(191,14868013200008),(192,54595601),(195,34291180222),(197,41757838),(199,49888910),(200,6768476582125710),(205,2217435532710757042752),(206,34283296927),(207,98860),(210,105004),(215,45666839065),(216,22726117932),(217,30780246572),(219,10878250428481),(220,30645766701),(221,15690632595501),(222,31316855428),(223,30644963373),(227,28681277053513),(228,4620181770076516514),(229,20217633197577),(231,1206476516632765567159970),(233,8178673267856036),(234,3897595155639242884),(236,12531015438503),(237,4619511816911409319),(238,15828877659782),(239,15829951401606),(240,15829952974470),(242,4618172472159698985),(243,14389804357263),(245,16593534132872),(246,15967658250281),(248,2236405538076710489250),(251,34272272042),(256,1182847226295195308604),(257,2364504306296068046889),(265,8176609665829017),(271,16518491988013),(272,4512205964880409),(273,45962796),(274,23533000236),(275,44897836),(276,61691436),(279,16103756338221),(280,4367733275011927714),(284,61962410),(285,33612214986),(288,17693168448112),(292,31854512684),(293,16868134976171),(294,31859231381),(295,25277581356),(297,31720032300),(298,31724753964),(299,31724754084),(300,61962404),(303,13080231231108),(304,16593264662181),(305,4618313341976478264),(306,24731742225),(309,8390120671074351),(310,4331809623769197101),(311,1163826959576649649171590),(325,3465178944296222783),(327,16380648574094),(332,1163559481751226640831625),(335,32528492178),(342,16792264405043),(349,16789594468885),(359,98964),(360,8175853332622899),(361,10911423485731878),(362,15972897474601),(363,9024754188123298),(372,2310316863656844817),(373,16789596842532),(376,25549696675),(377,2272956331818945424521),(378,8668368259077782),(380,3429222239252845700),(392,4006951485453440045),(393,32408717868),(394,16317982808109),(395,14868013200020),(409,25272850052),(420,1163753641890541595077257),(422,32408705580),(423,9018898774252045),(438,17617467242552),(439,9022071166561945),(440,50687647),(441,14179207298191),(442,32408720940),(443,9024754053905570),(444,31584496173),(451,48062111),(453,34273574553),(454,4582918419581820480),(465,16588958154385),(467,9055396486008984),(469,23533014687),(470,17271987442733),(471,16788125427728),(472,8988608268682393),(473,50672273),(475,66936364),(476,16524812590254),(477,16243077732417),(482,37294097),(483,1967268544432590345),(484,2254794616010715668),(486,16248586211985),(487,8176888834756741),(488,1163753587528209726510212),(491,15696548434117),(492,14595962014340),(493,15695472822345),(494,15696547383940),(495,13078485603460),(498,1206420780084259341287056),(501,4582425144722485785),(505,15833181032070),(507,16590031896209),(512,1876493624525753364),(514,2093335253306581512),(515,1163753714054096768537220),(517,2374611794126635871369),(518,605617779863139998005268),(521,1163965887745850637102217),(522,14592593963657),(527,15970888681608),(530,13839371951271),(534,4277660737147869229),(536,16593130987052),(537,26485017133),(539,16108059989642),(547,2093475990794936844),(548,16520105230924),(549,16448427478573),(550,1211199173179659207666840),(554,7754327135428745),(555,2143576285511264837257),(556,30644972077),(557,31730014916),(558,12529939848749),(560,4620357342429540006),(562,83520),(563,2996110820121608),(565,11760318273576465),(566,11759150042745870),(569,32926673453),(570,3590998261305512070),(572,15209863127691),(573,8811238062104719),(575,7755151769150094),(576,16383207118022),(577,14321487285390),(578,28362955307),(579,4294759441364491396),(580,16383071587470),(592,8950049119174719),(594,31853726253),(599,16243340901421),(608,14821020293719602),(610,14248457082412),(614,4403830239999863341),(616,2328263024805976649),(617,11970670340647444),(618,11970670339852308),(619,16868810246701),(620,7048441744134788),(622,32805067465),(623,16796184021549),(624,66943139),(625,30645766793),(626,15146917382701),(629,10913279717174822),(631,16792833575060),(644,34423820487),(654,9023434247133709),(658,13378874294458428),(659,16446950020141),(661,22279223282185),(662,8314798604573220),(663,7732475925962986522),(668,8458289309571614),(671,17281662946454),(675,6849983777411738172),(678,8494098758845585),(681,3609013347950812169),(687,16934843550870),(688,12815647716448300),(689,7281835314229838882),(693,16247379040901),(695,4511742502628858003),(697,6627330270242873),(700,12666412489257),(702,16790412388397),(703,2180902048710804921353),(704,9023988857634867),(705,16661580728482),(707,2310320025832297020),(712,3877714062514761),(715,1155123350046239914009),(724,17623912874061),(725,4440873402391592),(727,17616119857173),(728,32122936877),(729,16042700419222),(730,11970670339830292),(732,17624981907584),(735,4620003017544997384),(736,16655661743758),(740,9021795216755384),(741,2254760661220179862573),(744,213845),(747,8531210907521698),(754,4349539930850546220),(762,17480562573870),(764,23380215507481),(770,16451657373322),(772,16103352639021),(774,66928270),(776,2346562741226744119360),(777,16520107335761),(783,16793362278464),(784,21246310465),(785,20438906945),(787,31316054573),(789,112684),(790,31852931629),(791,20433633809),(794,66968766),(795,32400301612),(796,31724756524),(797,620129226451101604298703916),(802,15904050614934),(803,16868546303021),(804,6168417304649348),(805,32926664749),(807,16588957894700),(809,3897384050215954577),(818,17625267687637),(821,8601230931712085),(824,3898581832712670854),(826,17487022103726),(827,16868139702317),(831,17623381274281),(832,16386971770993),(837,24737821332),(839,1182883749601334042189),(842,9023791439106604),(848,17481641034312),(860,2021311739013894660),(863,4602237942708659886),(864,27291899437),(865,12942122747948),(867,32400841260),(868,4421703078139220525),(878,34290362002),(879,32663236255),(880,66965167),(881,8246431608280109),(882,8140671397224086),(900,34423820472),(904,32927468077),(908,32399237765),(919,16661581484706),(920,16868142848045),(921,9023439911321645),(922,9023791847809191),(923,4313548934117409940),(925,7444458927821200973),(926,13449243309435966),(927,13449243308645438),(929,16520376819793),(930,17546997218948),(933,17623904485421),(934,17626477227246),(935,17626477227198),(936,9024755127647394),(938,17557085609150),(948,14937944845480),(949,2021313870263504399),(950,13150294198927),(951,17626475647177),(952,17626475638968),(953,2365605300280283996322),(954,221977),(955,1893942731504359945),(956,3609507099540793993),(957,207625),(959,16309511069229),(961,187149),(962,32400826001),(963,600609128559294159794696),(965,219929),(966,8812409389685445),(967,31316855341),(968,12668305177144),(969,14039999611417),(970,203589),(972,17483251647060),(973,28642218644),(977,13694354521346087),(978,16999530716318),(979,23381421625876),(980,217901),(981,211759),(985,8493269818877073),(987,22591908397),(988,215861),(990,8460705111548461),(991,222005),(992,211767),(993,4349823121656666665),(994,215863),(995,3320923432240312328),(996,7191382291720748),(997,13836010201733),(998,32935873173),(1002,222017),(1003,32125832847),(1005,201541),(1006,6520674013221508),(1007,13764334261897),(1008,4620357345914997380),(1010,16799274392101),(1012,31591069871),(1013,217933),(1014,211791),(1016,217935),(1017,16383070510219),(1018,8988814843921561),(1020,6168419049741956),(1021,2310249450928633876),(1023,219989),(1025,7444104811786046486),(1026,6415535501557398),(1027,8531211309368364),(1028,9024754995808301),(1029,14868147417735),(1030,208745),(1031,20217631100425),(1032,34420672723),(1033,166669),(1034,22279762250253),(1037,4758337235311401481),(1039,27971127435),(1040,4620498977575507128),(1041,16247379040907),(1042,16524545479213),(1043,4620672901190340775),(1046,217969),(1047,6133853018201734),(1048,6168417304645764),(1049,19252876423688),(1050,25809665553),(1051,32936921749),(1052,17555875549858),(1053,2254758968997027281416),(1054,2226658904811106280068),(1056,213885),(1057,17616925430317),(1062,605636406539059761016879),(1063,4421952535086082722),(1068,12944004383282),(1069,4511354510036213796),(1070,4511002252253669924),(1071,114324),(1072,16799270758445),(1073,16237672548884),(1075,8315214016567828),(1076,8744173077047),(1077,4403829416445663277),(1078,49349185),(1079,16791486146596),(1080,6696735331081764),(1081,8601229867436140),(1082,16867872835732),(1083,292715718190990559978861123085),(1084,3067664394171462165),(1085,4257672568673432109),(1087,8953285389671595),(1089,4421882510738265222),(1090,25408907411),(1092,2190108324178457098797),(1093,34423815864),(1094,64072388),(1095,15898941149832),(1096,16792295123061),(1097,3824127777758801424),(1098,1211143706071354966081581),(1099,17624983483028),(1101,31316060717),(1102,11567056100397),(1103,7473268895554624),(1105,17555997152415),(1107,16937801314457),(1108,4258307129145063480),(1109,29980962960),(1110,1848139093323991232521),(1111,3826100923738925065),(1117,3947875437662217),(1122,34154315905),(1124,3608800588665467401),(1125,8600955257974450),(1126,9022548440860800),(1127,17482441613935),(1130,3609646665553687049),(1132,4403973796874766487),(1134,28504549952),(1140,620110290866689328277702701),(1143,16999529140376),(1144,2263985301754173794961),(1149,785376304128700459016),(1150,13218611277881),(1152,9022547631876224),(1155,4581578658210390537),(1156,16795920589988),(1158,8493546443186732),(1164,16520376848465),(1169,49901215),(1177,22591902253),(1180,4582072756907572776),(1181,16386965430889),(1182,2346201676996749065768),(1186,16593262018640),(1187,15212957750431),(1188,2272270620561327335050),(1191,4582072755541016094),(1193,16317702818857),(1194,3681703568247914526),(1196,8457464681127966),(1200,2292126540332028433),(1201,17616928852096),(1204,8458832482179629),(1207,32945580211),(1208,4511351342090493572),(1209,34426713278),(1210,32931924617),(1212,16309914768429),(1213,15903245824167),(1215,15972892756009),(1222,14592597373077),(1224,21246320764),(1225,32945592030),(1229,17205148073516),(1232,9024754995808445),(1233,8458432407446080),(1234,8460291869331529),(1235,3338937695614604425),(1236,4620181694369058438),(1237,8248979208379019),(1238,16792833574968),(1239,4331810036355540013),(1240,16792828323876),(1241,305095279384833594351319846953),(1242,9058908439412398),(1243,6767929773030943),(1246,4330716840452742720),(1249,63810231),(1254,4620003024524319292),(1256,17006119437356),(1259,9023585683308657),(1260,16042289099429),(1261,17005848672418),(1265,2291988140651474991),(1270,32677943853),(1274,4223406572419237014),(1280,16241731855405),(1282,2219576780765041172),(1284,9024205912121506),(1286,4602306453206556322),(1288,32265787949),(1297,25277057581),(1303,8422353468739117),(1307,11980184308269),(1310,16446950297133),(1314,3429362909091271725),(1315,7191382291712044),(1317,15972892217385),(1321,16661043303980),(1322,17205419906604),(1327,16248984358957),(1334,25953390757),(1335,8108098900808866),(1336,8601234563483756),(1337,33749059746),(1341,15349182973993),(1344,17557215627426),(1347,17556679805090),(1352,8811378326997060),(1354,16035036089990),(1355,1552450439530025652868),(1357,16520780027977),(1358,15143562465324),(1360,13081980263980),(1362,11153129673862),(1365,11153936034449),(1366,14662795871391),(1370,1088250649245951154784300),(1374,12597447169156),(1377,14659030946950),(1378,32677140525),(1379,16524814698541),(1380,12942659635757),(1382,1016519721563463126084),(1389,3843235300226965129),(1391,17616928833581),(1393,14593399007876),(1394,1921997211314451157518),(1396,2310283152688701079211),(1414,6520538316996649),(1419,16524545464485),(1420,8706237800749730),(1421,2365587071120497211400),(1422,12048903512712),(1424,1140280484668453644768418),(1431,17623373893692),(1435,4223477354694022306),(1437,11565311006345),(1439,8494579795200162),(1442,2310320025829129748),(1446,7048439730082438),(1447,25811300496),(1448,2365551221556785536674),(1450,2365785408737402523792),(1451,34423548600),(1463,1182883853224522038804),(1464,34419863703),(1467,4512023977606617231),(1470,15968194580525),(1471,8988814838162594),(1472,8988539676860973),(1473,12048901414532),(1474,9023445019983949),(1476,9021511193108497),(1477,11153935504516),(1480,16799272331309),(1485,66968735),(1486,6886012573481468463),(1493,8988883288415906),(1497,27832958609),(1498,54534665),(1499,9023991546456621),(1500,16447353721901),(1501,8316591374129199),(1502,9059242625026605),(1504,4620358173518319270),(1506,23929571852),(1508,7294317211491972),(1509,3320429744669083673),(1510,5957311072113801),(1516,12529267931686),(1517,25549431961),(1519,16524545444397),(1521,33213237410),(1522,8531211309390498),(1530,6627330270242872),(1531,17480561001000),(1532,16792295131284),(1534,34423558357),(1535,4439367419895815815),(1536,9019867572283520),(1537,6489131617622183433),(1538,27022149785),(1539,4619017311823659088),(1540,32262667905),(1541,4618383303241695294),(1542,7261129469144719),(1551,16792828307501),(1552,31720032301),(1554,17617462034477),(1555,8493684152421521),(1566,16792833582244),(1567,9024135424715401),(1569,8386824561576046),(1570,34420388009),(1572,23380213668425),(1576,12528190827145),(1577,7048430181699601),(1578,4439156516737329802),(1580,6696455190109737),(1581,9024755122128017),(1582,4602273200239371426),(1583,15140068332678),(1586,34275419306),(1591,17555720577581),(1593,3644901477547057806),(1597,4620001784357781612),(1598,3321064861217082376),(1600,13287730782332),(1607,32946903705),(1611,15903245824169),(1613,9024754725537954),(1614,13148952006673),(1617,16455272319021),(1619,12667243753517),(1620,17624594485905),(1621,13079560617005),(1622,8317003665267213),(1626,4620179704458846765),(1629,15965241806889),(1630,14864787777672),(1631,4258728101983330349),(1632,6696184630023300),(1633,11153933145220),(1651,2272848033490703029380),(1679,305071034699753854699164210308),(1685,33612737226),(1687,1211282075159989040270498),(1688,3699591022661129),(1691,55937177),(1692,1211282129344266468938402),(1693,32262669953),(1697,4620285322802036816),(1698,16241699080725),(1709,25546276491),(1711,4618383715553279027),(1712,41756302),(1717,16791456205333),(1721,4403830242415782445),(1722,8458432946446984),(1723,2365533020839199674900),(1730,4403762352959352994),(1731,1182883747260700057105),(1734,2310320025829145620),(1735,64345812),(1743,17487022115502),(1749,64346835),(1750,32397163708),(1752,10280714513697284),(1753,32528492181),(1756,12662664876581),(1757,20574442630),(1758,17616926231193),(1760,24736246920),(1761,48050824),(1762,17693168189081),(1763,34426707134),(1764,16383207117454),(1765,9058902111215646),(1766,8142874722520726),(1769,8460704180427947),(1771,41755271),(1772,16865855118026),(1774,17209454057099),(1775,8706511870202564),(1776,32805857940),(1777,4006951489757084331),(1778,17624055783625),(1779,14661984791688),(1781,32805062804),(1784,27432946341),(1785,8811376984816277),(1786,16318115461330),(1787,4331810036355540172),(1788,32130567823),(1789,51728549),(1790,199463),(1792,15828877659791),(1793,13766482534537),(1794,30645766788),(1795,31853726340),(1796,33750622413),(1797,8953355325263054),(1798,32274470565),(1799,4637526219185287830),(1802,26757124263),(1803,4404040798364584082),(1804,2310320021797884441),(1805,16317982808177),(1806,17005031803545),(1808,2310320021934203935),(1810,30783661714),(1811,104124),(1812,496790094862269765913604),(1813,16524545479372),(1815,32931145362),(1816,60140237),(1817,109244),(1818,12939701855364),(1819,4006810749442281639),(1822,16868546291916),(1823,17556276605081),(1824,3321064861379665544),(1827,16524545476653),(1829,67239607),(1831,27025822361),(1833,8812271953355915),(1834,66928281),(1835,6849983777411741756),(1836,13378805574973505),(1837,4348767320188208273),(1838,4439367835568378503),(1839,48050836),(1840,595945812159428046952149129),(1841,14868144796308),(1843,6146009968129091592),(1846,29712019103),(1847,93855),(1848,215893),(1849,1876493624525727752),(1850,2347050187718836706440),(1852,2292234641039718455),(1853,17624595013833),(1855,55933081),(1856,96277),(1857,17212399777951),(1858,13449243308622391),(1859,211839),(1861,17625266885304),(1863,6886012574027243039),(1864,24736245907),(1865,8175708781978172),(1866,31854512779),(1868,9023166913530921),(1869,66928278),(1873,34290130079),(1874,4602273061310914210),(1877,8177645701649031),(1879,15147331818117),(1885,8706511868364936),(1888,9023172831717560),(1889,13449243309403679),(1891,1159132840584402526343812),(1892,17623247057065),(1894,28636704409),(1895,17209452240589),(1897,1182847509348702779448),(1900,49888918),(1901,49888921),(1902,17624998465240),(1903,34423795863),(1905,196465),(1906,22962928652814),(1907,26749511816),(1908,14596634151561),(1909,32939009701),(1910,34420649625),(1913,13484419343480888),(1915,8495405637407428),(1916,14595962262169),(1917,16798747553975),(1918,8670227180917398),(1919,33200091796),(1920,109189),(1921,45956750),(1922,45956753),(1923,49903794),(1924,16247379041997),(1925,28494080647),(1926,7472853366680201),(1927,8177645567419016),(1928,105108),(1931,112661),(1932,16937803682488),(1934,14045668520580),(1935,48053902),(1936,10351428197436934),(1939,4511953608862442189),(1940,23532479111),(1942,34290114223),(1943,8600956737515656),(1944,7826077123959979),(1945,276136600307031751799606276),(1949,109204),(1950,10281058111080964),(1952,16383207119558),(1954,6633810856246811153),(1956,1182883747329690066463),(1958,1163827537165161588665478),(1959,1948551218563944980),(1961,32399250065),(1964,14595962014345),(1965,17625266899669),(1966,23376050819604),(1969,16592989691590),(1970,17557083487415),(1971,34420657848),(1973,17209450134687),(1974,34426711230),(1975,34426711199),(1978,17486879217319),(1979,8389854532038313),(1980,33750620868),(1983,27824829063),(1984,1182847721010469317140),(1985,9857678887364616),(1986,15967658264617),(1987,9023166913530517),(1989,14868144796296),(1990,33200091784),(1991,41759374),(1992,28507736741),(1993,45956758),(1994,13449243309407287),(1995,64087735),(1996,34426713326),(1998,22722979985),(2000,17555873968312),(2004,17624998433433),(2006,17625266868889),(2008,34426711278),(2009,16864778488452),(2010,17624576897684),(2011,33191962760),(2012,33618519730),(2013,64072345),(2014,13837351069841),(2015,8460704180426383),(2016,14868151087752),(2017,16383207118025),(2018,34290130110),(2019,109209),(2020,1995857725152438591620),(2021,16247378249867),(2023,27824827531),(2024,16313948932740),(2026,17624998441129),(2027,2309826275586629134),(2030,34412523177),(2031,923708835994542283268),(2032,16455819415183),(2033,16518488326696),(2036,16586001699464),(2038,8636626986706594),(2039,8175443316134564),(2042,67207864),(2044,16937390539448),(2045,34426708655),(2052,16866929110707),(2055,9024755802143919),(2056,16589229740677),(2059,105148),(2063,32931145365),(2064,33199580821),(2067,14592593963652),(2070,9020141376438317),(2071,26883437141),(2072,15696548432533),(2073,4620181701085978283),(2074,28494080651),(2078,6414433838246534),(2079,25277581357),(2084,25547325073),(2086,67239583),(2088,16518491996726),(2089,11759150178277902),(2090,7331016101371945),(2094,50675347),(2095,32399241873),(2096,30659676804),(2097,2310320028923227679),(2098,49888915),(2099,15969947823752),(2100,2143972039743123820678),(2102,67207870),(2107,16317296233608),(2110,16314218419850),(2111,11702187084308),(2114,2051487103508289498246),(2115,4313618889333612168),(2116,8493823476189841),(2117,4439931887864602281),(2118,29712021674),(2119,8174410239388293),(2121,9023792653377169),(2123,32805857988),(2124,27961664133),(2125,4602480794114018950),(2128,4006951489757085355),(2130,9023792384941711),(2133,12254926890029),(2134,16524537583269),(2138,14589773260865),(2139,8175715613692455),(2141,41759295),(2142,17625265851096),(2143,31328406153),(2144,13766483585673),(2146,2365369490963500667452),(2147,24742807700),(2152,14389802781321),(2155,3699934612167178),(2157,25550745665),(2158,14934711012484),(2159,17617467277377),(2160,17625264517273),(2161,7259960295104138),(2166,3876132708717081),(2167,16455824414833),(2168,16313948112969),(2170,7259959083209865),(2173,16447352950406),(2176,10312046829900804),(2177,15349185071145),(2178,12530342776457),(2179,15828877659785),(2180,7048441743351945),(2182,12530342776463),(2183,16448428265639),(2184,4582918419584704064),(2185,15829951401609),(2188,665327331016819347974),(2192,29979920429),(2194,16037322251431),(2197,1885033075555321270823),(2198,56986277),(2199,29970737288),(2201,16518489899566),(2202,65632419),(2203,14179607584389),(2204,8531211577286306),(2205,7191381609062976),(2207,6633810856246812717),(2208,16929735394966),(2209,24607806105),(2212,34291180270),(2213,16592992837325),(2216,29046966420),(2217,55937172),(2218,2226604753794581728388),(2223,14664815953041),(2227,17625130037417),(2231,128660),(2235,4331669437093847689),(2236,23930939539),(2242,7331833062660621),(2244,14539958843371039),(2245,11978433175173),(2247,8988535253984406),(2250,17624593182904),(2252,8987161403160715),(2253,4331843912636899470),(2255,16315023723157),(2256,4439931887864606383),(2257,27824827537),(2264,4440177901580423830),(2268,16383071558791),(2269,17693314196110),(2270,32927468164),(2271,32927468169),(2274,13378874294442541),(2282,6021283025603812881),(2283,32677944012),(2284,108220),(2285,5921439236297348),(2286,6019629290723229201),(2287,8670640303837831),(2289,14590714915474),(2290,32274501324),(2291,16524543891627),(2292,32274486981),(2293,34275424426),(2294,25281258644),(2296,16232983321105),(2297,4006810749039628455),(2300,30645766805),(2301,8989227832695505),(2303,14595962014396),(2304,2309826275586629137),(2307,8668436978551961),(2310,2051487103507484191878),(2312,17475181249055),(2314,7825802248416918),(2315,32132375176),(2318,11759356201950751),(2327,34288791215),(2328,8354461990884038),(2331,2272956331817464852147),(2332,27702433451),(2334,16315023724741),(2335,66968759),(2337,17611280678929),(2340,17557075357359),(2341,2273262788112292355734),(2343,8601221393867309),(2344,32397162665),(2345,6886012574018330143),(2346,7472851218407561),(2348,67207855),(2350,13378874294460973),(2351,16247378778769),(2352,32400286350),(2353,16593123117201),(2355,4186567089708147336),(2358,16242537164845),(2360,2310249451334432788),(2361,105153),(2363,6414433838246543),(2364,16317309628629),(2365,15829951401615),(2370,13764315349535),(2371,32927468181),(2372,49903779),(2377,16315023723140),(2379,28636689032),(2385,12964290093176912),(2387,16593127055053),(2390,4331774299940685968),(2392,8670293209736358),(2393,16589363972232),(2395,27560583819),(2396,13449243309431870),(2398,66970295),(2399,8495471129881752),(2402,55405747),(2404,15831159361167),(2405,32946903764),(2410,13378874293660205),(2413,8672154281406121),(2414,32946890917),(2415,34291180207),(2416,34290130095),(2417,13218599694873),(2418,29973568041),(2419,4439156453128106121),(2420,2347246865331660602511),(2421,32943220915),(2423,16386971730545),(2425,310085905487173550798829588),(2427,34288784025),(2429,112833),(2430,31854512772),(2432,1163753641890677153403524),(2433,64342227),(2436,5588936221332884502),(2441,8636831934548116),(2442,17625267663001),(2444,5444222898795205134),(2447,17620553760818),(2448,4511355059797308040),(2450,12942122764932),(2452,4187445528637297316),(2454,14179604701327),(2456,16520779472969),(2457,17480564637215),(2458,16798746767543),(2464,25281507977),(2465,7261750336716817),(2466,2273100658525699920039),(2468,8460429710954664),(2469,16040144767620),(2470,34421983928),(2471,3970782161138690185),(2473,27026076295),(2475,11267811955735607),(2477,4512343795203127),(2480,54353567),(2481,45956761),(2489,17625256383129),(2491,16656067552917),(2492,1182847721010468524564),(2493,15697218472580),(2495,15833585258121),(2496,1163827537165161992891529),(2497,17615046115373),(2500,4439367835569164935),(2503,32784836625),(2504,14587878474265),(2505,34271477401),(2510,17620688266905),(2513,8953355317894287),(2514,15970888682632),(2517,16933231366806),(2518,17624324747476),(2523,14320680915592),(2525,67239614),(2526,3876132708717076),(2528,22722981000),(2534,5357938585176137),(2536,33199580818),(2539,34271477393),(2540,27022144150),(2541,2290824721524350484),(2545,4439367421650088597),(2547,2263912680934764524181),(2548,14595962014357),(2551,128700),(2552,64072340),(2553,2310319197164163615),(2554,66944129),(2555,16724382543510),(2556,27567399566),(2557,17624589233833),(2561,17624594489513),(2565,12666410129961),(2570,61164169),(2571,3717099120264025222),(2572,5769115597764849193),(2574,8460705126259886),(2576,16937388429977),(2577,4331774300477556880),(2579,8812748684743826),(2580,14593398482057),(2581,66970271),(2582,67239599),(2583,28642216084),(2584,66970287),(2585,28368513673),(2586,15969948371080),(2588,66970350),(2590,8354738748100776),(2591,11565311005257),(2592,4313616686947848868),(2593,16315023723145),(2595,31321311876),(2596,5858627394517110824),(2597,64333477),(2598,15828877396617),(2604,12943974758441),(2605,31316855445),(2606,16868810248357),(2608,16451656322694),(2615,34272269471),(2616,8458293877201472),(2620,8175715633625129),(2623,1025688344169342310921),(2626,34274895007),(2631,32797451428),(2633,32795871289),(2635,8175440747319817),(2636,12664957903493),(2637,9019866230368905),(2638,785376304132727777288),(2639,2051487102957728377993),(2640,1948551218833166868),(2644,16792295122964),(2650,15965234418188),(2654,2365551221281365515938),(2655,16243077705773),(2659,4349895001157473414),(2660,29706755211),(2661,16240652343828),(2662,4403828986244508173),(2663,12530342776465),(2664,32400817809),(2671,9020686559400521),(2673,8953282166611115),(2674,48050697),(2675,34423795353),(2678,23380213668377),(2679,9024754995802316),(2684,6633810856246825037),(2686,17486997160464),(2688,6633810031202570793),(2689,16731107859630),(2692,24467505721),(2697,16380780371468),(2698,3665026476184084),(2699,7470652195152009),(2701,17620690103961),(2704,14868143219335),(2705,2272956331818946997391),(2707,537784795454404140086353449),(2708,17479208567350),(2709,17624998440617),(2710,32400839364),(2711,34423820439),(2714,8632906588164137),(2716,12528184492607),(2717,17478142427711),(2720,10875024736798),(2725,16521162434625),(2728,34291180239),(2729,24870451240),(2730,14536653853463054),(2731,9912952062480),(2736,8988677405264034),(2738,1145039690876508902609570),(2745,8458293872984109),(2746,13449243309403695),(2748,595813474639608110642179113),(2750,4512343800444953),(2752,7047339116343305),(2753,2021454951349243398),(2755,7046775531905033),(2756,7473132549999168),(2757,8460704181212815),(2760,6767929783779367),(2762,32274487341),(2763,31852922925),(2764,49367685),(2765,7226434788877),(2766,31863166629),(2767,51726893),(2769,7261750336723520),(2772,22591899693),(2773,8636833684348581),(2774,32140284461),(2776,6132957650160657),(2777,4620181838512856713),(2778,16861149089426),(2779,2272956120020000248452),(2780,8953285932588206),(2790,17626474049199),(2795,3916595128752738948),(2802,8953836360801454),(2814,13219014196368)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33377,get4 s33377 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33377 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba8b190e9cbba0e9405b0168d713cfc91aa504f37043a4cd33bccee010498b56b9085218c6ea21841b306c89893bcd45e0cf4eef13e9819129d8421294c8f3238041398ce620104dc7371833d3b5e07e1274e6b170a04114dc6f694494e619b8fd214d8b050d4c35235e8b05343d55609d9db2329864a0bb4cb30ae8ef1325c3c6abc4bef28296310f8cdce504404b32c80490e6c39a2c683e2403836612b4bdf5399ca62c14bb329b86752e6ce2a1a1a5e52dbc01a7c7a06a6614b1b2b88acaab24b0b2f79d561e5c7963e78f352bfc472316a07d2b1c69a22d47d72db8e691dad1aa45645af58d85ae41d966516bce4a3959661168d6d607f9a2907ad6b65cf81ea66d443b02781c510dc85659042372c98629012c7da2ec9eed002c8e63258e22acf8076012843696e800a0f197da441958a33d8bda21c8341002c43696e9dd6012800a388ab3e239854a08d83c6666998e441958a33d8bda21c9176665423708d8437acf88e68a9423708d8b46981804a3258076775a5ba587949a35d90ee2a143435f595ce45d97cd08dca6a08d404b0d0804a3258012acf88e62d1843643a845d10dc8e632580121958c1e00285fa2938e220fe956601d8b460d1911e0e6845a2c1873e36685fa1a584363ab82ca19f843a48b85fe48e443b181861a97187d6abe93b910dcc1e0e7cd5a05e4343307800a23990f62398d7aacf852d012c69632580121958e2201d800a17e842aacf88e62d190ea1178c1e17e8de6a1696ea56f400b38883c632580760128012acf88e62d195a25a0839e0fc840e16b90ea14b8d7a002864e117834212da2a637ba85a18c84361689a3a585843a68645a34628f3233d8d5a2d8876a025ab065f59996168823ea9492291dad6065708b0a3b544370e7ab3e38883f20028dee325834210395a20f1807610d991a6439906343888645d95e1002c8e6acf852e35e839e37b80090d0cc960048b46239ab3e43a845e12d834114be2a696e443b4078f424068f3e3bd8b5a0258b121fe9a622e6a3e20364343388839e10383f25688c9601dab3e10d960a68382276449a322bf81523bb414f5499521002ce220e7840e0fc95a20f18c9601dab3e10d9402656800a11e98f22c6888665b996257a8b5a2958d0e1fea891002d5a2acf8436656876a0d08e220e7840e0fc83c6325807601288e64339966582991268c822604e87fa0258b5a2c48bee002814e14b901e10e8ac526bc9f295845af388863a0e7c6963258012568a4da5a08e2201dab3e2398b4616b90ea117839e3b38bda10a8c12936875626b439f32580122d188e6acf90ea117864e3888346543839e5de45af568a4daacf88e62d183465c9864e43a85ad5c9d5a26728c96004a4da01d8e225bad18a2f6842a2938d595a0cc9601d88e60b2864238850efacf8c96004800e2d190ed568eb3e32580120038b4643b8235441eb2a4f6a85e96550ef2a8910618a4d6f43b99652fbce220f18c9601dab3e10d960a683991268c80967908b121fe814d26bc20a5a74437325807656a88e659c804a0048e22acf96c21da96ce2c689ae2bb8d6e35e96b20d0854a08996b610383f25b2969256880962d684b611796962fb843679949af26b8a9e96e55af1029265568d2eaacf95aa1e396c1567cdb645348df2378c09557cb6208554eb2ea8b05530d4c215e854655754c353a854e530557f55f856253255771979be555cdc5e80f9d214edd3b6356556f462a85a899556755999be666854a5f65567559956e15297de33e97d555bd9ba33e99c1559d99e33e9995554cdae5d5a5c10e9c6320e9553f190914d3b4ce123b48e0d547c6161879239546c1125a7550b0ac82c26e655070a386fa17d54f30f19f0a65d82ba19154d36fc99cd533d16a074878952cd53e1589505521c56256b53d35a6a18272e53cf59e983a04e9373618986a59e81fe86b517b10899765fb516b45e91694d1ca6228750df34d8d4a69c455f437855e5f085625f8455f1579ad54c7e2026d8492b19289290ecc5ba0ec52b361d97e61639a514a7c0b284251cb472a63d488d8766948562669517b00a917947fc9e66d58e0d472d4ee158959d44cc96a5e4820940bc9324f94fa7a4b83ea6154fa3092954a9c483a93e7d03e5614b2f19f8d962a48b2d3dacab29254f6355994f215895a1229c8a67934ebb16e85b61464b5f2d797e53a9c2be7604e8301ca2aa5a64e475439f61348d4e619e4c67554854655d4c07664855e5f44bc70ae969d2e9c2165a74b0337b8dfaa7745c7171864529cc20a8cd499f2c0988e2679a9124adcde24a49e3696989e1589ac9267c58e5fd492b832853d249cff266141b77c781b606a98bd234d1ae231c93a05e47a7ae691891cfd50e97046c74a0802a4c3461313a892e119460b4d1802a05e84ea24992b916cc02a4ac8ebe4b544eb4b2802a50144a34af802a4fc446745b802a46b43a385a94150e2c02a4a7431b9c8941509aeae600a8a7108dc8e60bc420f3b098b5) (ReplayFast.packedGroup 6 0x37e969e462807200684be62882ea7949ea66138f9a147a06a1498caa140a8c29308a7e21b82220534527ad98525147cd9a36795b689c851d0a1c072375801a19185f60a18fba860825a3d9941a46243af4ba8dee00683fe26c80a6191811a17183ae16e8d2213d90861e94d231298b36348490b12582ea37d8dee12d8042239a85a55b917a3b1846a12983ee6fa8b3618a8523242852235986522294ec71d584f23aec20a1e28bc740c802a4064a4f7cc85124b9449712580411c3c70e06d8645125c2ea37d8dee37e801a239a7063a59546197845619384966d58bc62298d661408cb6293831e930909eafe8eba0aeaa2d3aed03a92191692f1cb364f6912a3684aeb55e85f5281c51219e490b1a5849a34e80429c1846a34f8d362cd9b5632a8cbe1488702144850a0858bc645e4523006852232d83523484523006851a148867a5398aea0eb950a19145233aea03d0fbc90a53e429f0108c5a00c8992090824608ba0fa2818042562a59631682ea167ab2a3b1846a0fba1562be9be6158865261999563548d3e259a706148816a3cc872e350923a05b829e44f4ec7010ab2a1978ec66f184763c88eae4a24a0700ca0fa26482ea782859e245920e1978ec66f18476281a462478520f010958a091a596005a52600ca0fa08b8992078801a11aa1562be9be615894e62c993cd478d1e200a92ba4af891a13a51e3ad193f13dfc4961958042300862a2cf8a6229a8a6655d855d3c8ca0a85e4ec7300862a0104b43291864276447e30068d9a36793ea1f88b0502fc00688c40bb02f80ba90aa3e515ccb4215c854e6624b433c899a90d3c3460d384ad22fd3164c4930a4c08e2a365a6f103bd54a09e80ee9e0485f58796c5212e32a2c1479b73f969d1c8c24a72f443f38d870a74d92e20c7430f943801a36b843e3aa8e9e3b18de637b8dea0c3a4be2ad97022128ace2d0879a1dc88be95b8a7a3e893d21c886c5212e50e006843e3aa8ab69818a862178fa21298b629fc93d208247231299f0a304820910fca8229b91e27bc431b505835e48e403700d831a1c297360c7a0ca2d898ca3e79c5ea15872210f93da927431b1c88036a84867e483831a10f918a30ba4ba76990921ab8ffe520835e49b431b483872200d867e212925e520831a73c8746058484b1c8aa1219f90d249b823e0d783324009ce23d08f7e3ba908a7828746a688596419946651d83560d680c68e28c3a3cf933e3508bda108884a259a76d483c67e4f893d6a94aafa48b40371a58d96505925e4f5aa120c686965059e0a4e786a600d817aa1594823cca6b500dde0a4e78696505867e33d80366379481463d8a646351c383389ae75d85f5022c08a48391c2032924d53fc7068f5503b0d69039483c08a48380d645854a327c89ee8d053230cc91bd4a4ca463db92660b3451714594354a3c9de70b478f013878d1cfc34e116873d1e3db125979af664c878e58f52570cb9281477d3be766aa3546dc70e9b1864545cd416abe942540ed8e260d83de577503738391de38450331b791b5406c6de45c49cb2a789c93eddf6e3b44f431b791d93ced84611e9685295cf424068f3a3ed87fa2958c326014b9f2d68b9e1fe903240e8fb63bd8a5605490352b9cae65fa51d3a0a92ea3874b579779a4e6918b5668e4bf73038bf612b4a8f3658a8d1d7cd8a365875d459dcde46946df47586de1a591ae1199cde4698e8f1aba6b51b7eaae1b791ad1b8cc0e35646df1a586de0cf8eae013868e92c86e24c846df3ab8e72291a9fa3a386de3ab8e72a7e8e8e18f833e459a8427d48bda9288daa002a596468d1d212951673ab863e39ca9fa46a918e4598bd69a983be74c51673ab918e469863e0cf91667c69dfe884898a0d6860260a838692c91a1459ceae463863e291833e3858e220d686026154e8f18f8a460939a6e94b9dfe7da807a7fc9f911d2c986264a3c5167c6961d2859e300833e562862a2cf8b363a387511d2c63a0cf91661678c0218a8b3660fab2a0bb928e008813e495874a1b5984a0138e4a64087660828e82085528f167928e495c33e6d6ab29459c59e30092920cf51234598152495459f1a5833e2bf859d152d122a5499a215299c511ad4fe52e846a52856332bd8629587d9d611f9865277c9de08b98793a3c9de9bb9879215ddb22858aa22159e823a39ed5578d54a2919015568e0ca06e831d559e6a6552475b3609ab61d69ed5549ddb26ad9715548c9163a19b92309550f3009c8d526eb320dd545f8ef8119504cb3e01f83754eecc024a4cb3e18a528f3008dc548ad58a14f51ab291a32945deb520dc8016712515b9a697c5451dd2a4bc4a3b0148a3a5b6511f31682ed441c1223b550f735384b11b8e0ba1b8833e97d86d64a39ab652250ef04f92f143acaea5394437784a29610d50872599cf5062d5ae06245f336c9781178c5e217c426b1a5826941dc01a6c24ad72a88ad500dceb600d501f2b390e93e7c70a4514d7300c92912c6e64a3b54aeb)) (q (ReplayFast.packedGroup 6 0x38d842700681929eb801e36b8eaaa8187723688e1a84c86450b4c10622b418b06282d106dcc3a4af418b00a80c23ab818a06d87163b39b964b58d96109802a4b8909242390963ff905a3ea85924ae989278884a1164c02a1649cbe4a8459336b802a19f859245b9f3a04386c68b79dcea0c8f369d286a24af89163aa8c2a951459300a81de9ab86a21a9929a0109f8a7968c7a184a27d109c99600a823a2e58d964b8909242290963ff8f723d392ba3ea802a36b8a4619f804210992a209f847a18d9b866c78c8e4c2442736b85fe9ab859616486a21a983560d6852a7e2929a4a098ca13d84252e5c02a4b5471700a818a06d8eae3b087162e5823a4b58c3f365867e4ae8a2605692d91c5cec206281b61c58b9700a9cbe4b592da43492a11c5c24a3b0802a06d804282f901a1c5ab2e354980a4a0835a59e81fe619471700a818a26581b60db80420ba8ec200687163db895e12986564b697b6a9c47171909df2578895a41141b7291801a2ae9db609d9f1e3439b8a2e582ea090824a06d81ba1c5801a010ab2e43b83ee1948a8623d814283e8a1e3148bed2e5ca4609d9db640c8d151c5ddb60dbc042192864e12988e63db86422e5418b291801a0db8aba76d82767c79f8e73780429b1864a19386521c58d167c582ea027954a0508a8627f818a0fb4717030864237b9292886855e53c93310dbc36e291802a0068d0e7e392cd0b4d30250982d23b080c21c58c3e37b8dae29189966c78c8e4c1827e6e1930b01085ea06284a54c1c0c250987160b48ec230f89966c78c8e37b817a0108c2e55c99be002999a151986d30fc17a36b8c3e54f86c60108c2e0d69a42252987130fcd8a3658c3d0b4d42650a87164ab867e3ab82d209f93be76190a24208a8e4c0df8e50542d350a87164ab942629180c219f8eae4c093be76190a24208a8e5059f760938dee0b4530350a8e2a19f847a18d8db66e19cbe766823a505a4e23fd8a8e27493e641fa7b2743a37e39e86a25ed85ea402d2de1294717509867e3ab9db67e386a25058d962a4871650a9cae41f9d0e7ca9cde4ef471709d8eae50993029ec930e7e394163658aba29187169c993beac8938240286026458deea93530309d9d367e394164f98a26365867e308942a2a89e2e05652e774d8ecd4b8e5aa01050330b38dee010864a56b855d3c1d6266dc95d92b0c8865f34a573c18ac111ec63656743df166ab3e56b85b640c90d64b8847a65698f265895ea0f78a554b8d692a5a96ca5b095aa295c0962959e41435eb3e35b4b972e590d535bcd6e5b352d35ac96d615996714a2cb623574b972e5a4da1539721493d7225008566a65520f2a1814639951e36af9a7945dc22e1928dba3a7513f092a9313c1cf0600049e3a49a55a27840c301080c244f903a002916b44d854944fce020308de6a4740c31a580c144ad23a00a91ed030c0c201050cf90b9ae9030c0c238086561928c6aad684a644d8b1d030c0c219580423b38bc22f6837212950bb39a9f6d1cfdd4a1cf4b1f0028b1e936509f530957e55349e325e8c26278502b01fa88e3328e0e0b082593ecd9b266e87fa57c4d1f89593052d5ce2a30a8d1d131cebe1314b1f5c8857ea6544bb69097da1599999089eb3e002972212e995a0e590ce659a99a15f864a66f95ae40c960a5dd903a0894397acf995a0029722266847a40a97ba3ec856615f9bfa652a4da56b903257a98f22c78f1e45d996216683952c7d5ae57aab3e6568b1e0f1840e2d5996112ec00a5c8ab3e26696ce5a596725b092d2159857e5aca4da19295ae40c96be56a969212e9a625b2903b1038f1d40cc5ba0fc9175163c58e83f4f671958f663e6c64e9dd4f673b3918a2674f3baca851e2cd8c8e4d78c0211a4f2b4c98c8d2e7cece4628e6511bd97e11b84863ce4b571fe8b9d1e7c01a0709db212f89761e7897111bd6865c3846e5a94b0304f84a5293c00a11c428737b8a4e462828613e85026e34a4f37d8dee35685021298dee37d8d5a2d18cb632a8352ad58d763568502281428737b918a2938a6e35d8b020a18642a2e84a52c0c01a5d5a5ba129428737b918a39c84b637dab9a19183c60a14a7f5ff9e99242c496242a7de96f490b12582fa80b8a6e2c0847237b92e613f9f311e9d4b642e45275c19ac1148cf2a40a451f29e9bb1125c69605343af1978b622298d65053cdf637b8dd637e801a125814e19082ba090824a6e182b294390620eb851e807917a3b197ee70a84a65259b56287451f4629fc60579b8e53c850e1e243af05382ba006824a0909062190a50e6e1824e1258df637b8dd637e83ae7f1815e64e94f10ebc3ae81984a50ebc0426d5a596a188ae2193917a11aa689053c2ea37d8dee242a8664ba814e12980422cd846a4d79bea1488ced053c64e05342872d58179053c656125890a01c83aea198dee3758dfa00684be0a18632628814e2ad9b8e8ef8a1e336951aa30414f242807200684be12583ae195828618c8df637b8dd6) (ReplayFast.packedGroup 6 0x878efe14195b620a92f6348413352d84a61b9a4c26f1410737380ba004818a0108f6e1b1835a0ba969e00d801a3b08e367968706554a5c23ce87a60c3a06a30240bb02e8dee00486c60309e221288042002835a2bc85aa5098cee29640bb9f8818a00486c6010835a02e810604c941636597aa08f912904cc35a00a85d64b341070d6942600a92ce47c823e5e340bb06280125a79e2212880421b180360308eae6fd894a499913a8b780ba195864e13c8502152a96a1d39eca47081063089e22128802a4b38ac23354107010810600a92ce335823e30e91f1041de2230840bb252818a0308b1e49383de1d34037004818a5a7803602e804251b894a49989caad4913a089821e255a26d02ecf6e0104037010801202e86c60d6803619786561578d821e94037030818a00480ba041874e3778e061b1969e00683ee11a820265da3be00d9e2201c969a26ea7f281a957a77e81d900dc18a030801202e81063778e061d383ee11a86c608099768ef84a60d6969eaca8d52619821600d81320ba9bea216829281a9dee0764133129801a1579bc2192a88614c81324dc403711a83ee2be835a4f49cc2157864a438828200d978d041c6c601081066538af20d68396187923e175923502ec0121b180c237b842602e8af201040bb06280121b18dee03084268819f0a11b921647a8dea37380420d6843e52d91fa02e8c9687d85de91f985e1b29241109e37e10983d911bcdee00486c6187804210fc00aa0544276fda50e8de852e0038ae20ee439799a91f9041c65642781050a0d29600a937d080ce0671b401f00785e9041c65e1958d825fc92126f9403708f8d9649a401f2808a0e79840130108012194864e192810608080360628dee3818dde00782820e582ea15795ae4938d520c043972ae80c20e58d520bc849a16883ee85582d215893ce6194397077801a12995ae493a06a01f874a1e288f66734013832831e0108202062801a004825a1ef95268b782f219e8aa224a8ad2562837e2c0401376c828a285a0ca0c7804204181de00d9cde0a0801e00481ce0e59ec6117842634e89027a08a82562a84d109c4a656b83010e5c01e00d818a73786460c79db20a28106077828200481ce8088a02010820237b8cf62ae80c23548d4623889460e5957601f84a50e5ddb20a286460e5865624a8ad22b887ae0f084a6a6595ae43590f226684250e5c3c615795aeacf83f212e839610f823e13492d110fc1de4b4843e448439751681524b441070108202062801e00d82827378ec23d0810619187460f18dee33d801a0309ea60e5865619392f211797720c7875a5498ace22e82ea03f87ae4b484ba11b84d208f945a30e947d134cac20d0446f109926a10fcd9630e991669299fe134921d109d45a30e92610e5c01e00d818a73786467a98202041a9a21d18e063778aba00684260e582ea10f825a064971626486522b78a7d10fc0fe01f821e35484a50e5c20204180360629cde191801e1d18dee0a0801a030910a5e6821e3548d46a6584a6acf83f2493864a2668d6e516839643c8c3aa899225109c01a23f8a6a6394107006801206181921938105080c01e3b087ee3d08a9e00d818a7378e06007828237ba7e20068dde62a80420b589862ae9e6244687ee19182021298d520b498662be865a1589991080ca9e01082d626182020b484a5080c9162a780420b5801a38f865a0808fbe1298b0a216433b785a06aa0b42030ce81fe0809486569428300d828246d436b78f86561168c12541428300d863200d818a37b8dde0078ec201087028248aba00680c27c9a6c2781955a12f8a0228582820da8d3a109865e19588ba7dc8b865f28f7e6f144271c0a09214683fe0c08f410dacd5e143850212995ae01fa996435830243c91610a0ca1637b8dde0308d52351828214683f21294283006865e195845a22e9f722e18b060da8b4e1ea9dd21084037737828200d942a3ab818a1098036030923a10f8a9e28d93be509826601082d611b93821b0aaea70c90a64c38f8a9848382107446f0068702556443f19f917100dc4260a0801e0628eae10f926e524804200d87ee0cc8f4110fc43e11b83321b787ee00d804111bc67e4f786ae369846e0cc86dd11be9a2782947242693a510fd26a19f8e2a48b9d0a1ab9de5109c18a737aa1248e86064ef433b07f820256e42d33c682910a0cec200741070c5801a5c58b6e23c82f1007cece30692e60c4828a0a389f63b38dae062801a0308106007a7ae068819238d8eaa109a1361dcaa060818da2386864610897020d8410718482d24b983120a0828e27d8ece06280c20108dae3aa8aba0068b62a379c5e386864604195a223e88ee6958339041e8de00687ca3a2955a0ce879e04189750cecf9e4f68ad60ce82ea089846d0b4d2e60c482820a38a1627d8ece36b818a00680c224585921848eaa0b48e860108aa22d8843e3e793da2b542d3245801a03088565688c260b4a10d184ce363b3459324581a2))) (q (q (ReplayFast.packedGroup 6 0x108a46004a77636b9f6219399463834467157864a004a7760109f7600d92b2118d7ee3cc835a61798721cb8d9650944275fb835a41e87b208898610fec0129c143a718586024ef4147004a62a70e8e1100dc012190803644b803619082ca004804226280361908a4618b957286340371908a4600680120ba8242092824e57881469e09f1a5b89dbe7d6a6e61ee9f166c78da23238d767e5a64200d8696050878a11941470068642578824e09082ea0048a4604281160e99f5a61f8e1697391d22f4a6069759b1e3688c8e35d84a67e5a8460518c262a18c6642d43a736a8db614f8daa28289fe045810a0048b42190801a0e983fa2a1814621a915a12943a796e83a50fecdaa00683fa2f6a17e3748e5e2fe89e10fecdb636a8012384a652965845612943a7190801298a8e121049f190dde7ea462435700a81d3aa092d9030c0c2004842653684b1030c63a00487521b481d211b80c20d5807600487520cf837e2b3866637141d3030835601d833e3138012045a02e0df8eca00487661d4842625e936a3408481030c01210984b20cf8012030863a51140c300480c207487520cf846e08286d604f8dc62b383fa13e83a63e58be20dd43fb0cf842a52643a70e981d20878eca25a80121d4820a1b386d61d98dda37f82ee8eca4ee04c41d3074878a004833e109846245882ca44d83f9118e97e0a9846257d41d311b84d20fe80121d484260d3813e1b5a316074905e2ac87de8ec8dda37f9a3d134c0121d4846e13e878a0cf8426a5f83fa2cc84da11884d245844630a9846213ac48a56a44db0fe80121d4833e11b84fa1e28426a5f8b3213491620a995f5134c8b20b243fb03080121d4842a1b4833e0049591030c33e00480c22cc83fa52640c3004a02e11b80121d484d2082833e109a97e3bc84da3408d5e548960212080c1136c46e0048752134833e13b8d823bc8eca29c44d30cf86ce22e44a33a48ce911bc0121098471118d60a0a999bd10feb02032ab0d0d5c356109c59e0e9c01280b435700484b10a5c00a15286562c742275578d5d004c696004418b062857e15e978d062c5765f840c35da82a64584013004804100dc01a44c821d004c18a004969e00d801a0308eae08983562619e762a7801e8af829613484a611a9bea28d9c62136896272da4c23b0821e02795b6076935640f83a6444894265542973ab80c2062801200d8226007835679d82465a79e02261843d007c35679d82462a7969e78089860f7801a1288c3a109801e8e28d8a28d911a0b59fa212986560a594e255d4427006846d007d69e7809e7609190923c5907e3f6823a2a78986006923a4ab93e60988a2e118820a28d80c65e682d67c182aa4ef85fa0e98db64e19fde77d801e367846a2f743570f7830e0d59e22128a38a4248ffe0c643575a7867e0c69ce2422a4ba292817a30783568e284a10d5dea681a801a2589cb69308ad67048d5e041a04e2d88a05089c18a00483de5a78036030867e3ab802a0e5823a0ba8356089a06a0c392ce2a48426738908a96a8a4a05e8c1e7a989629538c3e3578cbe041422708984d3acf800a44642271348eae062801200d802a0e580c20d582ea5a7801a08984a62be8f3a26d89622a6a4c240f821e02795b607644d33ab818a004803600a8396095824626180c20d5969e10fc01a0a595762ad8ece258a4c210e821d089c9863ab818a004803600a83965a7801a3628226195829610f94b255d4227030803636280120628eae00a83960ba83560069c622fb82264468a36261969e129846a13688a20b48ec2930821e19495b60e2995510fc986006829652e95750a5cd8205182950d5c02a0e582ea0f7969e00684a230e8356362830e091825628d911a0b5843e7e884a61958fca61b446f28c82d610f435700a83960f7823a1288a968e290923ff84264b38256091908a3dc8f1641f8fda5a7801a19f91ee18685960d5843e4ae8a2e118820a0319f060aa92a2097863236d85ea6534463006816e5e49dca13a443f0449ea628c820a7879062108ab2a2c0a1c5109cb6a47b43970f79e220e59e76128a38a4b390923ffa9da44a43df2e594250e5cd8a9f8830f46e802a0a7d2ce36592d50a0c076acb422728da5b5080c14655d41332acaa45041c21e87a821502ec20a9bf821500dc01206280ba1b1969e00d80c20108f6e04c8dc204182029178d5253ca4f60854203370870638d8ab6004818a010835a5a78c6aaca958e3369c6252d88a6087821620a9f7e281410704c8e3604180ba06280423db803600680c21298656115873ea478b4e1d3a862020a49255ea31d04cc0ba004818a0108f6e1b1835a5a780360308ece3c28132129865e1e9a472258928a930413300d818a004969e3b38f0a04180ba00680c2354821e08595b601c882a0278c9286e829e08a8c5231297c641d874e7cb86f611885f5041c0ba004818a0108f6e1b1835a0ba969e00d801a0308dee7c285aa37a81063b38f0a04c8cee354a4c2) (ReplayFast.packedGroup 6 0x1178ace1bc837e78884ba8c5a26e09a895684c445b1938042004898a195865e7dca77600d845a1368f1e38484621918ec626b44dbacf911a004898a0068e5e0048eba2d88d5a462830e69442df19582de157431b89c97c68458b050b7c64e0dd86561979f7200680120ba831a1368bc22ea911648482dd0c6c64e004831a0d5ea5e76c431b004864e9dd80420d580360048e1219184ee108969e0448d420f780c60ba823a109801a48e8a2e7c18f122508ba2257831a3008a36332a4f25f144ef22e83fe3ae44db1368042197865600491ca2678f6213b8d826f944ef1978656004845a00d9f723828de222644db193846f00480369dda57e4624467096a852020a869118c0360049035109ea524ef43cb6918cfa69343bf24d8f410eac07ea2343a76759d26678438b50d923e4fb940e50793c22aa80ce28b87c625f8f0d0dcc6821a3940e4fe9aee4fb436f1a0868e50743031b884710b3c6f211742c72cd950d09ecad22b88be5080ca36aeb41d740b8179051c0121b1830e0d698ed03ed51e5fb403703e8012075814600d80fa71780168de8012192a77609c80269628a46010869609e97ee0e9835a61594ba906aa6a051803603e86960108a46004864a9dd820209e9c5e005a37a5fb83a60d6985637594ba46282729628d7a0069c062f582863228ee509ec04271780168de86560fe42031a5804271780168de865680f8d7a7e3a59678880122e7842639941d77e3a73903ec1460c0804200d81d618f80fa0518df63758636291801208084960ae82ea0b183b609e89fa47f851e0fb95329f3836e3a5875a09a96aa45e42c72ae8ab252594cd09ec1d618f82020ba82ba051849600d80fa37d8dd618d8a4600483b679899769c1917a7f19ede7d88cba5334203075863e05180360b18202086de2233b420308081d618f803618d8a460048b5e462956e8289fc6a16904e0864203075863e00d814637d8636291801208082ce65e827a4d499761b1420305181d637d801235a8d5a3758a460ad82010b1c0122ad920297297ed0a1c5e6adb420300490be0bc9e76299a75a3daa70103ec1460758df6375863e291801a004820232980faa1683720109e227e39b1e398838a65a8d5a32d90be0bc828629982c50e2c01209a918a63d428700482863a54373051830300d83010a1c28608240fb051803603e83032d1837201040fb03e8a4600682023298146075863618f80120109e227e3a25e33ba2de0e283029dd438b6c7871e19e845e04f820903ec01a07580e203e934e080a2f200d863688282b604381468df8a463298dd618f80120109e227e39e3a6c790be8b782f23988a66287838a9dd9f621939bf2a64438b004871e19e81c60e2835a5fb9272605438b1c780120ea9816634968e63a98360e2888634743ab2fa822263198321339729080c146075801a2918d0e0ae849600da50e37d863618f82021c78012a6794f245e9272680420301082ba051803694380122ada77638d864e08784a60fb88a633b41d70ea81d60048dae870801a0518b2a1bb864e7d8803644f80428de9945075c3aa00d8a46004aa420808db6776827e07584d254a4203051801a0ea9f8e6c78042291aa4200d913e8de8d0e1d983be55282021c7864e95b8e6212943bf44fa37a7e3876600498027de9e225fb9f66088835a0e99899080c46e051801a0ea9f8e6c78042291aa4200d913e8de8d0e1d980120ba82024668466118a32a0ef84da1ca83ca49e44db00498ae0d686c5080c0420ea913e0068a4605180368de8766004918a5fba32a0d683a653294c60808d2111bc04205180360ea913e8de8766004846e5fb835a625873a18091dd11bc0124784463004918a3238e66197920d0eac01200d9b7a863869611b8a4600484628ca8146006824a0ba84da7c582da0ea8bc628396e21e28b02050932659b44db01082ae093824a13682ae09382ea092869611b8a4600484628ca814600d864e19797b688984ee4108a7a7639d3276097ee9a68e9513bc01246694f65fb44db05180363888a4600483ee129846a2cd9d8e76044d31bd97b511bc4622919f4200680120518b2a1bb876234d804205180363888301118c6960048462010918a56f446300480366de846205180127c6a1c22ca84d211b84a5134c0124d0446f0049f1a870801a0518b2a19386ed119c01253b95621519581118c04205180368df80121a5a18e56f82ea3ce83760c0c64e12941471a58012a73803601083023db814656b903a3ed43030109f760048036119830219686561929176118a7050c0c04200483023a5804200d846e0c09f7613b84a50c0ca46134846e119824a0109f7600d84da5fb835a0c0801276e801a2828a763839f722f5a6965f2822253543037dd846e1368f3200d97ee13484660108012a738a46141a91e2be82ba365851a0ed8f8608783021b791e5146c2ea006870e0d59425141c0427dd84ef1938461136c01248844d311b80124629221120ce96010446f)) (q (ReplayFast.packedGroup 6 0x2f682f21c081e60a483150bcc01227f91fd0a4c0fa116801e050918a2f68aba041929e45e41e703e87421be845a00781424628bda00d837e1948aba010810600680122808a160c4aa5e0b48cee59f884293088a63508f4203382f259481e6572421b1a5801276c89f6286802a03ea17a2ae82ea2809bea76d92460108142007814611b837e462842618aaa5e1d184963d08bea65583321b09429080c072080410708681421a582ea0da80faa1982ba08e80c600781460068012010837e462810610581120398632129846a35084266fa8a2e7c18f122e882921d18c522589cb60f798a23598f4ea3093ea3cc429300780fa08682ba05086960df810618c8426099836a0448d42051804211a84a60baa86608e80c617e816a33b829247d911a3cc41071a5801e050918a010821a0ba836a03ea866051845a36d9cde129846a0418cee0a48afa049d11a0c341070ba80720ae801a00489629308436027a1ba04987962f5a06a3838496041436b03e836a0cf821aa1981460ba846a129859e6fa80720ae863a04a811aa8b8fba1f889b90dac21a03ea86601c82ba050814611d969e0ba8aba22a84a66fa80f60108c1e007801a0df918a3d08a3e0cc942a5098e2a2cb8f32216895a1e5421b0da8146129804211a82190dac36a05184a6788859d0dac042051836a163978e050801e9f883cd0dac1462be8041050cab603e801e051801200d8dae9fa87420108e367cc836a00a82ea0fb8a86826a85a5a78f7aaa8a3f6041814208543972a196ee23782150dac1461298ab6086801e9fa864a157426b5918886595418b3e98f0503ec04200d8146129994e11a80fa863826a06240fb051846a0fb84a60ba9bea0da80fa723436b05184a6004a69903ec14612983ee11a82ea6fa994e1a580fa006801218a83960da8bda6229cde7f794e64d5969e76788a6041439700680127259ff6437a88239140fb007801203e9c9647e436b007837e18184250bcc3329a1402b05184a5007c042120801e1268369007c01e00497e5007c042007800a120401f007848e08e804205180129c184860f280160bc9cde2a89229007c48e08e803601086960fe8146004a70625282f22a883965a7ab2a00a821e353801d123c36a01043570048355121c0122dc426b4c98b3609a8f29120c146004a7060104477006969e8ed952d09ac26a975445b00d86450fec04211681460fe446335a88b65c293f5000c0022958f023658521116c07601083cbacb83690ebc40a271436b05180120c8da461a796d9051c146010430b36d88c10b7c3ca68e42c7018931d053c33e2e94147051830a0b786960c88656002843200480360b1814e0eb836a4b142c7051830a0b18c0239882de1a582ea19390ee1d6a4c25a743af051830a0b18bda00d8c023988b360b7800a00680120e4842e107826a304a4c292a436b00d8c1e08e8d8a19f97ee03e835a1658f763d4848d0c2c322051800a1a580123a5918a00d830a37d8bda5fb80faa05430b0c8869600481460028e9600d864e25782de1cb918a0da82ea3568d6a2d8831e5a7942625589624ab816a6f1830a30e94ad0dad53252d848652742df0b783230048f990b7c14600280121958b5e05182de2cd86963008e622a8865e6d590be3c6a6262298c8e0c886560048d9a0f3836a0d697ee5f38c062f697d60ebab365c7436b05182de1a58b363008e622a8865e6d590be3c6a6263668f320f380360df8c8e002836a37d8bda5e597ed0dad0be0b781466d5865e3008e62229800a5e88f1a5e78c8e0c880125e983aeacd97190b7d0be195814600286960048e9686382de5e3836a0f3c0363cc823e0dfd23a49b8eb649a436b1978012051800a3a586960068df63678d9a695918a5a88d810c8c146002967a19597890b7da8a43141471a5814509ac01a00496ae28d8849051c65619380129dd804209a837e38481460c882de4628db618c8d5a383947a26b4323051801209a8481051c0120df8e1209a864e010a77600d865e195801a0c8918a3d9950eaca8f620ba9c6281a92f205191ca1919d9e2299bca6a1860a1d5a11e5494147004837e384826a0108db618c836a0514323300826a0108036195845a2ce911a0c8845e81a855d0c8c64e1168b3a4468c520df826a01080129dd803619786563df83223838f2228689fe36d8a866f182de65aaa5a330899e3599db292a83ce3ae43230df864e010801200d865e27989ea27d84766f1996a3308d660f38321116cc020df8042195865e7dc801a004862a5f18aa238391fe6ee89ea18888a6a5e437f01086561979f72006837e3008b2653a90490dfc26a1938042195865e7dc80129dd801a3f298523a590c246285662f08baa5e38b0630587a509ac042195837e09a840e45a426b004826aa97864e76c437f09a804200d801251b8f1e384846219189f20da426b195865e7dc804209a801a0048c022cf894a5ef91461308a120c6426b1938042004898a9dd8656116946e3ae813e) (ReplayFast.packedGroup 6 0x30804e3d68f5e2e88f8a27585a615589a6394942509ec0c20cf837609e8be212786fe191449f030833e382827a2f883763ab9a762f38bb664d8dae2ad8706010a9de00c803a0bba8b61f39ba6129427b030804e1cd833e0dd827a18d86425098e4a1a387060d2a24aac89f761abab12650427b030804e1cd833e0dd9a763ab827a1038bd22ee993654088c23979f72509868e198849d09ec0c20cf827a23c8e0a36b83763ab86fe226459f7338b690cfc0c23ab8dae3838a463328ede013873650580c2013873636b8eae17ea09a7d89c965a78296828834a00e889208e923a4f990ce09980c647d40c3030a0da7faa4e6167833e00d48f7221848a18548f32b3a6910e9c8aa0be400b00283a507cc00a07c430300283011b6c00a1b644c700284c51e3c00a1e345730028571238c00a4a348df00289dd230c00a2fd479b002879919bc00a19b48bb00294fd22dc00a43d48b3002a68116bc00a16b4537002853522bc00a2bf439b002839922ac00a2ec486f0029e0d21ac00a44748670029105217c00a81f485b002a189215c00a6b9484f0029335212c00a522482b00292191fbc00a56447e30028c9d1f2c00a270438f002838d048c00a04847bf00293611eec00a4d647ab00290b11e9c00a713479f002a3d51e5c00a3e4477700295691d9c00a550476300295391d5c00a52a47530028fd1013c00a013416700281651d3c00aa3c474b0028cb107ec00a07e402f002802d1d1c00aa5f4743002a8b11cfc00a60f423300282311cec00a603472f002a3d91cac00a2c64717002a9091c3c00a8ec46e300291511b7c00a36146d7002a5d11b4c00a31c46cf002a5111b1c00a89a46af002a3fd12ac00a12a46a7002a3311a7c00a86f4697002a1b519fc00a890467b00290e519dc00a621467300296f919ac00a84646670029c65197c00a741465b0029c69195c00a537465300296f5193c00a64a464b0029af118fc00a5bc463b0029a9918bc00a6bd46230029629185c00a67446130029a69182c00a64945f70029afd17ac00a67845e70029aa5177c00a63045d7002951116cc00a54542fb00282f9127c00a12745ab0029989168c00a6be459700299d9164c00a6a7458f00299e515fc00a6aa457b00298fd15dc00a616456700299d5158c00a56c454b00295e514cc00a5ae452f00295f5148c00a19d451f0028669146c00a66a450700296e513bc00a6a544eb0029741136c00a6c144c3002963d12ec00a6c544b300299e90cfc00a0cf86d218e959112bc4ea582449b00299d612296c5125e5de0b7448f00294bd121c00a2b982f261e4483467817911dc00a19c427309c8045116c00a3b54053002805108dc00a8168c02116823511cc00a612446f3008629116c00a61286990bbc00a0bb82fa299a7c510dc00a28e44170028ec201443fb002a16d0d3c00a0d38d623568bae25b43ef1c299810f7c09e59d81cd0f3c00a52393990f2c06279e43bf0028b7aac584ad0e5c00a740436b0028b324ec43572ca83510d0c00a1dd433b00299dd0c4c00a1a18d966c0430f43b82150bdc04218a42f30028b362398ed6300a02e18a42eb002885d0a8c01a2c14297002804e43681450a4d18e4ca40334628e3600284b200c88663db9ae66f5aa96505403308683764628dae3a684fe1989f725dc80323039a760a48e5e332429300284b24628dae0139a76397ab3e384902a6b9836d086c00a11c41e700290da86f41471a39425050c00a0bd41273119425041c00a43640fb464920901dc0829a54043002a02d00dc00a12c402b002ab31007c00a0bb40130028f3228e400b00780360028696462400b1a58042004802a002ab3e00d801e60485b2446817a509830e927401300d802a00480422cf901100dc69603e802a00d804225283c6acb8076002ab3e3168cf6007801226f8bda28483cea1a81060a88341041c02a010ab3e31697cd03ec02a00d80420028b3e00680123a8864a62ea87100dc04200a800a03e903a049835600d810601f81420048d5aacfaa5e4468316096a14a144a659041c02a40e800a04141430498aba00d801200a80fa40e8d5a35a95ae0028956258820a067818605081070418355050c02a22c86f20ba874a2b2839638d8cf1049c02a05186960029722acf8125041c02a0028146192924d03ec02a00280125db829600ac696010802a050801e0519e760f3a0fe5e3402b1a58042051802a0fb81e500ac02a0108652007814203e8146655872e250402b00a8bfa389801e05080360df918a01080fa30781060048db65a783de0878b2e2588f327ad8629079c042051846a007814200d802a01082ea46281066fa8a860b4821a398911a81a886e0798956087421b00a8106229821e079c0365a780fb00a8c1e08e814203e801e2ae82ea086874200d86fa1c08652462845a2f682f26fa8a8607989f628d8a3e3cca06a350829276787460ce4293213801e462816a21b9e9ea6883bd079c0fa1d086fa116801e050918a)))) (q (q (q (ReplayFast.packedGroup 6 0xe89f20839f765fb86ae088835a61842d70068bd628f80360bc8e0e0838a1276e8daa7dd97ca8cf8e120aea869048c12202e82d60e286d2189801a4e880ba112a272047900d112c0c202e801a1b493a20e29f2e3b4441f18b84c21fd84d9035c0c25fb837e3508222035810646e96490e2c0ba1b681210dcc0c25fb837e3508222035861e588436f1ca802a11642d700aa379083c0c240d411f0309dba5288ed102ec03a0068bda02e8cb60478632190820e34f836e40397fa0b5840a116801e140844a01c998605342d70dc82d61084373030836e00684920d885aa007969e2db851212f436f32a836e0dc8b3e31682f50dcc0c211c8422013850a14388961a3868211d851e6558e3a2e085150dbc28211c831b0308295083c036047840a2f68d6a00680ba32a8cc2083831a0d997c63838a3e0db8c6e25b436f12a8502082431b0308bda0838a1204783f21028d6a02e864218c8cc212d803aacf911a1e3a86a1a386820db923e0e2823e46b89620dc420f02e8cb632a8b46ad5835235d86d229384fe19b411f02e8bda047820e10784f6129420f02e8cb60069faa2f6811e0c68c76775820d0c6dfaa3308bda00e8d924688a4e2629eea10a411f00680ba32d8caa7ea8bda34fa69a3b9835235d811e0bc82f77888629047c11e10782d713d845902ec0ba0068bda3569ece7eaa69a62282f62a78a365fe8c760b5831a30084590bdcbda35680ba7eaa69a4b79b1e0bd820f0be844622a411f124852102ecbda356820e02e8dfa00689ee845811e40382fa29b9f72111853a116902a007446b161858260842d363b85de16297ad047c042030811d083c0c20068daa36c93a25f2811f0a5802e4ee847102ecbda356801a383a17a02e811e1c0844643a884d047cbda35682f200740bb02e811e2f68d5a38382f285e9022010958a18aa5964078c022a782d611a82d1047c11e0d88121047cbda3568e0e199a5962b8a17a9759022359811e0fc81231118459047c01a047a5fa195411f19086322f684220be8a628ef801e6288a1e9bf8812255811d02ecbda3568e0e35d8666965403b36b8ec200e81222f68e0e38780ba96f890a8b740bb3b0803a36b81222f68e0e33f8ab6a1c8cae32ea85638d9eda083852202e86e63bb813e87a81da10880b6a258a1d02ecab636b803a048a5ee2f68ec233fa87232b8cbaa1581721c3820a02e8692007420f006a03e39b84e1048c0c23b086ea0489c96191412300e8ec236b801a0838fea38396fe2f08d3604886ed083c6ea3b08df6083a2923568e2e647420f03087061ba8df695e801a32fa21e08394f200d8dae3b08df661f824e08e8cba32b8ab630782f234f9fda1a6821e9f1906e9599bf21e291ce45f91863cf9181083cec21c18cae328803a36b86ea37d803685e83522d7804e006aac295e88b2151820d1c1c6ea37d803a3b08dae00a8fc11bac01a00e9f4241c8d3600d803a7d086dba2d801d048c662129812212a45ab0878d3e08644e319884e1083c0c24c381e71a1933900ee856030803a3b081e6a188dfa0418a4628d801a5a7820e007a06a78581da0828202102a85208b9221105c0c247e86461b64147518944a49a947e876947100eca3e28d8ec236b8e367d8aaa231e8146030804200e93f208e8416505a77a501441703093e5051c0c205184150c0c6ea0c045a74e883025f1457703091f915cc8b608745472638ae24d99975146e87a08544e737b858d127c5aa1468572151858e9438575089c0360898219119c466122803600788e6199945a163849b3659461119c03621c888223da11211942270878c4e08944671269a2110cc0c28884377832875a7369ab6212427b2b69631075d9f657e87fa67b40330108031057c22a119403304180c250980c20578eae4628032a778dae2ad8376013827a725870a7d8864605c868e00d821a0d9840e0eb902290b81d509ec0c24628eae00c815e48e804e393a9de725a0a218199bd075c4fe8509ba62a7a75900cc0c2224803228d8a3e013873650981d646eab121ab8e4e6cc9c7a6cb4033030918a28f896a3ab8dae7d88cc609e80c24628a3e25a8eae36b9f6233480320308a3628f8eae2e4804e1cd9426ac48e4e68340330308eae4628dae7d89c9638d8a460dd864637e803208680360d995d109ec0c24628eae3188b3609ea6990cfca6e0be4173030969d057df8e03094260308eae55b817a224849e05788d24628dae7d88c7a725a0a2a1683761c28e36291a9de1a8804e3928e4e4ab81729d685a633187060cfa6321399fc610c86421488356870433f0308a464628dae3ab8f564148d262e2833e38747076d288ee5e145a7a81877225c8da26d2449f0308eae4628dae7d8a85a2919f8e9d6833e3b8a1c26c78b2a8bba42e339438703094250cfc0c218da0a21909fc63ab956e0e18dae7d88c7a09e837638d8d8a1a885fa7e394160cf849e14884e37759009127c0c218da0a21909fc63ab956e0e183761a88432138433f) (ReplayFast.packedGroup 6 0x1d7478b58e84f21d7c78a02946ab11c941210d464f2d683d2714459319380a5163c59216346a72f58baa37f8dda1f999cd193c62e0cc9205182cf2616a45ff3809b8117dc7fa18545e7495862d0fec56616587f218542d70b583f9164c5920ca81b706d92d5164d26a30e9251163c5aa30e8385152ccfa16544ef152860a1fe864d07cc83e07c82f5131c9660bd43ef17d87326b1420f080945d029c3ee029829a05c40a745884c6029858e0fb91d646991da434820e47344e700da3ce11644c716383ee45b80a646986aa1a991d617f875e1a1803a13184e612c44c71a1817a13184ee15f8de63a485921798cfa769471300e803103dc0f60bd40a71a9858e0fb91d645b81721a19cbe18d823a09391ce5b791da02987121a540a716386a60fb81726e19cbe09391d61a1916e08e91ce5b791da00e817a18d8a461e480a60108ce24719c9e30a82f630988191e4c63636d86fe90346a716391d63af87be183c03a05e43ef0fb858d14ac99267343ef007882a1c5822e08e870a31a916672a9162183852a16691d69628dba1a183ee1e491cd0fbc71608b87ca1c28aba2a7825628d86a61e883ed20ad16647591da19991251efd1d63ad91d91e6c7ce0bd47979d582f512dcc2e12d478f2458932112450314084591dccd5e2d88219030c0c289d43370308335109c0c2109446303084611dac0c2250475b03088bd1cfc0c29a1473b03091791cac0c295f43a303083a11c7c0c2455471b0308719088c0c2088470703097ed1bbc0c24aa46df030a8e11b5c0c22fa46cf030ab211aec0c299946b7030ab1105ac0c205a46af03093791a6c0c23cc437f030837d1a4c0c23d2466f03086d5194c0c24db4647030906918bc0c24c346230309101186c0c243e45df0308645171c0c24f045af03093fd16ac0c24fc458f03091ad15ec0c250145630309415151c0c2503453b030942d14dc0c24fe45270309311147c0c248e45170308ecd144c0c24e2450f0309375142c0c24e044f703092ad138c0c24ad449b030871d101c0c24e343d703094310eec0c250a43b303093bd0dcc3c670099750a4eb3e00d420f0308799051ca3e9bd4127030803a006829a18681260ca92d64e994922aea9a2010801e1c3820e51ca06a326814638c86de5c59db232286fa114864633c99c1083e9a20109ea651c8c9a05140fb030837e3cca93a109408b013885901dc0c2004803a08e83ba0839e1a079807602282921a685ae049408b030915e0228aa61da843e1ad97ee6c680f90a4c0c29f482f60a4837201382220498e4a59243732168b7e5998626161a3f25774293030816a516849a599407707983ba0839e1a004803a2ea8076a2d88b62b180c200680364039f2e191837210182921ce41e70ee820e78681e6a2d8571079c0c220a83ba0838796786801200e823a38483d63568c1e189a3f207985c60ec886d0f5c3020f5803635aa3f2255ab71083ca3e2f5820d0eec01200e9b1e138869a965a33e2b884f60eeaa5a33c90850eee50e785a5962b883ba1a6a33e4b78c1e08e9e1a0798df60dc92c5079c0c20bd917a65d885a07988bd13dc4e22cd84c1138e50e00d44c3030aa2e9439b1e0049e16006823a368a5d65f18ae238e866e0ee86a20be8a8a2a8a06213095065a744c3030864610591fa3e380c200e9d160dc915e022876a2e68125052c046113814912fc10e0bd44b71a2833912acf3e9de8cfaa8a446b29882f9045c1160bd444b7e182f5107e37600d43fb2168d5207c43ef1c286ce53483ed0efc21a58b84590e2dfc20ef435b9eb8e361c287165d98d7e19743530308cf63b380510bdc0c24f9838a513844a4f282f60d492490bdd44a03082f61a193e50bdc0c24f9838a199944211293ca183944e36983fa4e493c605e82f63fb835e51242f7030841e46f838a513844a4f28da64f983fa4e4835a4ae82f6743973aa68943d107c0c2107444b03093e60e2835a73792b90fec0c24f9838a0d692ba9b18702492a0924c8438b03093e62ad8e3636b838a1db88ba96fa5c22d8944a05e868a30b85d613a833aaca9c1a2298f1aad682ea14c8616acd86710e2c0c236b93e600e844a46f83fa0308dae00e844a46f93e61c29db60e2444b38d844a4ae870a7519766a81865d112c0c24f9817a5128686010943a30a832a0ce924a8eb9f8e9659442365858d107c3324f943fb0cb92b90e2c332492435b942944e0bd944a0d493ca18d86ba0be801e7668a8a08e8b9a510435351290d27e394410bdc0c235042d73528d4e10742d322182971fe865108dc6222218561048c3fa15e411f1498925035c35219540bb11a82d1004c0c200e80ba04880d66fd8f6e38889ca252885600440d704880ba035811e21980363008b360bd411f11c804e1cf85861ef40d7030812203580360a58235035c12203582f200d40d700d80c202e801a0358c5231297c63b49f2e14da27204740d7048847202e82d600e835a3838cca291820291e80d50d6c0c211c82d6)) (q (ReplayFast.packedGroup 6 0x3ac292022c08a21a8459022c1a602280ea07c8b3a54340eb0229c1a022805203a85d619f851638d88a503aeb2a022c1a604380ea06f896602282f601384726f882d506fc2122d88d6503ac1a60438d5207c804203a41a7043821e3008d4e412408b2288d4e354895a02282f5062c54a17a416714b85f6165405b0388d5200d805a043c0a614b81f614c405b33d81de25889666f882f613b852e165805a18540e308780e103ac2121dc8b3a11b40e307e80a501dca362618df641b8d9a3b98d662dd87d620d92fe4f4400302b801e000807201d80e21c3820203a85162ad8dae9808042196816608a881638640eb03880ae007800201c80ea3db865a00d822e12140eb04380763b0800200780e208080ea0db80ae01c801a1999e1a0968bd6259822a08b818a00d88de4e88d3a189a36219d84464cf932e32692ed062e50e6fd9bbe386410f01d8ec2000801e03882021c380ea0db80ae01c82fa1968a622a7802608a822e7868e8221b8bd6322821613ea5920629f0a4a984529439bf63578e1aa96abc9038c0ea01d836e007800201c801a03882420718046043841e3db844d043c00203a8042043807602b801e1458dae059914e1b688f27158035059e50e057c0362cd84e503ac0760db80ae007800201c80a603a82420ab82be10e815e06985162ad82fa0108a66adb88160a1a756386816607a8e86943856a61941a701d8ec2057800200780ae03a82be0ab836e01c801a0be8a622998fa20a18a1eadb881611384561f3a9c678c82f2357415f000801e01c836e02b807603a824210e82ae0c58dce36d8daa14f88e23db84460c240eb0078666a8b40770db807602b801e0008072006a93600d8c029a697c603a815e1c7870e083415fa4d80369a6801a30097c601c82ae98aa1c2981954676340eb02b8002007a93600da69a006836e30097c601c80ea04380e20be82420ab82be87081c62d9851903ac66602b8002007a93600da69a0db8c0201d86aa079804231840c3182925101dc33e1e980c22ae9a5600c8eae007800201c836e2db843a5c182420628075030c0323ab801e000807203082fa2a7836e10e82420c68075030c01e0008eae02ba9360db80c200c8216259831a3ab80ae0078002006803622d8c0218980ea0938ea503ac03234f8eae01c8e8226c80aa4a99a5e1c140c30c6803201380ae007800201c801a029836e05c8736179824e0ab82be0e183a23658e4e0be8446113834a2988a66a4f956603080ea00d9f0a353a0a903ae50e7039a4102dc68e1a0838502bc00222c801e01c801a0db85de1c38db6080874a73780b603a80ae071813e08a822e9d5a1ea1b984fa2ba40b711a945d02bc8b21c3801e085881220c866605793460be4003006801e08280ae2ae82fa0108a66000836e04f80b6177824209282c276d954a3fc81ba19897fe062871636a8db2377845243f94a60698d0e02941a707781a600c89723a19711069c6260d340b773780af00080ae2ac820a00780b60db813e13e86620be83422998a9e1779e1617385ca41788ea287821e255a42e3828e0637e803205e82de706922102dc0ae082801a007836e04f80b606981be552817102dc20a0db813e02b8ab2007823a0d085de1c382fa21b85be16e8db69d58a9e4c69e1600d905e23a8c1e087895690b8a1e00c8c6a381961a014875a1a1800d02bc002082801e02b8242092836e07180b60d084fa00782fa21b8a6239a82ed0d0c20a0078242092836e07180b60be8a620bb90ba0c2c69221b419f354851502bc172087820a00782fa2a78aa20db9e1681a81da1118f6e00dab2a3548011003cc420e14003003820a0db84fa0be86622a78aa2062800212480ae8eba596a4740af082836e00384fa0628002124801e0be8a9e2998a62198813e006a91e1ba93a29658ae2964819e1ce837202b869e3548dea0878fa2164419f18993a20be8a9e2998a620078df215c8d4a3e884c102bc37218b4003082836e00384fa062801e198803600a837a6fd9c0a2b280ae9648cf60f6862e00da50e1ea8002150849d000c342132855a141863a15f86e2000418b1fb90ee00d40af00d9bf69439e5e38482f61459c7e1bf85763ec400f082801a007836e04f800e00d875e561954a1d1400f0db80ae007818a00382560108c02706ab2a8f2a3ae3189c56965a69a1458dae38689f6a479b6611184dd062c36e082813e006801e1d7804608b886d02bc18a082801a007836e04f80ae561954a067857600aa50e0de931a46540af00380b202b85e26e08575067c20a0db813e062801a007954a15d924605c8036082821e25588b635486e60c2418b082801a00784ca029821e1d7866606287921b4955606781920dd802a0798d5200d418b0db818a1b680363008042715418b1a587a2706818a18b47a3007801a1d7820a04f954a19980361d1d31a21b46d3255879204f81da0048d521d186d11e4c21a1168d523539f0d1d7c20a02b9b82009800e196801d082c20a) (ReplayFast.packedGroup 6 0x4ac346007807e06481060438eda061a88e010804e145812a0be8a9e555931a0688cea0cf9f7217c9cde0e994a60d985dd043c01e0d182fa2a795564c6833e1488042007804e14581060619bae0d1812a0be8a9e555931a7c881a233a80d20cfa15a0008452737810e8b383c2052842a1258206118414b1048be26ba410f145810e384412baca82ce0c841070be8a9e007814e0cf86c66b08516007804e1e99bae0108106049c14a01c8209034c7a601080d28d181a2a689766285891214581266cf8129053c07e2db412b0138042000820a1a7840a139412713f8cce0ef40d3782804e01080d2000821e0448126145923268b4127006801e034821e01c821604a845a00d830e06180025e6822e5c59bae04495560be8a9e299804e0108aba049869e488a5960f88dfa2b88a7d049c01a0bd9eb201c86a604986860fe41474e78b9a4ea412b007801a0858186000821e5e6822e01c833e04aa5fa148412b007801a013821e000840a1a7851655582fa2a7822600c81270499269041eb2a3a540d303482f6259804e1458cea1209a4d03ec0026eb804200d84e68f2a0ee73783c1034c01e01087ea25a801a55582fa2a780ea034803249a81261a08089034c0ea00082fa2a7801e01087ea9f4804e6eb803622d819e73780d103ac2fa2a7801e01c82062db40d361d84220b583c21618ae29659a5100cc002034833e1b195560be8a9e81a8a667829cde6eb804208e807e4c697162db81921c583a68d186a297e80ea1a1803103ac04e15880d6087811201640d7013805a25985169d19a4e1c686ae0f5405b0bd8f4e3fb9d0e0ee9f2a0ec403305b9f2200c80d608780ea24589660bd805a5168d968178f4e3fd815a3fb8a52aaa9455016c2f603a833a5c580322ae83ce08d86a601682d24a783f218e861237a854e19240d77c88112a0a82060fe82f5034c33e1b195560be8a9e81a9e0a1a3808a01c81e62db822e0e990ee11786f200d40af0e1832e4b5407729082f5013c71200cc10601383861a38076029803203e8bd60bd8bda1c180d201383863928b8a07e80d610980ae2f08baa04a869a2028d8e05a412b4e18b061a3886103eceae03584267768076737817102bc04e0e18e4a39483ba035842636d807602981f21b580323ab857a02b814674582f62358fde2e880fa3ab8032035842636d9d1607c807604a9dda09fa9ce46a8bc28839cbe17b824e804414702b80d6109807607c863218d83de78f817102bc07602980d610980ae18d837e0c99cde07440af01080ad03ee7f62888a361a6839626940af15e81f21b583ba01d80a63ab8032035842636d9d160bd87c61cf8c9a01383863948e4e05a896e02b959a1a6877a28da7f61c1960269b843d035c59a01d80a607c86d60138eae04183860ee8e4239280d61c186ce4b0860215e8ab203e837e17780ca63e40fb1668a460ed98b25ec9916126a37e9439979035c0d6190837e09985fa00c8bda07c86d604183ba1b08da601383863928e5203e86661a68a2a0d7823e3fb859e3e080c698483821ce40fb19085fa00c8bda10286660df804e04183860ee8aaa3928e5201d80a61a6897e28a835e08f8fee167804240180ce7c887c206f40d700c8bda041804e0e1868e166807607e81f23ab8bca7ea988a99480d6760a5d62918a3e896872e0df82f692a86063ec40d728d8a9e5fe8e1e40393b502bc1f21b583860ee857a32689a101dc1f21b5804e00c81060e183ba3938e521a380ae0bd80762458962255816a15e87c6326959a1ad8a9e3154077087803201381060e1804205a80ae0bd868e39381fa3ab80c601d8a2228d8a461a6837e0d7823e4008f3e3ba857a7c1a9a221883b213d826247d861e053870605baa56a018d2a01280fe051a5fa035407700c804e04183861a381fa3ab80fa35a93a201d40fb00c8bda00040770318032010816a02b82f63ab8e1e17e88b20df80761a6823e03ea7f60004077013803204183861a38eae38391d2116844e38788b201080ae07e8a9e9a782465e680761c140af00c804e04183861a381fa07c8eae2f5995242189660c09cea0e4811202b41d307484f507ed1422328eb645241f300c8eae004414700c8eae2f6814619091aa7768012994414705c803613d837e09880322f6804e3ab81f27eea7f618caa560bd8a3610ba69a975869a03180fe051848608f87e205a822247d856a150988107cceae00c80122f684f610981fa07c80fe039820107cc49a07c9745080c036116801a081813e359a98e1408b6212686261dd41fb1168bda108801212681f25d18fae84986e507cc6be194840507aca2a16741e7007807219641e3078827a18a8c0219541bfa1a82f5069da361fe9a11062da061fe9a1d043df7239740eb1458051038c8420bd408b043808a0ce852e03a818a0bd80e20138436069a4c61198d560a5863d069c08a0ce8042508418b043821e043896605e808a0ce821a0828b620628be202280360ce821a0828b623c78189))) (q (q (ReplayFast.packedGroup 6 0x810a02982260b7801e090824a013814e0f883ce099403f007804636d80020f786321159fde01c803d011c046142408f1a38089011c04216a860e011403f007810a10283f600f8659011c08e011801d023c2de012c3660004047006808e029823a12782d22ac808e36d803201c800218c804a039833e1e98216695818e55e8046122822ea26a91e00d8d8a307804e00380fa2899f0238a83b9127c31600042d315e808e00c82d20d281a2214804e00c84f60ee83861b2817e326a57242a8fe223687c20a1849704480010b4c04e24687c613d83ba0e18e2a7a4408f01380320b482de13d83ba0e1808e15e449306695850c8c1a20c8448f0109461122c03e8a08045080c202ad844873a482bd120c32613d427b068827911fda5212c8e56691447b2ad82bd05eccf67054107041817911cccf6128431f0c78179079ccf6079446f33d93490bcccf60bc446b33d953500ec03a05e420f08381790bbccf60bb438333d83810acccf60ac415f33d815d119ccf613943bf33d83bd118c5a605e401300481790e2ccf60e2404b01281790e6c39a05e445f33da839115dfd205e445333dab2910fccf61b7443b33d86ad08cccf608c443733d9bed10cccf6706442b33d9c55109ccf68f2441f33da3d1106ccf68eb440733d8ce90f8cd5205e43df2f681790f6ccf633943d733d8cdd0f3cd4e05e42eb35281790afccf6145427338085fe40582710a3cd06a6f410704180ea10d87fa355848d099da1a58587fa68e40d30ba80d21fc8671077e3be07740a302882760464237116878a0e742270a2828e08982662288b3a02184e5089c28e08982be0f388a20bb8d5208d80860f5845a04f81ce02c839d0f5c04e92143cf111808611643b747b832e14743a3571870e70742bf0a38222089808600c83a20af84590e8c28e08d8226021839f10880010e4c89e2a782910c7c0860a5862600d428f0a28b3a22887b678082950a2c08600d409f04f809e073422b14f8521021cb4a021a0c20be41e73849c7e14541c70998179070c3c6000407f0c7839e0e49db20a2828e08a9db607181c2010833e079807e1978ae20f083a20009c821ca84210e8cad213943930e4839f116807e76c822a76d86590e4c04276c828a0a3822a76d80320c7813e07181e6073807e1e280360008c02108841a1ca9c550dfcdce0df420f08382660c3438305e88c624b94510dfcddea47420314a8045074c1d208080e10afc6e608242b309f82b20af42a37cb847a07e82a10dec7021d9437705a953d0dcc4960e7436f24d85a90d9c112029435b0b59b850aec22e0ae86590b4c2d205e434f3408d5e05e426f1e6822209b434b08381790d0c33200c43376fda2a2943a12d0c8c17a08383210b7c2de05e419706582090c8c2660c6c79a09e431718c8a460429f810c3c1a21e682850c2defe6dd4303176a7a10bdc79a24141df077a7990bcc1de998411b07781190bbc1de25c41cb07781c9073c1de073421f077a87d029c21e029421708580a5088c222029410304080a50b7c4c6029411304480a50b5c4be02942d325580a5081c20602940ff03f80a5039c0e6029419706580a5066c19a029418f06380a500cc03202942cf3ad9b190b0ceb65a242bf46c80350abceb22d5403f00f8d710a5c7ea1eb42931fa87b10a1c8460bd427b20d82f509bc83a0bd426725382f508dc81e0bd422720882f5088c9520bd410304082f5084c8120bd420f2f582f5044c1120bd42032ef82f507ecbce0bd41f320b82f5078c8320bd40f303c82f5074c7d20bd41a328f82f5067cda609b41932198761062c68a02241871e785221bf9b6500ed2ce13d86860138b0e00e92d905cc446148416b2f882f5042c10a029415b248a3a9053c21a0718209052d8d61619b4504ac5c291b410f20f82f6043812a062960104ac7f21ff95fd043c83e04382f5034c61603496c1049c1a6583410f68796061fd9a09041c4ae02240fb4b3925e0ca856103ac6165b0848a68340d75b29a322219a09034c47e618405b013805900cc0d200e8031034c35a00cde0a00c405b11c93ba10d403300782fa2a78a666eb8042035a9a2000801a7a9955600ca06a6c78bda016807e4c68b4696e97c62b88cf21f999ce37a80fa356405b035800200c82fa2a78bdaa689bae00d845a9658ae273790fe0f0a6521088dee03a8d6500cc01e01680d200c838503ecb3e0e981e2124405b03580027a982f6007801aa6880d208e82fa2a7804e010803630780fa354821e737807215881921a8805a10c85462c8853503ec0d6006804e00787a66eb847203e9ac204940fb013801a000801e6eb8186737922208b9b665e68ae215ca0d1035c0d20be8a9e013801e010851604181a233a80d600084e600d80fa2c9a33e044820648c93ae0cd9b35035c1060688cea0618516034801e08e82fa2a78a660108aba0d1807e7c8955606497164c686a2043a88e3b6812a6c7a5ba4ba8dd637e962e2b8950629f8496158883e0358539) (ReplayFast.packedGroup 6 0x39d80110d2e3e200443371c680110c8c0421bb80110c7c04210f80110c2e7e6004430310e80110bae9f20044233004804208c42e7004804210d42e3010a33d0b7c0427c842d3010842a00442cf004804210942bf90080110aee43a00442a310780110a7c04210680110a0dfae00442777a28011099c012010a1dd096c43200442537478011087c04241b42171018011083cd1a00441ef3208011077cc7e00441c730c8011070ccfa00441bb30b801106bcc2a00441ab0109c36004419f01085ad064c042494418b010946505dc042516417301092bd05bc04216a4163010910d056c91e004415324c8011053cd1200441473428011050c93a004412f0109451046c3da00441070f5801103acb8e00440e724f8011033ceb200440cb3af801102acc8600440a334b801100fc2be004403b34c801100bc0424e54027010850d008c042004845212d401300e80a20088562010802e00e801203185aa02a8d8aa7690023ba906673783b1008c04202880222ac80ca00480aa00b829a2a7814241b80260c883de00f402300e802e008848200e857a7378042032803a16a804e00883b2033850a174860e0ee40cf02a884e0dea03e8b740cb010803a16a838630e801202a868e0ce8b360a0862a300885d004c03a0e1808e199804200e860e0ee838623285aa02a802e00885620d78fee3f680123798dee37a80e603380ca083862e15e842e64b815a2d19dd6539817214240e702a801237b8de600e838600b85620d790023ba906657c83b2187862e10ba5ba36f80a1004c04200e838600b85620d78fee3f6860e0ee85aa0138022004850a056857a083836e033877e596822659340ab00b803a19985620e180220d78d964008eea02a83b241980c69c740ab73780a300e802e120802100ec03a00b4027008821e0688aba013807e01c811a028802602a9e160cd8abe36d830215d85de0df9a66105855262b40d3007804709d9f9e0c2403f00680222619a6e2a78a364469d5e0778d9e373846100bc03e00b860e49b402f013803e49a851e00b8e8e48b402f00b92461be802d00fc02e183801a00f83860ee8e2a007804216a9db61a89f1e0138022092824206e8ff215e9b0e142403f010802e0068a461839db61a89f8e7c7804e00881c200f804651f945a4cc816238a86424059cc6552823a06b81aa0519b0e51a404700b81c200f804619086364ce90d24be404700b81c200f801a2919db61a89f1e7c59cc608e824a09082ce06e8ff212393a64ce94729ed811500fc0420068a461839f1e05b9f8e09d9466520933e19090169e09cc655280c604581ae233947500bc046034802200b8d8a7dd832e0a7402f0108046034860e039863600b92d64af92da1a18a9672c90923ff803e8a187424a0403f010860e4b692d638a92be034804e008aa764a69b0e4b29f8e00f98924b3402f011802e03440e718380d2008832e01092d64af92da07b92a1034c042013802218885aa18684f62ab860e0e183ba2a58e2a03486ba0ec9f2a36990a242990aa42b8ba24208fe27e3856225f80ea8318d962a380e630d989221e878621d8322297857a0b982e205da3ba82989ce269819e155898103ac042013860e0ee83867ca90a24209f8e1588ba216a8a961de80e73658a8e26a856e1559c41034c04209f863636d80d22a7824e6f3825242f880d034c4f6010856218383ba0e18e2a23285aa01380e642880d2142a4a603a857a00f87220a440d3365863609f802203486f60548c3a1a38dca1d4a7ee223833a96582a103ac0424288fc618383ba0e18e2a16a804e00886ca9298e7a15e89d227683220db877ea728805039c0420e18d9618383ba38a88ca16a804e0088ba242098928e2803e034857a14286ca6c3403f29181c600f40d311186f6034866a06440d31bd844604b8e3a0e640470ed802100fc27e1e68ab20d283220c38db618d9df62af882500ec332008402f0cb80230138002008810629186424058045008c04200083de008803200f803a062868a00b858e03f81120ce83e2053886a034403b199804200c80c200f80221a180e603a82de18380fa2c3a42200e40eb000863200c860e0cf801e029821603f82ba19b40e7010803e008868600083de1a780e601286660c783f9039c2260f8833a185888614c405b029810a00340230088032041800d008c022011803200340230078002006803200880ee003403f01680ea116801e00080e600c803e11182fa2a79e160f7860e126886e08b9b660968ae203f83c20e740eb01680ea08680e600c803e00a801e111865a08b886e183849903ac04200a80e6ace808b0cf801e148822e196405b016808a1a38385016c0ea00bc042013805a00b40eb01080e600c82660b783e200d80c286880ea0be877e2a780f9099c042039803200080fe04483861a3858e0ce82ea0a080d2053c04287840e70398107010804e7e38002007810a09288ae029805a0b783e20a48105039c01a000801e011802203b4047)) (q (ReplayFast.packedGroup 6 0x15402b13d802a120806f088804900ac32600b8e7200f806600b829a003815239c803e015800208280169a681aa0f38c0200a806d00bc48e00b829a030816e0d0802f064807a058816e03280160078686090824a0cb81727c79db60118ff20e0812e0bb802e02a84da0f783ed01edf8e05d816e008803205c801e08e80160b0818a36b8ab60078a46006833e0be8a663e8844e0618aee0ef406b3868e1236b803d005c016377806a381809244680862a7823101ac016381801601a802201e808e38083e21c380420bb80961e68a1e0078072571408f036801601a802201e8e0600780321a183e23ab870e81a9e1600f800218ca07a287809a082876e023409b08e8916084840a00d80fa0308c1e206408f04c81d901ec06a01e803202480da012808e0c480f9023c152030407b01a80160068e0600f808e0e08142039832e0cc8172064a7267c78e021e6830e0c6807a03c82b67e78201023c686159406b00583e23ab809200f8e023818dde02386661588d9605b81422a5831e02685fa01a80de01082ee02580ba1e680c6147870e287823e09781e9037cd9605b81420c7809a6cc877e1db831a14282be15e40bb22c8095023c16e0238666158406b0b7806a0b8801d01ac33a01a868e089408f06b80ba0058e06380803e0f88eae0248996365808e245815a15e879a0c3831a0a882d604481020b7959617783a204a855d023c03213d8d962a581ae17e80de3c48fde036851e1108bf208f826228a82aa2948ffa0318fd6023888a1db877a142826e0ae8579037cba20d780da14740bb05b801e02e80db190800102ec0160f8803e3818dde0be8a662a781ae02e83da036823a0548032785800218ca07a04c820a031840a11680fa0019ce5036c33a1a380da00a8035036c76e5718a1e04c8f6a1f787da91f83c2135850902ec0160be8a9e020815206b8032380809202e80da6d29b2e5c39b4236587fa09a88b203e40db0369c0e10280a5036c09202fc0be001845902fc14a16840bb01c80a5020c0820a4406b0ce9b4a16198d9017c37e06e805d005c04e01a8016026c37e017c68e0ce4017005809212c9a521619875005c01668e8092021847e2cf825a09983aea6f9a525b69a4e58581f665b96da017a8fe8fc83f2646406b0248c1e11f402728480e1005c36a00581ae3078092129801e0cf922239a866201f8e9e00984ba36581767dd80c1009c1ae06e8e561a19b2a111832200986ca0674017024806a6d784ba0b3829e0b48b263008bfa005406b024806a0b3829e0b48b263008bfa0148017006865611d85b66d9853e02e80161039c0901ac33a161858a63a83aa607405f5b6996e5f99a1a04e806a409805d024c04e37b80925518b360a7a5969818a9e0b9409300d801e4ba8b4637b8df637e821e943810e0248219025c04206f40930dc809223b8209024cc0e0f681d204180de046406f0d1818e00780ee022406700d80862d4405768b800204480fe0be83922a7856205b877e68640070df825a0198b8a0019866089986201595d61fe822208280630968165015c37e001825a0199866089986252e8496000810a00c833e1e99a56030877e03e40070df800601996c601595aa081966a08996c201b853200080620ff9692026864e13396be19885525ac406314c856a5ad40570df800601996c608996c21fe83ea088a23202580925a4814659a40073008b8a0488006105810d001c1222c5825a0df8b8a08980be0018b162e280560b199766dc8582154858657395ee584822eada40072e2837e09681220898062001813607f83ca0608f2e5d295fe3bd80da00084220e281a6053828d07fc25a2e283c60fa80ea65d95c208884f28869cde1b9418304d80062e2837e0968b16048822602f81821fe815e1619611060c37e096822288c95c2059c002108814700c86e502fc74e14b816618580be0b14123096815e2c5825a0df80662e2814604d82c60f180ea0f483e60b587ba17781a20488586154991616e99a1048c5b2175856604882120604147019814613a8206159414701981461619751051c2061619a29019c20e0198146300825a1059a1a618814f185858615a9a1637b99b1051c066053828a6834067053891605180660db8b625d3ab365b340672c487f2019814605396cd051c7f22c481460df806609e96d1019c1fe21f80667ef427b0df8b8a1de89161fc82ce111839a1e68279105cb3a06a427777182750a8cb3a0a8826611244071cc99b506fc2ee089879a06f43fb1e682ed004c48600443e311e80110a3c28e004417b05e80110f7c47200441e707980110bcc46e004404301082f200443db004804211a400b00280110bbc01201082ed0a4c0420a4429701082950e0c0420e080110acc2b2004415f004804205743d71e38011030c04203043cf004804211943bf01083be00443530d480110edc4aa004438b0e280110abc2ae004439b11780110dfc042114801106dc04206d437ba8080110dbd2760044367) (ReplayFast.packedGroup 6 0xc092002800601a805a7e3809a00380a602b8001003c07e005400306c808e0004007001800a00a8031002c0320059f8e0108022029807e026400701680ae0029f8e006801600d83da007823a1e9800602f809a0038c7a07080c6034954a1f0818e3f9400f005801e08e9f8e015809a0368ffa4168012001808201380be028837a2e28096022810a003802500dc01e08e8016008800a7e380a602680aa03740130058052002400f307801600381d6070801204940070018056013805e00580a6008822600d809a0339a0d001c056013805e02980220898006013801602f803602680e2415803a03a80960c58009001c056013805e0298022089801602f800600e9056038809a00dda6e0024007007829e0019b660e9402f00c8009005c02e01880320028036005802e018821a000829e01282060cf801e01d82fe0908229018c06e01382ee1599a2e01e805a00f870a67c4037000820a0198111005c01a00b806e04f803609680860078002005803203b8009005c2ee005403700d813e006802e30082d20078002018811203d809e01c811e072406304f839e08d806202c81cd02bc0ca0df80b60ce406f03080a5011c03202b837e03282ee688402f008822201b8045003c0d600b400b002800d038c38e00b40df9de802d036deba00b40271a78025034c80200b40cf1df802d032c1c600b40c3056802d02fc15200b40af050802d029c00a51c409b002947d025c00a4ce40930029269020c6b2009406b00293a5015c00a4b540470088046088802a0158001019c11600a4047008822207881f2019802a0119979019c00a00880ae08840530938081008c02201480d2016c00a02b4053008802b009800a3174023002803200890ca024806a029802e008803201380520198036016834e00a80260029286004840a1a54053016802200c805203080960a5810e026815e02f409b00b802a054809a0969a265b19a0665787821df813a49f81560fd8efa3d19909030c05209940bf00b805a05480bd014cb3e014409b0df81b668840970069e760918256243818e124405b00b802601381520164093063819a007954a003408b002aaa6003406b1e982f5016c56668b8e02101405300b815200d845a30080060b49a1d00ac02e05480ea687402300280220c1805a00040230cb8025005c0925b1400b00b802606b809a0ce800a0b48bfe2c98266008829e00a8566050815205683d605a92ca0ca925a0059f8e0b582ca6e0a5961b682b1002c0260328016008809a00284b20048695008c026014802a008806a000805602e406b01480420254053000802e00981ae026833a03081aa30082ce01a80ce082845a0148dfe2bd80220d8816a0f6818e09c8089033c1e211684120bc406b033802e06b809a0ce80c206a8016068806a1999b1d033c02600b801e08e81ae026833a03081aa24580ca00a881a19980fa6c7801607940c7066a371030c02600b891606b809a0ce80ca00a8b362c98016079806a0688a3610080f902ec0ba009407b1c98025015c07a010805502ec32e0cc91ed026c686009402b009868600a835101bc02e0df8349017c02e05f8281009c01e009805e00a84f60e180161db850a36b8e362ad801a02686fe02ea03e148844e01b40bb00b80260e181ae00580ba0ec8dae446856236580c26b49b3a18086061df862e0dd851d030ce360a79b66061825aa4740bb021821ea47867a0a79b65026c026017802a13d8386005876e1428dae38d8ab6006875601bc2fa00b823a06b804e2a78562365806e28881a27c08152502406f00b8a9e1588a6608e81ae0138fa214786460d784423fb8a523f682ba15e806e0549e9d009c0260ee405f0178385025c16a000402b1c28029024c02e8c29a21023c01e006954a042819501fc02e0e583b501ec0420fe405701d811601e40270e180267e3856200b8056033802639c803e01f8e2a2a581ae9b18d96396907e0eca31213d407f09f86f618d84d2a739dda1d48dca0d5405700b8e7201f81520238032013803e01580266e1849a0248642005852614484e20c285c5024df8e2919f1a0b68e165b8a5d621b408f00b807e0548e72013803e0109a2d01fce7202382160cd807e00c804e00f80260d6849a1da9b2501fce72013803e01f408f39c803e0248222009808e09f9ddaa738db607ea6061e5408f013808e0e14027009851d024c02e39c803e0138026024830e68b81420b5851d024cb8a00b804e009851e142838607b8e2a0ba9052743825239fa17613d407b0a1822603840270099cde009807a0e1802600c804e023c02e0ec850aaba81ee09d407f00b814239c82ee0c082166d4407b1c0802b01f801d009c04e01e802a0a6800e00b81ae39c803e02389160bb857a015802e38a8a9606b81a221482ae0d98b8a3f3907e2228e5a1de8d8a009408f00b8e7200f857a05681de6d39b520b3817901ec02e00a8e72054807a00f83da0e1965a0a980166b3407b00b815239c84f600f8326))))) (ReplayFast.packedGroup 1 0x20a6802e005804200880020a680ba011804e00180be01a9a2e1db803d))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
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
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1254:=m.sepC 24 (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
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
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33377 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1024,(zp true [31,38,41] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1858,(zp false [9,27,63] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.2.1.1.1⟩,⟨⟨Z180,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),Z180,Z180⟩,⟨Z1190,(zp false [20,63] [46] 0 1 (by decide)),Z1190,Z1190⟩,⟨Z2043,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [11,19,41] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1415 26),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u124 (zu 59 1 [63,51,27] (by decide)) 124)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(zp true [19,31,35] [] 0 0 (by decide)),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u93 Z1612 93),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.1.1.1,(zp false [29,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1067 u29 29),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1887,(zp false [17,20,30] [] 0 0 (by decide)),Z1887,Z1887⟩,(zl 53 0 [52,55,61,37,21] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112) u126 126),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1308 26),(R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2076,(zp false [18,33,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [11,31,62] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1459 124),(zp false [3,30,33] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 0 [60,63,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1652,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1652,Z1652⟩,⟨bk113.2.1.1.1.1,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1113,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1113,Z1113⟩,⟨Z1959,(zp false [17,24,33] [] 0 0 (by decide)),Z1959,Z1959⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z323,(zp true [7,19,37] [] 0 0 (by decide)),Z323,Z323⟩,⟨(R u26 Z1324 26),(zp false [27,63] [40] 1 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [20,53,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1530 26),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk109.1.2.1.2.1,(zp false [24,39,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z936,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨Z1744,(zp false [6,33,39] [] 0 0 (by decide)),Z1744,Z1744⟩,bk113.2.1.1.1.2.1,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z139,Z139⟩,⟨Z1161,(zp false [17,24] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨(R Z1995 u70 70),(zp false [17,29,63] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z346,(zp true [7,35,62] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1390,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1390,Z1390⟩,⟨Z2204,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z607,(zp true [14,37,55] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1590,(R (R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1590,Z1590⟩,⟨bk49.1.1.1.2.1,(zp false [27,33,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩,⟨⟨Z988,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z988,Z988⟩,⟨Z1784,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,(R u124 (zu 51 1 [49,55,59] (by decide)) 124),(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1031,(zp true [31,38,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1870,(zp false [9,30,53] [] 0 0 (by decide)),Z1870,Z1870⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z186,(R (R (zp true [37,47] [32] 0 0 (by decide)) u48 48) u112 112),Z186,Z186⟩,⟨Z1194,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1194,Z1194⟩,⟨Z2048,(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2048,Z2048⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1421,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [23,33,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u124 (zl 59 1 [58,57,63,51,27] (by decide)) 124)⟩,⟨⟨Z767,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z767,Z767⟩,⟨Z1616,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z1616,Z1616⟩,⟨bk49.1.2.1.2.2.1,(zp false [29,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 55 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u93 Z1077 93),(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z263,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z263,Z263⟩,⟨(R u26 Z1312 26),(zp false [24,39] [46] 0 1 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2082,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2082,Z2082⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z500,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨(R u93 Z1496 93),(zp false [3,39,51] [] 0 0 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 0 [63,45,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨Z2575,(zp false [39,54,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1128,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1128,Z1128⟩,⟨Z1970,(zp false [17,27,29] [] 0 0 (by decide)),Z1970,Z1970⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z331,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z331,Z331⟩,⟨(R u26 Z1330 26),(zp false [29,63] [40] 1 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u26 (zu 57 0 [61,49,25] (by decide)) 26)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,22,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1547 93),(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z959,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1756,(zp false [9,17,24] [] 0 0 (by decide)),Z1756,Z1756⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u60 60),(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z160,Z160⟩,⟨Z1166,(zp false [17,30] [46] 0 1 (by decide)),Z1166,Z1166⟩,⟨Z2020,(zp false [17,33,63] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z350,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z350,Z350⟩,⟨Z1394,(zp false [3,9,29] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u124 (zu 59 1 [58,57,51] (by decide)) 124)⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1600 93),(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [27,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 0 0 (by decide))⟩,⟨⟨Z993,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [9,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u124 (zu 51 1 [49,59,19] (by decide)) 124),(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1876,(zp false [9,57,63] [] 0 0 (by decide)),Z1876,Z1876⟩,(zu 53 0 [52,55,61] (by decide))⟩,⟨⟨Z190,(R (R (zp true [38,47] [16] 1 0 (by decide)) u48 48) u112 112),Z190,Z190⟩,⟨(R Z1198 u88 88),(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2053,(zp false [18,27,57] [] 0 0 (by decide)),Z2053,Z2053⟩,(R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24)⟩,⟨⟨Z406,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z406,Z406⟩,⟨Z1444,(zp false [3,27,33] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨Z2242,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),Z2242,Z2242⟩,(R u124 (zl 59 1 [57,63,51,43,27] (by decide)) 124)⟩,⟨⟨(R Z776 u77 77),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1625,(zp false [6,17,18] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.1.2.2,(zp false [30,53,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1095,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1095,Z1095⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1316 26),(zp false [24,63] [40] 1 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2091,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2091,Z2091⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1503 93),(zp false [3,53,63] [] 0 0 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.2.2.2.2,(zp false [24,27,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨Z921,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z921,Z921⟩,⟨(R (R Z1676 u80 80) u88 88),(zp false [6,27,53] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,bk113.2.1.2.1.2.2,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1143 u88 88),(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,(zp false [17,27,53] [] 0 0 (by decide)),Z1981,Z1981⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z335,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨Z1371,(zp false [57,63] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨Z2177,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨Z579,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z579,Z579⟩,⟨Z1572,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [27,29,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z970,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z970,Z970⟩,⟨Z1772,(zp false [9,17,39] [] 0 0 (by decide)),Z1772,Z1772⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u60 60),(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [21,55] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R Z1170 u24 24),(zp false [17,53] [46] 0 1 (by decide)),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2026,(zp false [17,51,63] [] 0 0 (by decide)),Z2026,Z2026⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z354,(zp true [7,55,62] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1407,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (zu 59 1 [58,51,27] (by decide)) 124)⟩,⟨⟨bk45.1.1.2.1.1,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1604,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z1604,Z1604⟩,⟨bk113.1.1.2.2.1,(zp false [29,30,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z1003,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1003,Z1003⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R u124 (zu 51 1 [59,35,19] (by decide)) 124),(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1042,(zp true [31,55,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1882,(zp false [17,18,33] [] 0 0 (by decide)),Z1882,Z1882⟩,(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z194,(R (R (zp true [47,55] [16] 0 0 (by decide)) u48 48) u112 112),Z194,Z194⟩,⟨(R u93 Z1292 93),(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2061,(zp false [18,29,63] [] 0 0 (by decide)),Z2061,Z2061⟩,(R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,31,35] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u124 Z1448 124),(zp false [3,29,51] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1637 16),(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.2.2.1,(zp false [33,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 8 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1103,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1103,Z1103⟩,⟨Z1943,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1943,Z1943⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z308,(zp true [7,14,62] [] 0 0 (by decide)),Z308,Z308⟩,⟨(R u26 Z1320 26),(zp false [27,30] [46] 0 1 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2099 u112 112),(zp false [20,27,30] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,19,22] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨bk109.2.1.1.2.1,(zp false [24,29,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,29,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.1.1.2.2.1,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1147 u70 70) u88 88),(zp false [9,63] [46] 0 1 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1991 u70 70),(zp false [17,29,33] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z342,(zp true [7,31,55] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1385,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1385,Z1385⟩,⟨Z2198,(R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88),Z2198,Z2198⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨Z594,(zp true [14,31,55] [] 0 0 (by decide)),Z594,Z594⟩,⟨Z1580,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [27,30,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z983,(zp true [22,55,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1779,(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1779,Z1779⟩,(zu 51 1 [50,55,19] (by decide)),(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z176,Z176⟩,⟨Z1186,(zp false [17,63] [46] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z2034,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2034,Z2034⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z360,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z360,Z360⟩,⟨Z1411,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u124 (zu 59 1 [57,51,43] (by decide)) 124)⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(zp true [19,22,62] [] 0 0 (by decide)),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1608,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(zp false [29,33,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 3 1 (by decide))⟩,⟨⟨Z1017,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1017,Z1017⟩,⟨Z1849,(zp false [9,24,57] [] 0 0 (by decide)),Z1849,Z1849⟩,bk49.2.2.1.2.1,(zb 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1025,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1025,Z1025⟩,⟨Z1859,(zp false [9,29,33] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.2.2.1.1⟩,⟨⟨Z183,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z183,Z183⟩,⟨Z1191,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1191,Z1191⟩,⟨Z2044,(R (R (zp false [18,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2044,Z2044⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨Z386,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨(R u26 Z1416 26),(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u124 (zu 59 1 [63,43,27] (by decide)) 124)⟩,⟨⟨Z724,(zp true [19,31,37] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u93 Z1613 93),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2521 113),(zp false [29,39,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1888,(zp false [17,20,39] [] 0 0 (by decide)),Z1888,Z1888⟩,(zl 53 0 [55,49,61,37,21] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1309 26),(R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2078,(zp false [18,39,57] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [11,35,41] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1460 u90 90),(zp false [3,33,39] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u88 88),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1655,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1655,Z1655⟩,⟨bk113.1.2.2.2.2.2,(zp false [39,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 7 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1114,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1114,Z1114⟩,⟨Z1962,(zp false [17,24,54] [] 0 0 (by decide)),Z1962,Z1962⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z328,(zp true [7,19,38] [] 0 0 (by decide)),Z328,Z328⟩,⟨(R u26 Z1325 26),(zp false [27,63] [46] 0 1 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1532 26),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [24,39,63] [] 0 0 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z941,(zp true [22,31,55] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1749,(zp false [6,53,57] [] 0 0 (by decide)),Z1749,Z1749⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 26 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z141,Z141⟩,⟨Z1163,(zp false [17,27] [40] 1 0 (by decide)),Z1163,Z1163⟩,⟨Z2006,(zp false [17,30,33] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z347,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z347,Z347⟩,⟨Z1391,(zp false [3,6,29] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2205,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z611,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z611,Z611⟩,⟨Z1591,(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(zp false [27,39,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 (zu 63 1 [62,59,31] (by decide)) 124)⟩,⟨⟨Z989,(zp true [26,31,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(zu 51 1 [49,55,35] (by decide)),(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 44 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1035,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1035,Z1035⟩,⟨Z1873,(zp false [9,30,63] [] 0 0 (by decide)),Z1873,Z1873⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z187,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z187,Z187⟩,⟨(R Z1195 u88 88),(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2049,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2049,Z2049⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [11,22,31] [] 0 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1424 26),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [23,33,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u124 (zl 59 1 [58,57,63,43,27] (by decide)) 124)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1617,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),Z1617,Z1617⟩,⟨bk49.1.2.1.2.1,(zp false [29,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 55 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u93 Z1082 93),(zp true [37,38,62] [] 0 0 (by decide)),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨(R Z268 u14 14),(zp true [7,11,22] [] 0 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1313 26),(zp false [24,53] [46] 0 1 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2085,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R u78 Z503 78),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),(zp false [3,39,53] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk45.1.2.1.2.1,(zp false [24,27,29] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z883,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z883,Z883⟩,⟨(R Z1673 u88 88),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk49.2.1.2.1.2.1,(zp false [39,57,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1130,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1130,Z1130⟩,⟨Z1972,(zp false [17,27,30] [] 0 0 (by decide)),Z1972,Z1972⟩,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨Z332,(zp true [7,19,62] [] 0 0 (by decide)),Z332,Z332⟩,⟨(R u26 Z1333 26),(zp false [53,57] [40] 1 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),Z2155,Z2155⟩,(R u26 (zu 57 0 [61,41,25] (by decide)) 26)⟩,⟨⟨Z559,(zp true [14,22,41] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨bk45.2.1.2.1.2.1,(zp false [27,29,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z960,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z960,Z960⟩,⟨Z1768,(zp false [9,17,27] [] 0 0 (by decide)),Z1768,Z1768⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u60 60),(zb 26 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [21,37] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1167,(zp false [17,33] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨Z2021,(zp false [17,39,51] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z351,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z351,Z351⟩,⟨Z1395,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1395,Z1395⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u124 (zu 59 1 [58,57,27] (by decide)) 124)⟩,⟨⟨Z615,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z615,Z615⟩,⟨(R u93 Z1601 93),(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.1.1.2.2,(zp false [27,57,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z997,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z997,Z997⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u124 (zu 51 1 [55,59,35] (by decide)) 124),(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1039,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1039,Z1039⟩,⟨Z1878,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1878,Z1878⟩,(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨Z191,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),Z191,Z191⟩,⟨(R Z1199 u88 88),(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2055,(zp false [18,29,33] [] 0 0 (by decide)),Z2055,Z2055⟩,(R (zl 55 0 [54,53,51,39,23] (by decide)) u24 24)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1445,(zp false [3,27,51] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [19,35,62] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u16 Z1628 16),(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.1.1,(zp false [30,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 56 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1100,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u126 126)⟩,⟨⟨(R Z272 u14 14),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1317 26),(zp false [24,63] [46] 0 1 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2094,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1507 93),(zp false [3,57,63] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,27,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨Z922,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z922,Z922⟩,⟨(R (R Z1677 u80 80) u88 88),(zp false [6,27,54] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,bk113.2.1.2.2.1,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1983,(zp false [17,27,54] [] 0 0 (by decide)),Z1983,Z1983⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z336,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z336,Z336⟩,⟨Z1381,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1381,Z1381⟩,⟨Z2178,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u88 88),Z2178,Z2178⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u16 Z582 16),(zp true [14,26,62] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1577,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [27,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z971,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z971,Z971⟩,⟨Z1774,(zp false [9,17,51] [] 0 0 (by decide)),Z1774,Z1774⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u60 60),(zb 31 3 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z173,Z173⟩,⟨(R Z1172 u24 24),(zp false [17,57] [40] 1 0 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2028,(zp false [17,53,57] [] 0 0 (by decide)),Z2028,Z2028⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,(zp false [3,18,29] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u124 (zu 59 1 [57,63,51] (by decide)) 124)⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [19,22,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1605,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z1605,Z1605⟩,⟨bk113.1.1.2.1.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1004,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1004,Z1004⟩,⟨Z1833,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z1833,Z1833⟩,(zl 51 1 [50,49,55,35,19] (by decide)),(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1045,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z1045,Z1045⟩,⟨Z1884,(zp false [17,18,63] [] 0 0 (by decide)),Z1884,Z1884⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u93 Z1293 93),(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2062,(zp false [18,30,33] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R Z455 u77 77),(zp true [11,31,41] [] 0 0 (by decide)),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 Z1449 124),(zp false [3,29,53] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1641 16),(zp false [6,18,54] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [33,39,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1104,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1104,Z1104⟩,⟨Z1949,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z1949,Z1949⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z309,(zp true [7,19,22] [] 0 0 (by decide)),Z309,Z309⟩,⟨(R u26 Z1321 26),(zp false [27,39] [46] 0 1 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2100 u112 112),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,19,26] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk109.2.1.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z932,(zp true [22,31,37] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,29,57] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.2.1.1.2.1,(zb 25 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1148,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1148,Z1148⟩,⟨(R Z1992 u70 70),(zp false [17,29,53] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z343,(zp true [7,31,62] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1387,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1387,Z1387⟩,⟨Z2201,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨Z599,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z599,Z599⟩,⟨Z1581,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [27,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z984,(zp true [26,31,37] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1780,(zp false [9,18,29] [] 0 0 (by decide)),Z1780,Z1780⟩,(R u124 (zu 51 1 [50,59,35] (by decide)) 124),(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z177,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z177,Z177⟩,⟨Z1187,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1187,Z1187⟩,⟨Z2035,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R u16 Z364 16),(zp true [11,19,22] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1412,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u124 (zu 59 1 [57,51,27] (by decide)) 124)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(zp true [19,26,31] [] 0 0 (by decide)),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1609 93),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [29,33,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1018,(zp true [31,37,55] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1850,(zp false [9,24,63] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.2.1.2.1,(zb 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 42 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(zp true [31,38,55] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1863,(zp false [9,29,51] [] 0 0 (by decide)),Z1863,Z1863⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z184,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z184,Z184⟩,⟨Z1192,(R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88),Z1192,Z1192⟩,⟨Z2046,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2046,Z2046⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1418,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u124 (zu 59 1 [51,43,27] (by decide)) 124)⟩,⟨⟨(R u16 Z732 16),(zp true [19,31,41] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1614 93),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [29,51,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 54 0 (by decide)),Z35,Z35⟩,⟨Z1071,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1071,Z1071⟩,⟨Z1889,(zp false [17,20,53] [] 0 0 (by decide)),Z1889,Z1889⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1310 26),(zp false [24,27] [40] 1 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2079,Z2079⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1493 93),(zp false [3,33,57] [] 0 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1658,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1658,Z1658⟩,⟨bk113.1.2.1.2.1,(zp false [39,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 61 2 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1115,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1115,Z1115⟩,⟨Z1964,(zp false [17,24,57] [] 0 0 (by decide)),Z1964,Z1964⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z329,(zp true [7,19,41] [] 0 0 (by decide)),Z329,Z329⟩,⟨(R u26 Z1326 26),(zp false [29,30] [40] 1 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1534,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1534,Z1534⟩,⟨Z2329,(zp false [24,53,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z953,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z953,Z953⟩,⟨Z1754,(zp false [6,54,63] [] 0 0 (by decide)),Z1754,Z1754⟩,(m.sepC 51 (by decide)),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z158,Z158⟩,⟨Z1164,(zp false [17,27] [46] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z2017,(zp false [17,30,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z348,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z348,Z348⟩,⟨Z1392,(zp false [3,6,39] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2206,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1592,(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1592,Z1592⟩,⟨bk113.1.1.1.2.1,(zp false [27,39,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u124 (zu 63 1 [59,55,31] (by decide)) 124)⟩,⟨⟨Z991,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z991,Z991⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,(zu 51 1 [49,55,19] (by decide)),(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z1036 u88 88),(zp true [31,41,55] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1874,(zp false [9,39,63] [] 0 0 (by decide)),Z1874,Z1874⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z188,(zp true [37,55] [32] 0 1 (by decide)),Z188,Z188⟩,⟨(R Z1196 u88 88),(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2050,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [11,22,35] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1425 26),(zp false [3,24,27] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u124 (zl 59 1 [58,57,51,43,27] (by decide)) 124)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1618,(zp false [6,9,17] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.2.1.2.2,(zp false [30,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 55 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u93 Z1083 93),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨(R Z269 u14 14),(zp true [7,11,31] [] 0 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1314 26),(zp false [24,57] [40] 1 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2087,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2087,Z2087⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1499 93),(zp false [3,39,63] [] 0 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [24,27,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1674 u80 80),(zp false [6,24,54] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk49.2.1.1.2.2.2,(zp false [53,54,63] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 22 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1139,(zp false [3,24] [46] 0 1 (by decide)),Z1139,Z1139⟩,⟨Z1975,(zp false [17,27,33] [] 0 0 (by decide)),Z1975,Z1975⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z333,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z333,Z333⟩,⟨Z1360,(zp false [53,57] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨Z2175,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),Z2175,Z2175⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124)⟩,⟨⟨Z565,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z565,Z565⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨bk109.2.1.2.2.1,(zp false [27,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z967,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z967,Z967⟩,⟨Z1769,(zp false [9,17,29] [] 0 0 (by decide)),Z1769,Z1769⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z164,Z164⟩,⟨Z1168,(zp false [17,39] [40] 1 0 (by decide)),Z1168,Z1168⟩,⟨Z2022,(zp false [17,39,53] [] 0 0 (by decide)),Z2022,Z2022⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z352,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z352,Z352⟩,⟨Z1399,(zp false [3,17,27] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u124 (zu 59 1 [58,63,51] (by decide)) 124)⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1602 93),(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 0 1 (by decide))⟩,⟨⟨Z998,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z998,Z998⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u124 (zu 51 1 [55,59,19] (by decide)) 124),(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 48 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1040 u88 88),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1879,(zp false [17,18,27] [] 0 0 (by decide)),Z1879,Z1879⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z192,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),Z192,Z192⟩,⟨Z1254,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),Z1254,Z1254⟩,⟨Z2056,(zp false [18,29,51] [] 0 0 (by decide)),Z2056,Z2056⟩,(R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,26,31] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u124 Z1446 124),(zp false [3,29,33] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1631 16),(zp false [6,17,33] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.1.2.1,(zp false [30,57,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 56 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1101,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1101,Z1101⟩,⟨bk109.1.2.1.1.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨(R Z273 u14 14),(zp true [7,14,19] [] 0 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1318 26),(zp false [27,29] [40] 1 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2096 u112 112),(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk109.1.2.2.2.1,(zp false [24,29,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z925,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z925,Z925⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,27,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.2.1.2.1.2.1,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1986,(zp false [17,27,57] [] 0 0 (by decide)),Z1986,Z1986⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z340,(zp true [7,31,35] [] 0 0 (by decide)),Z340,Z340⟩,⟨Z1382,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1382,Z1382⟩,⟨Z2180,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88),Z2180,Z2180⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨Z589,(zp true [14,31,37] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1578,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [27,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z979,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z979,Z979⟩,⟨Z1776,(zp false [9,17,57] [] 0 0 (by decide)),Z1776,Z1776⟩,(R u124 (zu 51 1 [50,55,59] (by decide)) 124),(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z174,Z174⟩,⟨(R Z1173 u24 24),(zp false [17,57] [46] 0 1 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2029,(zp false [17,53,63] [] 0 0 (by decide)),Z2029,Z2029⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z357,(zp true [11,14,31] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1409,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u124 (zu 59 1 [57,63,43] (by decide)) 124)⟩,⟨⟨(R u78 Z716 78),(zp true [19,22,35] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1606,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z1606,Z1606⟩,⟨bk113.1.1.2.1.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1005,(zp true [31,35,55] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1837,(zp false [9,24,27] [] 0 0 (by decide)),Z1837,Z1837⟩,bk49.2.2.1.1.2.2,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1046,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1046,Z1046⟩,⟨Z1885,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1885,Z1885⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [47,55] [32] 0 0 (by decide)) u48 48) u112 112),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u93 Z1299 93),(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2065,(zp false [18,30,54] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z459,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R u124 Z1457 124),(zp false [3,29,57] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1644 16),(zp false [6,18,57] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.2.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1105,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1105,Z1105⟩,⟨Z1955,(zp false [17,24,27] [] 0 0 (by decide)),Z1955,Z1955⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z310,(zp true [7,19,31] [] 0 0 (by decide)),Z310,Z310⟩,⟨(R u26 Z1322 26),(zp false [27,57] [40] 1 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2101 u112 112),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,19,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,30,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z933 u90 90),(zp true [22,31,38] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1731,(zp false [6,29,63] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.1.1.1.2.2,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1159,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1159,Z1159⟩,⟨(R Z1993 u70 70),(zp false [17,29,54] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z344,(zp true [7,35,41] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1388,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z1388,Z1388⟩,⟨Z2202,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,bk107.2.2.2.1.1⟩,⟨⟨Z605,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z605,Z605⟩,⟨Z1582,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [27,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z985,(zp true [26,31,41] [] 0 0 (by decide)),Z985,Z985⟩,⟨Z1781,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,(R u124 (zu 51 1 [50,59,19] (by decide)) 124),(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z178,Z178⟩,⟨Z1188,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1188,Z1188⟩,⟨Z2038,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z2038,Z2038⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z366,(zp true [11,19,26] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1413,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u124 (zu 59 1 [57,43,27] (by decide)) 124)⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1610 93),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨Z1019,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨Z1853,(zp false [9,27,29] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.2.1.1.2.2,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1030,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z1030,Z1030⟩,⟨Z1867,(zp false [9,29,57] [] 0 0 (by decide)),Z1867,Z1867⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z185,(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),Z185,Z185⟩,⟨Z1193,(R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88),Z1193,Z1193⟩,⟨Z2047,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2047,Z2047⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [11,19,62] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1419,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨Z750,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z750,Z750⟩,⟨Z1615,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z1615,Z1615⟩,⟨bk49.1.2.2.1.1,(zp false [29,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 54 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u93 Z1076 93),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1890,(zp false [17,20,63] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨Z251,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z251,Z251⟩,⟨(R u26 Z1311 26),(zp false [24,27] [46] 0 1 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2081,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88),Z2081,Z2081⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [11,35,62] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1494 93),(zp false [3,33,63] [] 0 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1664,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1664,Z1664⟩,⟨Z2574,(zp false [39,53,63] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 61 3 (by decide)),Z88,Z88⟩,⟨(R Z1117 u24 24),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(zp false [17,24,63] [] 0 0 (by decide)),Z1969,Z1969⟩,(zu 54 0 [52,38,22] (by decide))⟩,⟨⟨Z330,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨(R u26 Z1327 26),(zp false [29,57] [40] 1 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [23,24,33] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u26 (zu 57 0 [56,61,25] (by decide)) 26)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1537 26),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk45.2.1.2.2.1,(zp false [24,53,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z954,(zp true [22,31,62] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1755,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1755,Z1755⟩,(zu 51 0 [55,35,19] (by decide)),(zb 26 3 (by decide))⟩⟩,⟨⟨⟨Z159,(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),Z159,Z159⟩,⟨Z1165,(zp false [17,30] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨Z2018,(zp false [17,30,63] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨Z349,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨Z1393,(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u124 (zu 59 1 [58,57,63] (by decide)) 124)⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1599 93),(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [27,39,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u126 126)⟩,⟨⟨Z992,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [9,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u124 (zu 51 1 [49,59,35] (by decide)) 124),(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 10 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1037 u88 88),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1875,(zp false [9,53,63] [] 0 0 (by decide)),Z1875,Z1875⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z189,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z189,Z189⟩,⟨(R Z1197 u88 88),(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2052,(zp false [18,27,53] [] 0 0 (by decide)),Z2052,Z2052⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [11,22,37] [] 0 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1427 26),(zp false [3,24,53] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (zl 59 1 [58,63,51,43,27] (by decide)) 124)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1623,(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1623,Z1623⟩,⟨bk49.1.2.2.2.2.2,(zp false [30,53,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 9 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1091,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1091,Z1091⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z270,(zp true [7,11,41] [] 0 0 (by decide)),Z270,Z270⟩,⟨(R u26 Z1315 26),(zp false [24,57] [46] 0 1 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨Z512,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z512,Z512⟩,⟨(R u93 Z1501 93),(zp false [3,53,57] [] 0 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2312 45),(zp false [24,27,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨Z906,(zp true [21,41,55] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R (R Z1675 u80 80) u88 88),(zp false [6,27,29] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.2.1.1.1.2.1,(zp false [53,57,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 6 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1980,(zp false [17,27,39] [] 0 0 (by decide)),Z1980,Z1980⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z334,(zp true [7,22,35] [] 0 0 (by decide)),Z334,Z334⟩,⟨Z1362,(zp false [57,63] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨Z2176,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨(R u16 Z576 16),(zp true [14,22,62] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u78 Z1559 78),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [27,29,51] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z969,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z969,Z969⟩,⟨Z1770,(zp false [9,17,33] [] 0 0 (by decide)),Z1770,Z1770⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u60 60),(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z165,Z165⟩,⟨(R Z1169 u24 24),(zp false [17,39] [46] 0 1 (by decide)),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2025,(zp false [17,39,63] [] 0 0 (by decide)),Z2025,Z2025⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z353,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z353,Z353⟩,⟨Z1403,(zp false [3,17,63] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u124 (zu 59 1 [58,63,27] (by decide)) 124)⟩,⟨⟨(R Z617 u80 80),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1603,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z1603,Z1603⟩,⟨bk113.1.1.2.1.2.2,(zp false [29,30,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z999,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z999,Z999⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 51 1 [55,35,19] (by decide)),(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1041 u88 88),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1880,(zp false [17,18,30] [] 0 0 (by decide)),Z1880,Z1880⟩,(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨Z193,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z193,Z193⟩,⟨(R u26 Z1258 26),(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2059,(zp false [18,29,57] [] 0 0 (by decide)),Z2059,Z2059⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1447,(zp false [3,29,39] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1635 16),(zp false [6,17,53] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1102,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1102,Z1102⟩,⟨Z1939,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1939,Z1939⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z300,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z300,Z300⟩,⟨(R u26 Z1319 26),(zp false [27,30] [40] 1 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2097 u112 112),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk109.2.1.1.1.1,(zp false [24,29,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z930 u90 90),(zp true [22,26,31] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,29,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.2.1.2.1.1,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1146 u70 70),(zp false [6,53] [46] 0 1 (by decide)),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1990,(zp false [17,27,63] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z341,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨Z1383,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z1383,Z1383⟩,⟨Z2195,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88),Z2195,Z2195⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨Z593,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨Z1579,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [27,29,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z980,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z980,Z980⟩,⟨Z1778,(zp false [9,17,63] [] 0 0 (by decide)),Z1778,Z1778⟩,(zu 51 1 [50,55,35] (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z175,Z175⟩,⟨Z1185,(zp false [17,63] [40] 1 0 (by decide)),Z1185,Z1185⟩,⟨Z2032,(zp false [17,57,63] [] 0 0 (by decide)),Z2032,Z2032⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1410,(R (R (zp false [3,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u124 (zu 59 1 [57,63,27] (by decide)) 124)⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1607,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z1607,Z1607⟩,⟨bk113.1.2.1.1.1,(zp false [29,33,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1009,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1009,Z1009⟩,⟨Z1844,(zp false [9,24,29] [] 0 0 (by decide)),Z1844,Z1844⟩,bk49.2.1.2.2.2.2,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1065,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1065,Z1065⟩,⟨Z1886,(zp false [17,20,29] [] 0 0 (by decide)),Z1886,Z1886⟩,(zl 53 0 [52,55,49,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1304 u90 90),(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2068,(zp false [18,30,57] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u26 Z475 26),(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u124 Z1458 124),(zp false [3,29,63] [] 0 0 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1647 u24 24),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk113.1.2.2.1.2.2,(zp false [33,53,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 61 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1112,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1112,Z1112⟩,⟨Z1956,(zp false [17,24,29] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z320,(zp true [7,19,35] [] 0 0 (by decide)),Z320,Z320⟩,⟨(R u26 Z1323 26),(zp false [27,57] [46] 0 1 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,39,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,19,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1519,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨bk109.1.2.2.1.1,(zp false [24,33,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z934 u90 90),(zp true [22,31,41] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1742,(zp false [6,30,53] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.2.1.1.2.2.2,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(zp false [17,24] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1994 u70 70),(zp false [17,29,57] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z345,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z345,Z345⟩,⟨Z1389,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z1389,Z1389⟩,⟨Z2203,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z606,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z606,Z606⟩,⟨Z1589,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.2,(zp false [27,30,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨Z986,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z986,Z986⟩,⟨Z1782,(zp false [9,20,53] [] 0 0 (by decide)),Z1782,Z1782⟩,(zu 51 1 [50,35,19] (by decide)),(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z179,Z179⟩,⟨Z1189,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1189,Z1189⟩,⟨Z2041,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2041,Z2041⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨(R u16 Z368 16),(zp true [11,19,31] [] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1414 26),(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u124 (zu 59 1 [63,51,43] (by decide)) 124)⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(zp true [19,26,62] [] 0 0 (by decide)),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R u93 Z1611 93),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z1023,(zp true [31,37,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1856,(zp false [9,27,57] [] 0 0 (by decide)),Z1856,Z1856⟩,bk113.2.2.1.1.2.1,(zb 41 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
