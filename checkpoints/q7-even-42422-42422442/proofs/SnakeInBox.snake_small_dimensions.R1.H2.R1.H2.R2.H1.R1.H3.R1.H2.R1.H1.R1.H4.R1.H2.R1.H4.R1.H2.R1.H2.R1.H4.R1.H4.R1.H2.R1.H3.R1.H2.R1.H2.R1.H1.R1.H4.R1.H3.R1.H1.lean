import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8120967233) (lf 57349) (lf 57349)) (node (lf 105014166282383) (lf 100064014286876) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661834773) (lf 1044957720237375526) (lf 33538661834773) (lf 33538661834773)) (node (lf 974919) (lf 801730904363253796) (lf 974919) (lf 974919))) (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 1116985075021316136) (lf 22542605918217) (lf 22542605918217)) (node (lf 33539064487979) (lf 720652915320127496) (lf 33539064487979) (lf 33539064487979)) (node (lf 761933) (lf 7231916400593078714404) (lf 761933) (lf 761933))) (node (node (lf 6420178585566483398790) (lf 3539297) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59927477755949) (lf 116554675683392) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911309487) (lf 8560136001704948105224) (lf 105015911309487) (lf 105015911309487)) (node (lf 15503777959) (lf 7231970450385677025328) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230218758660702340) (lf 756683910691487760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403519221903) (lf 1004400582968360974) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 9003056020057410568204) (lf 15772262603) (lf 15772262603)) (lf 16577896691))) (node (node (node (lf 1597579) (lf 3293453) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 6862963501421172195358) (lf 417827) (lf 417827)) (node (lf 134702322573477) (lf 1062972119015325738) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 801734202898137130) (lf 2023575) (lf 2023575))) (node (node (lf 9597722763) (lf 3522871) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 900815587818078254) (lf 11342766217) (lf 11342766217)) (node (lf 9224218816401005428890) (lf 6567707497755597504520) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876647) (lf 8781695104366632828964) (lf 876647) (lf 876647))) (node (node (lf 97316511015053) (lf 3260783) (lf 97316511015053) (lf 97316511015053)) (node (lf 130303739125901) (lf 122607358337072) (lf 130303739125901) (lf 130303739125901)) (node (lf 1614019) (lf 765699906978791436) (lf 1614019) (lf 1614019)) (node (lf 9150634525732254580904) (lf 8560172059089269456956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12282224791) (lf 954842291477413904) (lf 12282224791) (lf 12282224791)) (node (lf 8781505959233624260750) (lf 1004399483859370004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 6494001589552452780046) (lf 15906480269) (lf 15906480269)) (lf 1117027414004498644))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 86869874835486) (lf 99517145063557) (lf 99517145063557)) (node (lf 11437512784544503578646) (lf 1004406082942500914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761939) (lf 846774597218435122) (lf 761939) (lf 761939))) (node (node (lf 81000834017453136398098436) (lf 3227973) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90067113590792198824411146) (lf 7527172400960118521908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 33538661785629) (lf 6272631650169745866760) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 9002812839971183280166) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 1004407179635572744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412634141899923931268) (lf 8781388846397831544844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726061)) (node (node (lf 10805780629) (lf 819738699360550936) (lf 10805780629) (lf 10805780629)) (node (lf 97318524526761) (lf 122608164274236) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695945) (lf 846764700808478740) (lf 1695945) (lf 1695945)) (lf 136905775554793))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 819747495453573160) (lf 100617059377319) (lf 100617059377319)) (node (lf 16711606441) (lf 1099000917242314812) (lf 16711606441) (lf 16711606441)) (node (lf 2056415) (lf 6272640672762163413028) (lf 2056415) (lf 2056415))) (node (node (lf 43433863553039) (lf 3375445) (lf 43433863553039) (lf 43433863553039)) (node (lf 8633913991695749628042) (lf 102261024358458) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 69823350956087) (lf 9002758780282980319240) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 8560081977201117233194) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 13087260736) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123585067) (lf 950362884863918092) (lf 61027123585067) (lf 61027123585067)) (node (lf 12101532535098123534344) (lf 7231916387398939181068) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040714415)) (node (node (lf 10671579275) (lf 92367432777756) (lf 10671579275) (lf 10671579275)) (node (lf 92487031301390908245950482) (lf 1004406082002976804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 9002758786880050085908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958525)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 8191210140627843104910) (lf 102263037575196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 64324987412501) (lf 950356289807319082) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827033) (lf 1044925284241702948) (lf 1827033) (lf 1827033))) (node (node (lf 6198790635083801870468) (lf 3326257) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 94564442964012) (lf 57727112241161) (lf 57727112241161)) (node (lf 105016045559987) (lf 6936606350433440595976) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832795852) (lf 9002803831672416895012) (lf 14832795852) (lf 14832795852))) (node (node (lf 7600842271574581174406) (lf 3178857) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 59926403915789) (lf 8456503360) (lf 59926403915789) (lf 59926403915789)) (node (lf 860289795624386718) (lf 8560145008904202862600) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13282196222757368004648) (lf 9002857881465015205936) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2080579607) (lf 6862972500923845558288) (lf 2080579607) (lf 2080579607)) (node (lf 105015105904783) (lf 1004410478573158414) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710789) (lf 747685508603494414) (lf 59928551710789) (lf 59928551710789)) (lf 9224480056519836713138))) (node (node (node (lf 872488965) (lf 3375377) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 783713200876404766) (lf 1466531) (lf 1466531)) (node (lf 16443220149) (lf 1099000916034355242) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 1044928582776586282) (lf 8120901717) (lf 8120901717))) (node (node (lf 13624270987) (lf 3178813) (lf 13624270987) (lf 13624270987)) (node (lf 97318121808009) (lf 1116988373153087534) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738222026781) (lf 8707529810309797806088) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 6567806593440074252326) (lf 1925349) (lf 1925349))) (node (node (lf 9731956873) (lf 3482023) (lf 9731956873) (lf 9731956873)) (node (lf 103915728511117) (lf 116009215262728) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734412161093) (lf 855771899526365196) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 8781695117560772362300) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261021641035644936) (lf 7822320286348798918672) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 26941189333009) (lf 1004410478975811604) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028197556239) (lf 6936777490517815869454) (lf 61028197556239) (lf 61028197556239)) (lf 1117027413064843444))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113757855906) (lf 774711501327269928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12282388631) (lf 1044957721042681906) (lf 12282388631) (lf 12282388631)) (node (lf 778267) (lf 855787294031331388) (lf 778267) (lf 778267))) (node (node (lf 112711552835717) (lf 3293511) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 837769590544482358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 95507501207548606221221916) (lf 7010501413119470108680) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852564549) (lf 8707709970787567370278) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 26941189349391) (lf 1071979315988381704) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 6936723446222775697420) (lf 5302198343) (lf 5302198343)) (lf 15906480301)) (node (node (lf 10805780617) (lf 83571339952152) (lf 10805780617) (lf 10805780617)) (node (lf 11879702697) (lf 127558315409512) (lf 11879702697) (lf 11879702697)) (node (lf 1679505) (lf 1062937482922655764) (lf 1679505) (lf 1679505)) (lf 16712114393))) (node (node (node (lf 13356032135) (lf 3162407) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 837761898123837480) (lf 127004935774343) (lf 127004935774343)) (node (lf 16711590041) (lf 1071979319612260414) (lf 16711590041) (lf 16711590041)) (node (lf 1728667) (lf 7010510435711887654948) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365067) (lf 3490133) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055131661) (lf 102263037886522) (lf 26941055131661) (lf 26941055131661)) (node (lf 34638576148527) (lf 7231889363602151653384) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 7231970447087142141994) (lf 7047274535) (lf 7047274535))) (node (node (lf 83417800140907063963435012) (lf 13087260768) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 1004410478438940684) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512009) (lf 8560090967907697573900) (lf 13490512009) (lf 13490512009)) (lf 16040960177)) (node (node (lf 33537050976269) (lf 94564442800156) (lf 33537050976269) (lf 33537050976269)) (node (lf 100617462112403) (lf 1062972118612672548) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704738771093) (lf 8560081965106489327636) (lf 134704738771093) (lf 134704738771093)) (lf 8523735103)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 8456241180) (lf 88521290481808) (lf 88521290481808)) (node (lf 11363716799950764785684) (lf 1004406082405629994) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728711) (lf 765703206855852070) (lf 1728711) (lf 1728711))) (node (node (lf 7379454317793767399558) (lf 3309875) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 94566456492076) (lf 57727649128457) (lf 57727649128457)) (node (lf 138001394393267) (lf 6272532570977943535624) (lf 138001394393267) (lf 138001394393267)) (node (lf 1040479) (lf 7231970443788607258660) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854093) (lf 3342697) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915728511147) (lf 918844283602698312) (lf 103915728511147) (lf 103915728511147)) (node (lf 105015575691422) (lf 6567680478356856487948) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712016103) (lf 8781695110963702595632) (lf 16712016103) (lf 16712016103))) (node (node (lf 3691175943) (lf 810727102059282448) (lf 3691175943) (lf 3691175943)) (node (lf 131404458746023) (lf 1099000914155307022) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153036) (lf 846764700405825550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 66528305913909))) (node (node (node (lf 1409392645) (lf 3490065) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 819741997895434270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103915996881045) (lf 1004406082808283184) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973286937) (lf 801737501433020464) (lf 5973286937) (lf 5973286937))) (node (node (lf 15944059559947) (lf 3375425) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447385737) (lf 819754092523339828) (lf 128104447385737) (lf 128104447385737)) (node (lf 33539064438813) (lf 765699906710355976) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 6936768496512700645414) (lf 1892547) (lf 1892547))) (node (node (lf 88520417976457) (lf 3309941) (lf 88520417976457) (lf 88520417976457)) (node (lf 130304812884133) (lf 1004393985495842824) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115943859833552900) (lf 1071944681640542220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787)) (node (node (lf 1261056275853262856) (lf 79173293703184) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35737416605713) (lf 122606553661476) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339913230) (lf 8707709957593427836942) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130803))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 783718698434543656) (lf 1368103) (lf 1368103)) (node (lf 12282290327) (lf 950367286131720252) (lf 12282290327) (lf 12282290327)) (node (lf 614427) (lf 1071960076145508412) (lf 614427) (lf 614427))) (node (node (lf 918828891648401546) (lf 3457353) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102815948431499) (lf 100062001102902) (lf 102815948431499) (lf 102815948431499)) (node (lf 12685050028) (lf 6272640657369000624136) (lf 12685050028) (lf 12685050028)) (node (lf 16443580645) (lf 8781695105466144456742) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 79169333723152) (lf 12013707411) (lf 12013707411)) (node (lf 61026184060967) (lf 122606285062156) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512007) (lf 6494019602851450667020) (lf 13490512007) (lf 13490512007)) (lf 69826438094895)) (node (node (lf 7969714099905612644488) (lf 954846690329395224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11879686289) (lf 134155385176180) (lf 11879686289) (lf 11879686289)) (node (lf 942163) (lf 6493992585651732906004) (lf 942163) (lf 942163)) (lf 1007723))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875298439) (lf 1116985074618204200) (lf 127005875298439) (lf 127005875298439)) (node (lf 136351657132184) (lf 1071979320014913604) (lf 136351657132184) (lf 136351657132184)) (node (lf 9224371956932425629850) (lf 6494019616045590200356) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96216999387271) (lf 3359067) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403964965) (lf 109959619084352) (lf 59926403964965) (lf 59926403964965)) (node (lf 69823216705583) (lf 7010555456314998652936) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040927463) (lf 8707718980185845383210) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 684626316653428752) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155307) (lf 1099000914021089292) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107668906181) (lf 8560136003903971360780) (lf 128107668906181) (lf 128107668906181)) (lf 1941737)) (node (node (lf 10478164998020038606860) (lf 837768490630152220) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 133603213598867) (lf 950352991003951142) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406084) (lf 8560136008302017871892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040481)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 10805772432) (lf 6715371534432717832222) (lf 10805772432) (lf 10805772432)) (node (lf 12148170901) (lf 1004410480452206634) (lf 12148170901) (lf 12148170901)) (node (lf 2023647) (lf 855775199403425830) (lf 2023647) (lf 2023647))) (node (node (lf 2885787659) (lf 3359031) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402149) (lf 837765192497971246) (lf 128104447402149) (lf 128104447402149)) (node (lf 7010609527555859234970) (lf 6051198663690790535176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348696) (lf 9002857874867945439268) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1225005488064806920) (lf 3309933) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 95119232770189) (lf 112158642536524) (lf 95119232770189) (lf 95119232770189)) (node (lf 4362575921) (lf 6493920523659648335884) (lf 4362575921) (lf 4362575921)) (node (lf 16712016101) (lf 9003074055346641010738) (lf 16712016101) (lf 16712016101))) (node (node (lf 12282175639) (lf 819734305474789392) (lf 12282175639) (lf 12282175639)) (node (lf 8781505959783715651750) (lf 1004393986301149204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480325) (lf 6272631653468280750094) (lf 15906480325) (lf 15906480325)) (lf 136905641320629))) (node (node (node (lf 4630683653) (lf 3277077) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 837756400565698590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9002857884217955877012) (lf 1044957720908464176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368537) (lf 1044931881311469616) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143965709) (lf 3506497) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637749897) (lf 954862082686713908) (lf 15637749897) (lf 15637749897)) (node (lf 4362575925) (lf 1044923083607834632) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 8707655927592038826022) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 1004400582565707784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 6493992581253686394892) (lf 125908377247941) (lf 125908377247941)) (lf 7315693645)) (node (node (lf 88520954929289) (lf 756688306724732952) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215841098488869093392) (lf 116010289201200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714383) (lf 747685509006147604) (lf 16040714383) (lf 16040714383)) (lf 16577781943))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 7379508369780556333096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12282405033) (lf 1062965523153518652) (lf 12282405033) (lf 12282405033)) (node (lf 1810643) (lf 1098982773421408318) (lf 1810643) (lf 1810643))) (node (node (lf 43431850270731) (lf 3359055) (lf 43431850270731) (lf 43431850270731)) (node (lf 6862972516324592599178) (lf 100064014630966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356244511) (lf 7010510420318724866056) (lf 35738356244511) (lf 35738356244511)) (node (lf 15906676933) (lf 6567833617236861780010) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 10939531328) (lf 1220629) (lf 1220629)) (node (lf 34637770743847) (lf 950352989259120652) (lf 34637770743847) (lf 34637770743847)) (node (lf 1646665) (lf 7231889365801174908940) (lf 1646665) (lf 1646665)) (lf 16040943823)) (node (node (lf 1946378251) (lf 86869874556956) (lf 1946378251) (lf 1946378251)) (node (lf 32439284441139) (lf 950356289404665892) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990867) (lf 6494001592850987663380) (lf 1990867) (lf 1990867)) (lf 16846250171))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 900812292907139112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638710399027) (lf 1099005866588143720) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321693) (lf 8707628904894762926116) (lf 6510321693) (lf 6510321693))) (node (node (lf 113811198713999) (lf 3408225) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538393350181) (lf 112158642372672) (lf 33538393350181) (lf 33538393350181)) (node (lf 69823216672799) (lf 8560090965708674318344) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 7231925414389403238448) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 6420223621556246741008) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524477583) (lf 1004393985898496014) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564270217) (lf 8707718963693170966540) (lf 14564270217) (lf 14564270217)) (lf 130857723297968)) (node (node (lf 10551960982613777399830) (lf 98964502642716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8929061900174174208146) (lf 950362886608748582) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 9003074038853966594068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523620417))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 102258876825628) (lf 105014031999119) (lf 105014031999119)) (node (lf 64325524299827) (lf 1062972118746890278) (lf 64325524299827) (lf 64325524299827)) (node (lf 581655) (lf 846766900637040676) (lf 581655) (lf 581655))) (node (node (lf 110512261111943) (lf 3211569) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 7379508371979579588652) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576115755) (lf 6124949611188743929864) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 8560081973902582349860) (lf 6241755165) (lf 6241755165))) (node (node (lf 7600770206283894702214) (lf 3162467) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 1117009263874179136) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015911309471) (lf 8707709954294892953608) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266164902) (lf 8560136023695180660784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087049461892) (lf 774698307187736592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015105904807) (lf 950362884998135822) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772278987) (lf 720657313769357326) (lf 15772278987) (lf 15772278987)) (lf 16846332147))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 774706005782396958) (lf 1351843) (lf 1351843)) (node (lf 134702322573461) (lf 1071972721200316458) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 846770199171924010) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 10403029131) (lf 3359035) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 918829986595995694) (lf 15637749927) (lf 15637749927)) (node (lf 9224227823600260169882) (lf 6936642379230459625480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 9003056033251550101540) (lf 942183) (lf 942183))) (node (node (lf 9731956877) (lf 3285391) (lf 9731956877) (lf 9731956877)) (node (lf 103915728511141) (lf 1004379691844468744) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630403) (lf 792721504743063564) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 8707746011679214305340) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 79171280175120) (lf 12282159239) (lf 12282159239)) (node (lf 1450033) (lf 950362885400789012) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 6936723447322287325198) (lf 121509793800333) (lf 121509793800333)) (lf 1117027414004498612))) (node (node (node (lf 13221568645) (lf 3473689) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 927828393113272350) (lf 99517413499013) (lf 99517413499013)) (node (lf 11437512784544503480342) (lf 1004407182454145074) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761931) (lf 855781796473192498) (lf 761931) (lf 761931))) (node (node (lf 95117487743115) (lf 3260741) (lf 95117487743115) (lf 95117487743115)) (node (lf 90068884532267570048622626) (lf 7822320306140008218676) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4094074925) (lf 6493992579054663139336) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 7010609516003201613862) (lf 7852630117) (lf 7852630117))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 1044951121154342920) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 9002749775282748817420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307900154029)) (node (node (lf 10268876937) (lf 837753097870065688) (lf 10268876937) (lf 10268876937)) (node (lf 97318524526737) (lf 116011228725310) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695889) (lf 855771900063236116) (lf 1695889) (lf 1695889)) (lf 16712130805))) (node (node (node (lf 11208351879) (lf 3260709) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 837761893963087912) (lf 96218610196615) (lf 96218610196615)) (node (lf 16711606425) (lf 1004410481794383934) (lf 16711606425) (lf 16711606425)) (node (lf 1826971) (lf 6494001601647080685604) (lf 1826971) (lf 1826971))) (node (node (lf 43432789794823) (lf 3391829) (lf 43432789794823) (lf 43432789794823)) (node (lf 1417261) (lf 1116994970222854202) (lf 1417261) (lf 1417261)) (node (lf 35738356146207) (lf 6494019600652427411464) (lf 35738356146207) (lf 35738356146207)) (node (lf 9003074085041038983332) (lf 8707655929791062081578) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801155093) (lf 8456503331) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049810447) (lf 1004406080392364044) (lf 61026049810447) (lf 61026049810447)) (node (lf 12101532535098123517960) (lf 8560081960708442816524) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1076488969238724782)) (node (node (lf 12550660251) (lf 810742494416699420) (lf 12550660251) (lf 12550660251)) (node (lf 92487031319405306755432466) (lf 1004407181514620964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762089264516544363790356) (lf 6567833605142233874452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 892989)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 8191210140627843072142) (lf 113254932676636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33538661720085) (lf 1004399485335765034) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 1062939682751217700) (lf 1777863) (lf 1777863))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 94566456229932) (lf 26940786647049) (lf 26940786647049)) (node (lf 105016045559979) (lf 8559919828922833928200) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 8560090981101837107236) (lf 1826911) (lf 1826911))) (node (node (lf 7600842271574514024582) (lf 3211625) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 59927477723149) (lf 136347898544192) (lf 59927477723149) (lf 59927477723149)) (node (lf 105015844192430) (lf 8781505937789120135176) (lf 105015844192430) (lf 105015844192430)) (node (lf 13282128667113555558440) (lf 8707718983484380266544) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3691192343) (lf 783705504295010320) (lf 3691192343) (lf 3691192343)) (node (lf 131404458746027) (lf 1044957718626762766) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551661581) (lf 765699907113009166) (lf 59928551661581) (lf 59928551661581)) (lf 2007157))) (node (node (node (lf 1409359877) (lf 3408145) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 783713205037154334) (lf 1351717) (lf 1351717)) (node (lf 12148056213) (lf 950357389721616432) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 1062942981286101034) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 3162431) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289445) (lf 95665967857710) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575931) (lf 9002677715489687502856) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 6936741474914936373286) (lf 1990885) (lf 1990885))) (node (node (lf 97317584773263) (lf 3424627) (lf 97317584773263) (lf 97317584773263)) (node (lf 130304812916909) (lf 122606285029384) (lf 130304812916909) (lf 130304812916909)) (node (lf 55531042086981) (lf 882793497290637324) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726059) (lf 9003056046445689634876) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573011789929414664) (lf 900799096754339856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737416622097) (lf 1044957719029415956) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920488879339946054) (lf 8781451897892126474254) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 6641611585233067819048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16577388723) (lf 1062972119552196658) (lf 16577388723) (lf 16577388723)) (node (lf 680011) (lf 882808891795603516) (lf 680011) (lf 680011))) (node (node (lf 774698310208405636) (lf 3375433) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082665643) (lf 7600896327959819272246) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399665325) (lf 8560027915313891016712) (lf 103916399665325) (lf 103916399665325)) (node (lf 7852564517) (lf 8781496947082539794470) (lf 7852564517) (lf 7852564517))) (node (node (lf 82814444134824463330082835) (lf 3441023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61026184060971) (lf 1099000913752653832) (lf 61026184060971) (lf 61026184060971)) (node (lf 5302181895) (lf 7231871351402665394188) (lf 5302181895) (lf 5302181895)) (lf 1067481769849749676)) (node (node (lf 119307817394313) (lf 7822320290746845429784) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879702673) (lf 129756533358700) (lf 11879702673) (lf 11879702673)) (node (lf 1646737) (lf 1071944682177413140) (lf 1646737) (lf 1646737)) (lf 16712016089))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 900812289283194920) (lf 100617059360903) (lf 100617059360903)) (node (lf 16711491737) (lf 1099000917376532542) (lf 16711491737) (lf 16711491737)) (node (lf 2056395) (lf 8560036937906308562980) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 3539285) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926672416811) (lf 918844280247222336) (lf 59926672416811) (lf 59926672416811)) (node (lf 34638576148511) (lf 8560054936911655288840) (lf 34638576148511) (lf 34638576148511)) (node (lf 7986864231) (lf 8560136020396645777450) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840614172431630340) (lf 684626312492679184) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 61027123585039) (lf 1044957718492545036) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 8781451896792614846476) (lf 128106595147913) (lf 128106595147913)) (lf 1958121)) (node (node (lf 10478020865789331144716) (lf 95661806960668) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 102816485367955) (lf 1071972720797663268) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510330671253) (lf 9002803822876323872788) (lf 121510330671253) (lf 121510330671253)) (lf 69826975227967)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 10805821592) (lf 954873077803057180) (lf 10805821592) (lf 10805821592)) (node (lf 11363716799950764670996) (lf 950363986388828202) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2023635) (lf 792724804620124198) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767399556) (lf 3391797) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 6863008546213539004462) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911276715) (lf 6493893499862860808200) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 8560136017098110894116) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3178861) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318390292621) (lf 954873078608461896) (lf 97318390292621) (lf 97318390292621)) (node (lf 35738356260913) (lf 6936615359831718608908) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257865) (lf 9003056039848619868208) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268893331) (lf 810727104206766096) (lf 10268893331) (lf 10268893331)) (node (lf 131403384938639) (lf 116009215361044) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601103884) (lf 855771899660582926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7852433461))) (node (node (node (lf 2483134469) (lf 3522833) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 7600878300367170224158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 134702859460773) (lf 1004407182319927344) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 846773497706807344) (lf 8120901657) (lf 8120901657))) (node (node (lf 42333143932939) (lf 3408193) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879653513) (lf 837768491032854580) (lf 11879653513) (lf 11879653513)) (node (lf 4094124077) (lf 792721504474628104) (lf 4094124077) (lf 4094124077)) (node (lf 1990891) (lf 7010555472807673069606) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3252619) (lf 97316510998665) (lf 97316510998665)) (node (lf 130303739076749) (lf 950352988990685192) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747322053) (lf 1098966279404814348) (lf 117111747322053) (lf 117111747322053)) (lf 15772246187)) (node (node (lf 1261056275853246472) (lf 83567178907672) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35737416572945) (lf 122606687879206) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 8781496933888400261134) (lf 16040714443) (lf 16040714443)) (lf 16712130791))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 7600842277067709333544) (lf 30239724216359) (lf 30239724216359)) (node (lf 16577388711) (lf 1004410481660166204) (lf 16577388711) (lf 16577388711)) (node (lf 1007643) (lf 1098981673909780540) (lf 1007643) (lf 1007643))) (node (node (lf 918828891447050372) (lf 3375437) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129205167038635) (lf 100064014368822) (lf 129205167038635) (lf 129205167038635)) (node (lf 1564735) (lf 6494001586253917896712) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 9003056034351061729318) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 10939531292) (lf 12013723795) (lf 12013723795)) (node (lf 34637904994319) (lf 950349690724188172) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503843527) (lf 6567806579146423091212) (lf 15503843527) (lf 15503843527)) (lf 13503584176538450182190)) (node (node (lf 1269787) (lf 83571340214296) (lf 1269787) (lf 1269787)) (node (lf 11879653521) (lf 1004393987374891044) (lf 11879653521) (lf 11879653521)) (node (lf 679955) (lf 7231862348601457147924) (lf 679955) (lf 679955)) (lf 1007675))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 92367432974376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 136351657033880) (lf 1099000917779185732) (lf 136351657033880) (lf 136351657033880)) (node (lf 6510321749) (lf 6936741473815424745508) (lf 6510321749) (lf 6510321749))) (node (node (lf 113809185431687) (lf 3440987) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538124898317) (lf 954875276826345536) (lf 33538124898317) (lf 33538124898317)) (node (lf 69823216705567) (lf 8560081958509419560968) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577798375) (lf 8781695107665167712298) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 6420178585559972954128) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524510351) (lf 1004384090293698574) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502109321) (lf 8707709956493916209164) (lf 119310502109321) (lf 119310502109321)) (lf 15906709681)) (node (node (lf 85837127663780156267462668) (lf 98960341893148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6863008549520194945170) (lf 1004396186532397094) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 8781496937186935144468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040449)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 6862945487022662680606) (lf 303139) (lf 303139)) (node (lf 16443154611) (lf 1044951123436044330) (lf 16443154611) (lf 16443154611)) (node (lf 1826967) (lf 1071947981517602854) (lf 1826967) (lf 1826967))) (node (node (lf 2885804043) (lf 3408183) (lf 2885804043) (lf 2885804043)) (node (lf 11879653543) (lf 7600896323561772761134) (lf 11879653543) (lf 11879653543)) (node (lf 9224227824150620029098) (lf 6124985639985762959368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 8560145024297365651492) (lf 843877) (lf 843877))) (node (node (lf 1225005488064790536) (lf 3342701) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 130303739125925) (lf 113258154164302) (lf 130303739125925) (lf 130303739125925)) (node (lf 1441187619047702576) (lf 8559955859918876213260) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108474212521) (lf 8560145037491505184828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 837748699823554576) (lf 10671546515) (lf 10671546515)) (node (lf 8781442908838841073806) (lf 950352989795991572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758931085) (lf 6493992582353198022670) (lf 13758931085) (lf 13758931085)) (lf 136905641205973))) (node (node (node (lf 4630814725) (lf 3293461) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 954849988058808350) (lf 99517413531813) (lf 99517413531813)) (node (lf 1499191) (lf 1062972119417978928) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1062946279820984368) (lf 16711885001) (lf 16711885001))) (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 98962489475124) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738221912093) (lf 1062937482117349384) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 8781442903887011250214) (lf 7315726437) (lf 7315726437))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 846751502306869256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747289221) (lf 6936714439023520940044) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005)) (node (node (lf 10805780631) (lf 756688308737998872) (lf 10805780631) (lf 10805780631)) (node (lf 11215908654132681342992) (lf 122607358967856) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 113813078204559) (lf 765699907515662356) (lf 113813078204559) (lf 113813078204559)) (lf 1117028513516142774))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 7527082322370501181480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12282405017) (lf 1062972120223285308) (lf 12282405017) (lf 12282405017)) (node (lf 1810635) (lf 1044942876427747396) (lf 1810635) (lf 1810635))) (node (node (lf 43431850270727) (lf 3408207) (lf 43431850270727) (lf 43431850270727)) (node (lf 8633913991695816810658) (lf 900822184887844922) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 69823350956091) (lf 7231871349203642138632) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 6936768498711723900970) (lf 15906676901) (lf 15906676901))) (node (node (lf 46730922074131) (lf 6442999872) (lf 46730922074131) (lf 46730922074131)) (node (lf 25841409253391) (lf 1004396184787566604) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 8707628891700623392780) (lf 57729259970569) (lf 57729259970569)) (lf 16040943791)) (node (node (lf 3959660571) (lf 810740295393411100) (lf 3959660571) (lf 3959660571)) (node (lf 63225610002451) (lf 1004399484933111844) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728659) (lf 6567788569145960087572) (lf 1728659) (lf 1728659)) (lf 138004951548090))) (node (node (node (lf 79791760605869320014209030) (lf 3326251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 7822338313941447966760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638710399019) (lf 1099005867393450088) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820749) (lf 6567833613938326896676) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911371) (lf 3440993) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941055082509) (lf 954876376337989696) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216607263) (lf 9002812823478508863496) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911047) (lf 8560090987698906873904) (lf 16040911047) (lf 16040911047))) (node (node (lf 810731505810817156) (lf 6862945479326081286160) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 131403519221927) (lf 950352989393338382) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012041) (lf 8781532961585907662860) (lf 15638012041) (lf 15638012041)) (lf 1990771)) (node (node (lf 10551960982613777367054) (lf 837769590141796380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8929061901273685835922) (lf 1004406082137194534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729159) (lf 747687708834709540) (lf 729159) (lf 729159)) (lf 991329))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 954865381221548060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 29140480991253) (lf 1071979318001647654) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 855774099891798052) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 84122371432581) (lf 3244337) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663433) (lf 7822257251347178405932) (lf 26940786663433) (lf 26940786663433)) (node (lf 94905178124558541550665754) (lf 6493884492663606050824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761885) (lf 8707655926492527198244) (lf 761885) (lf 761885))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 116556688949312) (lf 33538124849165) (lf 33538124849165)) (node (lf 105015911243935) (lf 8781496930589865377800) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 8707709976285125509168) (lf 1908841) (lf 1908841))) (node (node (lf 954862087250813060) (lf 774698309201002512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 96218744414351) (lf 1004406080526581774) (lf 96218744414351) (lf 96218744414351)) (node (lf 8634004080183119200394) (lf 6936642382528994508814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16443662515))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 6715398556030482104350) (lf 1368227) (lf 1368227)) (node (lf 12685058213) (lf 1071979318270083114) (lf 12685058213) (lf 12685058213)) (node (lf 6510288981) (lf 855777398426681386) (lf 6510288981) (lf 6510288981))) (node (node (lf 11476770955) (lf 3391803) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 927837185984954414) (lf 128104447402121) (lf 128104447402121)) (node (lf 1548349) (lf 7010429355525432049672) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 88520417992841) (lf 3309935) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318390243469) (lf 1004380791356112904) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663171) (lf 801728703997820940) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 8781532987974186729532) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 1116971880478670864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622125) (lf 1004406080929234964) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 6936741461720796839950) (lf 130305886822541) (lf 130305886822541)) (lf 1117027414004367540))) (node (node (node (lf 10000375941) (lf 3490073) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 86869875097630) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292339) (lf 1004410480989077554) (lf 12819292339) (lf 12819292339)) (node (lf 1007709) (lf 1044932980823097394) (lf 1007709) (lf 1007709))) (node (node (lf 95117487743109) (lf 3293509) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884478223274941366282) (lf 7822338320538517733428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4094074909) (lf 6567779555349635563528) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 7231970444888118886438) (lf 7315693637) (lf 7315693637))) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 26941189349415) (lf 1044957718224109576) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 6494001588452941152268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676941)) (node (node (lf 119307280490633) (lf 954846689523925016) (lf 119307280490633) (lf 119307280490633)) (node (lf 11879702701) (lf 122608298491966) (lf 11879702701) (lf 11879702701)) (node (lf 1679561) (lf 882793497827508244) (lf 1679561) (lf 1679561)) (lf 16712130793))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7600896320263237877800) (lf 127005338443943) (lf 127005338443943)) (node (lf 12148088985) (lf 1044957721847988286) (lf 12148088985) (lf 12148088985)) (node (lf 1728715) (lf 6567788577942053109796) (lf 1728715) (lf 1728715))) (node (node (lf 43433863667727) (lf 3424597) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055131685) (lf 102263037624378) (lf 26941055131685) (lf 26941055131685)) (node (lf 69823350956079) (lf 6936741458422261956616) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 8560090984400371990570) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465157) (lf 10939777120) (lf 29139004465157) (lf 29139004465157)) (node (lf 34637770711055) (lf 950363984375562252) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 8707655913298387664908) (lf 128106595147973) (lf 128106595147973)) (lf 16040960233)) (node (node (lf 12550627475) (lf 819749693805658140) (lf 12550627475) (lf 12550627475)) (node (lf 92487031319406406267060242) (lf 1044951123033391140) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632852) (lf 6936768486617095995412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852630077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 116553870213148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 64325524299813) (lf 950357389318963242) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 1071946882005975076) (lf 2023641) (lf 2023641))) (node (node (lf 7379454313395251101828) (lf 3195187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 7527172396562072010796) (lf 57727649128485) (lf 57727649128485)) (node (lf 103916399648939) (lf 9002641686692668473352) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 8707664933691781955620) (lf 794719) (lf 794719))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 90671650296583557193433100) (lf 7822338331533634011208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 105015844192414) (lf 9003056017858387312648) (lf 105015844192414) (lf 105015844192414)) (node (lf 13282196222757367775272) (lf 8560172052492199690288) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3691175955) (lf 783705506442493968) (lf 3691175955) (lf 3691175955)) (node (lf 131403384971407) (lf 1062972117136277518) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153092) (lf 792721504877281294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8121131093))) (node (node (node (lf 2483101701) (lf 3440913) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 6862999530218191224862) (lf 29140078370853) (lf 29140078370853)) (node (lf 16443154597) (lf 1004400585250062384) (lf 16443154597) (lf 16443154597)) (node (lf 6510288969) (lf 1071950180540858410) (lf 6510288969) (lf 6510288969))) (node (node (lf 7453250302387237781643) (lf 3277119) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11342749833) (lf 1116988373153349678) (lf 11342749833) (lf 11342749833)) (node (lf 33539064504349) (lf 738678308946083848) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 8560054953404329705510) (lf 1925351) (lf 1925351))) (node (node (lf 10805715087) (lf 3178869) (lf 10805715087) (lf 10805715087)) (node (lf 130304007577741) (lf 950349690455752712) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681079912863791333380) (lf 1044923083876270092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846282987) (lf 8781713131959281877052) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261056275853262868) (lf 954842292282884112) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 35737416605737) (lf 1062972117538930708) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322848423038629232654) (lf 7231970431693979353102) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7986896951))) (node (node (node (lf 13221666949) (lf 3473693) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 6715398561528040243240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292327) (lf 1071979318806954034) (lf 12819292327) (lf 12819292327)) (node (lf 679963) (lf 1044938478381236284) (lf 679963) (lf 679963))) (node (node (lf 918813498284261508) (lf 3408201) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218878664843) (lf 837769594705231926) (lf 96218878664843) (lf 96218878664843)) (node (lf 12685099188) (lf 8781388844198808289288) (lf 12685099188) (lf 12685099188)) (node (lf 6778560549) (lf 9002857875967457067046) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994343) (lf 1004380791624548364) (lf 34637904994343) (lf 34637904994343)) (node (lf 98531217785703672605851654) (lf 8560036924712169029644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 14563942553) (lf 900803494800850968) (lf 14563942553) (lf 14563942553)) (node (lf 97318390276241) (lf 129757338665068) (lf 97318390276241) (lf 97318390276241)) (node (lf 113263389507728) (lf 1098966279941685268) (lf 113263389507728) (lf 113263389507728)) (lf 1121531563521933528))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 927833887450071080) (lf 127005875364007) (lf 127005875364007)) (node (lf 100067639099544) (lf 1044957722250641476) (lf 100067639099544) (lf 100067639099544)) (node (lf 1663131) (lf 8781397866791225835556) (lf 1663131) (lf 1663131))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538124898341) (lf 954873077803057216) (lf 33538124898341) (lf 33538124898341)) (node (lf 69823216705591) (lf 8781415865796572561416) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927751) (lf 8707709972986590625834) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840616371454885892) (lf 7822104113566684741648) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91277957943850287122137102) (lf 1062972117002059788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 7010609501709550452748) (lf 15638012101) (lf 15638012101)) (lf 16040927409)) (node (node (lf 10478164980977407000588) (lf 900815587817930780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 133603213615283) (lf 1071979317867429924) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206549) (lf 8707664924895688933396) (lf 134705007206549) (lf 134705007206549)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 10805821584) (lf 8456503324) (lf 10805821584) (lf 10805821584)) (node (lf 12685058227) (lf 1004407181917274154) (lf 12685058227) (lf 12685058227)) (node (lf 1728663) (lf 801732003874881574) (lf 1728663) (lf 1728663))) (node (node (lf 1138699) (lf 3506485) (lf 1138699) (lf 1138699)) (node (lf 11342766245) (lf 819750793988456494) (lf 11342766245) (lf 11342766245)) (node (lf 105015911211163) (lf 6936615357632695353352) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 8707709969688055742500) (lf 1827023) (lf 1827023))) (node (node (lf 26939175837705) (lf 3195245) (lf 26939175837705) (lf 26939175837705)) (node (lf 130304007577771) (lf 109959619280968) (lf 130304007577771) (lf 130304007577771)) (node (lf 4362592317) (lf 720657313635139596) (lf 4362592317) (lf 4362592317)) (node (lf 136904835915977) (lf 8781695112063214223410) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 6863008529720864587792) (lf 10671562903) (lf 10671562903)) (node (lf 131404458745999) (lf 122606285127700) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480331) (lf 1071944681774759950) (lf 15906480331) (lf 15906480331)) (lf 112434528969722038816768052))) (node (node (node (lf 4630618117) (lf 3358995) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 819742002056183838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134702859460757) (lf 950367285326413872) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368585) (lf 855780696961564720) (lf 14564368585) (lf 14564368585))) (node (node (lf 15944059559941) (lf 3440961) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637815465) (lf 7527109350565335220276) (lf 15637815465) (lf 15637815465)) (node (lf 4094124061) (lf 801728703729385480) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 7231916401692590342182) (lf 1925283) (lf 1925283))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 130304812884109) (lf 1004396184519131144) (lf 130304812884109) (lf 130304812884109)) (node (lf 125908377215173) (lf 6125057699778824273932) (lf 125908377215173) (lf 125908377215173)) (lf 9224444023324234301610)) (node (node (lf 84122774184073) (lf 711652308303462424) (lf 84122774184073) (lf 84122774184073)) (node (lf 91880723694654925561987088) (lf 116009886548010) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714439) (lf 9003083042754686468110) (lf 16040714439) (lf 16040714439)) (lf 16712130743))) (node (node (node (lf 2617319431) (lf 3408159) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 783718700582027304) (lf 30239724199943) (lf 30239724199943)) (node (lf 105015642841255) (lf 1044951124644003900) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608356753915930) (lf 882809991307231294) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891648401540) (lf 3391821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204227498123) (lf 927841587252805686) (lf 129204227498123) (lf 129204227498123)) (node (lf 35738356244535) (lf 6567788562548890320904) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241445) (lf 9003074048749571244070) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013756563) (lf 819741998096760862) (lf 12013756563) (lf 12013756563)) (node (lf 61027123601455) (lf 1004392886252634124) (lf 61027123601455) (lf 61027123601455)) (node (lf 15503777927) (lf 6936741460621285212172) (lf 15503777927) (lf 15503777927)) (lf 13503584176538449985582)) (node (node (lf 2080612379) (lf 774706000279355420) (lf 2080612379) (lf 2080612379)) (node (lf 797232803100295312) (lf 950352990869733412) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1745107) (lf 8560027921910960783380) (lf 1745107) (lf 1745107)) (lf 8523833403))) (node (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 7822320299542938452008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 136351522816152) (lf 1062977070374420584) (lf 136351522816152) (lf 136351522816152)) (node (lf 6510321741) (lf 7231889378995314442276) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723179) (lf 112156629106752) (lf 59927477723179) (lf 59927477723179)) (node (lf 34638307647519) (lf 8781442887394336833544) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257863) (lf 9003056036550084984874) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235077) (lf 6715326490739862650896) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403519221931) (lf 122606285078542) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 8781496932788888633356) (lf 128106595131529) (lf 128106595131529)) (lf 1941681)) (node (node (lf 10478164998020038557708) (lf 918833285130780700) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8929061901273753084066) (lf 1004399485067329574) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 9002857866071852417044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817057)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 756691603112132638) (lf 319523) (lf 319523)) (node (lf 103915996995733) (lf 1044957720505810986) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023623) (lf 1098969579281874982) (lf 2023623) (lf 2023623))) (node (node (lf 2885902347) (lf 3424567) (lf 2885902347) (lf 2885902347)) (node (lf 97318121824393) (lf 837765194645454894) (lf 97318121824393) (lf 97318121824393)) (node (lf 9224227824150620029082) (lf 6272559592575707807752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 8781532974780047196196) (lf 876645) (lf 876645))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915460059277) (lf 116556689047636) (lf 103915460059277) (lf 103915460059277)) (node (lf 565315) (lf 738678309214519308) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 8707718990081450033212) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282159251) (lf 837748703984304144) (lf 12282159251) (lf 12282159251)) (node (lf 8781505959783715651726) (lf 1004396185324437524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906611405) (lf 6936714440123032567822) (lf 15906611405) (lf 15906611405)) (lf 136905641205941))) (node (node (node (lf 9463472261) (lf 3375385) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 86867861569566) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638307680295) (lf 1071979318672736304) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 1071953479075741744) (lf 14564270233) (lf 14564270233))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1116991671687970868) (lf 1400875) (lf 1400875)) (node (lf 4362575917) (lf 1098966279136378888) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 8560090982201348735014) (lf 7852597349) (lf 7852597349))) (node (node (lf 97317584773257) (lf 3391869) (lf 97317584773257) (lf 97317584773257)) (node (lf 8707709976289488486540) (lf 950362884595482632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172896167502018) (lf 8560027917512914272268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13429720636300764741676)) (node (node (lf 10268893321) (lf 783709902341521432) (lf 10268893321) (lf 10268893321)) (node (lf 11215908654132681310224) (lf 116010423418930) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8781650092016033906830) (lf 792721505279934484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 7822230227550390878248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16711606453) (lf 1071979319478042684) (lf 16711606453) (lf 16711606453)) (node (lf 2056413) (lf 1062977066146562152) (lf 2056413) (lf 2056413))) (node (node (lf 25840603766799) (lf 3440975) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 927843783054721082) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 35738356211759) (lf 8560036922513145774088) (lf 35738356211759) (lf 35738356211759)) (node (lf 16443547845) (lf 7010555475006696325162) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004465171) (lf 13087014976) (lf 29139004465171) (lf 29139004465171)) (node (lf 61026049810471) (lf 1004399483322499084) (lf 61026049810471) (lf 61026049810471)) (node (lf 12101532535098123534404) (lf 9002776796880513089548) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040911055)) (node (node (lf 3959676955) (lf 92363272028188) (lf 3959676955) (lf 3959676955)) (node (lf 92484965266054652776169490) (lf 1004400584444756004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 7231871355800711905300) (lf 1744981) (lf 1744981)) (lf 1007725))) (node (node (node (lf 79791760605869320014209028) (lf 3506477) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 1116985074618466344) (lf 1384489) (lf 1384489)) (node (lf 34638710399003) (lf 1071986468652433516) (lf 34638710399003) (lf 34638710399003)) (node (lf 761941) (lf 6936768495413189017636) (lf 761941) (lf 761941))) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (node (lf 59926672416805) (lf 113256140750912) (lf 59926672416805) (lf 59926672416805)) (node (lf 96114251527134608856825886) (lf 7010609499510527197192) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911015) (lf 9002812845468741419056) (lf 16040911015) (lf 16040911015))) (node (node (lf 954846693886673028) (lf 7822176171160722800656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015240155279) (lf 1004396184921784334) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 9002893890470824935436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852679219)) (node (node (lf 88521357582479) (lf 100059853537308) (lf 88521357582479) (lf 88521357582479)) (node (lf 1482805) (lf 1004407181648838694) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 765702107344224292) (lf 974937) (lf 974937)) (lf 991297))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 8191210140627843104918) (lf 102261024309276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 64324987412517) (lf 1099000915765919782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 882795697656070180) (lf 1777875) (lf 1777875))) (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128487) (lf 837764097147093036) (lf 57727649128487) (lf 57727649128487)) (node (lf 94905178124558541550600218) (lf 6567671468958578475016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832804045) (lf 8781442902787499622436) (lf 14832804045) (lf 14832804045))) (node (node (lf 7600842271574581174410) (lf 3309923) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 59927477723173) (lf 136347495694400) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015642808479) (lf 9002857859474782650376) (lf 105015642808479) (lf 105015642808479)) (node (lf 13282196222757368004680) (lf 8781496952580097933360) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 131403384971431) (lf 1004407180038225934) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 738678309348737038) (lf 1679437) (lf 1679437)) (lf 16577880243))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 6862972508620426952734) (lf 1400995) (lf 1400995)) (node (lf 12685058197) (lf 1098994318964588586) (lf 12685058197) (lf 12685058197)) (node (lf 5973385289) (lf 882798996190953514) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 11879653541) (lf 95663954591790) (lf 11879653541) (lf 11879653541)) (node (lf 35738222026797) (lf 7231790284410349322248) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 6494019617145101828134) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015049) (lf 3342703) (lf 97316511015049) (lf 97316511015049)) (node (lf 130304007577765) (lf 1004384089891045384) (lf 130304007577765) (lf 130304007577765)) (node (lf 1613893) (lf 846764700271607820) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 8707908141265799938108) (lf 7449960491) (lf 7449960491))) (node (node (lf 1253401) (lf 79173293441040) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 1004407180440879124) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854107422429315212) (lf 6936768483318561112078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1103514964915290292))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 774711499179786280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12282388647) (lf 1044951123972915250) (lf 12282388647) (lf 12282388647)) (node (lf 761883) (lf 1098976176351641650) (lf 761883) (lf 761883))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 98964503003188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4094009373) (lf 6936714436824497684488) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 8560136018197622521894) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 34637904994347) (lf 1062972116733624328) (lf 34637904994347) (lf 34637904994347)) (node (lf 1630279) (lf 6567788564747913576460) (lf 1630279) (lf 1630279)) (lf 15906676909)) (node (node (lf 14563877013) (lf 83569326686232) (lf 14563877013) (lf 14563877013)) (node (lf 97318524493969) (lf 122608701145156) (lf 97318524493969) (lf 97318524493969)) (node (lf 13758963857) (lf 1044923084413141012) (lf 13758963857) (lf 13758963857)) (lf 16712114409))) (node (node (node (lf 11208417415) (lf 3326245) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 837761896110571560) (lf 100616656707719) (lf 100616656707719)) (node (lf 16711590057) (lf 1062972120357503038) (lf 16711590057) (lf 16711590057)) (node (lf 2056403) (lf 6936723459416915230756) (lf 2056403) (lf 2056403))) (node (node (lf 81604190059559036492267526) (lf 3473749) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350187) (lf 927843786276061242) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823350956063) (lf 7010528434717234380808) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 7010609518202224869418) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801187861) (lf 8456503363) (lf 46732801187861) (lf 46732801187861)) (node (lf 61027123585063) (lf 1004407179904008204) (lf 61027123585063) (lf 61027123585063)) (node (lf 15638012103) (lf 9002803818478277361676) (lf 15638012103) (lf 15638012103)) (lf 1958125)) (node (node (lf 12550627467) (lf 954857684640038940) (lf 12550627467) (lf 12550627467)) (node (lf 102816619602099) (lf 1044957720103157796) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726246480931749908) (lf 7231916391796985692180) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14020074998952721350716)))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 6442975260) (lf 88521357598865) (lf 88521357598865)) (node (lf 64324987297813) (lf 950362886877184042) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 1098968479770247204) (lf 1777815) (lf 1777815))) (node (node (lf 7379454317793297612932) (lf 3227955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 7822320301741961707564) (lf 57727112224777) (lf 57727112224777)) (node (lf 103916399648923) (lf 720654014831771656) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 7010609514903689986084) (lf 778319) (lf 778319))) (node (node (lf 9346855575561) (lf 3309929) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390292645) (lf 918844281589432392) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015844126878) (lf 720654015100207116) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282196222757233557544) (lf 9002893910262034235440) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3691241495) (lf 783705508455759888) (lf 3691241495) (lf 3691241495)) (node (lf 105015105872015) (lf 1071979316391034894) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052438445024641036) (lf 801728704132038670) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8121131061))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 6863008537417445982238) (lf 55528894308389) (lf 55528894308389)) (node (lf 16443154581) (lf 950362887279837232) (lf 16443154581) (lf 16443154581)) (node (lf 6510288921) (lf 1098971778305130538) (lf 6510288921) (lf 6510288921))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 15637749925) (lf 95665968119854) (lf 15637749925) (lf 15637749925)) (node (lf 4094124085) (lf 747685508200841224) (lf 4094124085) (lf 4094124085)) (node (lf 1990887) (lf 9002776811174164250662) (lf 1990887) (lf 1990887))) (node (node (lf 11879456911) (lf 3277173) (lf 11879456911) (lf 11879456911)) (node (lf 103915460010125) (lf 1004392885984198664) (lf 103915460010125) (lf 103915460010125)) (node (lf 97926681115941660810297348) (lf 1062937482385784844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 9003083092232709718120) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573011789929414664) (lf 1116971880478933008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 26941055115281) (lf 116009483894820) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322920488879339945998) (lf 8560136005003482988558) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8523800631))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 6862972514117985091624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16577454263) (lf 1004407183125233724) (lf 16577454263) (lf 16577454263)) (node (lf 1007691) (lf 1062952876890751036) (lf 1007691) (lf 1007691))) (node (node (lf 7527046280383705464964) (lf 3424585) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 927841584031465526) (lf 129204361732267) (lf 129204361732267)) (node (lf 12685099180) (lf 9002749773083725561864) (lf 12685099180) (lf 12685099180)) (node (lf 15906709733) (lf 8560145025396877279270) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 1004384090159480844) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 9002758782482003574796) (lf 15503794375) (lf 15503794375)) (lf 69826438291535)) (node (node (lf 14563877001) (lf 7822338305145354944536) (lf 14563877001) (lf 14563877001)) (node (lf 11879686313) (lf 130856850292846) (lf 11879686313) (lf 11879686313)) (node (lf 696403) (lf 6125057704176870785044) (lf 696403) (lf 696403)) (lf 1040507))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005338427527) (lf 92365419708456) (lf 127005338427527) (lf 127005338427527)) (node (lf 136351657132200) (lf 1062972120760156228) (lf 136351657132200) (lf 136351657132200)) (node (lf 2056347) (lf 9002758795676143108132) (lf 2056347) (lf 2056347))) (node (node (lf 87420906365063) (lf 3473751) (lf 87420906365063) (lf 87420906365063)) (node (lf 24741897609229) (lf 109957605818432) (lf 24741897609229) (lf 24741897609229)) (node (lf 34638576082975) (lf 6936768480020026228744) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449927719) (lf 8781496949281563050026) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371656237060) (lf 684626314640162832) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524510375) (lf 1071979316256817164) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490495625) (lf 7231970430594467725324) (lf 13490495625) (lf 13490495625)) (lf 1958065)) (node (node (lf 10478164998020038606868) (lf 95663954444316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 133603213631667) (lf 1099000915631702052) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 7010609506107596963860) (lf 134704470204565) (lf 134704470204565)) (lf 1040505)))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1138823) (lf 1138823)) (node (lf 88521290481808) (lf 6420223629252828135454) (lf 88521290481808) (lf 88521290481808)) (node (lf 12148170917) (lf 950367284923760682) (lf 12148170917) (lf 12148170917)) (node (lf 1827015) (lf 846768000148668454) (lf 1827015) (lf 1827015))) (node (node (lf 1006739467) (lf 3522869) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 819750798149206062) (lf 92919941079177) (lf 92919941079177)) (node (lf 138001528610987) (lf 7010402333927667777544) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826975) (lf 8781496945983028166692) (lf 1826975) (lf 1826975))) (node (node (lf 1225005488064806924) (lf 3244397) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 103915460059301) (lf 954875277631717452) (lf 103915460059301) (lf 103915460059301)) (node (lf 4362592305) (lf 6124985642184786214924) (lf 4362592305) (lf 4362592305)) (node (lf 128108608430249) (lf 9003056040948131495986) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 819734301314039824) (lf 10268893319) (lf 10268893319)) (node (lf 7010555477762724118670) (lf 1004392886789505044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 6125057700878335901710) (lf 13758980237) (lf 13758980237)) (lf 136905641320661))) (node (node (node (lf 2483200005) (lf 3178773) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 837756396404949022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134702322458773) (lf 1004410480854859824) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885013) (lf 882802294725836848) (lf 16711885013) (lf 16711885013))) (node (node (lf 24740957921293) (lf 3473729) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289417) (lf 918833285130879028) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738221977629) (lf 846764700003172360) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 8560081975002093977638) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773261) (lf 3187075) (lf 97317584773261) (lf 97317584773261)) (node (lf 6936768500368374268044) (lf 1004399483054063624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 117111478853765) (lf 6272631652368769122316) (lf 117111478853765) (lf 117111478853765)) (lf 1941613)) (node (node (lf 10268893333) (lf 7822176175558769311768) (lf 10268893333) (lf 10268893333)) (node (lf 11215908654132681343016) (lf 122606956314666) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13893165199) (lf 738678309751390228) (lf 13893165199) (lf 13893165199)) (lf 16577880247))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 783718702595293224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076653868811560468630) (lf 1044957721713770556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1044939577892864062) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3457357) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 954863183003811894) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356244527) (lf 6936723444023752441864) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443613413) (lf 9003083055948826001446) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 6442975267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 1004393985764278284) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486430125394151096454) (lf 7010528436916257636364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584176538181550126)) (node (node (lf 1946378259) (lf 86865713807388) (lf 1946378259) (lf 1946378259)) (node (lf 1466419) (lf 1004396186398179364) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8707601874500905631764) (lf 1728707) (lf 1728707)) (lf 16846315707))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 900812290893873192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531963) (lf 1071984269629177960) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 8560054952304818077732) (lf 794717) (lf 794717))) (node (node (lf 113810124972175) (lf 3375457) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926403964941) (lf 1117004865827602496) (lf 59926403964941) (lf 59926403964941)) (node (lf 69823216672815) (lf 6936777487219280986120) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257831) (lf 6936777509209513541680) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136316053) (lf 711647914417700880) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015240155303) (lf 1004392886386851854) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638143177) (lf 9002857861673805905932) (lf 15638143177) (lf 15638143177)) (lf 1908913)) (node (node (lf 1302559) (lf 98962489376796) (lf 1302559) (lf 1302559)) (node (lf 8929043885775664726162) (lf 1004400584578973734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 9002893894868871446548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523817025)))) (node (node (node (node (lf 1335435) (lf 3260685) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 756691607272882206) (lf 352291) (lf 352291)) (node (lf 134702859460787) (lf 1062965521945559082) (lf 134702859460787) (lf 134702859460787)) (node (lf 1630359) (lf 792727003643379754) (lf 1630359) (lf 1630359))) (node (node (lf 5033517067) (lf 3506487) (lf 5033517067) (lf 5033517067)) (node (lf 128104984289447) (lf 837765196658720814) (lf 128104984289447) (lf 128104984289447)) (node (lf 9224227824150619963546) (lf 6493920521460625080328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 8707908128071660404772) (lf 942181) (lf 942181))) (node (node (lf 88520417992845) (lf 3244399) (lf 88520417992845) (lf 88520417992845)) (node (lf 130304812884139) (lf 136347898544224) (lf 130304812884139) (lf 130304812884139)) (node (lf 581699) (lf 747685508469276684) (lf 581699) (lf 581699)) (node (lf 16712016041) (lf 8781505966376422457404) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671546503) (lf 918813493921579024) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 950356288330924052) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 8781388847497343172622) (lf 14832738445) (lf 14832738445)) (lf 136905641074869))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 1116979577060065310) (lf 125905692598437) (lf 125905692598437)) (node (lf 65425170161703) (lf 1099000916437008432) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711884953) (lf 1098975076840013872) (lf 16711884953) (lf 16711884953))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841543503883) (lf 98964502741044) (lf 25841543503883) (lf 25841543503883)) (node (lf 4362575901) (lf 6125057697579801018376) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 8781451911086266007590) (lf 7047258181) (lf 7047258181))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 1004406080123928584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7822338331541218279556) (lf 8707601870102859120652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726093)) (node (node (lf 88520954912905) (lf 810731500105793560) (lf 88520954912905) (lf 88520954912905)) (node (lf 11215908654132547092496) (lf 122607493185586) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1695949) (lf 801728704534691860) (lf 1695949) (lf 1695949)) (lf 8121131113))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 6863008542915004121128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12282306713) (lf 1098994320172548156) (lf 12282306713) (lf 12282306713)) (node (lf 1810587) (lf 1099008062188847212) (lf 1810587) (lf 1810587))) (node (node (lf 43432789811215) (lf 3457359) (lf 43432789811215) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 954865381221597242) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738356211743) (lf 8707610875103090622472) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547813) (lf 7231916403891613597738) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004497941) (lf 10939777088) (lf 29139004497941) (lf 29139004497941)) (node (lf 34637770743823) (lf 1004400582834143244) (lf 34637770743823) (lf 34637770743823)) (node (lf 12101460469257547055112) (lf 6936768482219049484300) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040911023)) (node (node (lf 10671579283) (lf 92365419511836) (lf 10671579283) (lf 10671579283)) (node (lf 92487031319406406334308386) (lf 950362886474530852) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135043605) (lf 8560036929110215540756) (lf 64327135043605) (lf 64327135043605)) (lf 958573))) (node (node (node (lf 84122371432583) (lf 3457327) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663461) (lf 92367433236520) (lf 26940786663461) (lf 26940786663461)) (node (lf 67624193466427) (lf 1099008066416705644) (lf 67624193466427) (lf 67624193466427)) (node (lf 6241820701) (lf 7010555471708161441828) (lf 6241820701) (lf 6241820701))) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538393350157) (lf 113258154016832) (lf 33538393350157) (lf 33538393350157)) (node (lf 96114251527134608588390430) (lf 7231970428395444469768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16577781927) (lf 7010609521500759752752) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087250813074) (lf 756683908678221840) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 131404458762415) (lf 1004399483456716814) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 8707908114877520871436) (lf 5302231115) (lf 5302231115)) (lf 111830139851395719213236274)) (node (node (lf 105014166282391) (lf 100062001020956) (lf 105014166282391) (lf 105014166282391)) (node (lf 33538661834789) (lf 1004410480183771174) (lf 33538661834789) (lf 33538661834789)) (node (lf 729111) (lf 792723705108496420) (lf 729111) (lf 729111)) (lf 794689))))))
set_option maxRecDepth 524288 in
private def p28395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a7f2c5d51fc9414e2a48560a0a30e9c26e851aa09f1ecc38887cc9d77188c3e6871d0aad36867538da106c63aea826c6b10049412e07a8218a05f18ac817494d84a6110a43fc94d125221fa824c68502be40ac7f681aca08f1a5c0d081e3041941160ed84ad02be07ba0f6c0b903d910e62238438a08715a431150058d2e4012319c6850c661e348095041884e11d281fc5b9020d40f6042807f0049229649f88a4a077173c29485e0a07300f40674899928e226281bc54911db251c4768604a06b253446fc92911bd40ce03781b0a06318742be502f82c206b224dc3d9093540b62ec8670a057057c26281eea0531b5412450278c5a1a6244ec9351139409647d8841926a2102811c7931ff5403e3d987b10d6d214e8078852a04301140bd801d01a5407e34686989077175441d501d86c63c1a2fac5d50d0e17d22f8c5d50be914ce29985f0a03738f470f835d1c2540662ea85f0a02f076c25481eea02b07bc7f6c849107d024e0ea81891fda07e2048c091001e024a3ccc7990f3a1ada809c1611fef173c7fb4a498da21e9a523ca47149140461f3849ca01f251c47b41e183c203a41024ffb8c56173c7fd48a191762282806c8ff1171402e2e7862b0312058c0d6883d107e251c49f885311c607e432385e4a0131cac16e4945928e2512803c2d70d6d401628181a11e81400e1368456948f1ffc523500183ba1f4c349818f07b213ac24288a5127e21540fc493d927e24f22b1c563119b238c49f88cc91cb24d44724fff885213427fec93d127e25227fdc5e5035a3fe6471893f107d3fde2f28ff591ca24d442581ee9fe717543cd872d0d6d3fc647f885a909324fc4244fef83aa3d0c7f6c1ef1fd7214c4a388469fd306547a04fe78c5e1a6211ac03b04693f9634385330be521a603b8869126e203a7f1c7010dfe188a7e5c6bd0f7e1c22011cfc10f0a008c35b4fa7844a1c047d34fa5844a3e9422986230e023f2a7d2c22504ea11bc3d98fa49fc31ad4356805d04ed3f7e02280d29fbb0b3c35b484591fe21127edc517076d3f66445885c90eb21d449c88830775159636985650e413f5e42f893911060ee27eac21b09060bc47bf4fd38242032a7e8c72b014a0c8416f4f8b9f16217a7d8c3710e560b6a06ac2291f610346068801101a93dbe3958f6e9f9f1c9c1b1809b05890a7e1bc86f7053e3e32526c05706b6086c526825b0d361a841198fc31f99293610d886910d624dc49c885d10ea08cc34e8fcc9497293452583e7149d3f3604d835b05893f2e03482769f7f029c7df4fc98d421cf27e3c51d0b1614c27e2c2e309a13f0e439885c9f8308a420d878507ed231647a88c49f7f0dcc16e4fbd9f0a21727ddc04502f53ee63f487529f6f1bcc35b4fb58a3a177c2974fad8692026c7d64fb384521ab4359827b00320fea79bc7271e6d3ec600b801d04f61abc1fd440d84361b2c20682329f5f025c08880bc9f5b086c17282c09f5718d43114fa98e821ada7d3c06904f13e9638086229eab01347aa490d926624320f3c1e703ca009240dc93910353e8e43b880519d9200e401800c9f430d541db4f9f8a260eda7cec933122d0ef67bd83bc8a8b14842d285449f37147436485df0a613e66111804b0862093a7cbc4251f1d222e49b888a9f2b01943114f938a4215127c8c0690c4524be4618923125d3e3e1118047065e091a48dc725043e02642c5891a9f1b018c13b4f8b9272220a7c4c27304ea005c35682e09f0f1b7c111842d0491246e67a82c4901b203448d4f85926e21a27c1c0990b1633d41634f818446013c370824c90db161c489873c900b20144364f7f8e4a0b0a7bec3b71ef721a449b88809ef314641db4f7781320ba41604f7590d63dce49c88749ecf0a4c111836f1ee2092c35386a91ecd3dc6007801104ee1ab416e4f6f86de0b6a496c795111624dc49648a982920f72264c1e901320bcc26482c110e622a27b6c87310313dae290804f0dc215027b4c521009e1b842a1483b8c6e17da404c809107521ce49b8872911b24e44464f6784ee005c16e482191ea20827b2c93311813d8e3c283f89ec3088c02786e104953d7e48b8861926621827aec6c7006e08e2685c1510f0a12341fc4905900a24143524cf58e7a21cc49b891299db087c02b835b04b504264a38852820f041c00b810899cf0154374825a992f325c6738cf106c233d2673c34b068e342a64bcce319da0d546734c9399263344671834d19cd324e6498cd9068e334a649c359068a33c2648cc931922339c1a48c9699230d4c1a38c90992733c4649835f19c5333e053872b05c1332e37e87290ec5234649488d099570a1c13f8cca986f30dc6558405199d30de2048407193115c60528313019515962b885650c4530d661b8c350c452d965b28b670c453d6e2508f598fb21f5c35b4f5783c200927aac5210bde1b742a2472d8e5e1cb4338470f927e238a386c70f0d361c32056c1e101593d4e472893510953d46424893f11f13d3e2bf858e9e9b381c1538e369e9734741538d229e930b2c1e0839c929f1cc4170466f90b623fc4a7449b83b612b42424499893619bc24c4f478336077c1064f45872609ea7a1c69303aa3cea7a0c1e3040d3cfe26a8f3d87b2110279dc4df1e73063c0fc4f37843e0d8423d82c29e6b05441fb4f33843608d2798c0450199) (ReplayFast.packedGroup 6 0x6b22f1c5290bc5408e33e9022a1df0c840d950ed8596127a875c2d30d6d43a647488949ee73dcc44150e783b61a1425a81f0a1cb343c64781151b19438e0af81aca1c321240f84185909e229a0bfc185002605fa811c18b2045437e008808aa123189c84840b1817202c4296800d918e003286ec0470195436e05282dca1b3017484250d78dbe1e8286ac0710231434e339901e83f713d406e81faa1a31b6c38dc047049d1c5e38b871b0d6d433e39486b6a19b01b47f34835906a231429650cb80da4092864c8c710cd431e36c85409e73075479c505d83aa07e22f0c5230c45164e2f0905d0b25431635787a2a1871e0c3d150c18142032a85fc1d503dd42f63d885f6a177183431081d08a7f012429f4fb18a923ec2079c0f3004942e610690b781f603f401247ed80c61fb285ac853203d42ce1f785f6a1631b847c950ada15a1792857c5e3215b1c3c855c8f9203d42a627581dd1fd1158e294867b0ac6178a853c0490a81033e05080cea14b19f40b187930bc919ae33585a6a147016404550a18116427e00c817aa13b18144688560a137078c1065099803a05ea84bc80310b942562a485aca127010c29f41a38b0219c20cec1a30339424629485e30b1a417646b88e68abb19ec294855d0bc540ae2938584a04f066c01250138ab639323d4c20503c6142a3d2c7a90d561e92805cf331f160efa7fcc19b02ad3fde37e827a9fe721847994fcd9fb20f827e3c6d30a8106ae7fc81aa9f73013c370824e9f6315fc2d54f898cf23f3a7c1d0191eff01342a04f77831640ba7b8c841205d3dbe42088fb1f9d3d760478f45807e010c2c24d0b8346339e02f8622995714e480c419d833a00924a3c7971fe524fe3628f828d2719fc7fb40938d26024a49cc67f2025132610f84c8926f1ebc82e49358d26402a499c6852055008e114802292571b9c7dc491b85ee246a346c68d204d08d63668234925308947b74927844e3e22491c2271f61247610e8fcc922b1b147e34911850a32aa483c41d1a1522a611088a892070a2467348ff843e3dda47ac21f1efd23ce1138f709177086c7ae4257843a095a3f6c2251e890f9611083e487c308841f043df84420f7a1f1c22107c50f7611083dc84b7087412d425f843a097a12cc21d04b10b1610f82c48583087c16042c7843e0b1a161c21f05850b2610f82c88a5b1474296452f8a3a14ba298c51d0a6108ce10d82328473086c11c45ad8d1e16b22f2c5cf0bc917862e785e08bcf173c2f341fb8d2607ea348c6910fd916c634785b08b571a3c2d545af8d1e16ba11bc21b046d08c610d8230912f22ec44b483191fe20c2427c8ff109d20464998810917f24e445f485f9272217a478c9391229235e49488d6905f24a4417477f926a1dfa46ac93f11a9224e49f88929017251c405414b928e052a451c947114522be457892691df22bc48848c7915e231a2a6c8f50a99209e47a8826902b23d440a48ad924622b241cc92310711a9649b86a4900724dc40148c9926e2472455c9371155209649b88248eff24ac3bf46a592061a9241ac9070d4919564798654901723c432a460591de18122a6c8c90a99052e41a814a801b202c006508f8dd2097610e825c9fd3063c0fcc69303f13f3e317901e8893106c3c2815308920fda299c6350d0e14ca7dfc195040d3cee3498f3a9f371a5c7f44f8d80723e6a7b1c21f1f9d333e1138fbe929f08947c64789844e333a2fcc2291ec514f6113894e849f088c127424d84460932290c5210a79150e29085428bef17643c441578bb6055a124c2230491092e111824a848f088c1234279844a09e213dc22504f50b6611382d884ef089413b4275844a09d2139c22504e517ce2ea85f88b0b17542f945578baa17da292c5250b0914fe290853e8a8314842a045238a46155a170c22705c10b6e11382da85bf089c16f42dd844e0b722dec6950b790fe611483f887f708a41fd43f784520fda1f9c22907e50fd611483f49e6b08a479a420b8d2e082a102c69704093d0634b8f40840f1a5c10342098d2e0822823c503208d3f461138fd0853f089414f4f67861e3d9a7a3c6971e8d42360c981d0841b1a5c106508b8a9e188a844c019030140960c58fe78c5e1a340d890251fcd421e0f08024a10b00f40445083827e0242840c8a510a9078634b81e09f3b15ac31148c18e7a3e74460507f8d0a076c25a81ee91c7238c49f883f03512a2e3c9907e951323a44a148cd95121fc4545455d919a157283fc685098a3fda83ed015035141ee16b874aa0f31a4c0c481f8a02f19fc0b09016a053088c81450778ad20242467c935119d403681281a890b7216c806851aa0d341a428d485191762142447c933111d41d64258841035141ce7d38622a0e30ea41298e128bc7173c2f1506f817207c2836c67f20d705847fd5069909222ca833c8d9105107b634181ec9fef059c7fb506582ce07ba403c00d11ea201a831c1890359418603681b0a0bf05640f74f398d2613e479c50098d2613d479c48e991fe23a2419c8bb106520b6420882c91b3251c46c41b3844e40220d4c1b30bfe06a282ec4f71299416e44c88b08c8b194c32281eea0b3210445a46998cf21a342bf9055105220bc4a3892911b223f42d685fb0d31415e2ff85fd088518a62e7862902ce1e4433f85e48a67175429950558172)) (q (ReplayFast.packedGroup 6 0xd6454e4a5786860b0c16086a1000e026c12d8b7f07262fd24bcc21b0c2e186430d8609046a08c42068c35006e30fc2d28f55174104868c282e307fa1a5434b8121078a31bc42e8873235e25e41b08f371ec6293c5c283cd020d293e34b8a4f14ae13cc50b51af85c646d479b8b5b065a3082637c21b05c608d41188233005a00dc36086cb0d8e46dc5d6832d16d22c8c5a791ab16e1298e5318a1b09ce29a25d6cb47175a31fc63791ab8bde1b4a778d1a917f504868c2898107fa3bc48d7812116b60cb461089798fc63042090c2e30242035c526835f12f20dec8d5832d16ad46ae8d58725180525e61e883cf12f1048634a869723661da419f8b8d02420e0408351b798ea0cb45b551b598b60cb45b151b385c61cdc39291b306860dec1c091aaa3671a5434b83d1020e46c63f18b84a35f0b8c34a869716de309463b8c5d065a1b0423d8c7d04661c9442e887305860d0c1af8b8f235b04840834ef1a30a0b8c1fe876d16de309462e832d08f631f439286c70466217443982c31de20d7c602829f171d46ae8d58b8d170a2de4363847b1de23f0c11951ab813629341628c0310ee1b1c4308232a33b1a5c28b919c92f3294c4bc51a98dde096a54dd1770a1d2a4e34b8a9293131a5434b8a271536037c4c45185930246145aa51a78a1a2f8a8d2c0a10205468e34b91a1842a2ec28c2c697230a2ec28cfc69704262ec28cecbb117c614348cdc45b042546662ac91978b0e17328cac6950e621bf43b146f18d2a1cc43788762923f1a5434b86ef0ea6247c46488051102096c1dc805100ae04340818b76a32704e44cc51918a1e2d928c7c6970876144252fc4f914bd463634b918b8392084a4c0c425130210b45b887e116c545de331866122ed434e31290d2a313105c250517787ce1282529c6950d2e285c06f8a5294cb1a5434b8a1b01be29924c0d18722ed25fe4c087f112fd461e34b9185827208528c1c25b23031c2c8bfc8ef10e145f602c8102a2f71a5c109437f8c2e186430d86970c122d745b78b6506fe143a8bbcb5106660cbc8bb51798dfa253a8bbcbc1179a10b43f28bd0a2eb1c9c1fe82e30d2e456c04c810d058a085443b886122e245ce2128bb0a2e300cc118516f9f860b128b6c697021a08545e751698d2a1a5c8b4516b86861a5434b834706a630945c79169814e018c08551679866302c1b08c3ca2cb18ec31f808e836b06d487f5163814e0e1416e5161805a3cca667c72b062a333a8afcf5f0e7945763739158a2b702648a951598d82444c8abc0331e6545562b78f6aa2a71c9c1a583b91ee60b127bdc0571ef53f261c682dc9ef71ba41a783b91ef6096a34dc69b1f91205e46388169ea71e141fb46d38aea1b4c021854283db17947a981ec8b27189c2c951518d9e1b5c3e648538bf6180c80f885303f1453e31c808502ea07428a6cd5f1cfa0c24782514b80861b4c2ba85409cc70c6402380d299a7005400f80ca9987330c1468287052232fa661ccc3051e0a0c6694cc39cc6330a8a4ce89060a359a8a3c73121b545168a28e931ae20bec7815145a28a358c17c8d3ca28b0c1417f8e8299ab4514147828319a9451675e828119f1450e01f808e9c8b380470a82831c8944f68a1913d1aaa0bc469d513d85ee44f28a1cd731d2a0bbc7765141a2820bcc1828e78a283356c1768d3e9de30d641614d7985060a1c73e4d57a282355c77882f31af1355e17a830b1aad450678e8ee705ee35b289fc6db049542b631290ac8d2712b4349411b8172046a3c8c6df049118a63c88628a27b0c2473950e1a1c2215289dc83f109207aa855c849215518a63148167227323ac44b8412a26f0bc46e44e638512398a89ac2a9048d44ce13f8a468fdb1b6c1244647808a060a0fac6fd0fd907ae0f5864703e944c602480a1019944be487870aa25b44ac2e6400d801a14ba895c5b90ef144a602585f2a24f012c0278584a24b131c0f8464b8c9616aa891c78522431b5c3d1511fa03217c4026817aa23b0b2c19c511b9fc609ea7f2c6351fc944661a78e1aa22f011402485849eaf3c9c2ad8f2284131b3c15d40f19ff2082c104819f1ead03ae07580f1004943c602390f0a22b028408251138e1644464778866a003078c104440b8c1e187c2be43ff88160ffc20284011c05102e6df8e4108163802257c4af20013fe60ef819b040d02d60ef8ff8816302d4058500b8d82402a887c70b00ee443640a890e9fe70efc3638ff31109442e01e80cca21315fc2d74df582ce37d27fdc1631ff5441e1658498a04f067c81350e98172345281bc68f206d42763478549213941ae4688604a04719fc0c5906a9fe3058c811489f9fe2227a2c9c67b0a52164a1ffcdc107fe36da7fdc67d1ff510462f290e908212a7654e87f5153d44068809109220e3b6c1828d50a2130b9417d82f91aa9441e17682ef1abd44068808e7d1a720bcc7385101a20234dc17f8e72a20b0b9417e82f91dd9440e17682f11e09440617482e71a7543fe0a681a4a113003c84450fd8dbe093a549d0fb152613ec2788a2e952728942798a92a1f713a427684f9144d13a627a84e909ee28e2045c5c5011543e60268f92a1ef01bc7f345778cf617922b3c5770ace188a37ac6f50de6188a87ac6730bc943ce312862b0c4e2732878c6db21e1228645088eaa1e30ccc12741ad8316) (ReplayFast.packedGroup 6 0x1a5c1308a1b013a0c8405285a5101629941db868b020e040c1c480591682144c59f468b87fa4614090826114360b8c04e83210b4a202c53283b70d2e1a2c1658a5f15962b9c2898a9b95362f02565cb3f0a262b9a52fcacb14be3ef42064ae78d2e2a741c1850d17662b5622d8216953b1a5c5e28a9b1681297e3a683a30d2e09443778259073e10ec286468b85c64614090826107fa286c04e83210b4a202c34b8a5f14ca1a2c565840d10ba3e144bc8a9c881b086c11a82310466103401b86c1132b1b1c4ca4acb98b62e1436389791f7a08ca54ecb751537072410b468b85c604841fe918504c2286c04e83210b4a202c52f86970d160edc1dc8b7917f6144c5298a5717f9297e34b8b25167e0edc1dc851314a62d0452bc4590a211a2e1719185024209841fe8a1b013a0c842d2880b076e0ee48c2812104c2027419085a510161a2c1508a528d172e14289868a90170d0c1a88357101628ce8d88b8c90171a5434b810722d2047459845a58b4a0d0c1a8835706aa1a2e34b868b16f22e1c376c44d0a211a2e34a8697020e047c8b48bb28b4b0ff417180a5143629941fe802d046221747c286950d2e0edc1dc81130a322e140838103070a014477845758d2a1a2a04ec3fd230a04841308a1b0746260417183390aea21744328f8510e6232446285a5013a202c37648d38e4e0b12405c06b0c2e182434ec7710af90276171869d00761b3439b8a1b1016156452b809c90170b8c376ca330772043434a85a10b991a2e1dc810d0b99027e08e917c813b1a742ac852f0a5a173c33d8a3314be1c9c7b182c3058a027c04e868b0b22234c46c880b0faa1d543a986ed0b59297e59a857b18391a7634e8727183116962ba83fd0092169436c85410ab2295c52f457587fa08c42ba823294bf28cc36c80490b4a150452f872710ba21cc1628095019a299608683b894bf15b460e4a578d821b9c889823294871b9c3854a338d2a1a5c1a1834b06a20d5c50ccbf316fa1a7e03180a102151a7634a86971832314c1a58f63058a3cdc5c48095000e318c8d48bff00c60e3c08545758d961b04366869f0d3a1ae41fe802700060014016803714320d2c1628877111e15d46298ba918e6108c622848107c515d62d285410aea3d5463d914b169515d659385751755286e10d82e3110a22044308873046a08c41198003005a00dc35c869d0d821b2c3638995064228641a582c4943330645ce8c290b4a17bc87c4995975a31d2130c121230a0b8c130497b84622654119426196c60ff4130897a933b0d0c1a8835716ae45a45a64261932a08c442f88830a320edc1a18260932b1b2c5b886c116d61b345b4802d006e2c8c8d58b4e84c31a5434b83b704c20efa4bdcb6307fa1a5434b823310be220c28c83b7077e0d0c130c357021a041c5a6412184c2048418a831316c61f8c5b6497980ae0da48d4495587a2041a090c261078a0482196c32d06fa0ddc5bc432d970e0de45fe412184c204843bf8b67189e0cb43f5c7e318cd1dfe34b8a9b0a210986090918513020b8c1fe86950d2e2d746188c3304c20ce4605897910ba3e14439874f0ece30f47b18b7f0142042c031805117ea0d748d4474f8e9e30f41c8839517ea29345bf474f86861c9c7b182c516fe001c1c783dfa3522fd2130c12118662d748c282e307fa0c8461d86c7046621747c2826106860e241c1838b16fe2fd461e8057235109861fe8c3b0d8e08cc42e888b18661a5c288850f087611dc2498c2d11520f7c5d0877d085e30fa090c6630cc2134c090849f093a0b2c1f382610e9e1dfc27d84e315a51dfe3a78697146a1394518474f8d2e13dc27a84dd1481098634b82610e9e28ac2708a288e9f13e4135c4df1555098634b8a97144a139c54a4121a30a0ff40908261062631bc42e8f8504d611fc1a1836f06e62d5c5a6865580ae095a23fc47f0caa1d3c54f84e315c91d3e32a847f09ce13ec54c465588fe1a5c51c8a270b53139451b447f8d2e11fc2d484f109b628a22d4c47f0d2e28ac26b8a4088ff13cc26c847d89de2aaa135c69709d209ac87d8a2b07f713ac54f426b88760f041358a1a84c304848c282e307fa2d74618832118761b1c119885d1f0a295c1308bf504c610f4616841b14bd09ae34b84ed09d611fa131c34304b2095c3778057187a0e345bf426198620b8c1fe832118761b1c119885d1f0a295c1a18867101a232410d86950d2e0e1c1c28c3d16fe098c135826107f611f42d48a4309da28ca2d4c69509e613ac56a447d8b5211f427984eb01be464c5dd447d964230c4171869708fa28d423fc4d5148111f623f847908fa1c8c345869709da1fac3a789550d4a1cf434087e50efe19521fdc69707f61fa451c43fb977604e41fd80df132a13e44ce43fb8d2a2b9c27c8aca84d709ac1fd8a6512f604e45dd43fb986211e42238c2c84d71c8c34b827914361b943a984ed09e62862131cc3b186200641358263143611e461683fb0f0a297e3f28c3e94371a5c50d8a5f14d1295e05282e10a7a1ab43598c3d14ae2fd48b48b7f06d6293c54e801904ce0fec5498c2d08f22a7a54ec45904f5295e34a86970dde0d9c12d805100ae042c5bf4121a30a260417183fd0d2a04845ae8c310672302c23d897910ba219c7c2887311de3cdc61e87650e5230e43608a5719961d8c5fa86e50e12))) (q (q (ReplayFast.packedGroup 6 0x1a5c1dc834306aa143c633412185c61a5c18f8121046630941dc834306aa143c60a423387721a5434b83430a1e332c60a834d17e5048634b899c823f0ff4171809d22e2217c441811f02420d1c7ed4121815e08ac1d182bd06760264171917110be220c09091530d2a31a41dc8343068a332c5fe41218d2e2a6a08fc09d01320ff4171917110be220c42e88731f0a132c34b850f0a1a0d0c21d9175058a1a8412c83b9021a45b410a83911765027617183fd0d2e461404e84cb0242047c1948335063a08cc42e8f8510e6095c32a8261168e3084633809f0a1e2e345268f6318060e4463e465598161954619426185c60cd4119885f1106219c406885d10e60c7434582610e4a0b1404d80950d8e0ee439e810d0b0e0334007803d15962c92130c6971431095e1fe823310be220c34b825704c2265450cc3b9133b043410a8bb6932b0ff4119885d10e6265404f8b471faa105459c4995933a2e347ea8415170108ce10d8235046208cc01b86c10d9626524ceca9d1f5a1c9424184151895098659b8c3b1816027c363872516fe08cc7e18a9c84af1a2c59b8c0b013e0d7c5bf411f85c62c8c50c8b5d12f6217c441825716b609844ce811f16dd0986171869704c1095e5ae82e30c2e186430d86970c12095a565c6950d2e02540018103046204347eb4a1985c61a5434b831118de0cac5ad885d16da21cc392869f153a2d3450c8059024e0b1404a8102953b0d7c04d82c48d3f0e8c17186170c32186c34b86091595048604e84cb230a0b8c1fe86170c32186c34b8609005a08c442e887302421a7c5ae831116b62a74565cb6506fe143c7b1837d16992a7634f809d02422d741958b6d06222d6c8c282e3153a0d7c50c8b4c953b0ff4016823110ba21cc7ea841516bd286634a869706860d641b0810716ae2dbc1e691788d3f04841fe918505c600b4118885d10e63e1404e84cb0d2a1a5c1948335063a30ec6058655186628641af834306b22dfc34f8bf494330ff4016823110ba21cc7ea84151859195634b874f0a1d04861fe918505c600b4118885f110621747c2809d09961a5c0908655066a1a2c50c8a9d0a1e0ee434a8697021a044c10a8b7501420e541c78103179e2ecc02891a8953b1a5c1dc8a9b821a08545e24a1987fa00b4118885f110621744398a190d2e043410a8bcd176e3f5420a8bbe94670b8c50cc51707691a2e34a86970686143c345834706a60d3450c49818d2e139427184d714711a2e1a186950d2e30541a48345170e1a7c5fe465585c6185c30c861b0d2e18245ad825784ae0ee41a183472321095e34b825682430b8c34b831d02422dbc4ce82618772095e086821516a1048608f865516d60ee43788113071a2d3208fc697068646542878b57069a2d9a04ec98102420e8c04e811f06821d9c5b7411f93024614090809d04c20ff4171802d046221747c2887310be220c08f86950d2e0c8412b83430d160434089810714651a2e1718121013a09841fe9185005a08c442e8f8510be220c4c08873023e095c1a1806b07461a5434b868b0e6246543b186f10dca0aec1df8a1b14be144421d8a650a322fea532c05504b9297e28c8c4e94371a5c27284e3143d1a2e1718121013a09841fe9185005a08c442e8f8510be220c4c08873023e095c1a18c5d077e1a5c2898bcf18d216968cd851084af0ee434a8697021a044c12b8107071a0e2462e8f9f18d1095e7bc8b84823f0e8c10d82e306720cdc08f85a50d161d9c34b8c5d180a015412b825b08761a84161847708f61434634468b8d2a1a5c34580a100c6040c085810d07260e3c1da8c5d0a2631a2345c6970ece317450d8b8e8b4b1a546088c250eca30744818bf319960e441c98c1516fa144c08983b4823f1a5434b83430d160284085810700c6047c5d98345176d098604e8121074646144c083fd04c20ce42d283368d170d0c34a868b1996297c5be834516f1297e1a4834f17e51a2e6128349171d16963b38c2518ba2d242d282e3013e2e3c5268c05007a1a5c3458c770d8208cc42e887314373eb423b848108f6313463484550a191a2e02e82a5081b15ec046409f8d2a1a5c050809e84c30274090918505c60ff4130832116de2c8c3b28b6b0d8208cc42e8f85081a195632a8b57070e465232ac6950d2e1ba412d805100ae2d34053838d0215103634a86970686332c5ab834f169a029c32a4261813a04841d1918513020b8c1fe8341014a103442e885f1f0a222c441826106861a2c50d8b4910162e3c1a78353180a31a434b86ec94370d0c05286950d2e465450d8b31069e2c94083811f1655286e1a1853d0e621a543b186e5232a202c50d8a538fc6300a50dc47706860ff41a7834d170e124c5c0918f04ba00241ee480b8d2a1a5c32a468b86861a5434b8c5d167e46545fd834f170a195602c810a881b08cc20686c718b509861718a6504c116960988bce84c30b8c1db82e307fa1a5434b82610b4a195462d8c5d189e1b1c39891950ec614441198bfb0dca10ec42e8f8504b1195634b8695020e0b8c1fe840d10ba2a747c2850f0a220b4c21d8655232a1d8c3728459077209645298b788cab1a5c56a8bce8b4b098417183fd0d2e0b2c2d2840d10ba2b9c54e8f85071214341c58b8f087619522d2cc5d0716313a130c6970a262a6c59f409d8242461417183fd0d2a) (ReplayFast.packedGroup 6 0x1e2634b850f0f122f141a98b74876b001404e80af0caa0cdc593812105c60ff434b8b21076a0b44119850f17892ce659c826184c20d541ef426184c230ca59ccb8f18d20d4c61e4b2782421954002809d015e0b8c1fe834307820cdc16683b516431a5c565c46504250ed634a869717622eec8b8885f11060ed40868115159645f45904b23949e2f122bac575024215d45918b0908ce1fbc5834b238aea1fc423387fb16152b9e5208a678fe228f22bac0050cc619842ba8a4f14ce287c24e83d114d22a7634b8a9d145f139c27084db145d2a7634b8a9d159a136451a4a9d8d2e135426f8a3895370014534ca5f1865299e2ba8a638d2e466a527c6970429287e33186610d2e143428882cb094115d60028bc1104a12fc2ba4825800a2f0434b84590a2a14645e28bbb0782144232ac0050cc6198434b8655104a105c250849d061e0b2c288845b042627865e08519177525565e08bbb0a262f1248fc01b0d6d209611d81208cab08ec09080050476195441286970aea12a4443d19b1781209632a823b023e001434b850d189e12a42ba46558476107653387f914d1047e34b8a630d2e025450e84f314e5025634b8094800b1094002409589b2136c50f4005800a0254265809d0d2e047c5ed841d17c6143c1ca834307122fb48ba8bd6883b02542658005023e2f6c8ce84cb012a001408f8bdb083a0d0c04e81210caa2f5c8ba8bed072611645e9841517ba120c21e8ac88cab0d0c1718697063e0b341c2838d17d22f4c5f687230dde0edc48f8885100a0964275c4f909da28da20ed19d04660d1c1aa834d17ae2fb48ca8bd284671a5c54c8a2909e62aaa08fc6950d2e047c5f18233020e0f340908981149d08ce34b83c32341047e34b837d0a1d001604a8425000a2ec434b81430429001604e8095084a2ddc04b84cb05c60ff434b8bdb023e2b2c1198001000a00c45cb919d086a10741da8bef17ba2214440877d111e20941f083e301ce10ec27591a68aeb1fcc4f042638fe629fa090ca730fe229ba08fc11f012a1a5c597918b1761047e04a84cb013a0b8c090810f023e2054443842517b608cc8ce83b484671a5c1a183530a1e2f8a090c095084a2dda08fc06b012a0274057869700a6043c03a81a7042605145d8823b12fd025604e80af05c60ff4115803322e2219440a809504c6047c090833b0e6e08cc32a8b7e8243047c131809507fa0b8c04e917110ca205441080330d2a1a5c090809907a208545ba8053021e01dc8cc80be82430b8c34a8b7d012e014c08780bf00ee161c2ac83d10b99047e131809507fa0b8c04e917110ba21cc7c286950d2e047c1958a9b02422fcc1e8810706860e041c58c2482430b8c34a8697013225541a18381058a1c943938c7c823f098c1fe82e3013a45c442f88830456132c057833b0aea047c0904a9b8d2a1a5c1bc89548aeb1a5c5dd82d5825a0852131c09507fa0b8c04e917110ca205442e88251f0a00cc11584cb06220b542ba8263187a0e2c5fa865516fe28ce1c291688cab1a5c029810f00ea069c1098bba871701548d442638d2e098c619838b0a1d098e2ba806b0caa0e341c38b7f17ea025c029810f01ce098c27c84df132b13ac5724655949e1bc48ca82ba8aeb1a5434b83430a1e30cc27483df187a1cc43b191950dca29945fa43df86860dac1b38b7f22d22fd216ac09507fa0b8c04e917110be220c2658697022a28cc1a1850f06860efc4c0826118d214f43789195014e31945fe8f7b170d09861a1835706a22e1c8b48bfc812b0ff4171809d22e2217c441822b099602bc34a86970caa1cdc4ca8a9b04c20cec1ef82d5012a025c2ba8a9d077115d634b83430a1e202c29e8b8706aa2e3a1efc85f11060f7c590857514662b9c5a04b218d2e043410a8b2a95cf0d0c1aa853d169128ce42f888305c60ee22bac2e30d2e143c1a183b887bf1a5c05382cd164a2b2c287857516810b5604e80af0456195439b803307fa0b8c8b888651042132c4ca8a9b0676098442f88830d2e0f7c05382cd0a1e2b9c2c3858b15962c842ba8c630ade0b522bac35314650b562658697059a143c171857506a6318c8a582d49643029c5c4914b0ade0b52565c69715952b9e34b80bf15970434088821516e90f7e1fe917110ca208401986950d2e0f7c05f8a9d821a044410a917d16e90f7e1fe917110be220c2c5858707be15642bd856f18da45748ac8c710dd214f41c38bfe87bf1a5434b85750b9a0d0c08681290a1e14f41df8981170e0d5c6344261813a00cc1fe82e322e2219441086550996265454d885d1f0a1a5430b86190c36182459b8c0b07be09842c3858b186a15bc2e6813f17750b5634a801105aa0b342a086a70ec61de2130c69704c202fa1efc095000e025c5bf880b06860e341c283df18792a6e1888b350d162eda4cac73705c645c442e8873045602bc34b82bd0e4a026419d82c5058e0d0c28789951302286627784f1148126561a18b41132a2e1c526836317fa31a414e805d133b1bf413b49958d2a1a5c09381068cab08cc32a8c3b168e2f34345c697027a085232ac2330d2e0cac59b918b177509860868215177508ce1fe82e3013a45c442f88830456132c05786970746047c090833b0466043412bc215179908ce42f888305c608cc63e83b90d2e0d0c287919518ce0d34601423385c6)) (q (ReplayFast.packedGroup 6 0x202c4c08b5d066a30ec3ef880b16ba0c746058335187610945ed8095000a0b8c1fe8927187e0e3c1c8843516fe30f45d088bb1ec52606277842509961a5c2868005143228944c048bb90ee218445d4a25800a09fc40584cb0d2e14342268b570fbe0cd46014a1989de202c2128b55066a2fa43ef84ef084a132c34b850d13020012405c42509961a5c28680051016260622689269017109426586970a1a10ec17183fd084e1054226845b042626045ed8ba1185a00cc365880a9303001417183fd176200cc365827f04722fdc5cc885d0efa052444583e0924f10a45f78c3f04fe301a48dc6c5123522a63be814907c113be277842517c513be04a8343000a09f417183fd084e10542148ba7188631ac01b877d02921b2c11c885d10e6222c1f0843b09de30cc146827f051631945fe8b41104b1bdc287c05d04f113be17186170c32186c304831106520cac60a8b6518ce0264274c7250589025604a84cb000a0b8c1fe8425084e10542148a9b0d2e143c274843b09de2f8c6358ba718861b2c01b880b8efa05247e6823889df1a5c1ee84ef09f613c451b44ef8d2e29042778ae489d31a5c287880b09d22a4c1ee8ad2901709f45f18c6b174e310c36580370efa052411c885d11160f841298bfd062a09cc4938c6900c630541b18b868eff0a4459746f1a2f62eea32ac51517890fee5d98bb105022caa1a9c69707ba195450c8232862b1bf413a426b882e127204ac095062a09ac5c28c310efe313c1fd83530de11fae031827287f700143318661189e0d4c1fd849d093e0b4420b8a33101626221a9c34d068e2fec5198c10812b001413e87eb06a61dfc04a8981115220944a786f70dfa04a450d851304660d548b54a1b96820a4463248a99436305452f83451151286e289834d046520963318661093e2fcc4128bfc930302541a980051466029c4058a1b1311209623d86558caa0f764c083dc8cab1a5c1198a3707bf13ec5724095862a0d4c3bf8c330d2a209428a88a907be025460543df862a001450d83df0caa30f23bfc315000a1a5c287877f05a228cc4058a1b131726245fa8b3705022f6a4c4c98904fe0a14597498996620a2c5e94353862a09ac1a9877f0d2e144418a826b16fe00142268b79143609fc5bb47eb862a09ac34a8697020e0d4c2888ad516e919be4d387f113450d4e5bf8b870a260d4c119834d167246545bc42338d2e2aac119888d14490d4e5c386630cc22df424f834704650c5613586970d2a0f440838a4f16e909ae3f5866f04d6313c1a986630cc20c5424f83d10d2a1a5c4c484ab14522a9406f898a8fd719bc1358c4f06a61a5418a8c1506c60d6c6348bfd19961faa18ac315189d1396391873c862b0c543f5426b8cde09ac34b8a2b09ca13c427d84f7146e22345184a2b8d2e28ac520898109ba223451a4a2b8d2a138c0728afe84d719bc34b8b47111a2894515826b152d289654a8a2909c2289254ac4e709f22a525a3c23307bb1a5c1ee8a9f09ce289a1eec69709b2136c51543538cde198c3308b49093e0d4c1ee8b4718650f763378b4906a6198c330849f07ba2d1e37883fb8d2e2a4c51583fb152d0f763378005189e0f745fe827f17c610b45a343dd8cde2d2460a8c4f000a0b8c5a78c691ec621dc44783dd168f1f8463543dd84fa0ff42168be3085e106c146828b174e310c5a38149090210ec1ee4b4f989e001434a86551996319c3f2842d18d50d4e5a78353069230525a7cc3306be302a5a4c66f01ae001450d865516722a6e45487ff14a71fcc55746f188ba22343788c3318621454119488d8cc6198480846f18de22aac3f78aa88de3145c52f466f800a1a5c288850f0efe10ec23b83e7089a286c33786f114a62a6c4468bf5180a14641ab88a8911b22341a7851911532a9c3f88aaa911b015c1fe8c2d187a0ed41b486ef085e097c5d0886b111a22a254dcbe1186209fc5fd4a538efe1a5c2888a1b08b6143c1f3847708760b8c1fe8315142e2d2421782131536316c6208ba511763f64454466f8aea0c543378b490506294c62b4b4b80ba09da5a4cbe10fc62fa25a3c27504e61bdc02e8b44964f01741394b2397821f845e84a9b8fc62f3250dc31b1435294e3f18c7494971bdc13b4a17942e31843ef8c5a9437286c62d87df085a318250dc42d142f1f8c3f08c7e904b1f8c61d43b5876a30c23c4cc570fc231ea337ca5317f5195632a83390de246542ba46558d2a1d9466585758aea19545e9828d18011956143827f17cd15d65ed8c3905062fd21dac7e1187d098608883be8243014c03b409d8cde1a4204ac35922ce332c5fa4005800a02740578655024202541da83c1066e0984165845915390ed604a80050cc619841da84d321da047a1dac0950caa0b8c1fe82610786293c5e28bb106fa0dc41bb8b75176e29345d94261812a15d432a8005013a02bc34b833705960984222850c84c32a6c0904095824215d432a8005013a02bc1fe8261066e1e241da8a690d2e286c04a8a1709be292a1dacb2107691e2634b84930a1d0ed6412812084c3048400282610efe0ed41e68a4f10490ed63318661000a127c08f83d11645098613083d1149d098618a8005179a1f8c5e0412182420f3c59381210aea1954002809d015e0d0419b83b516422eec3c483e709262f14130834d06a62f3c5d981f516e9) (ReplayFast.packedGroup 6 0x1a2c24f849d146610643a78b5117622f045ca8bc5060a25523a7c419000a1a5c56a8a4f164204ac3a7892316ba30c45d08a8d12ab07a44ea49238a2626245b18a8d148d1d3e30b86190c3618245b28be317fa30cc54691328d170cb43a74389865a02543318661084a105c24e83890d161d3e2778bc5149e04ac53443898d2e2e1c5ba919b09dd0cb604a83fd0d2e0cb42128417085610b41c48b4d16ea2e145c08b731722084c01881e902921df40d3845b02d2143441b847711160f8a1c4c32d082e109433186610d2e1a2c288850d07121282345c425085a1a5c22d821316450cb604a86950d2e1d3c1968bb116ee04ac1be8106865b02543a784d3000a1a5c4aa8b4d16ea1a2c5928923078e291c140832d0dda2de21e3c69708b2119428883c7042d248e182830905de2e145c68b7d0916248a4aac0950e9e1a5434b837d020e04ac4aa8b508e9f00141fe8697154a1d3c5a88b4d16ba2d545648b470a2214344bd834307120e5423b885d16b62dbc439872705851d3e0028aa5160e00cc4ca8bbb16fe2b5459b874f04fa28941408bf5071e2d262268a638dee09d23a7c00507fa1a5c523823108b221742888f8510e60e243a78c0a932b001434b899516ea298c5658a46966b1df41f14a63851a0a2c13f8b8b164a298c5bc499589a62cd41458b47132a0ed45954b478d2e2b545648989071e144259ac033000a0ff434b8a470462116442e85110a1a3e14439834307120e541c7847711fe2edc5f98c2515aa0e2c59a4b078d2e2ec45bb8bdb15921444286834307120e541c7847717ae2fb45e988ff10ee201456a8b2f13120e2a56ac6970392049410b4ac9800a1a5c226845908b6291c10b812513112a965648a8d15aa2ddc5ed830305d22fa45528bd695ab0c2417d82ef18762dfc5528c0a95932d345ae8b5505f20bf41728b6316da2d6c552c72b0712122c16d4a9d951a2d745b182f916a92a365468bdb05fe2f82549c2fb148d025653e8094951b0bec1828c3094fb1a5c533c21308d2221a531c44d1049297e3fc8a7c94771ffc1314a1b8daa0ac4020824a904b0a94412498393060c241828c5a93cb2054432498397c20c2c5f4409596a202544aa898293ab275426f89e492ab18643048a1b147610942148bb106122f344aa8886947712f45e04a1b8d2e26145e08515178a0f2c28889e188ba221a4c2c3fd0d2e1094213841508522ec45ca8bbf17a200cc365823902921df442e888b07c20f8c21d847709aa28ea4c1cb5107fa1a5c5dd85190a2e2f045e28425084e10542148bb1172a2efc5e8803305f61b2c11c81490efa217444583e107c610ec23b850c923f0ba48ad409596a2025448f8bbb110e186430484290eee1f324aac7730f99247e088891f05f645ca48fc005130a1fe44c14095812a2f3c3b789e08cab1164277409597822d440028095060a0bfc1798bb117762edc1538654812b2f045a880050cae18244f08095054e3d845e3842b085a2e542f88bd103d2177c4f347898b162a3204acbc1000a0ff45d88095176e195413e917110ba3e144bc829b176519561ea83710ca902565d8803307fa198c3308697057a3d8c43b886122e208e436086cb0d8e2f245e88bcd0ee625545dd841b09a62654250850c800b02541e28004859b0b3c16686b1123e09e23bfc77f168a0a2c5f3477f851a1dfa319c6fd04f10ed613e8bb104fe0a345d988251791095e2e280cc80372c2c3f88b06800b006c12b8b230f120ed431980050d2e10b450d845d0f8e1434632828d17c5286e216801b0f120ed431980050d2e286c22d8a3b8a1a2f1250dc27d08e626564ca844d178926565d9827f17611e265dd801b876a18cc34b801b132a30ca00dc3b50c660254002827d0cc2186434b8789044a45ec22d81c90a1a286c5a086f7051609e45f1801b00c6091420b842d0bee1adc167875b073928ae0e082128f130ed431986970f122656531850c8f1300145fe8285231a2d021f5c9610fe225721dac66104ae198c04a82cb09420fac1149177000a09f420b83370672461c1da87891776265450ccb2b05162ec24cac09f13291e2613e85750f12286451246b18d6209bc0124a2597b62cdc1478c389433467c145828d16891e2601e805d011209e4061904c876b198c3308257012a0b2c250841b082e106419b8339230e45dc002827d0c3618240e8809f076a26543c4828d17c21f845f749958eca22ec1cd89278dee09e245dc05d00b20e6a443c7fd0ffe1fcc58f463384ae0254331866109a643b426982570d2e13bc319845b04262552319c4ef0d2e18cc53384ef0c6613cc3f88ae08c67095c34b8a1115ca12d44434257812a132c12b83c51176249c27784a50cae1824213842908ba116c2f88981132a28445728b0513922c2c0ed863293031a5c4eb8a3b130226d24cac4f314062b7c4e1898182c22e52493ca6309dd22ee27786972336145c5dd480b81be2dd2277c697153a13bc275869f932a2902277ca9d0d2e28c4569837f89e62b22188c6190c36105422b4257899602541a183fd0d2e13bc286843b10160c44191832906560f0c1be837704ae1a7c8d186c706fe10a4614469f8d2e085434f8bb084af1a5c12b469f8d961a5c10a8bb706ff0b8c392837f006602648b7823886ff0e8c34f837f16ae2d3443b86ef00ae201412f480b89de)))) (q (q (q (ReplayFast.packedGroup 6 0x42fa0a5c5d30295147e28f854c84d71b741354655853a1bc20dac05b036919160528e628c37010489a46178c56429211ac21b0469182601a89148bdf08a448345ab8c4a19cc85745a58baa3eaa2a2c5490b5514560f18204895b15fc84a44958552092a1e3ccc3078e2444735828b19b91196115913d060e450220ec4950ce1106e2e58088878f330c6798e8305023ada1dac1db04650df631b858486e712b40ed81ee86a712dc0b3867f1fdd0cb66df84071b6d0b6e424893d0c8a1f9a16cc74d0e0a1de2135c5ef0a8508ce315893881cb029c3988fc8804300840028095119a039434b8233042a0ed2119c021000a025446680e5153a04e41da421d80921b642a240e58d2e039456589d4823f1d7c3ad86b681cb0014216811f01ca092a08fc609000a3d8432b842b0b0a10b404a88cd00421a5c023811f042611a410e8233174a31842ef8c528467001404a88cd04661fc42638a108467001404a88cd098e283a10ecb0516021fd4581411f97762f0417f8b5081cb1b6c50b402180420f2c002802101ca0dc408f8095119a293c5db8bc105e608ca08fc02104fa03941be837106ee0ff41e382a708c9039608f802106860ff4072827d05360a9c15a82b317fa2f8c6328b41043a00b4360898481cb1dd408f8005012a2334627802118ce0394183841d12f62f8a119cbb705ea0bb4119411f812a1a5416c8aff0d2e290408f802105b6269c527826a85b70f2c01042d9823e008416d84d30cc6198416c835309de127434b8095147a195c3048419083617c419684690fea28fa196c69706590d4e26980950c32186c34b86570c12115c22d8419083617c4196c21313010b662698021012a13cc196888d15c2117416c432d89f2134c34a86630cc213bc567849f06ea0dcc1e5899701be1fa45c742db86f60dbc3f48c2484d7202c1b98bb684672ec45a884591799047e01086630cc2134c15e849f0caa025400286190c362334277811f0466115c22e841704d60e8416d898917c2027c1778b6285b70bb417a82f317d22d543b9809f124509ae331866109a60af424f826b08f62b9457082d98fea2b8a135cbfb17c21454141876518ad08ce0028095119a0084331866109a60af424f865506f60de4119826b08f631741e587e90d2a1a5c5208aff01be269a135c6950d2e28dc56e80df0796266a119cb8505da0bd41798b77171a11645a640218cc61984010823309a6127c1a942338042001433186610c2e186430d86090466169424f8c15189e0bcc1768b6517c60a9c20e4233812a001446640e596ce09ac62740218b4a00140728021228e265404a8bc5179e2dd41b58232804303940028095119a1694331866105b212741f682db0e560b7401087690ee6255439582270c2e18647b386db0e061ada16dc005012a233420b898285b3001404a88cd06a60b6c5b38c4f0e5609ae1858c6681cb293c09b8005012a23342d283d301ca09ac7b3898312521cac44682dd002e09ca072c6950d2e04ac1e98a6d143a29cc52880e509f62e1a135c005012a23342d286630cc209f41ea8137027a262c13582d905b60044196498b93061dcc49145a58d2e16944c589e09307260c5b18b55060e2db24f0c095000a23344aa89d5885a2c8a4cac6950d2e46b24c5c005131604ec1ea498b8d2e295a481c0a521dd145628a8c1105e2316a28ac2ed060e30821fdc7350d6d0ed65dd8bc105f22ec214fc21d1205025604a8467110d025651d8515076a0254002829f026604dc1fd4989967e2f841408bfa853f28ec28a83b5053e00141ea897b149e2ecc5d882830eee2f224c2c9031f7a08da4bdc6630cc2109420b897a87f72ecc59583fb05120f745e4497b893a0dc4250492392462f4c5f38289165d248e4918b3105062d12491c281051e300228aca3b012a0ed4002829f12460f5409981370a2a2ec4595828f17921bdc4f082749247198c330837706de127c20a84a28de304cc86c44a780ba02221daca3b110e11a4378888708ba11a4253851522f60ed450c477f8efe28923a7c6ad05b9145614f8095000a198c3308425008e105c125849d09421aa4052838305b9129e04a8005110e28ec25383dd131611a404a871d026a0242253c6190c121f34216857486234444384429f8d2e0a7c188446597822dd45d98bb717620bb45264311862229f45e2441d883a319c7e88c1505da2f8c22cc047227d107617a8307182a2f8c05282df008e0cb6354824a8623145420e832d012a001434b8c4f062213bc1d68c3108b62f0409b8216883b107422c8bc4883b0cb404a869708b2313c20e8465042e04dc534441d800a291c253841c88b313bc22c811e8d17029416c43dd8daa0e26023824a865b0014267429f93c2143204ac0950d2e0a7c5338b7486231a5c1ee429f87120cb400286970d16116422d829f0e9e0c441eec3dd1446136454343dd89ce136c5104311800a0cb41c4868b08b2116c14f874f023e0f7434b83ad12460c44109895596a22ec41828bc0924728cc1bc8c0b16ba0bbc5ed474f8cc6198444683e7062228cc251429f8c2e186430d86970c122f145b28be315aa085c5a0812b053e2a4c619429f851e0a2c1408c6518660a7c5fe468b94fa1a2c20a8389065a198c3308b5117622f144c284ef06120bec2518bcd199e2eea345c389065a001433186610d2e) (ReplayFast.packedGroup 6 0x25b64b689ca925f177c7da892f0f292f0e307845111212ee609d80d0955b10142048e0e925b2f145e186228acb11cc72484790906388a040c777010112061918425049111ce23c84811c490b1e04c8725058d02066168aad1b7a384c2b2892d17721bdc36a872104f202042394bb98daa1bdc496872117762ee42288566925b1bdc5dd8bb90f7a1f1c3e58e3f112210ec223845d1c623e0420481490efa38dc1f086c90bbe24b22b2ce130dee2eec5dc8dbd185a2ab46ff80370aca1f1c3e58e3f0d96103c448843b088e1174718814907c2222c42e82390fc20b8c2688e3291233e9c13c80670c4515966de8dff1c261bdc6168aad0aca09e461f84728acb1bdc5dd8bb90876114422385651c6238dc4488e3f0da22b3a622c7fb161122463668149080a00dc2ef83e11122222c462885d1f1a14bc11c85590e761c843678e3a987f020439086d10d9e30fa616caad0c1a18843e28c4508a630b40e88472988b1ddc7094c439ebe08e2556c2b50546384a554caa9155a1ff45534aa98ffe1fec55447a98f521442620cc411c7a44646ca4c4198820d5c1b48e12988336341a88d88987f38fc3ef8e3a9877005c008808c987338cc13f8e168f77005c00880888de744f48a0830b05ea34da227c57b089e1f1437982b90e421aac3dd4c2d88a620920b5c14902d50f863be83e098531b2c2078037046d279601789e500ed0b1612d8007058930963189032984319d47e74c1d80b24452471c16311c6185a077c197041e03bc10248c382d6230c2984169829205a260cc54f0af9108e2118f34982b006400e810498231e4c6fa4c0b9f4e09e437b857c980f1e4c34949e593ca08d2602ca6904ea1bdc3bf4c039f02093436a857c902f029c170407b8d7e156c03d88170a5930061608f7504b12ffe51f833d048d2ff60208bf78daa09325fac5db0baa060a5f9c59906792a1e3c283f48d031a0405c90ab21cd10de21b8a8697df1afc14f852d117e21aa5e6c115196d2dd65e68b7486db094c1b647a38f4e0df43d14bed806207a405e4be9885a28925f3c425048d2f76146915697af162c04b80be97a7015c1a7825a979f017414b808e979b2f345e782f905f635ca5e7cbcd1aca0c148a64bcd860e0c2417e8d5e96eb2f345ba8d39061645325bac30116e92f367428d3f05fe3a525e3cfe30bc12f061e2811f0ef12eb60af80929757419c82a4ba9829e05ea5d3c5d50bb21e9a5d2c7c70da22a943904b99889a2e625d0c0290d76162c5cec55b0a592e661c7829504e52e5e03080650c46071c844863708e11a4e0ed86928e671ccc16e4b9182c2024a5c7c7f115a52e363ff87f116092e2e3f887ff15e12e261d990d496171ffc58549158f3618dc65544d989b22452312c62521e9178e3db90b288ab189c2f1407d823a01f2040c63d0101035622a8383092603547d982e0970f413c75d42cd844a0b320f6c67f03d90b6e34282da9703062c824493f843e24fa5bfc5990ef12df62c0873496f31e143d34b77867a28fc19b4b75860634ea4bec97d00de29d25b9c6d70f4d14e687e8539049d2dc62ed85d907ed2c2e3f88b0a96df18dc2fa4b6d80e640925b5c60f08ad04661d48118918720e44614b6984da0e622c2c53b0b092d9e2a9870296cb22fc485456180e215825b1c675203d2d7e35b8f59205923f647e905296bb1d341cd4b5b878644725abc5530c452d562809002969f05842f24b4d8db23e4a3faca6f0fea29ca5a3c2f11c452d16025818284d7266c0a2404d809a09aa2a1c6e10a8521c64578870944714045114b2b87862caa590d05f0be1136627384d887cf0f9c590438b850a0e2a47ec8d111f92d063a483d10681157e2a4855e966f018c13c4995932a00924a6c18f09ea2532598d081090d2cbe02c802496570b2c19b4b258b3614fa2f9c683017607c229cc5390be52c8e05b81f096431404583410180c60402583c4cb220d0b5e35b873f0b020b5c39a45b58b6a188a571c2cb06750dfe27c837e95bb1ee484545218db2148256ac4e709be2b62434c29f00aa21a2567c5670e412b2e2dc81449593011c5124aa58d4e431254acfe304f126de2e0810292db26dc038896c9527013c858482d905a0462546c42b150f012c12640f3809603ca53ec0a1020129b60a883f894d309cc13a80671fc516962b78f450a8115462a885a485bf1cac16f4a678446089c19b4a5784760cda526c56d1f8d10660a8841907ed28fe36d824c94771e0c3ed40838aa2020c2be4a3580b202221c4c6df064a0e22517c6dd00923e4a079c6db049d03b607680f2944b1b7c1264a2385960e72510c2cb0731147e28f912e9433153c3814a178db243e2500c05d0119278624c84470731136626f84d915992456517891514712756007801102011e3e74285d31dc51e363c7878d1571266e06180c50049265631c81732119262e89c85769313359c2ef8d18930b064c0ab49819e023c242ef8de4922b136448a407d80b200f4046407b80f6000403e497ba06a4422040c197010207424aac505200124e62828f409253136c26a8a0092470684283820a8bc719ec2f1491589aa136c51a4911850e3dea483c7931ff52236341906e9017062c87145638c4e158a2aec6270ab91ac611286b089d71384275476589f62a52378c6732159174e172910283f7063c0fd454d8cf2)) (q (ReplayFast.packedGroup 6 0x87c02882e3057e0d6c1ae807902961c2c48588bf0a5a161c0678f79026a348a067c2a91a3a361c01e8133019d052e1718cad196632046478117808e3f2203cc6c50a3a01541d089091216243c7c286a5100622fc40a8a650ba22e74297807900ee062c1ed87ad0b1218ac0ad8117105220bc46c814b0b5e192428f860487431b14385416b81020bac17a80510e6e3f1c71982a702d5073e374855b0d8a460414f416b8e6e01447e38d2f008e020417a82eb1c661b14171824707ba0e241fe8e4d1ca6073c6e08039082e39043be816b0ab21efc497416b8f7e1df401c85df0d8a0e843ca855b126232dc404813302d6069c04843a180721b142a1892f118a1a8c4878706839f0b8c02386c28103014439b82e31bfa02046978e230602387c15385a2810314e471386c5010201446fe873705c610947bd88a9055a0a9c1578cb11c7638a41d08a81039e1db2454ce2f084a1b142ac82471f1e092400780130096010469086a70d561b546dd8cb10b1638a42ef8543117a3e144458ac11c5e296c1448e1104f210ec22388a91c41296e52d853314b9073e4858dbb008e073a2a1c0391f6914e60288dfd009e0b8c370824f1ec20a9c2128e1f0602388a040c0511bfa14e41538080839f22fc2a140818a7201446fe873705c6020471482ab07ba073a040c0511bfa0b8c0408ac380961b0e21582468103020465880511bfa0b8c7b08e270ab614e439b8dbb0b4634bc690858b174222f47c28be7002610943c882491c5e1aac2ef86c31583102471083f70876111c70880550dd20a2412e46c395862b043438f368b47011c1c482471c5e10943f28e228a7301446fe873705c638ec70f8a810602011c7118be705c601446fe87371c762a040238e1f0602388c7b88e2f0d86020465885391f3210c436a86e11c52389c5db8543805e156c2978b9d0bba161c0c1801d1fbd14e617180511bfa1cdc71d8a81008e387c1808e23010232c46dd83a11c4e3dac2a185a3084a14e21d0c2e300a237f439b8e3b1502011c70f83011c463dc471786c307422ede462890f0ed921ae36a871a8edb09f414a82af1c2238a4374855b0e150e8601582e300a237f439b8e3b1502011c70f83011c463dc471786c31f6a156c1578e28810301446fe80811c3e0c0471182ad074115ae08e90c087430b8c0208be6810301446fe82e300821cdc30d82a90102073e2128d2e810304cc72f40518e6e0b8c5e582fd0d8e0bc41848bb71c3e34846148cb1007a04cc15983d50686113c040808d012201f4028805f00ba070c0e786231c223ecc01b83a11c560a0c374825b199621ac3de885f046e0ff4202846f089638821d0c76d0741020601e8e1f02660b8c04080ca889f016c0de80888103156470f82b302660b8c1ea8343176e2f2c00b80a10f7617046c581bd0386073c0408e2b1fa2384454a8fe308a631d431140818eda15ac040862304a20e8622783a09fa30a0c374805723053f3600b80ca9f8b00f472fcc3b019530a61718737168e0bf41788fcd1fa23ecc7ff8e5f081e30a442e888b1f8a10547108b351fa711dc2674fc58e6e3f145a34b3582922cd27e8c2e30e6e3f445a34fcd9f9a3f4621384d09f9b0a3c14080811c513f260508fd29ef70b8c3c886df0e363dec1538e3a9ef70a9c5404d2f9ef6349c69082f51a5d3f1e6fe8e0b05ea380a72fce2f05e2397a5e5cbb505e22f2a7d9d1371b7538ae71482f11cb92d1e7158307168d38ae71582ed1c9d3eb63748cca892b010424a4fab8086431a30ec61d0f993e963e687b51f471ec41fb49cf8b16177c4e74f9f854e3d827bdcf7b1c560bcc7274f7b86160bdc7114f799eea387c69182ef1bfe0bcc71982e3084a13427bac2e301a13dc621990fc9c7738ec18182f71c3d38ee71582e91c752a066918d2f05d6348252fca5f15013d7e366852f1e8b432411a4e639cc6115279bc04f2251248e07a89229de3086410a81952135237681386228b6315242d848db91b62374387889d1d77415c2f24e6b8fe21ffc55f4e6391c223647d84e3f831207548244e3782b238925a7c67f169d38c60af907503d507b60b0862b03d938963cf8b6e9beb141484d4dbf802e03326cac7510d2136260f18195041e081a6b3c195041e145268cd06903e133ce05b912491730c0c681472f8e5e1492418c831117133767b8884a999f166c89844378dbe10da5cec6bf17390b16377872706ba0b1248ecf8510e633b4350891c9997096c8bf8708975715fc5d585ac86db0ea41b64cc3a2020cdc4664cab85223932051c0a3019928b625c84ab145931fe0ca820498fb02a40824c779a46043c6594197832e339a581c279037a3f8a55ec2f71ce11e363c68b030f262af263ac56900be148a639c7050f9919060c5880b02be12dc41e883f11da2124326864103dd31c628b8e4898df172452645d398de44142e98eda98df39f474a82eb1ce50aae155902898db19fc8324c6b8546249a634c1cd0376188a240c2a70901319e191861a98c729a42288fa498c31b1c1849156935b00fc0c149a1935a2682242c7d3096a076c2424c5383461ada626c06904ed26b63ff89ac98970af419d485b90b63fa261fc7450d6d30b60d089cb840e412c10648358a3a20d24d4cfa3123925f61c286f7129d0fee2eb85d90cca199c1fd496d92da25f4039806d1351) (ReplayFast.packedGroup 6 0xbd46af4d2986160bdc76d42f39aca3b8c1798f049a43348417d830305d239e2690cd211a7e0b946ad4d2185d60bf469b494d8dae2e9a3f7c7bd0fde2532095c2010256085268fc6272075006e443801a8b771a5430885bb0ce1125e57b87fb15e9107624b841c9a1f35d474b83091e591ede3db8fb6931326246b0452f8ab614ba591c0a1024616e40318b22978718845e14bef805e2fba03dc02f00f5333e33a90ca98e300ec7af4bdd8a3231c25e7c2fb17b924fe17b893e8a631b34298409b85d6026a0adc39102b52cd62048b34843f111410f4b4f8246333a364c62b169d150e3648542969301045e7493185462d22399c041126111661998458815702ac39949158d0e2452676c385129e1ab48b14b8787d62e1a058c51d0161278628089e0997719ec848493f8e4a24fa5a0c0c716812d563dc8b5486ff139c1bf44318862012c0bd4531807614c2658c1c9057532be7f5888c991f019c7c84ac18cf22b02640c1d519e507e60ac818f03f131fe01e90c08bc71f5c2f14b7596ea0d041644c678a2e3e82622c39322f1026e1a4809b09d1107e20f848f02aa17e22c2c6870b0930a617e82c897fb1b1c8b04be78aae1a224fcc9f70fe227e25e5cbcb1c360d2c7084bcb86a20d147164bc79de2400204ec4f90f5e027479c4bb9a00a2ede096904694470f145114bad8c7615f25cec68706f925863ff896094b7296c1644b9181ea31fa5a3c3d105910466070811896470e4c08244739c9211cc72146f38c5a1a92232c2c908ca1bca58fc115123d2b0685a905c87d72b041f549618fe22582585c16119ba41fa560c7ff0fe625a2540c1d5202a418a532c6390aad0ac61588bfc94b72d1c7e34a558cce19843114a518c5a414a3abc72b22c512c62588b228eab2abc26b8ae88d431d543508756949b01cc83e494d929a2c2c58f494d8ffa31123cac3230f2924e63a38fa8926f1af42ad854292630ab45f441ab8c4e06ac22a492f82223202482cbe90f99230e2a4906b0abd22fe2198a24915332ec3ef8cbc913f331c1428e6690ef062c79e417782ee3892435c195041e24e241ac195127120b634180b903aa438479d48098402041a2a6cf91178d08ce0ea823283f307542a68feb03f1174633e85d088471e1421147ad8cba1cd23cac4330f211db60c589368e370d2c3484707a00e0e72370c03f21411b0e0508f308d4b19e40ea90b520111a8e0178b9c8c0b17243a545d18c4e17922d7ceb11b4e0d6c76d45a387220c522c4c15f21d115ae317880a8ac7062c83045398d0a13145d641fb929a227c0fd451f80e605842b143f580da41f21f2c67f17210f6e7bb8fed202d0b2616488cc874301bc4168c2485931ffc3f98a90857f014c2ad8077221a1c3210fc489082a0fd2005c21f059221dc447890500160f9214eca510ffe2952040ce6b157501e62cd8a4c80a301e404082f705d60bd4028873705c60a747e38e4b1f3e38ca14ec29d057e34ac7a58f60857f109438d8f8f0dc23d3214ecdff1a3a381c12fc13b0b3603420b5c62308a62a520a3c6e70e1624247c2835d053d01e604082f705d60144171816b00f2051c212825f1a4621ac71c425f884a0a9c1558f8f1a59051e6ff87771c1104862ef86c502921cec461407982d6020417b82eb00a20b8c03c85590ab6051c21281211f1e091c0208c8082430a9c09041479bfe3474656813b05663f12067c639203101e60b5808105ee0bac02880cf00f237fc7cb8d2280f3033c0b581471f2e02040b580cf028e01e41a186c505ee1c9439b82e3084a3dec1238c671a66012c6408d150a8622f47c288c9053e347c1bb837b1a5224ac698407985ee0b8c03c8f97084a091c6338249001e320435382771a3e073e14481ce80f30afc17b872505d6087c1718f9707aa097c68f86e906b60d746878127190200bc144807884bf097c694829d1a1e0d8c3b78d30853b11343f5425f86b20d841af8d1f1a6245e4687414781020bdc02882e31a3a051c5dc415b889a0c520a3c05101020bdc68e81471bf61b142c3815b06860ddc1bd8e051c1a097c296802f007232b46db81c30ca9097e392814b829622f20adc08100a20bdc68e813b05c6033c1ea414b919224aa0a3c08105ee1c94175821f00a21ba40ad8147195a0a240a581cf19da0afc1ae8078828f056c374805101020bdc68e80cf0e0a05ac362872505c604cc01e83d506860f6c6c380d10196161c3dd8147038636da0a3c0570136094428e821f106a14b43bd88bd1f0a200c676825f028e0524722843b082a0fda0adc05101020bdc68e80cf05c6009c0178039195a36dc09980cb03861eea067c08100a2033c017815b053a0acc656429d854e056e1758dff02430ab465940cf81020bac02880cf0dd20e841538051019e1ba40ad40cf81020bac0288121019e0a741d0cdff052a384a14ec2a700a20484067815b853637ea090c27d02961b1404082f700a20b8c676829d1216243c45f88150a5a161c090815b00a601dc08683a10526034468e43a181a2347a090c27d01020bac0288dff1c263de414b810d024232ca14ec27d0741056e0ad8caf052632b20adc29d055237ea0a5c6c52301033e13e80cf039e020417b82eb00a20b8c0a5815b055234746c383db807a04cc860415b85c637fc6918d8d008215aa067c27d0d8a020417b872505d6))) (q (q (ReplayFast.packedGroup 6 0x8fc2268c1b17e20a4435d842700aa1ba48c0908e806f17642ed83f9181a303c0048bd50baa08c45ac8047027a10042018037173608e4613413d84622d641548b3300122f540238c0f0056302411f8c1b052204f411b423f855e2fda09ecb33005630240048bd521e2307c1808c1b084e0aac541823f174e04f2155c5d50c22181c2be859b15250aa60048bd521e2307c607800917aa1ccc09e4231805600245ea80af04622ccc02082ad17fd08c605785d90bb60fe46068c0f005600245ea823117e20aa414a82ab00962ddc56142ab80122f5414a802b1812303c17f80af173607a44f189db16ee0a44007892718350aa60048bd5052a00da118c0290056302408a8c0f015e17642ed83f9181a00245ea85d50462100420180371736309c0258239830211ac86b423180563024142800917aa1754118823915262fcc7dc423998361ba40158c09050a015460b855b00ee203c5da8f851a6108de60d806b00122f5430886071f02305c2be855b14b108c60048bd50baa1b5411882af14922a3460b8a5d1c36309a118c02b00122f5411185d90bae17545498f691f723e0438b8743067904860158c09050a01540048bd50baa423c437881500ee15642ad8f69182d00ae0048bd5054e00245ea802b064619a433385d90bb6048420b83f9037f0fdc222849e824300245ea802b064e307c1918c0f024210b409ec7e5184d04860048bd500560c8c6078c0d006e199c33484a1064e307c1928b590cca19647c08c170b4e162c55a8ab70cb219947c085a7095227d201bc00917aa10042018b9b086e309a015c00917aa00ac7c38009054e2f52015c00917aa309c01582a700122b0c5ea402b80122f5433486670baa2e6c1538f61182e177c0158c1b0daa0f74155848116b2105c60784a103d2281425989e680572e6c0048bd5054e3d8460b85df006e2ccc01585d50c22181c382855b0afa2a3c09e81a7037e2d640238459048e307c1fe8417024230320dfc5d5151e199432c80af037e2c343ba85a6837f02ec509413d8c22181c01b87050afa2ccc2ea896d02862ed201bc00917aa01041548be9184e04f424a861b0db6109401b413d80122f5402082a917d2309c1918327006f303c3f28c1e801300240df8b9a80132ed41c080371646306c360859903920024159813d0122156411b8bf105061ba48898230846f166409e81c9056608dc3348615078a2c9c10b844d041900262cc81c907022dec0048c27006e2c8c60d82370456302411c828d007a04c4118885d1f0a10545f885438542129a20ac6e917a50e060048c27006e2c8c60d8599046e08ac20a8bb503920e04604828d0462219c4778239007a2cbc85182250ab205b45f843818b3207241158237082a01645918c1b05c60acc3dd80911c2215645ac854307020de46118bf1050645722a1c5c102091056093811d04730cdc4a6833a82df010c5a64009935a08dc17180371646306c360840f0472219c4778009182e05bc5f88b2318361ba41418fca82df166402182a100ba1b3c044416d8d820a0c70f4009846e0b8c01b8b2318361b04207823910ca2314431883910ba3e142cc822b0bb217542ed85df1f1a150c4d0855902de09f415982a118122fc43748bd316f630a4851803d16b202e40b680090292423c606843b07ee105419b4c298b320a841598b23045632c45da416f8b0e17544d080911876069c0b780b922162d62592c429149106fe2cc803f037d2c8e4d68599057215ec3678090935b2ed409f85988f43050409a833a8b33166460487771836166460487a10ede308a3d0cb33005a1b04147823110ce23bc37387a08b332ccc1d18b230b32306c3b58b3307462c8c2cc8c1b184626b40898b2516f52c8e599802d051608c44328815074608dc1158d8b16f62c8c19d8c290ece2c92591cb33051600b41188865102a362c5bd8b2318361dac592cc1b16662c946114b23851600b41188865102a362c5bd886711de1b045914e1f8dd21c2a614c23705c608ac5ac833b0ece45746114599846e08ac213859906752c8e38586e90dce2fc45918c22964b00b4145823110be220c42e8f85046e0b8c1c58c6717e2304c1c78930935b00b4145823110be220c42e8f85046e0b8c1c58bf105461bdc1dc834306ae253c5bd438b86a20e2a2ccc5d50ab2156c60b85990a411e862ec85d50e161c247e5855b0f7a309c60b86dd0f4108c611b82e31e6608c436586c107fa309c5248c1a884f175459242ed8baa176c21389ac80371fbc00d4237846e0bb43ef8775183d2fbe2ad8bee85db0bb43ba8236929b10a44a642ed984e0b241768fff181d2cd628284a2949317642ea8a488d9f07245da42379812387c11b8c27085225346148c1e846f302416482fb05fa2d6460f823704fa0a3413f828b18362fc459982250dee20945a58b2f0d9e11341ce4237966a08da70dc5df17352cd61fe840f1a6e2e6a11bce1b0d96387c11b885d1116134420a8427181a2e6c7e98b349c3f303c17c82c89a632f4c12d8d3116f51b3e2ec85d70d9e433a70dc5d5007600cc60b821d16b1384601e813501112c962ac855b164a305a6c5c053022601da69fc33b059134de0228bf49a6308041a18508837f06fc5da4b2f807a175c2ed80a1165d06fe2ea85db037e05f2176c30705da307a694c2e71ae50bce1798d291aa2) (ReplayFast.packedGroup 6 0x3c00b80d28f7f0154374910e8d7b1af43df8380902b3bbc1ab8da4857f00bc15f478f87163aaa2e9c2990dee2cda180c81307310bd67018e2305ca38ca173c2c90ba61e3c17a82e7060239e217ace8505ea39c23c7c5d3220a0c1c3c742f385e60b2230ec60b0c3919ee33d8d1e90270fac08f480f901e0a1c1428c8a901f320c1488d4c900732146a282891ac50bce1798803101e0ba4694480f90063bb417f8d5a90070c0418182eb1aa91fe61a78eaa83070064007818281e342dc07842ef9a420bbc3fc830915791fe669c82f11aa11bd637a87208be717cc7a88b628fcb00fc0bd47bb83ba2cc485445ab8082091a2b2c5290b55121616582c888f706243178ac088e711cc2b2848508f638823c4c3ed0bed1df6343863720311d0e6578f388e2f1ff453746cf93be1ffc4ee46658cca098e1318a6e8ccb1fc43ff8a7285df34847428ee305de359232cc1a10a0e42e2303c6130e5a403a2ebc38d00b216e40948104884310845124105814e04122e3c63b08da10a43e645998d820a3c799456f95d62c3c3fc8b108a2700a443445098c6e188a250c2eb02260d2404d8f730771127e68387df1a0512162b28e4089034304007911488f302bc6254445815e1cdc19d4427801e427a1fac15f07e910460b38410866310dc198425984b2335a20ac16702be2712201c01121311006077908687f32ffc66143e382c628321f0c01301190e9633c868c872318dc0bf438180ae1ba41a78cca830b41fc0c2848484b30964763435ba07a074219bc12d04310cce37d852286633e0436f87a2864f012c5fb431f86b60d8c7654317866e440416442098db6082216ac3390ba60b22155c80b0bfa21da154c1631bdd0a5e67782891e0509661478e66848312fc25589f08473141485c42378d8e310c39e423184020b52090c351024108862b7909284230c7c16441e983d20a341458b4283d32cb41488be4837f0a1c20a415b852a056a0bec317059105a6088891082931bf41c8827a827b0a5c5a541218dde0962079c72700561b9c43d88af0ea5030612282c8812f090c164407b86620b22018cf6d017d00ae1a588d2801300245ea803100f600ac21282b0805700245ea807b008200c40158c090cca17642ea85db0cb2306c09e8c17012e2d643998c2705da10941568b9b147e177c60f85a70b1629ec562828708122fc4606844707ed025e0048bd5006210940048bd500f600c41568f8e80f700c40158c0900122f542ea8b330182069c0a48c1b01e60a4404b833116b2307c08a807b0242305a03dc58b00f505260048bd500621094599802b181219942ea86590daa2c94157823f184e3e3c8148f81151a003c5ac8331182e169c5cd8c1f0b16177c53d8ac5050a10245f88c0d088e31aa060c00917aa00c42128b330056302433285d50cb2052436a8b25055e08fc6138f8f20523e04546802716b20b8c1988c170b4e2e6c08a8c1f0b16177c4e78f8d158a231c0af8823018105260048bd500622ccc0158c0918360a4404b8b5901e60b8c1988c1f0d7604f460b855b1742162c4628919121e1a6c385413d80122f542ea8121952617147b440f39836025c0048bd50062109459986110c0e3ee460b857d0ab604f44a680f3184e04845cd413d982e2d640158c090cca196460f85a706061e22090cb3300122f5401884251f72305c2ad802b18120a442ea85df126e29d454788bd052a3e145768bf1074a0a7a04bc02b18122ccc148800917aa00c42128047065e109c7c78d37049e3dc47dc829517361ae46138c1717e224dc374803796ca1c2a018c00917aa00dc2158031006e303c0048bd50cd2199c2ea8b9b012e12f42558417085a128461387e5183e0ccc10e8a850bbe305a04bcb9b006200dc607802b181200245ea86690cce175404b823b119a0c042598c1f043a305c20b842d0942309c2ef8ade812f303c0048bd5006211643f18c1e806300ac6048c0f16b20bfc01b800917aa00c400782430082090452388cd16660a44142851318362fc4609844d124d00c62ea85db024205f46078b59173607a4334803700122f5433385d5082e10b42508c27027a305c7b4856f0baa00245ea8c0f173619a45ac81e9006e105c6068667094210b4613813d182e2a4c2c38f690efa05241108031024200ac60482ff07fa088c59981150182207440c888f07c60f8423c843b1826025c0b48bb4812f00ac6048b59166604545bd8053012e200c2e3895082d3175c2ed8201042203ac284413d8bbe28142558a0c824300ac6048c0f16b20bfc01b83fd00122f5433486670c2a181c0d38121173600c40f48417085a116c60684a1184e05240b4877d106e20e4445881f10260f8c7d7847916f6304c3678b3303a204541008bed0a12001c1c78075050a2fc2090c00917aa10ac01bc5db0bb2199c3348037037e128201bcc0f005630242ec85db07f2303401b8c130a2611e409082a9166600245ea8047047e306c155842715b504862ed800917aa17545a28b59181e17642ed83f9181a00dc6098479173607a420089f0806f17642ed83f9181a303c0158c0900122f5401b843b027a2d6417f844d17e20484020804b16662e6c14281e90802278c11e89da82432d640158c0900122f545ff823f055a306c59981150052048209ec2a9166600245ea90f1183e011c21d802b1812)) (q (ReplayFast.packedGroup 6 0x16fc58d8bc710ee134c557851b01c222dc2e283a1905e2e2458a43538bf22c642df8b1b136210ec10c89d303160d4c06b83a10bfa2abc56383ab09ba146c45888b3116a236442488411266202c32885fb0b590e8606b89d312d2259458c86870c6e14144d780fb204e14ec89383b10b8a0e8458a43b18a2e0ec41d98e55082a38121a9c5bf163625542fe8aaf075603846c68d9106a611b20d1c7b3201e3d640d145ff8a6e155a2a6c46313e10aae3da86370baa0aaa222c65f03a62c820d6c7f303590fb62fa842b16810aae22b846118c506b62e480b10bf21ffc0d684bf0d0a2ba4155820f08d21334563846313e211141ec8b911c82077c1f942ab95d2278c2ff8ac7208a057c423884b113221041558ad90a9a1d5455783ed074e19062308a7e8557135415545ff93c612fc22e879f13e2119c0c586370b9629fc58a85ff0c6201cc0ac81b10aae210c29388d10abe221a0d6c7ff035915ae2b5884111f63e220d6c1e30c6e175434b896912ca12fc5dc81ad032a11ac107886b1b1203bc2e88a690d2506b63c88ac713c6057c58c84bf12ca25a44f88839155e13743208a7f0ba206b4828905b20ad190656386370c821e2c324883f8b962c52324c3d30e3e057c318880b107a20fc46c82db0e6e1de43a685c31f622c6a320c71f158e172c3e68b150f5618c45c086490c821524443c5c3163520e607a8505079626bc310846d0c6e1c7c3e687970f36047c7a4839d20f61de23c8c63708ba27c43cf846913c61ffc0c5846708ba25a453f84bf0f222abc2e884dd20a222c445a88991082415c22181b10f5601cc3e6871d16291e4634b80f50a0a0f2c4ef89ae8bf32e3458e454d83421a5c3da86370baa03d428388271e8e197c88f85c30bf2115c2e5854c8d2707848a78e17004a12240b989848a6b14d42ab462b897e38943cf817708ce056429989e30ffe17fe5748a7f162a076c3428a4c8bfb1174712879f02ee119c4f881590a66278c3ff8b150c6206b22f2c3d902be0612222c50b088a392226bc67f137d12a63a482c886a70f3c26840eb87d603aa058c8870fe612a4058846308d21ffc1a944bb8f661ec449c44a989521fcc4f144b789960b2c8c48b2a895302c43f9862b02c219fc25481d520c620fc42484bf03dd12a63ff8a44888b111456684d7152d111626e84d5153d0f6e56c8ae909aa12a21b9c3091a4d08b61e782c881630f6c05889070ffe1fcc33f8ac715d2059c3c9869306e617fc2fe884711323cfc2f340b187b6118c25b83db120e1fcc3ff81950d2e12fc56389b112c62b640588aaf106a21dc07e846b097e2b1c4b18ad901622abc0b3863f0bba29fc1d984450c4e2c5438e8a7f0392070411683c5193e2e7c6f48289152a3762116ca7f158e12fc2688a911be2379441c8ca3045a0de43c882891b9d11163c981670cfe2a2c2f2865311d6239444b88511282104c25d81eb0fce08ac1e282cb088902c63c981670cfe1374058490788d20f6a25bc3db10d63624269846b08d21fcc48389e7096e059c33f87ff0f2629fc5578253138a4142483c7ff158d223e3f987ff1631174656c8a7f04a62aba254c1db1a31046e038811a87db12a444743db87da0f6c3f987ff13a62b1c574862b180d0f6e1f687f307b61ffc2e843db8fe6278c1ed87ff15d10fb61f689f1208e0cdc80243ed87da1fcc4f1818b0ffe241c56343ed88ba27c41f687f313c605843158467035b12fc3ff8aaf035a29fa1f6c45d07da27c63f989e687db14144f889af0d2e1fcc1f586210c2a183c4f1816120463ddc3c5883f08ce413c3e6884917861c644f984bb078a2c1c510822907da047a4f9c7ff136127c63f98697135e141407a83cb07d6277c3c5845d13c6408c4f3c7ff15b1278e3ff89d293bf188430a860f08ce413c3e68bc30e320e5c1cf8227023e3d643c443ad95220eb453f48bda08e16ec31140f781ee359a2f3c46315b1174622e8ad886a72b1c522835315b102c61d5851b117a22cc0eb89c51092224c38782db04aa07ac20985d10bce1b1c05843c18782295a4edc6231fc6313225dc4bb06160b224e7c0ff10ed209e2838c2c81cf209c07349c5916222cc44c870f1d7526fe7fa8454935f078c28289ca935b03844b6c51b106241522aec5490ab925463ff89ae926f021c15d490f85ba004412548f59e8e0fda469cdc11c96177c72948c79b4e407476d436d81c20db22cbc5970b3e19c2462c33915920cf2173c33905cd0bbe1778d3e835b06b482c905086570cac1644669857a0e62102c669040922f68348c6c915f06240ea81610cfe33740f7488fa0d20dca445c72519ea23d243bc1951be912ee25d82c88b07160c39a486f801e36fa434ccf3059111e639b84788963076c258473f8e7e30fa432c3a710b5218e3a487788c23403c311430b816e07aa183caf30ffe2c5a182c305060e3a4c1858d3c860f0c1c1848d70860b35fc74f83051e4d16ee03286110ce216ec63e44159e8a14c2120c24110c50f8e20a83e31365218e55984b513e520e63f98ac718222c7241bc7f314292006411881f11c62002411c9c90fe2271a40fcb8d160120064fc8ab1137e408c55c42ff85fe297a3fbc71f00351fd63fa8a7085ff20043fb8a7e85f30bfc40f82f905f635da40fd1491e110bfe74c8e8905fe350a40ec40f1df920661de829e81a7) (ReplayFast.packedGroup 6 0xa9602e82a5081918ae1a2825a8c2b1bf439885b90ec517f646086a28bf7072410c456d8ada3daa2fcc28d068a179e36086e902da24244858f8510be096c0008f328bcb00bc35f8d8b221a290a2e8c4530c4505ae227808d0ad215e40b5440d807a04d420645bb824644b22ccc1290119164636c90a68b1b1f14448458595a22a9c1298a6e8b072b5458484f915a1152e036854a8afb016401e91150b82428a2a6c03d146913862a68929141213844fd454d9406284427689fc8a9701bc53b454792de01c44e6453b8d763eb2028c0511c9d0dce72783731c0514e605d8d728a6f0544323451b801a146a297c2e3001a03446bb851b816e02ec4cf44df979a349a26ec06f00da29aa26ac9a700da29ca25fccb70dc2370225bce5106ba388a0efc28d1c05066e0cd81df13950fa61e2886282e305c41f480b4896333bc0878da68473078c11c444184b621c43a94435a29e265212ac2e305ca0ba470190d11a4d064612a819108850ca619482c8882b1aec27243d98d7e14ba1e6c61517850ec60168598875b1f5c3c443ab823a31fa1d0c06317310d6e3608bce80f3012403c41478512051a19dc68519010c1e8728c77022624ba16bcfe5086a14ca08fcf59023e0b5a169cfe3060109ae1e28a2082f305e42c241b1878a2b8a006c00d0035068e05a80e282cb1d64169858282bb1a543dc8b568213445c893833a81c7065410781e106b502c63d787d51132228c4a28443090e02c434840e18e8e0eaa058c251057a2d7204ac3cd04d50036006809501621ffc22e83b30166118c230868503aa12fc3f98ac713a60fd453f40b1812a003405887ff021206c425f8ad513e202cc0ea87f30346216a059c7f3136102c60068095016211a425f87f3021202cc3ff89d315b22b544d88685105a0e8404940b393421ffc56b89d1031e3d0c416885701c20c1a04ac00d012a02cc23183d881671fcc059841503aa12fc07187ff15aa2b6453f8865155d038e006809508d60f62059c7f3001a0ec404a83d90962105405987c30ffe12fc3d5863715aa2b64563818f1e861a1442b8fef113a0564220855716de42ec8aa8aac81670f643f9846b016627c426f818f0b962e2c3168ac0816712fc1a181d50c6e2b5456c8969158e258c4b3896510b63d0c2578685075a215442c8ae91fde212449e88df093605640b2815d03e202bc2e58b15096e1f343c5879717821cdc49c87490b861f9c3728b191636193c3e880b31f6242543a980e3100e249225bc3cb0c6e1f1c2ab8f810ee22b8a258c7f3001a0ec404a83d9082a1ffc25f83cb03aa18dc56a8ad912d22b1c4b2885b1e8612bc342885515d23fbc42488d5127a05640f8846b015e0eb425887b109762b8c7c085570f361f045e044b1859625944b483cb0c6e17540dd849b0b922c64258878b0f2e1f1c4098bc10e6e24e409687e70736193c7f1858d0cae40aa258c3cb0c6e1f342ab8f810ee20cea24dc6370f361c643e644458e6a2df432d8f830be110964098706882b003408443db8c6e1f321ecc1b1021211843ff87f3097e075456389d314fe057c342907d00e620fa0d8c1090ffe2b543f98ac70a72274a084c7ff0765025622e84690ffe003410983b1012a18dc2ea83b315aa0424288846714d238643f985d0821300341d884bf076627c47a1810911622b543cf84670a36215c44e884110aa21240c781d5042618dc34287f31fde07c422289d314fe0eb40ac80af0be2197425b850d17ba1094702827f0516415c0d843b38fe629121d8c0b106d90eae122833a86db1fcc2fc4353870e1d8a0d6cc151e8d021e0f18697010d00363f9800c830b1d441b6400d8ffe00341a981ad07b6179c57487d30d0a076c4d8896512d212fc31b843b09aa0ec456383d90936061445388a502b2213c459888d0962146c58c8a9107560ecc48a87490bea2abc53f87970e3e2f021edc00d06a61a1457481db035a26c425f89d307b62b6422e8ac707ea19021edcae9087613541d885e5158d0ec634284bf0c562c6423380b914fe0ecc1ed43a19c6e2c621a9c0b10ffe2c72070c841184a171458940878f6a22f2006c4bf035a00342a68219200a27c2032c5d5122a1a1c7ac8c52801b02c40d687ff001900e60708698801b01942fc80870742035c0068aaf09ba26c41d5896c801b035c4d880b912ce258c34189cf163615fc1a9846b14fe0ecc82a8bab1056152c42488d5111a07ac2c8858f03b2075c39c803900190e8604389b1178e21dc2698aaf07422c542e089b1155e0eac4d68b1a87430eac2358a7f023620c48284087936202e421d821913a6062c1d080d7010e2abc1d584dd12d9021e4b289690c6e26bc07f80fb0c3e188481391970e3a14dc3e6857d0f3e021c23643a1936218dc5e3851512aa134c3108aaf0756146c45988b5109221040f58c2502be2c54563871d0f3e1f321a9c5491756068e1d9846b14fd01963ff806482ef05cc0ba90b680cb10ec2fc86370baa078c34b896912ca2c644d889150d0e16fc0d18353032a05dc235862314fe3e9c1d880d700ca2e1c3cb8331082a2abc2dd90511eb222dc2a783a0882b1a5c0f185d512d2259448a8687034611ac53f8637032a188c2df8835082a07047f244158a8e2c6c3428b150a462e2438888291056072446c8849078e16b41e2865110d10ec64d88a7f0766))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35cc64481cf0eee27421c4c2151a5d051e09d8147014a0c4c86e80cb007a1ddc12c8664828f051c19282c91356051c1928247808e0e24068824707573d8400d877d08d22b0c1b6821911a500de06885870756430412c89b1009200da0a3c76f028d26e612c85fb1371051e4dd8146932b294c5534147828e1ddc54d89950cc926ee09b83d114b5051e1e283cb06860b243bb80d10b8a166c45a8fc5028d24be099803d140104160318104900f2fe45ef8c5118aa05b62ad816c8fe71fcc4034919923226ec497831f00ae26fc4e24037937624bc45a89bf0dd2156c01b46118e3218fc30842f19d2e0bc477749df9e4a3b141b48dac935b3cb476483671e39245e4b68f291b5e0dac78d49139226245c4398861122a26b47398eeb051e08d24d6c9ad07623a5c4e9cf631b3926b67948f631b5d245648a8d04828f26ec49789ad028e156c68149ad839e26b466348b5916a3c8a4e8cf271dd60bdc6b849cd9a26368c6d788dd1b3925964b28e16938b2aa43de8fac937f1aec3608e94937724a479349b99c06385c1418e4c9363331c68189ad85e233924d5c13700a10d7e1b5835f1ddd269677583611e35267e7948eeb06c636ba4cac25911a20c7a4c9cee71d1e0bc478e498d9aea35541b18d12903f09d413986a7001e092a3fccd751a920d746aa413d808204f402e91650ff112de464812b096d0db61b6881e92f33c8c6b782f71dd1235646a87d305123c9c2c58d7092e33aac7648d4912363b124b7c63f08d925b64b4828f1a0a32541b58cfc92d33a5c6ce836b1d1d259e6ba8d3b12a232222a5c5470a9625fa4b2cd2711ba380a4b1c96512c60a0c74b83671d1d259679483671e35258e4b183671d2e23746ba49639d1e23746b649518dce0c4246ec6e90d821c24888915684b3237412c493d9b62344c1848d9c926735bc1848e9092633a3c78e83091ad91d3e1398275002e1d3a232c46511720c2479683691b610dce0958372925f22cc76449299d260bc477547a7a09e11a43d348dd91ba0a0c1448cc6828f3cb47938e951dda340c76486c1028d246648c8db08fe72e2c3f98b14923336741788da486231b041478311076124566728f631929151e2a3855100e62e2c4d5454780e201b45c58546920f118c5c28b8314d1237e6728d0506c6325246ece931a020a0476345098baa142246acf2119fe0a2476244b7896e385a464c8d511923b2c1ac8eee91ab3b9c78f835d1d85234603e85c1183923261b383611d5516f62de8bad0b992306431852906d922f62a985cc91733a5c1b48d9c916f35241848e6688cb35d41b48d12867f0cfc232431f863e3b2c75583631b450c7e45b831f06ba36ca45bceef06d2369245ace9105e23ba2459ce6705e23aaa458c0470c8a03440668edb05c6028439289a91b4d165e2cb80cc9157084c71948a7850233ba258c4b11abd227e2028de4912f2dd40e5c135057506e60e581b90c45223e00b8011011d22264f587ff13dd221e443827f050e3a4a443ce67051a3b1a320c2230c8121c64c787f1131921a67268e1712223642432cad115763fc4580485b8ffe264a37cc7ff12dd067e31d87f9009e067a2a8c9710fe225ba0cfc63b183201043fc40838e620e34082885b0ec6067c04186970df215445494863900e14a440f484390863c8242dc38d207d216657e88478fe22bfa421cdad12223b1241fcb750b9a44ac15687c1107319bc3ff80b2906f1a5c46e47f997d2413a277c4ef189d147637c876285bb005c16e44ff8a3a13fa1a4c3491b4a0d146d1434986921fe2418cc9506923392417cd9d1b5210146c2452d8a5a36421a9c7310dfa0d4a253c041094d0cc621683308feb1f1c32447d7911e1f5a17fc2ff0fe911063778440905b011c02785a680c3040c0308f9480ef00a403b482b9aea0d446a44101814e0402414c46901212056234801a900f2e2c57746eb8dd61ff63ff88368faf2be43f88af48fa73224681858b19fd1f063e08c8902223252179c33d05e51f4645c8c888f83044c08a8d128f7304546824197811a024431f81968f2333941758d028dd7283c3f88a108d8f0a441428ec680c3018408146a197d2182e3ef8ecc8b1b182c3e642018402085a2a5c58d0a9601bc3f88a788b1b26e43f889ba8a63317c62885df17450b166728d0519ae0d141db88851102201443982c48a5b044c65b451d8ffa254227fc9a50ff6268a10dc6f70f9616320c6c6f7079a114c22e8ace81373394681809b1929037e40a834b069236ca06dceeb1a023c9c2508dae81b33bac1a58f28807709f44be87050b0e086c1458d031a0a2cec64a87230d8e1cf41ab86991226245c48c880d0b3633f445588c91eca222467f87e90a2e14c428e803b0d421d4c1dd852d01b6036406f86eb0c4e201c27f818d213904c60988e0282d7017401e813502d51e263c48cc705223a4a3c4c28d051634023acc89f051609fc66b46cd98ce3b0a0b6c6cd007614b45b2816c85fb331c17e8d028eab25e47de82348e730724841470780f20a9467f823510be220c6338cfd0d330e0c498464f9d8a193c76146938d8e457c5fe45e58ab61792080c38502011a0e7338eb105fa3b22327c2351f16319a324c7df1e11191e1ba87310c8d00de01b86a28c8f0c4c86d42b7856e1bdc1b78b4a8c831b7c409459980b21662206c1c32285) (ReplayFast.packedGroup 6 0xdc0038b75000a0ab400280830b96043401b800716ea08ac17986eb001a09f406d87790b92170c3988f6b061e0a5c17e80e5071a0b8c11d83bf110a20147b28811067601540148075034e11c421d825d0dca1d8a19dc00d1a061f4c67f860915ee18a455b42fd852e003417e8843077e00d444288831022206c19d80770ab63c9c5eb8dae867734040b48c9485fb1f4418180bb1e4e36c4791834f17dd0a5e6b88d7319120a5c6b742f790560ef4644838b1ae9020e01b800716ea00141568082848700344d1896b1342058437841cf88d60862041c6eb001a001404185c5003611ac23084670432096c41187f300de32da041c0db006e001400382f30ef22dd4375827d039e08ec121801b08d6118441f85c10c76096c04187c084b700344d1899112d615ac4cb424396ea357c121846b043238ca121ccef00523c0c78286bb0dd6003413e82430ab21efc05c849684871bac0068f6b092e02e418741cf801a0b24072851b1a26357c6b88c890f820d3c40c40db806e001c00280cb855e2dd2003c0370dd60034002827d000e04342e5824305c6031c06583191ed6096c2dd813506920c3c06d81cf1222325212dc0cb055e0012127c475198d090e00380cb008e051c09a85c90246191412740cb800e00dc0028147112d001e01b800504fa051c15980cb05c60c6415680470dd6003400382f701422d3c066858705fa096c1a1834d068a090a12dc055076e2214441880511e20a7c12d869b1e4d0bf67828edb1e063c0435d87250bf90bde02380070692073c7828da71db63c0c17b86bb123a1c9443641cf839e036a17bcf0511621ba478140cb828e0acc02380050196430405282ad049f00dc1a482c9000a09f415a805500361ef4233833b049e036c35c8fac856b1e4467742b3806e1bac006800505aa0aec052806b221617ec2e2859b0b3e006c235846108ce1b841be836d1c9620042ef84be800f33bc6818ce5068a0edc44288811106201443988f1013613a40508007019a096c2c3869a854f3bdc44f8e7c828f1fdc00241178a5a38ca024c2fd19dd00de01b8ec9000a0f3c1648049054e22da024c005079e0f4c15a80371d8e034408b8571009200f42e28ec519ae04ae2ad87f2822f00141e782c9006e3b2415388b2806f00141e9803680af0c9486e4037800a0f241e78037022e015c0a380e502562a6a0a3c2a71b6235cc1e782c907920acc681810f10e21dbc2324057800a0f3c08b803700ae0a9c0a3416d888233f20a3c0e5059209f468782b3028d015e01b8005056a0a9c1e782c9079209f4182876f127a015c4df84651389045e01b8005054e0cfa055cc8905ee339201bc005079e0b241e482b504fa03442c380370d1602ac32380a50ae24374024803d0b3e16fc2408a9b02da045c681416d93be22e4403837302da36ba1b9c36506d23c7c62e841c822f0dcc6808c9506d21aec02b89c4806f00141e782c9056a12dc08b8036896f1dbc00283cf05920f2415a827d054e246215ac2b5000904ae4d6812b1c9d125609b8e4e88eb08d467f444f9a4e043c6c84441825632da1b9c9b10c8e34120a3c3ab00aa051c1b989308757331c1848c8880b7016c6734371869e3df40df4349869216ba1b3c0411449090e1a48e2304863b9a19dcf051d6233bc78180550a750c3e7828cef1e063c0414bc6bb0ab600bc3df42598ff61c5a121d12b1011073e7be829e805b3ac47648683005a399a002c0050cc9051e39187e906ce1102016c02d1fe504c63e287cb089e3e740cb405f852e0a1c1428d00800b0cec002805f027e385a02fc147000a3ac4764833b19ae1d6436383710daa2a340a386eb001a017c6a481311d9a073c7c0878d14ca11d20e7ceb11d920c0c16486eb001a090c2e48c6f04b104c636a8e1717f62fe42168475037607342e586f480bf3b2402386a0800b0cec0a381cf061e0a1c002813f1c9900160e781310e66010436a8a1b05622a34002801b0e3a1f2c3e28469011e016c02f85090c461b4c298836c8747261481e4131828e0cec0e7830f04fe04c45ba430f827e38ca0e7c33b028e0c3c1d186eb001a073c142849f17d2013c02385c90fa6125a0e7c6eb1e0a19240068be9009e011c2e48f01039e357a19dc33b0756335c2fd8e168757051c19d8eb11d921b1c00d83718f8e182a19dc371028e006c1d1833b050e0eac79387330fbe3caa19dc33b07450eae158871d10510e8e1d18287050a34043e3849e87473c1467782890fea3c0a1bac219196d0dc60a383711d62399c3ac85fb18710dc60a3830f06e20c3c2fd8e0286e309fc19dc5fb1c650c3e3ac88a71cf901de02a8076861b31a410c42bd8cba19aa12ccec5039f162c24b4147839e0af40a383a30cca1bac006825904560c3c1648f61075619bc1ea80b706860dc41ba8d731a920c346ba8d6d0e4621f437787e90ea6213c490833b115a439c27e42598cca096424a866484b31ddc0a08258892b1ddc4dc431f832a08320e7c147039e0f442e482c9079612543b7812f063d1256444800d15461cec29c43ab8b920f4416486eb0fae02ec6a48777028223520e7c3ab039e0f143b784b715350eae0e783c515361dbc18f41cf87aa051c19f8f61068625c4164833f039e125430d86df07561bac28d852f0fbe35ca0e7c3d505920d0c19f8f6112f21bac006866f016e)) (q (ReplayFast.packedGroup 6 0x161c08b886f019a028c10a8927003a1962016c02d05360012016c76f000a01447b3802d1d2a0dbc03b810d07a233b447980e71b62015c79381410b9617246818541051e032c7914057800a01441b7807707a21d3c01682b700ae340a03bc02d1e5a00140288f671d2a316462d836f07aa0b8c3bb8f270dce051c681807700ba2d2c7f087010dfe010c0d0810f13b600442bc82e1012206e48024043842a393a016c76f005a0f44028800506de010c035808301aa04044a78a33014e1ab438086ff05c2140c80281e3043231a4223866709390356035808300a20f443bb80051ece0dbc0728665089a245a041c05107a21ddc0028f6706de3e9c3f5827304ea019c35386af0dfe2a6c00d8665122e03543d48a1f0432073428487a68087014401683d1000a0dbc03b80430202253c3568817200a04dc10c4043805a0f4402883130eee01dc17180051ece0dbc0218b4b04ee32246638b3f1a0a3404007806900ce020c433880d082a127c2c387d300361b747c987b50a11010e01683d100a20c4c03b82e3000a3d9c1b786ad04e2036c0878011004e010c01f82e1208e08547018e511a4e392c391858b046e111c1ff410f826e022206dc02d07a201443bb8077000a3d9c1b78d0115361994226896c810701440028f6706de3184226896d153501de002805106de3e9c3f58b2704e609d459f8d05167a325403386ff15360dac67e830d0f5100b600280511ece0dbc67682c911e61d3c073802d0106043409d85cb0b9201dc49e83050a82036c49940e78d4e1aa416e827681b7156c2b7858b1a760a3c065c2ff0f7a0afa041c00500a20dbc1ea40779ece01dc09d8141075501de7b3836f0ae2260c1d5805d16960234044863d03322b745ef830916c100b6028800506de1d3c525802d00af006c33286eb0e3a118c00687f300e6208a016c00500a20adc1648f67075600b403b40518ede020c1e883c500a2001402b833f18b2316c14980cb1a0604f43f5801b08c6052a065c05d094e010406d808c81071dbc1648057000a0cfc1498f6112f2014477687771e4e3cb404180cb0282172c0978d031b62156c1b18aa1001a27b2065c00500ae0cfc14983d5010701447768f2d0e4e0b240028057067e1ddc7938d7301320d0c1e5837706f20e240418d571b6207dc681892b00a6043c073892480a31dbc02840aba2ca2412028c0ab07a20b240a180508157032c0558777000a015c19f8293078a04f44a787eb0036067c231854a827b006c54d898d000a1bac006866f089e043c10c81cd120d032e055800500ae0cfc14983c5019604f400d40cb81560f141718777000a015c19f82931a0232240b687eb0196118c1ba40cb81962aa20b6cd05122a237c43d8871101a222405c841481571ddc1648057000a0cfc1498f6112f2274404180ab0ab60f541c4837706f21a5c0b683cd0416083410c865f0cda169c00d84631f4e16f20b6c01b033e1fca041c293094e20542d5405780ae1254002829b0105052e10c8e4e8107015c041876f078a0c9474a82e318b2316c0028f2d0eee3c9c37381471a06195449780db96962c9c0cc85791fc5020e03b800501061bf41bd82770526036a041c0570eee00140418293048d036e02b8777000a020c1bd80da81073c9c068858705923cb412f85c5116a020c06dc29b07a9020e776872706860f241bb892f1326020c68140578ede015a065cce501b6341202bc00505361ddc09d800501960de405088d10fd6015c0a580e50cca05b4794828f1d2d05b622689a5051e39cc1b08e8e829700141bc8ce51a0a2a6c06dc36102d9032e3bb813b000a032c19283c501b61954593813788c6006a06dc00505c6036c09b886f0b0e166c2e2814b034e3ca47778f250d761c94489873c834f1c8c11883631b5e069c6ce42319ce63bac0d3c28f0d25052e438829d111201c40068aa0826f0b8c06d827304ee1b9407281371e52051c74b413785c604dc6d78d9d028f0c441478258826f0d7c1b1844d1dcd0396438829d11122aa4036800d08c626f206dc8df1535032e3bb813b000a0b24068825f07aa161c2e2834306ee24bc123892905e222d44c989b10e46020e0a586a280ef003c7e6403786c22a6a016c137196d001e2eb8778800b00b43de80071d9200dc75886eb001a001413e808305e62dd46a48303028e3b1c03b8261077e368c08a8cd71c2e175c11886cd1d9501de35d80768107032c0414077910a220c48688f10e1a1c242ac80770d3500b601b8005005a036c1568b7481b700b4065c005028e04d415682b2805b001c76480371d621bac006800504fa335c01682bb1d8e020c6a4811506060efc4428f6517423b1427f85c90b963daa041c037000a00b415d8047000e3b2476386bb19ae3ac413e80831d560bac39284a11b4602840918b4f019a3b142c385fc810719142e48054805b00dc002802d019501de2c3858b1ed63b12016c00719ae00dc75886eb001a001413e82af1cce00b434181131b46385c118876b00f2193c76540758f8212c202ac0a506324372014c46b08c2119c10c811704b5001e01b86eb000a09f400382f316ea020c2e580290f7a1c7c3bc85c91ed60ab4086800d061e0a5c17e812d01ca0b8c1df8885121a3d94408805500ee3d5c03a8f210dd21aec38440759742393202acd0119fe1ba435f87088053) (ReplayFast.packedGroup 6 0x16542ce8a9d0156032c15d83eb0e56089c00d900f08d6005c0d982df083a0e7c8be81e316be26bc30f8702802f005c86f4077821e001402a807701960aec05282e3016604342e5813f02523eac4348eb11cfa3c1c6d387551e0102ce00280a50e8e016419082e300aa043c06582bb00d601dc395822700361ef4230846b0fae0fac25d80db0d6e17640b5821701ca04bc0598111139a029c100816d0b8203fc7d58a9b12c63b2c3278e6682db0aec2e68c75126e18ec41b40b38cde05c433a80b281cb01dc6af8d491a7635c441580e50d822a6c2ac83810b9a03fc4e6416b8f7a01dc0b5412f80ee3ac473e88dd1e05029602a810f01960aec03b800500b21cac164874b0dae02940978129228a0be40b681998fae02ec375418d9e020bec74840a580b2015408780cb057617ec05241718cde15444f8818b1fce02ca052c0a50592349c28d86ea82db357c6a486bd1a2505ae4b28e4c81cb01dc6af8d491a7635c441585e681b71c0c2b488bc814b029481c40ab97be30bc17d8b6081370104055405981b6026c02a801b000a05ac094805907d6010407282ad0297010436d82230496459425d890481cb1c7c38e808c8137026c171800501b6006c087805500be199423390f108d611840b5816d0296043409686eb001a0394719416d8732232454d416b86920e6c54d409b800a036c00d810f00aa017c332846721e211ac23082c901362a6c1cd8399029604b407a88ab04aa388a0a5c20102831bac09ec04304b5017e02f81411d6103960a0813d01c9050602f8140828f1ee46ba414385d233920a0c6c719ad04f61df82c5110a201409e8ecb1dde3ca41a2829e827b247c3c7413b810633ba087c7710009026e04d87f905d2043a072cd5f05ee352206dc0cb00aa0c5c06d80e50e3e072a097c1350411043e75583511ddd039606d8055062e048c1a4839b1551037e4db90a281b7036c02a831701962a6c00d83490e3e0aec235857c81b7015418b839b0142032c002801b0e3e0aec2d0910a81ab163438140cb8cca0154002877100ed026e7588edb06ba3c1a03bc8871d6235e478140558eea0012001c0030055014611f800f18d501261538357105d010e26f8e328077037c463402d8f1239f4677828f1e0500a673e8cef1e02020c4f24005808600b4002803b0052170c1a9804880530144021802d00761bac00280550c2a006c150802880ab010c016804900090146021802d007600141c38049852a0b52021c0050076311401686fd0dd6003402182f3070e0d4c5a585c300a9010e002803b0dfa010c1c3835304ee16fc2e1886e8087001401d802d0dfa0b5402380490b86014413a87630d52010c1264051805a01dc02485cb05aa17247b580050076311409a8139021a1bac00683430cca1fcc04d82b500a1026e65580839e02156c7814049805a0b54002803b188a1bf4375800d01062d2c13b886f00922a6c4188cee8107011c002803b188a1bf404186df0036026c02e84a70147118c13c409b803600b4375800d0cde19940028117043211a4231863f1f4e300c3f98071093d020e01d8047000a311401686eb001a0894126881300421764337801b08d205ac10c811680ef1dac01d404388ba006a01dc02d000a1de437b803b16ea0a6436a83eb0086172c2e487210ada199404180771496298c007845d17ed01de002802d16ea0a6437b86d50e421fcc03b87d681070a6437b86d50e4220942318b4880ef001411286f7005a0bcc5ba829907061b54375800d0fa601cc411863f00ee0b2c167900f0d6e176423184ef112101de36a8299049640a4007845b124d010e002802d05e62dd414c897d0dd60034021805580ea19ba021c2990af60104500403b805a00143bc82a3005a1de403b803b0246172c00282a50dee1bac00687210cca010c53184630fe62a6c411807319de34141ab8c9480870014016877900ee1bdc01d85cb0e42199402185c90c8a04e415280551246118c4558e03051632da02ac043000a0e0c112802d0ef21bac00680770dee00ec2e587210cca172432283eb0e0a3e9c493800f0032019c06982cd16b60b3c2ec87b109de184428487f30fae208c28f836c807700140168779054600b43bc807700860014375800d0076012402a886f149501de38c801a80ab010c002802d0dd600343bc803b12fa0fac15286f7044a0124068886f059e249c3db86b70bb219bc08b8219042a066434b856708c61c82024c5c50cca015c337403b80aa02941528cef0092331c6828b3d167e1c1c01d886f019a249c0228699088e328c67e8cf7080a1fa455f84390da20632021c005005a1de415286f70dd6003416a8299008e0f7436a8bf705c6010c08685cb02461c8433287f308d2208c0398cef1062014667788750135010e0168779000a0b5414c804717ee0a9437b822500a2340c02180770ba6253c1c783eb216e05c40cd4077805a3c14375800d1b62044c3374051805a1de416a800505320a9437b86eb001a0144525894f10de19bc2e28a9b0cca1fcc03888de80a300b43bc800505aa0a640238bf70042089437b86d507f601440c685d280a300b43bc800505aa0a641ee82e3008e0a9403c86eb001a0e74028866f022e0854283892710de1714332805780e21fca028c3eb06860894677809b1a0a33fc43d88730d8a203444084e50776))) (q (q (ReplayFast.packedGroup 6 0xfac1c7866508760d0c11280050fda28fc7c082e30e9224e402587d70ef6111c23180d900be0db40528edb1dfe357c7838f031dee3c0404c872709061b9c295800a814b039405240d980361c743e387cb0fe6151c2ab88c119fd02ce021801b08ba00a407c8043002e00bc1c2831704da006c3da83eb0cca018c11280050fda24e4223845101e61c743e387cb0a4629542fb4043800a00a400b8385062e0e3c1a1802f188a018c59b8927003619940cf80f3008611a42a38cef1a0a02cc06c4043800a005c014802f00c6249c1c283170db62cdc33286ff003603cc0cf8fa708da1fb431f8749209e17345d3869518d2010c41c40f380360e1418b838f0686311409685c9027a0b8c7268e330522036468240e5828e036408a82911ae103666808c8919ca33f404c87e901e5029e33a8b6c80eb0a4406c402f8036005c150871f0f7a01d400b802900c6001414a846708d611840fa827b0d4e1ab438086ff005e029c4818a7d0b42445434b874b0b820b8c2c880e50202043c284820315361fcc8098c96821f1c7c3de80e701c9040634b81fd0a12039e05187d6814f005c01481f500c609ec37f8701000a0c5c08281010eae28cc2df85c105c61f5c07380a70a41039e3f987bd01ca2304053c50903fa0502017c005002e00a413e80750e3e0a5423081f500c609ec37f87010d5a1a9c3de810d0b92172c091812d0b861d2c18b82e31466029c54d87d7021600bc290850904061bac0068e4d1c66259c1df888510c20d6c74b83551d1d00be3f9810d01ca14a401786eb110a00341df813a81a30c6c3ab40b3828633ba03ac0170542006c03a801704ca00a41c78393070a0014151829508d60c5c2d080d1000a16843eb83eb005202843de801700c6089417184bb1272017c1b6821d01ca14a43f9863b0b82102c3e681030f16086410386eb03a6003412181ed104501d600b8029070a0a54091831680530154014403b88a21742014c01b021e00a400b8005007601d402e83eb029619940738117210a02ca08bc05d08c618fc13c86a7209e11a45d380528167001400b807500ba00ec014810f07d6052c33280e7012241dc31d80b30f6a117422891510f9a2e9c31140b3802e00a401d807500ba02442e287d7011200fc31d82790166413a073cc5718620a345f040b38f1611b43cf836d04321bac00682431046058487440758076043c002807508b2012201dc017054200ea055c74701a1028e46087f2807700a401d81cf022d01d603a803b907200a605180050ed200a401d813301561dcc48184591536199409780b281570f2c051c005005200ec22c810f026a01260168664807700143ba80ab000a005c01480a30b9205ac0738017000a012440f87ed00761174554416b8156001400b802901461dc42e585c907d608943a3874100362a6c33287d70fe6403c01d8049005a2d2c593813f1f561c042268451167214244608e4a814700a400b800502d60b2408785c90b96006c332813d062e4514016872b0706017409f874b0d4e028c0b6413d8db61fb4125874b08ba04f20b6c88f05be40040ef88aa8287050c644416b80520014332877102d600b409f8e4d03be38ca0b5c005002e00a405583eb00361dc411284bb06360e74226816b00ba026a0b5c029002e3e9c002874907d6006c3eb87710b963dac3a38a8d044a12ec332814502da1abc0b5842d066211b45d3865718d105ae3f9801b209e18dc1b688c102d505b600287491ed61d1c54687f3002e089400d84bb0fae199449c827900be003c1b688c117d205ae4c08f21052233fa073c3170e56039c3a5413d801e1ab413c412f933e0a3c46f40b39d2e36741b18e7280a7017431f8b0280931cac18d86db121d00a600b829b002e00142e485cb0052012409c859100a61cac3a586d700361f5c3f98e4b08ce11ac46086372042155a029c2c9052a0bd2024c029059202ac00b85c9052a0014880872b00921b643a54049802e0a5416482a3228a0a8413e804900a6066416440539abe344c64485e51ae901260c68d6e805302ac00b82a30b961724150829504fa043400282e300920c842c8803b016600a2024c0050e8e02ac2e585c907d6014c2a08f7f0a42004c00d8017052a0014151822508ce11ac23084bb00be24e41fb826515361bac0068823010201240af8df280a7006c055801705420fac0a285cb0b9204343eb8053022300343fe40e59e4a3a44790895119fd014e00287f3002e089425d829505c60a84151827d01ca0444431852900be014c49c86ed0e021a5c0ff850880a703940178053110a25a41df813b18e104463a4822504ca24e400d87d70976017c43140e59ade3a4479080e51e0102ce442888110c221cc05982351e4a36b47b18ee881673a5c4e98e7280a700bc44280298772369c6778053005100be4308f65049e02cc1d88e91005e0f62072c0332015016602c895281b711ac10940cb8b0628f2059ce93046a3c82055c76700090296337885b0df2145c15440778576199200bc0050ece005a02fc6370f2e1f3202cc00d12b1005e00280590e56005c36d831b0c0a017c02a8059000a005c18d86db0e561d2c00d85a108d60ab400d846708c21bac10c813c80bf0154087801700b2001418d86db0496010402f8664802f043c002805900ee1d143a482c900aa17242e285bf0b42) (ReplayFast.packedGroup 6 0x269c54d80390236211a01cca9b0fe2003409389a700da04643f985c50fae073c01c41198fe2003409389a7153601b41d28901106604640e54127801a06e473587f112c205840368679041e11ac2318d671b1203dc43581270b92199456980d709a6211c54d8b8d0fae094c0b387930afe189446d88e10b5a22643018601088506be006816100da273c423887701fa035c2828e6b0c7e2e34231816721a61bc447b88f90f162364424846b209e06bc13c82c904d61d342d891090fe6074e2e287d68237074c2df87d700da0e9448088330236072a0e9c5c10fe5073e1d481cb88d61992093c46b03c603bc0ca81e10a2a3e6c2e5914f086a01f401281c3024e02d4244849307f104660388118837311a403641b39cc60b642ae40b7816e21fc048411b8752046a0c2c6970fd6081453440d18f66422a036c06d01a2061410c806d200a05820d7c4c10615066631b85f5173a1f1c5bf40d18cf200344118f6f0c5e1fc40684185801a01b4411862f030a19e43f88f6f01a106165dc806d02c3047400284c5048103460068abf10162b4a048c7af09ee3652036c18501a201b2037c00d033101b600d800d0432208c337806f0fae308405c88f90e1e02443648b8d0f3e119c699866510de42140368cbc8123002c3f0800480df0034411866f04321d240378b8d0f3e119c29984dd012222a2037c67902c201bc2e287f280df01bc806868c81a3006c0d38185001a06bc5c6845d08ce199406887d70b961fcc0538b8e81a318dc3cf80d0835f05842e487d70aca050a0d5c7f112bd069e0068822833312d44e1418d824a08620c2c00d119a002c00b417984a613dc7594171862a298c3bc416d850623720b5c28706e10596151821a82970b942fc41478b4a08820a0c7d902c904ee00583c080bf1ec402f41338016134208ec00b0999043e0058d368043002c01040878342021a080c6a90889034600583ec8177186430340b789ee0612058c80f1005026e144851281270fac85b4017898e0012005c0170126002c0068a148127002c00b8b088017002c00d402f95a200344ff400b88d21bac00b84a5001a1a144e3845d15a200bc337800b147a07542c1874301a204ec049400b801a00bc337801708ba2b444e3809b15c204cc05b84cb0d2e086400689c715a2062c4ae8959094a119c33283af00162c042ea8637016226bc28289550c4200b407f810f02f21732058c58514d20f54709409b894a026c3c5879f076a0db204dc1db03161a140068017094a119c332806d161641f458081590c6e38942ab8af50a4e223405c884b109a210446b8c251e9e0404577402f801a005c4e3845d15a2062c3d786850f9e12940178a3d03aa160c83c80d1013a024c42a885716021d340ac8849113a38940f8846715ea199405d876d059204cc221899509960f443dd82510a1a19a2017c429002e00344e3845d005e2b844ae895908ce199404d89af0a0a03d41e5860f0c42413c3e683ad0e32109204dc00d15a21ebc3e7899509ee1db444e894b0d221d4407c402f8d2e003400b89c708ba2b440c587cf094a11dc0ed84ed099e0f4408e84670cca2c2c58085d50c6e026c07a80b1119620f4017409b95a213b423b87af094a2654285858514d21db4759889b113a22944a5871b0135047623b84cf03b61a143e784a50f161e7c219836d02c21b2447088eb11ca228c4288941013607cc23c87e6805f172c577863100e604740d7863702b2155c293855f01f1005e00d84690ffe006c3f889c91422005c0a384a5005e1e2c3cf8233160900be0a087f1094a005c0a38a111392132c466862f03aa19dc0178a81160a05645b785f315f1051e4ec800d1481005e40a87ff00361fc40a089c9028e08648028ad30316284426588cd134e19dc252814b160a119c5398ccf21ee005c57c414b934e02dc00541418ffe1fc4572801b08d2044400d8fd30fe227243178a11028e269c3408af90e920864252814108ce135445485c50121051e088801b0fe2272433b845d15a6119c3328b6d0287172c3f941418f161e7c1da8b0480eb136c03a413d876628f2099c133001a23342658ae0827705645808e2515e904ce50384cb13d104be66f87df19c104765778b01141e17240b081ab15e9043e38e85c6820b1e7c1ed41018b822bf207cc5c315f903ce31a85fe81e318d429a40e5a08e23d206cc8e711d6235c428858f0ca207ca068c4f907c902ce3f38a890c2d02960ee8a0280531364014409f8a921a3c0c587af101620f446c864b11d9026e3ea84868107075451b407589e613c45144055955a391c2078e00809301cc0d54043996638e41478dfe805300a434f8ad280530dfc014402f939222bc520402d9ff203c2014c4eb1461005e16b8af08017058489d902e800b015400b8029005e002c00287eb005a04a446883170036041423185c1012100b64a786ff00c6292c04d801a800b002c00b8029005e0e140028317003604742a68463023a15341128b2f013e014a002c017005200bc0058005008228fc031801b07d6052c22e85d28017005c014802f00c6002c5258049000a005c01480d1005e018c0058a4b0fd6253c6228a9b003619940cf87f30742117464b8f8100ea020a005c005001600bc22c86650ee200b2005c043003611740598043002e00a40178c45070a0c5c136801b0f6a)) (q (ReplayFast.packedGroup 6 0x85c691416f8ee21d9c03d832b0442006c3de826102de084c71c8cb31bfe254471e416f80361dc423586650efe0f1c0e381b708c61f344a6907281bf0f1c3324089807e10340e1841a80ef1dc43b3802d04220cac005822102de085403b88bb01be0e6c044826504b2006c235805f02fd022601f81c30111037e005876704220cac016816f042a01dc45d81c3007e100c06f4077801608843b8807b0656010c03b801b0cca11ac132817f00be096203bc04300ed05be14f85cb1efe04340b7811d08ee1dc40168343042201ec159832b02ee08e4109812d036908e602183b9110a22044308873046a389c47f8d2a836b0acc19581c1028905de2e5876704220cac45d81290736070c150914282df002c3b3811d005a0d0c108807b05660cac0bb803f11762fd411c810d0b96170c094813f059e0e6c0da8d1d053e05bc3b3821100f608847038bb11c1a37f448f801b01ce09f41308637022e2e1c2f68f5c8473085468e87d702221bac10bc0b90cdd05be7bf857302de17ac0a341778ee21d9c14f821100f60acc19582170b963dfc0bb4217842a32b47068dfd1a3a010c58f4177823a11dc3b88767042201ec159810d0b9604ac0bb8873110204441dd417791fe0b0c3938d408257330473b812b1ce903fe146900a81f7113423640f5825a085a079c6370c7e05fa056c129078d02a60f1811c805b0474016850504220cac0548767073902a607a80ff0b9900b618086350baa04740f185050d2e0844195800b044200b443b819502ee03ec32e84a3015a0fbc1f880a8815b0a7c16982588153088411c8f5301e500b614f82a90c6a175408e81e30a0a1a5c10882b3001608844e588270336187c31080a9049e19742518f5305ee03cc056802c85ef18d40bd85eb007e1a72127c1e30d2e088412787130ebe0bdc3814301823a078c282869704421a24154829f01f6209c054824f0d5e0c02054c5c10a0a149405485cb178d0c0614f82110656002c110825906020bde132846c81f7170414f82a903c6141434b82110656002c1108877032a18f407d8525049e1abc3af830105ee3f8c189c66716e2128a187c30f001a211a187c11114150c360888a0e8617044457e43099b0610146c74305975e2e4c2028bbc86072ec45ca8405177d0bf67378dcf0812399217dc6af0f450be661b8cc485eb11341cd421b80160bd410d42f7854e08841088b6904b10bd60058e6a85e315fc65d873703650bae570800d140d0ba643289c685cb3c2c75c83591dc50b8e1718a0f0956281a16ec4c705b90b8e00684b515c1038e31f80e285c3097428442df8266005e00b86ea85bb12f42598a0285b31e4c57d42d78bb630542db829285930b8c7c34205840a0b2200ac015059106c60d882c885ab0b8c669414182820b22168c3e905910b3e51182c884d709ac16440e181c20b22166cae30591042608482c8812b0254164413b82760b22130c26105910b2e46282c881a70b8c06942c58f420b2212cc2590591095612a82c8857f288416442b787ce0b22125c24b059108f611e82c8856b0c8c16442b3866a0b22157c32f05910ab618e82c881930324164424985c60922154c74105910a9e1e282c8854b0f0c164429f8e8e0b22099c2e30265030e06182c8818b0314164429b85a20b22063c0c70591046608c82c8853310ac2168556847718cc11d42978ef204d431983c6852b109c8a1420587d6081208cc3eb0231068e1f581a280db0fac036402d87d600b2149c3eb106d09b61f5843481c70fac071409587d6025208fc3eb023d05de1f5817684c30fac25d406587d6019212fc3eb0e7d09761f5900e81770fac05d423987d608e212cc3eb127103b61f580ec84ab0fac5e0424f87d62d7a125c3eb133506761f5819c83cf0fac0f3424787d61e62122c3eb128d090e1f58f5884830fac7ad423f87d61ada012c3eb004908061008e6d069e367a11dc9270ef108de1f581c3074501d603a847d148107f67a390471ea502b61f58623106e07f405642338dae2de2118cff9091202d204dc55b0135088611081ab00b108863ff8058843b1dd419f421b957600344fb420d9cf63a242048dd0835f36340d78e348417082c5138a9f09ce2a62105c20b09c60f7a105c5a91471082646c854481d703ac0a2403b80d200ea102c22721d508061008e6106c6365a100c36906ba36620aec6ad02ba14920fbc687019d07b63cb85e2803f007c0f641998c723e048938a25019d007e00f897309ee06620f6c99912ee13d44c740cd8c76034200fc4f90331005600f80150446089c53380cd0e920ce208dc0991801010e021811b195a0a44704406196e2040c0f6806083e72dc41ce83970dfa18cc44881ed80323e8a0efc685098a0fd20eec27514c629a435387b3174e1f320e7c787083106e613a82730d5e00641fb41af86ca384a0ccc98709f625d20b0cb271809049e2cd86e28237010c146828b197104661a0833d048a3f72078c01907c100e600681ab007101b60ca820f080100e600d806d032a1a5c006863f037205844b08e6b0fe213140028133024e269c01c8877035e05dc2ea81190fe61c74068805f12722f043cd80f0823300340dc816100da00e44e7884712c21fc409389a7035e21dc0bb80d71cd613140028133078a0e9447b88d9095a16c43eb874d033100e63f8800d024e) (ReplayFast.packedGroup 6 0xa34360835b02da05a442e88670f7a3e1447784710e1610ec2ac8121214636aa015cebf1d5200ac6a3415580ba038c05a808900020a7c25482110566002c3b381551d5e353c76b802b813200ac1ad4155851a070c01f86c102aa08d48ab8d7d1aba3dfc2ac814a82ab1ba442e88671f0a23bc0df87090e161ef42ac8471214610ec0908db481130224000805d0e0a02d414f84a90656086c2e58f7f02aa12a4110801b01ce09841ed40e38002017438280b509520cac110821b00361f5c13083db0f9a285c31d80a302a9022602e828d0002017438280b50016088400d866504c201d61ed8160807732342038c8680070a846314001800201d405a84a91eaa017436082b30656000c044886711de006c154802d06561ef438486e50dce00ec61e86950ec5000e0008075016a12a47aa805d0d820844159800b01c606043728aa50dfa1ef43848909121621cc42f91571e6635640018d7a8303000400580b5005a088412c801b0f2e060413b827508c642220c0c0b500160586235817e80573f0c01540e38fde01d411a886711de0174360801b04421c2437282590e1a1564254879701cd00ee005894d005a00ec2358160807709dc13a81810075000600d80b500f60174382832b01c60aec0e182b3042212a47aa807500021b040b040018d8224244858f8510be08d48ab8f330112352c6ac80010dd218aa0b0c7bd0016088438486e504b21e5c0bf40e380ea1992044c23522ae358203ac00b02de02d44a6805d0e0a00b4108807b065609f403a83c70aea02440e1846d1a16022203ac28d04fa024463181610cc2198c22684a308fe30ca02ec0b5005a0844195800b01c61dc403a827d00ba2534105809118c5017613e821b001607142038c49188e3bec631828b038e017467c41c584fa002c63c8f1318f60a2c6318d0d038a017601f805d22ca410203ac0e30ee200b410882b30656086c03a8251080e3bd47898d810ece3cbc48f834b022a0a741508d0c84a301d43b8821105660cac78b8d691df63b94365803301323ccc42e887300561d9c78a416f844209840b741818032003c2f487a50c7e060203ac94d01c61dc405a802d0422002c1108665041601d4034806704d209643c0862301231f242f487a480eb084401680e30ee2082c4a680750c1a1884229911a80eb084401680e30ee2082c05a86650f161cdc005825100ea1bb4226814904f62a94235809084a319944a6878b053e0aa401687370016088451d90c304861f2423584610dfa446c04890fe80eb084403a814f8152128c08e4075842200b40718771041602d4332894d1456395c03a84a3029e006c3e4846b08c2069488d420b8d2e198433186ed094611fc63241559e1e101c77c40e38ee200b4108832b01c63adc77087671e220d7454d40e38422038c75687671da20d2c09f40e38422038c09fc02d1535038e1a283510ece3bca06fc2bb01bd02d6105800b016a2dcc3c1801b027e1e2c254802d04221cdc08e81e30946134c28186eb0436129400680390d0a1f5c1b68b09005e059c3e780b30fce208c49d894308d62264474858520ae15da05ac01b027e02d434b820b129a0a7c25482a904421e5c12c8155032a038c17080cd1179055600d822104161e5c12c8711005a1e2c09f826102aa0aac39b8091894a1bac0888a9b00721a144118b09005e1f3c3d784f703161f9c49d8899128a110c048825116ce2bf2155c737094a1d743758111153600e43428b09005e2bf43e780911ffa1f9a0bbcb8f15a1055634b800b03420aac281811c827f006c3b8820b129a00b403d832b05ea084c10a863f08c611ac09f85cb02aa05da17ac02d0ee20bdc17a851085ef1d9c195807b042200b41058771129a0bdc54d80ff0c7e118c235866502c22f2c71a42f782221dc4573802d153613d427d8ad305eb118c07fc4a900f60acc195821b0dd604443eb88230b12057c6db8dbd1b8e345401980fe859f0c246c3420b80360b3c10542d3842a0152167c63f023a0884130904f04c50b0e1d483a70cdd082e1108261023a098c25487370416413a131c29f04b2090c2fb420b8436129431d86370dd61f5c1b681110fe6059c26b88230ca602ca03ac20b022201d2106c20d049f093c6f184071bd5093e202881c842f085c5cf421f8436271c4718b00840f11243c2841f043e081a11cc4470371085e2028c2a839b072402a4177853a098c367800d143a29843798a6a80ab01540bb41b597ce19c20bbc32d1b9905be3c0912082ab05841e340b3843612943c9867d0165045e34a85b4805b12a401640778016123c0aa83f2805b045c03b87710ece084403d82b30656086c0b7802d00861f5c3758111104616240af8dbb1a2a36f448f8dca805b00b4109416f822e1dc43b3821100f60cac110816f039a05dc096811d059e0e6c00d826108d61f343328fa7129a1dfc634417782de00b410a416f822e1dc403d832b008619940a3c46b003504a617a839c822f01dc3b88767053e00b4108807b05660cac110821b00361f5c08886eb04c2045c10988230b12057c6dd8d151b7a36dc6e58dc7051a247a08bc01b0ee21d9c005863f08d6118c3e68665129a045c32b8575028e0bec2874117837a11ac31f81170c460e6c2db8c750a9e04a42e64077805a01dc0b781c30fae1bac088802d02de0acc195821302ee)))) (q (q (q (ReplayFast.packedGroup 6 0x18fc2358585054e06c43bc8f810e3a2e942ab402d83aa129434281ee8047390c70284051b85001e230800b000e1b7c5d3800101b608b423587c70ef2002411e817d0f16086c28886eb02222a6c02d88230c6e057c0168dbd004636ea016c6370dbe002c1108431175217b405d802c8047002c1a283471b862f1470c8431084e053488d40098f160884409879700b5001e235822d0f8e036c3c5800108c21f243e187790012006400e8013005a001c3ad875f023a121401f82bb029200dc011849b00b7086c005811106da208c1f186f110c900de08e81e50f16088410d83030946055c37581110cba061c411824520da0db2003c22d00021de410d8ff7057600fc003853d091a122c01b82ce807f34fc162808b221500de10d86eb02222a6c41181af069e057c6dc402d8bb6004c00e8019001608840a8817f175205343cb879b022e0474409810b0f523fdc01286fb0c4624b45d98bbb069a2a6a012c243040a128a004c22d0f8e00043bc87c30f92118423580db001608847a9800905761bf4012817f084e1e5c3cd825504f500963e3822d01b611ac23087c90f8600043bc800b1ea6002415d821b06060c14647821b08c2002c7a9846b01b608b43e380010ef21f243e18009057607d416783050606088425281a5223602541c386eb022234fc12d8823015e057c71881131b79002610d800b0fca0c0c182805b034a188c2b481170665000e000800b044205fc20184270bde05442f68109004900060058001006e448c004802d01b600b400080370016000c891877108d603fa016c001006e002c01f8f5302a6004c00c8221053e448c3c28259046625343b882a9005a01ec19581b90cca15d41e382e1019a11b404686fb0392018a01fc0090006002c000803722461dc4231821301fd00260018001006e1e1400582210012448c12c823302de25343b8802d00f60cac34b800b044218dc3c2811d01ca00fc7a9801d0026054c11882931fc6154c60a812501bd00fe8028463066d000e1548001006e1e1400582210012448c0018259046618dc20f894d0ee212a4016807b0656108c0a88a6d0bda00fc34b80e50342021c33880e902b900fe230800b08c61994109817b007e010a01bc05d028e088400d826100d2084c0058771003600dc07f406980ba1dc439b82210dd6003401c801b1612098423583db0f9e208c059836c80bb01740058221023a1dc4000802d00f60cac00d8261003e118c11c9005208e063406f405d801600b4000823900ba1dc403d832b0b9619941e3873906561dc403d800b005a000411c87670cca0174031c0ad18822a6a02ec001005a0844195800b042a1d9c11c866515360b0c80d402b8c72033c7bf85f0803f25bc3e640098002122408e400389221f6a000c01f000200b4108807b0012000c34b86610cc61bb4251847f17c50026015801f000202d4108807b056608842ec800905da2cb45a98259022a1bf437b8beb03d2247a001c01b0056007c00080b5095200b4108807b001601747aa80910f8e000c631846b08c201a437e8c1900c604aa034c22104b209ec02f908880c72a6c3f9834b1d423a742ad8ccc80bb007c05a802d001601740798c6280bb002c1108261003e02d41518074806f0f6c0bf402b8ece0cac03d802d016a000400f82111ce23a1c0158bdb17b2002c54d801b06c60d8423584611b3639fc0318511040609ec1c88fe280572f6c5ec800b18c6071c07d80371cfd007e00f800100f600ac704811d0442006c13087110f8e098a015c0b50382047405a829f0422002c110817f0432084c08680a900ba00ac30f81ff0946090c3b387710e0501761108261003500ae1088697003e000405a807b05660cac005806900360a7c154822105c200ac12c879704c500ae38886fb1d0634f473b803b123e3a8200fc221003e017413084630056084c08e81a100d3140c22b402b803e0174005822108c61c1405a807b065611840158575078e0bb401f811d02fe100c14a863703da067406882588057007c000821100f60acc195802b0239017600f8705016a01ec195805d0386117c1e382fe80bb007c3828001016a084403d82b30656410413e82bb023a00ac5158219024a411a015c477087637f46ff8dfb1a3a1ba41a2811a803f1c1405a807b0656002c00f846f08e2070c15d401f801602d4382802b01e6007a015c00b065601ec05a802b007709f41e381c308d900ae000821b094a02d40ac878b08262254422807b0656199415d846b00d604440d48822803f08841308c72800301ec02e8705065600ac06f802d0076038c000813704e5000607180b50076071c0e081b700560224000805d05660cac110806300d20c1c00f845304e229542fb8258803f00b4195800b08de09d40c287bd0dca144400f897f06220a3467840e3828e00ee015800100ba02d401682b30016086c0718121003609f436087bd08c209ec37283110e12242c42f91570075048614f82a9044201a4033908904d2099c12c8471217a198417040e38002017438280b500160884820826101c60f6c84440e3801602d482080fb0f7a00ac02e802d04220cac4ce82770dca0c4464b813e8057022405a803f0386150c05a81c3007e022402e82110566086c00580e3051a0554203876700561ba40908d6b1aa61c9c0a589a90ab2428c68841218dd2) (ReplayFast.packedGroup 6 0x222a01bc00b026604742468035000234fc29b871d0c7e413c231846b006e09e4287806710de04e40e8403784361994375836d01ce059c6f38ddd04fe374a01ac13308d618fc10d800b1f020ad402086650dd6413c01b88390b961724025803505620c9c2ab836d01ce059c6f38ca7050a377201ac11d0082002c2358f810266000401b88390b92118c5b8849100ee0ad431f80348097118c235863f0016012a01bc63f0082413c231846b001600dc025c05104f200647d24037821a00dc231811d008212240888177042a04cc15a846b0cca002c0be863f20e22a6c15f8761072e1dac00f8fa50c3200740304037823a01042448133056a11ac332800b1f02043431f904f02221bac2318b71032a3e6c84d8039007e2cdc584803715360b0c0bc4037823a1224375868521361a5c1eb81330436129415f876101fa1dac5c3861d010e17ec5d685570fe60db43138793082100d600f8fa50ef21864043801d006e06d2018c03501320b1c2c580308083002c110863f209e04cc0be82b508d63e047cb8001023a118c33286eb0096197432f90bd0946014c00f877902b6010434487d7107605cc0ba81c1038602c405c883900da03ac288404182660ad4000877902b60444375866502fa002c7c08f97023a11dc10d81f70b9216fc2e2836d0cde1fcc0b38071008214742828395042a0c1c0e180a1019a36ea020c66500161aa43ad8a8d049a2a6c02082c3193d014e11086d5047e1dac068404b8016088431f81110dd6413c09982b500020474235821b03320db40b3804b0daa2fdc38e82430fe642f411f808900a61f5c0d9885880a71604416404b88d6002c0cc82210c7e0444332904f026605f415a8f811f2e08ac000811d08c6007c30e877900a62a3402581830382070c3548c0303ce09e43f980b101f61f5c2e485bf057a19bc28e84a3072a0c1a07dc36d0c4e086c37581670222129417880b9131620e456582d880a704cc15a8463001611ac00f86190c26187410d86eb03320db40b381110cca3e047cb81030392014c07d87d7014202e441c85cb01ce1e4c6fb40a1931202841438d1681f7002c020824d0d52000415a877902fa3e047cb85bf0b8a14742cc83431b7a36e407d816b1b05040e0998001056a1de4235800b03320db4375817d1f023e5c115811d21762eb43f981030fae16fc2e482bd0b4e085433686190c261cb459a851c8207189c10d8167094a1e4c4c54029820600a206cc21b094a059c29480d908a9040e270800d007200fc58484ed05d5027604e8e0481ff087c0398aee81f738a472e8d2d1236396a07acdfb1c2a101c70e409381262ec204ecdc3081e3962041c20d013a0bf4143808281df2ecc5e48bb102da2d4204ec24f051a09fc04e40cd9b9224fc6e240b5996a32b4056c407197900b627c802c814b078c0ca8221041e03bc0f08d8904da122411b40a19ad2346c2048d80813b377c75e84091da5024e5e88407177d024604880931e3210146fc4093881e101c6f640919d4a375c2048e8c81073a8c6ea84091d1501ee4d98039138d004602e85850072004202dc05b03b6020a02dc0a513ad013e04390ba808f0be461b8cfb081e3282008c9fd04a627aa004c2210f921f0c3e3877922560e341c98011012211ac00482ef01be028409190a30ad245f4597829280131f1c3bc8395071a0e4c008809108d60884004819b012500263c587c7010200443bc8395071a0e4c048846108d61b7c3af875b00f619043cb836d01ea0024002849908e6033401489350169002636f846b08c21f1c004877880231f1c3bc8393071a0e543ad874d22561d7c06b87c30f16003c008809d04561b7c399804f0c82011c03d879705e60db4099823d00b602b40ca840b02061fcc2e487d70cf6238446c9109061e0c2a02dc4a5010211b422b805b034243cc08185c90fae262c0b180f38222208a056c7c70ef20e4c1c6839522561f2423584630122003c00880131f8202741648733086e190416581d10f0604b40a78102813b0bbc01e80de8123199451282ef01be02b4050825700f901165cb85e0800f005c04e4003802e006c08e8133000e000400182cc800f10bc36f8a8d0096001c2358505033605ea001c01b023a04cc3e387c3085e02440878045055e000c079846b038606dc332803b0efe41ca079c42f1f7611b40a689af000d000e11084630a0205fc201800317521e5c3cd819d16aa0092074c0170ef21f1c094839b054611ba06ac223044e0b9a031c06301a9039600582e880b7102c02d903108ad033e22e8080802f0a9c067801681c7130c04040db8c76036a031c0631d9e0a046844063851e018a06dc7cd1432091a06ace9b1cd20a2466440d18cb61eb202ec05d14dd033e09982a6819b12e44da89c1095e270a05dc7310e520b9a05aca2d146d02ce3988778815334cc68e84071a49025610e831681030254040409d90261de204ac00d0ffe27da046c7b301a9014e231805281171c540cf408985520502043c44b039d01ee1148785047d01d634788c280d70ae409840538542014a034c521152614fc5ba40638506336202ec03913b9016e3068b6a807f2b4401c89fc806f16cc397402d8036003410d81d5094a3ce442a884918da00b40ac811d0f5e215c44e818f02be000400584430d0a1f3c3f881f1013a271c58080af0e9a)) (q (ReplayFast.packedGroup 6 0x2600f87c70266000400f800b00063d4c00c846b001206e400b823a801304cc000801f08d6002c0018a870cca3d4c0098a25003a12342488b71083e002419485750021002600482150266007c235800b00063d4c0098a250f7a03bc00f800b0006002410a87c31ea6064c5b8863f08d6108c0e880130049002600f8003083e11ac31f800b04421a5c004800f08c62a1c7a98b710922123424481fd003a004c09980010f86004400b82d68023165c69f400f8006007c10782068013108400984631f81000e005801f00221b7c2358249000222fc1b387951f2e000c007821510720c1c00489d4801f007c00886df001611ac1248ba7117e003c00083670f2a3e5c00187c70f86118c31f8697032a2a543118779107219943758117066602c405c81d28023009c0998001002206c408e4011804600440998463061a00bc09e8111005a2c22011c0110006118c10d84a5042a1bac54d81110a2205dc01584f503f2008a015c11115cd004631f800b08c611ac34b81dd032a009c09980010006007c3e3821b023a11dc41c86650dd62a6c0888039007e004458487cf09ee02dc57e8031091600ac01b81c30b7e1f5c05c8d171a6a10146a3403783a2170402687f300e2320c66d8cdf127e3342015c21b0382072401585c100ae32fa018cf9b0392018a013c01f0f8e04cc194803100061f0c235821b004e00d60218664804f18fc0e181bd007a0c0c0134031823a000c10a8133149e07240dd82ad0652000400f87c70f86118c235863f0ef200c43118fa701bd00c60f1800b0626168c06f4027860a009682181968007007c3e387c308c611ac31f8003023a009401381330442086c00082a50cca0b3406280c3006a00c40f4821717b100d603f81e7046d00c61e3877f1f4e224431181930d61009e1a1810d003e1f1c231846b00163e5c7c086df04921e541b388bf02fa003c0138665006a02c401880370076338c770809b1dbd00d645f800f00161b7c12480010f2a08ea018c001068611dc086801f0f8e1f0c31f800b044202c404c82c110f2208405f80bd0062002400385c30b9603a40a287970666028c0dd8c348063003404c88750581009608e84770c7e002c11080030346043400f87c708c611ac01280351f2e3e0436f82490f2a22fc0be800f04e6199428880b1008200c402283451535011654d8c93068e0a4476740318a2200040888a9b02ee0b9412980311d6901062888037022200ec76e8ed9087a05da01dc287050a33aa01bccd11d5a0a447534035804a007c3e3846308d604cc0008b4702e2037a015ccd5080a377c1478c9a804b047400582210006007c2358367010a01fc0f38985046e04cc000824b05362d1c17740038266000400f800308d610dc3e38463001619945a381710075007e0e5801f008a00dc01a81c1038604cc000821b004a383c3ef8e0a804b0a040568cb4803f072c0228041003e00dc01a811d0266118c31f82210436413c38c871d0dd6090c3f990bd004a20e410a8071012603d40e18b2902c90096110823f040a1fcc1218001168e34fc05780c70fae1a1406c836d0056040432f88130a220092022c041003e00dc01a813300020474231846b0436011402a81c9008e072c027804b0dee09d415281390599013e10d8285168e0832025c2fd0096103c2028ec0809737842038dda808b0b4c10d4041803e00dc01a813300020474231846b0c7e088410d81e3008202440d1904f0e32199437581111072090c01c803f217a2c24012823f0fba14140448a9b016e2bf2020c11d003e056402080a501ee04cc00086eb02220db438e8b470b9200e43f987d703662bf2020c1c1023a20e441a86970c7e002c231846b03ba007c09980010cca1c740e18040803f00dc01a813308c611ac005801f0f66012c41c86650dd6013c02281c1038617143eb80b90436010c19480a8808b11ac2318035006e002c00f87b30096086c16981330002086c01b80350122013c231800b08d6007c08886eb0cca1ecc0258839023a00e401f85c116122bf43ee80b7153621dc00b8b370089013e231800b08d6007c3328035006e1ecc025883904361fcc038804f039a011a027c463001611ac00f8035006e1ecc02588390cca1fcc038821b0382070c05a404b8266000408e8665168e01142878275036204e402140458436002c01d8082806f00d40998001023a118c235863f0016123401b801f1f4a1ecc00c8279008a012c3328b47052e34fa025c133000220e4078804f042a199406f8017008101162358463001600dc00f87b30c7e3e9400c8279010e1eac30c811d0912123403b80350266000410d85cb1072199408880451f7e05dc04e80cb15ce1fc40fd8aab036209ac00b8761234a07ca022c2150bf6037c2e08017035900de3bb8036808304443f9801100e204ba01bc11d091a00d409980011a7e01e4099811d091a00d40008d3f0e3a18fc82784890016118c5b8846b044200dc41d877d203205cc0ba8f350cae1ec40b281b703861994088817700821b0c076804480830e5c54d8c9104a61dac6d0828b040100de099811d091a00d40008d3f006e161c06380c9023a122441c800b0266123401a80011a7e14dc38e846316e201dc23b846b0436199437587f306da01c40b3804100fa0c7c10a8b9500d5010664c8c9d193e32a4652822f068e) (ReplayFast.packedGroup 5 0x1c743f987110e321c1416f8033002e0014254802d0b7e009c005801f018e20e4375811100e200d4171801d0d66047a01ac3a5108e18b447e402785be006c38f86650e3a1fcc0198005090a11a4079845d00061bac171867916d9007611186d50e22004200acae7000614440238d928013002c007801d002a002401a40158e8a02aa004c033001e0054004846904ba004410c87110ebe00dc01340358066003c00e800b007612a4437846904321dc4013c4670cca4214021401585aa0052008c24704ba004200ec00f001604e409a8771003600cc2338034801300fc00e80270d5a003c00585a102460e6c15480d3000a006c0048278807f002c00786b30d6a1ab401f82a8803b009c00e86b30d5a1ad4005803b04b1011e27a876515550116382871f0ac21992020c62d16c500fe12f8f74807b11a4019403b85ba001201bc55504de1c0a019c0810063001426286ea80270aa4009402f84c2004c12e400180020252009c001002500b600080d4804f000405d4025800201a200ac0010029008e0008118803f0004179401d80022782007c001062d0036000824080170004173400988ce038a002c0050003000400d400393e205da000c11100120034007800b0006086408e9005000211b2007c009001e006601c86ea801f0474001800900f600342528a0f000201742e58aef00e6086c0af8685001e41f40d4864d107a00645db8ad0803318c4584818b0f5e40dc07c400f8006002c802846c801b000c00481110dd600e400584a504360034580867f001e0174001807b0b9603fa007c05d007201ec10c866f07ea11b40ed8018801b044400486eb0072000c23080e48013003400184a500110036375800d0006086c000801d0056003c33785cb0fe618c471f401d8006069a000c00102220072000c0010222007a000c13300021c7c11687790e9a1184001821b0432172c2e186eb02221fcc01c807b007e18c4584809f15f9007e230801d007e04cc000871f045a1de413e800300f6086c3a681330002017c11084a5023a1bac01c815f1612255c4ad87af0d0a1f3c00f878b0f36095455384f70d2225244a5884911260b6c44e81eb03de104c0c8803318c207640eb9096803f078c34b874d00be18dc11087cd209e18840328f410a2a2bd426980d70b721a444bd8afc803b11840998003043600ac0bb88230dd607540c4802d161218bc8244019a00a0baa009c0b305e500461d6823e801f044433286eb0056208c0ea81de80130444375802b06da22bc411400388c6007c235800b00063d4c0098a25150e064c24684230c7e00240998001001e0b140e8400f826600045a381391a7d))) (q (q (ReplayFast.packedGroup 4 0x170c0738025108e003c75a843f00e90076000800b001a0b7c00d8033002e1a9c35580c10f3a0a7c2338023024e037c33287d7026a333c41c400b8ffe06aa004c001001a0b7c00d8033002e089400e8003003e1214004800b0fae004c00882650cca009e66788390b96029c3f9401f80360074014800e803b1174019400f80021bac01c847b0055000600282e300b2003416f801b0066005c24282b700121f5c00087f30c76002c009846908ce004412e808b0ebe00dc827810501b6003c2e59085145e302a009c6b30552001a005c0c1053e002a004c4850066005c16884a90eb61d7c00580c1002100062c3855900360b7c242800901ce0db402c80050fc61f840888000801300cc00b863700123dac14c40018b0e156400d803305be0adc001848508ee00341fe8017068600142ee8593004a02bc09d800101c2004c00f802f0cca025c00884690ece00dc079808f00e6062c02484c919d1003601387d700361c7c332871d0fe61c1401980050dd60444342800d05c6010447d88cf003a211c01685c3107100b600282e300361c743f986eb007200ac02088fb119e044402d862d008a214c22e8028803b1fcc0028a5100e62054037400d80361c4438c82df0066005c242800904460074121875b05521cd433684170019009e00d871f0cca) (ReplayFast.packedGroup 3 0x1c00180091f9e23ec067884100e606a40af86ea801319e437540078cee2db2000c01b000a00cc16f800d000200f4079862f000e1464233845d0cca000c0c580090fae0b443a68761108e17242e288390fe6158c866883d0c860822004c01b0066117400184670cca000401e802701e5001e00d803308ba0024000800b001a0b7c00d8033002e1ef4001801d00260974082836d001e1abc3af808d000e0b4406d878b0e6e14843eb80e70fe6164c2168f0d1d6a05b4740400f8002003400d803300160024001801d05be004c12e810506da19cc2e78111031618bc00b824708ce1f34332863b0fe601cc87b88390b92)) (q (ReplayFast.packedGroup 2 0x161453487e3098e1f8476a829f05520042003c0070fe6000454d801b0dd6044401c802b001620e400480dd0062020422e80150b82041a005c143000f18b400380f3003200ac0008a9b00361bac35284630005002637580390429001e31680011536006c00386650dd6044401c8ae70d4a118400140078036) (q (ReplayFast.packedGroup 1 0x2c2400180050fc200cc004836d00361994005846901e5002e36488a10ed90026010800700b2000400d80050baa18dc3cf845d0dd604441718467209e) (ReplayFast.packedGroup 0 0x88803300361bac22e80330036119c0008a9b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28395 : (runProg 6 (evenMask 217) (s28395,get4 s28395 0) p28395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h92 h96 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3283 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R (R Z5137 u78 78) u127 127),Z758,Z758⟩,⟨Z1313,Z6384,Z1313,Z1313⟩,⟨(R u43 Z2222 43),(R Z7296 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z176,Z3545,Z176,Z176⟩,⟨Z992,(R Z5416 u127 127),Z992,Z992⟩,⟨Z1471,(R Z6715 u16 16),Z1471,Z1471⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7427,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z347,Z3764,Z347,Z347⟩,⟨Z1110,(R (R Z5774 u96 96) u112 112),Z1110,Z1110⟩,⟨Z1609,Z6851,Z1609,Z1609⟩,⟨(R u113 Z2617 113),Z7653,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z509,(R Z4798 u127 127),Z509,Z509⟩,⟨Z1184,Z6128,Z1184,Z1184⟩,⟨(R u109 Z1924 109),Z7029,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5211,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1342,Z6436,Z1342,Z1342⟩,⟨(R u107 Z2240 107),(R Z7321 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1023 92),(R Z5542 u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1517,Z6753,Z1517,Z1517⟩,⟨(R u49 Z2495 49),Z7480,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z382,Z3822,Z382,Z382⟩,⟨Z1131,Z5906,Z1131,Z1131⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6919 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2678,Z7777,Z2678,Z2678⟩⟩,⟨⟨(R u107 Z557 107),(R Z4862 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1200,Z6188,Z1200,Z1200⟩,⟨(R u104 Z1985 104),Z7083,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R Z2993 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R (R Z5276 u96 96) u127 127),Z923,Z923⟩,⟨(R Z1383 u28 28),Z6500,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2298 45),(R Z7344 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z273,Z3635,Z273,Z273⟩,⟨Z1063,Z5617,Z1063,Z1063⟩,⟨Z1536,Z6780,Z1536,Z1536⟩,⟨(R u49 Z2526 49),Z7520,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u104 Z398 104),Z3876,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1147,Z6000,Z1147,Z1147⟩,⟨Z1780,Z6943,Z1780,Z1780⟩,(R u120 Z2764 120)⟩,⟨⟨(R u92 Z603 92),(R Z4992 u96 96),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1228,(R Z6260 u16 16),Z1228,Z1228⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z7179 u16 16),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,(R Z5353 u96 96),Z967,Z967⟩,⟨(R u92 Z1448 92),Z6596,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2320 109),Z7398,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z310,Z3707,Z310,Z310⟩,⟨Z1094,(R (R Z5712 u96 96) u112 112),Z1094,Z1094⟩,⟨Z1579,Z6804,Z1579,Z1579⟩,⟨(R u113 Z2558 113),Z7573,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,(R (R Z4588 u96 96) u127 127),Z472,Z472⟩,⟨Z1163,Z6066,Z1163,Z1163⟩,⟨(R Z1862 u40 40),Z6975,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u120 Z2823 120)⟩,⟨⟨(R u109 Z659 109),(R (R Z5087 u78 78) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1278,Z6316,Z1278,Z1278⟩,⟨Z2176,Z7213,Z2176,Z2176⟩,(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,(R (R Z5147 u78 78) u127 127),Z774,Z774⟩,⟨Z1317,Z6402,Z1317,Z1317⟩,⟨(R u107 Z2227 107),(R Z7302 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z188,Z3551,Z188,Z188⟩,⟨Z999,(R (R Z5468 u96 96) u112 112),Z999,Z999⟩,⟨Z1493,Z6722,Z1493,Z1493⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7432,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z351,Z3793,Z351,Z351⟩,⟨Z1114,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1114,Z1114⟩,⟨(R Z1619 u96 96),Z6858,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2650 u56 56),Z7658,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4815,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1188,Z6144,Z1188,Z1188⟩,⟨Z1949,(R Z7054 u16 16),Z1949,Z1949⟩,Z2942⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5225 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1346 92),Z6444,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2245 43),(R Z7327 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3598,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1027,(R Z5548 u96 96),Z1027,Z1027⟩,⟨Z1522,Z6760,Z1522,Z1522⟩,⟨(R u113 Z2507 113),Z7490,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3830,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1135,(R Z5966 u16 16),Z1135,Z1135⟩,⟨Z1742,(R Z6924 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2708 113),Z7788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4870,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1207,Z6208,Z1207,Z1207⟩,⟨Z2012,Z7119,Z2012,Z2012⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z931,(R Z5322 u112 112),Z931,Z931⟩,⟨(R u92 Z1389 92),Z6516,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2305 45),(R Z7362 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z292,Z3649,Z292,Z292⟩,⟨Z1068,(R Z5653 u96 96),Z1068,Z1068⟩,⟨Z1540,Z6785,Z1540,Z1540⟩,⟨(R u49 Z2530 49),Z7535,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1151,Z6020,Z1151,Z1151⟩,⟨(R u43 Z1789 43),Z6950,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u92 Z608 92),(R (R Z5020 u96 96) u127 127),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u120 Z1234 120),(R Z6276 u16 16),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R Z7184 u16 16),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u92 Z3094 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R Z5372 u127 127),Z972,Z972⟩,⟨(R u92 Z1455 92),Z6620,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u109 Z2324 109),Z7403,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z328,Z3713,Z328,Z328⟩,⟨Z1098,(R (R Z5746 u112 112) u127 127),Z1098,Z1098⟩,⟨Z1583,Z6811,Z1583,Z1583⟩,⟨(R u49 Z2579 49),Z7598,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z480,(R (R Z4708 u112 112) u127 127),Z480,Z480⟩,⟨Z1167,Z6076,Z1167,Z1167⟩,⟨(R u104 Z1870 104),Z6987,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u120 Z2870 120)⟩,⟨⟨Z688,(R (R Z5097 u78 78) u112 112),Z688,Z688⟩,⟨Z1283,Z6336,Z1283,Z1283⟩,⟨Z2197,Z7233,Z2197,Z2197⟩,(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R Z5156 u78 78) u96 96) u127 127),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1330 u28 28),Z6416,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2232 107),(R Z7307 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z192,Z3560,Z192,Z192⟩,⟨Z1008,(R (R Z5502 u112 112) u127 127),Z1008,Z1008⟩,⟨Z1499,Z6735,Z1499,Z1499⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7454,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z356,Z3800,Z356,Z356⟩,⟨Z1123,(R Z5795 u127 127),Z1123,Z1123⟩,⟨(R (R Z1623 u96 96) u127 127),Z6890,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u120 Z2659 120),Z7679,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4828 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1192,Z6164,Z1192,Z1192⟩,⟨(R Z1967 u40 40),(R Z7059 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2962⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R Z5248 u96 96),Z904,Z904⟩,⟨Z1350,Z6460,Z1350,Z1350⟩,⟨(R u43 Z2251 43),(R Z7332 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z249,Z3614,Z249,Z249⟩,⟨Z1031,(R Z5588 u96 96),Z1031,Z1031⟩,⟨Z1527,(R Z6766 u16 16),Z1527,Z1527⟩,⟨(R u113 Z2513 113),Z7503,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z390,Z3848,Z390,Z390⟩,⟨Z1139,Z5976,Z1139,Z1139⟩,⟨Z1756,(R Z6929 u16 16),Z1756,Z1756⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4897 u112 112) u127 127),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1215,(R Z6236 u16 16),Z1215,Z1215⟩,⟨(R Z2021 u40 40),Z7141,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z936,(R Z5330 u96 96),Z936,Z936⟩,⟨(R u92 Z1394 92),Z6574,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2310 45),(R Z7367 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3656,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1076,(R (R Z5667 u96 96) u112 112),Z1076,Z1076⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6793,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2550 113),Z7558,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3979 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1155,(R Z6040 u16 16),Z1155,Z1155⟩,⟨(R u107 Z1819 107),Z6959,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2807⟩,⟨⟨Z613,(R Z5042 u112 112),Z613,Z613⟩,⟨(R u120 Z1243 120),(R Z6288 u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7190,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨⟨Z160,Z3506,Z160,Z160⟩,⟨Z982,(R Z5379 u96 96),Z982,Z982⟩,⟨(R (R u92 Z1462 92) u96 96),Z6644,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u109 Z2328 109),Z7411,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z332,Z3733,Z332,Z332⟩,⟨Z1102,(R (R Z5760 u96 96) u127 127),Z1102,Z1102⟩,⟨Z1587,Z6821,Z1587,Z1587⟩,⟨(R u113 Z2602 113),Z7608,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,(R Z4750 u127 127),Z488,Z488⟩,⟨Z1176,Z6096,Z1176,Z1176⟩,⟨Z1877,Z7004,Z1877,Z1877⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨(R Z695 u16 16),(R Z5116 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1299,Z6350,Z1299,Z1299⟩,⟨Z2202,Z7260,Z2202,Z2202⟩,(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z5196,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1336 92),Z6424,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2236 107),(R Z7312 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1019,(R Z5532 u96 96),Z1019,Z1019⟩,⟨Z1513,Z6749,Z1513,Z1513⟩,⟨(R (R Z2457 u16 16) u40 40),Z7459,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3816,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1127,(R (R Z5831 u112 112) u127 127),Z1127,Z1127⟩,⟨(R u64 Z1640 64),Z6905,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u120 Z2665 120),Z7728,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4848 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1196,Z6180,Z1196,Z1196⟩,⟨(R u104 Z1981 104),Z7069,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2976⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z5267 u127 127),Z908,Z908⟩,⟨Z1358,Z6476,Z1358,Z1358⟩,⟨(R u107 Z2272 107),(R Z7338 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z262,Z3618,Z262,Z262⟩,⟨(R u92 Z1035 92),(R Z5611 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u62 Z1532 62),(R Z6774 u16 16),(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨Z2522,Z7508,Z2522,Z2522⟩⟩,⟨⟨(R u104 Z394 104),Z3868,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1143,Z5988,Z1143,Z1143⟩,⟨Z1774,Z6934,Z1774,Z1774⟩,(R u62 Z2751 62)⟩,⟨⟨Z596,(R Z4947 u112 112),Z596,Z596⟩,⟨(R Z1224 u56 56),(R Z6246 u16 16),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u104 Z2032 104),(R Z7174 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z958,Z5343,Z958,Z958⟩,⟨(R u92 Z1441 92),Z6586,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2314 109),(R Z7375 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z304,Z3680,Z304,Z304⟩,⟨Z1089,(R (R Z5701 u112 112) u127 127),Z1089,Z1089⟩,⟨Z1575,Z6798,Z1575,Z1575⟩,⟨(R u113 Z2554 113),Z7567,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,(R (R Z4570 u96 96) u112 112),Z459,Z459⟩,⟨Z1159,Z6050,Z1159,Z1159⟩,⟨Z1837,Z6964,Z1837,Z1837⟩,(R u120 Z2816 120)⟩,⟨⟨(R u45 Z627 45),(R (R Z5072 u78 78) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1255,Z6302,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7203,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z165,Z3524,Z165,Z165⟩,⟨Z986,(R Z5389 u127 127),Z986,Z986⟩,⟨Z1467,Z6682,Z1467,Z1467⟩,⟨(R u45 Z2333 45),Z7419,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z336,Z3759,Z336,Z336⟩,⟨Z1106,(R (R Z5767 u96 96) u127 127),Z1106,Z1106⟩,⟨Z1591,Z6834,Z1591,Z1591⟩,⟨(R u113 Z2612 113),Z7636,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z4785,Z505,Z505⟩,⟨Z1180,Z6116,Z1180,Z1180⟩,⟨(R u104 Z1881 104),Z7012,(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5126 u78 78) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1305,Z6366,Z1305,Z1305⟩,⟨Z2206,Z7288,Z2206,Z2206⟩,(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R (R Z5138 u78 78) u96 96),Z767,Z767⟩,⟨Z1314,Z6388,Z1314,Z1314⟩,⟨(R u43 Z2223 43),(R Z7298 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z177,Z3546,Z177,Z177⟩,⟨Z993,Z5434,Z993,Z993⟩,⟨Z1477,Z6717,Z1477,Z1477⟩,⟨(R u45 Z2338 45),Z7429,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z348,Z3765,Z348,Z348⟩,⟨Z1111,(R Z5776 u96 96),Z1111,Z1111⟩,⟨Z1610,Z6852,Z1610,Z1610⟩,⟨Z2626,Z7655,Z2626,Z2626⟩⟩,⟨⟨(R Z510 u78 78),(R Z4808 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1185,Z6134,Z1185,Z1185⟩,⟨(R u109 Z1930 109),(R Z7037 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5221 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1343,Z6438,Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R Z7323 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1024 92),(R Z5543 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1518,Z6755,Z1518,Z1518⟩,⟨(R u49 Z2496 49),Z7481,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3823,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1132,Z5956,Z1132,Z1132⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6920 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),Z7778,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4863 u96 96) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1201,Z6198,Z1201,Z1201⟩,⟨Z1987,Z7086,Z1987,Z1987⟩,(R Z2994 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z5297 u127 127),Z926,Z926⟩,⟨(R Z1385 u28 28),Z6504,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2299 45),(R Z7345 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z276,Z3637,Z276,Z276⟩,⟨Z1064,Z5619,Z1064,Z1064⟩,⟨(R u62 Z1537 62),Z6781,(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u49 Z2527 49),Z7531,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u104 Z399 104),Z3878,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1148,Z6010,Z1148,Z1148⟩,⟨Z1781,Z6944,Z1781,Z1781⟩,Z2770⟩,⟨⟨(R u92 Z605 92),(R Z5002 u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1230,(R Z6262 u16 16),Z1230,Z1230⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z7180 u16 16),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u92 Z3082 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,(R Z5363 u96 96),Z968,Z968⟩,⟨(R u92 Z1449 92),Z6604,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u109 Z2321 109),Z7399,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z318,Z3708,Z318,Z318⟩,⟨Z1095,(R Z5714 u96 96),Z1095,Z1095⟩,⟨Z1580,Z6806,Z1580,Z1580⟩,⟨Z2574,Z7574,Z2574,Z2574⟩⟩,⟨⟨Z475,(R (R Z4705 u112 112) u127 127),Z475,Z475⟩,⟨Z1164,Z6068,Z1164,Z1164⟩,⟨(R Z1863 u40 40),Z6977,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2839 u127 127)⟩,⟨⟨(R u109 Z660 109),(R Z5089 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1279,Z6320,Z1279,Z1279⟩,⟨Z2177,Z7227,Z2177,Z2177⟩,(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,(R (R Z5150 u78 78) u96 96),Z775,Z775⟩,⟨Z1324,Z6404,Z1324,Z1324⟩,⟨(R u107 Z2228 107),(R Z7303 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z189,Z3553,Z189,Z189⟩,⟨Z1001,(R (R Z5472 u96 96) u127 127),Z1001,Z1001⟩,⟨Z1494,Z6726,Z1494,Z1494⟩,⟨Z2382,Z7439,Z2382,Z2382⟩⟩,⟨⟨Z352,Z3794,Z352,Z352⟩,⟨Z1115,(R (R Z5787 u96 96) u127 127),Z1115,Z1115⟩,⟨(R (R Z1620 u96 96) u127 127),Z6860,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R Z2651 u56 56),Z7663,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4816 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1189,Z6152,Z1189,Z1189⟩,⟨Z1962,(R Z7055 u16 16),Z1962,Z1962⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z5234 u127 127),Z883,Z883⟩,⟨(R u92 Z1347 92),Z6450,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2246 43),(R Z7328 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3606,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1028,(R (R Z5550 u96 96) u127 127),Z1028,Z1028⟩,⟨(R u62 Z1523 62),Z6762,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1136,(R Z5968 u16 16),Z1136,Z1136⟩,⟨Z1748,(R Z6925 u16 16),Z1748,Z1748⟩,⟨(R u113 Z2714 113),Z7789,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4871 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1209,Z6216,Z1209,Z1209⟩,⟨(R Z2017 u40 40),Z7125,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5327,Z932,Z932⟩,⟨(R u92 Z1390 92),Z6520,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2306 45),(R Z7363 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3652,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1070,Z5656,Z1070,Z1070⟩,⟨Z1550,Z6788,Z1550,Z1550⟩,⟨(R u49 Z2531 49),Z7536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z429,Z3883,Z429,Z429⟩,⟨Z1152,Z6024,Z1152,Z1152⟩,⟨(R u43 Z1802 43),Z6952,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2785 u126 126)⟩,⟨⟨Z609,Z5023,Z609,Z609⟩,⟨(R u120 Z1237 120),(R Z6278 u16 16),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z7185 u16 16),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z979,(R Z5373 u96 96),Z979,Z979⟩,⟨(R u92 Z1459 92),Z6624,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2325 109),Z7406,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z329,Z3715,Z329,Z329⟩,⟨Z1099,(R Z5753 u96 96),Z1099,Z1099⟩,⟨Z1584,Z6813,Z1584,Z1584⟩,⟨(R u49 Z2586 49),Z7600,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z483,(R Z4741 u96 96),Z483,Z483⟩,⟨Z1168,Z6084,Z1168,Z1168⟩,⟨Z1873,Z6989,Z1873,Z1873⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R Z692 u16 16),(R (R Z5105 u78 78) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1286,Z6338,Z1286,Z1286⟩,⟨Z2199,Z7236,Z2199,Z2199⟩,Z3229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z5159 u78 78),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R Z1333 u28 28),Z6418,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7308 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z193,Z3564,Z193,Z193⟩,⟨Z1016,Z5521,Z1016,Z1016⟩,⟨Z1503,Z6736,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z359,Z3810,Z359,Z359⟩,⟨Z1124,(R Z5802 u112 112),Z1124,Z1124⟩,⟨Z1627,Z6892,Z1627,Z1627⟩,⟨(R u120 Z2660 120),Z7680,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4833 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1193,(R Z6170 u16 16),Z1193,Z1193⟩,⟨(R Z1969 u40 40),(R Z7060 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u62 Z2965 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z5251,Z905,Z905⟩,⟨Z1351,Z6464,Z1351,Z1351⟩,⟨(R u43 Z2252 43),(R Z7334 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z256,Z3615,Z256,Z256⟩,⟨(R u92 Z1032 92),(R Z5598 u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u62 Z1528 62),(R Z6767 u16 16),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2515 113),Z7504,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3854,Z391,Z391⟩,⟨Z1140,Z5978,Z1140,Z1140⟩,⟨Z1768,(R Z6930 u16 16),Z1768,Z1768⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4911 u78 78) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1218,(R Z6240 u16 16),Z1218,Z1218⟩,⟨(R u104 Z2025 104),Z7142,(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z5333,Z941,Z941⟩,⟨(R u92 Z1395 92),Z6576,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2311 45),(R Z7368 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3671,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1077,(R (R Z5671 u96 96) u127 127),Z1077,Z1077⟩,⟨Z1572,Z6794,Z1572,Z1572⟩,⟨(R u113 Z2551 113),Z7559,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4170 u78 78) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1156,Z6042,Z1156,Z1156⟩,⟨(R u107 Z1827 107),Z6960,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2809 u56 56)⟩,⟨⟨Z618,(R (R Z5050 u112 112) u127 127),Z618,Z618⟩,⟨(R u120 Z1246 120),Z6296,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7195,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z983,(R (R Z5381 u96 96) u127 127),Z983,Z983⟩,⟨(R (R u92 Z1464 92) u96 96),Z6648,(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u45 Z2330 45),Z7414,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z333,Z3737,Z333,Z333⟩,⟨Z1103,(R Z5762 u96 96),Z1103,Z1103⟩,⟨Z1588,Z6824,Z1588,Z1588⟩,⟨(R u113 Z2603 113),Z7624,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z4770,Z489,Z489⟩,⟨Z1177,Z6104,Z1177,Z1177⟩,⟨Z1878,Z7005,Z1878,Z1878⟩,(R u120 Z2879 120)⟩,⟨⟨Z696,(R (R Z5117 u78 78) u96 96),Z696,Z696⟩,⟨Z1301,Z6352,Z1301,Z1301⟩,⟨Z2203,Z7262,Z2203,Z2203⟩,(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5197,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1337 92),Z6430,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2237 107),(R Z7317 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3574,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1020 92),Z5535,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1514,Z6750,Z1514,Z1514⟩,⟨(R u49 Z2490 49),Z7463,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3817,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1128,(R (R Z5846 u112 112) u127 127),Z1128,Z1128⟩,⟨(R (R Z1646 u16 16) u28 28),Z6912,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2670,Z7771,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z551 107),(R Z4849 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1197,Z6182,Z1197,Z1197⟩,⟨(R u104 Z1982 104),Z7070,(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2986⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,(R Z5271 u96 96),Z920,Z920⟩,⟨Z1360,Z6480,Z1360,Z1360⟩,⟨(R u107 Z2276 107),(R Z7339 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z267,Z3620,Z267,Z267⟩,⟨Z1038,(R (R Z5612 u96 96) u112 112),Z1038,Z1038⟩,⟨Z1533,(R Z6775 u16 16),Z1533,Z1533⟩,⟨(R u49 Z2523 49),Z7509,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3873,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1144,Z5993,Z1144,Z1144⟩,⟨Z1775,Z6937,Z1775,Z1775⟩,(R u62 Z2754 62)⟩,⟨⟨(R u92 Z597 92),(R Z4951 u127 127),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1225 u56 56),(R Z6248 u16 16),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2035,(R Z7175 u16 16),Z2035,Z2035⟩,(R Z3047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,Z5344,Z959,Z959⟩,⟨(R u92 Z1442 92),Z6588,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2315 109),(R Z7378 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z307,Z3682,Z307,Z307⟩,⟨Z1090,(R Z5708 u96 96),Z1090,Z1090⟩,⟨Z1576,Z6799,Z1576,Z1576⟩,⟨(R u113 Z2555 113),Z7569,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z463,(R (R Z4571 u96 96) u112 112),Z463,Z463⟩,⟨Z1160,Z6052,Z1160,Z1160⟩,⟨Z1853,Z6967,Z1853,Z1853⟩,(R u120 Z2817 120)⟩,⟨⟨(R u45 Z628 45),(R Z5075 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1270,Z6304,Z1270,Z1270⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7204,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨⟨Z166,Z3525,Z166,Z166⟩,⟨Z988,Z5391,Z988,Z988⟩,⟨Z1468,Z6684,Z1468,Z1468⟩,⟨(R u45 Z2334 45),Z7423,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z340,Z3760,Z340,Z340⟩,⟨Z1107,(R Z5768 u96 96),Z1107,Z1107⟩,⟨Z1592,Z6837,Z1592,Z1592⟩,⟨(R u113 Z2613 113),Z7638,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4788,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1181,Z6118,Z1181,Z1181⟩,⟨(R u104 Z1882 104),Z7019,(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2893⟩,⟨⟨(R Z749 u16 16),(R Z5127 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1306,Z6368,Z1306,Z1306⟩,⟨(R u43 Z2212 43),(R Z7293 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,(R Z5142 u78 78),Z772,Z772⟩,⟨Z1315,Z6392,Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R Z7299 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,Z3547,Z178,Z178⟩,⟨Z995,Z5458,Z995,Z995⟩,⟨Z1489,Z6719,Z1489,Z1489⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7430,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z349,Z3769,Z349,Z349⟩,⟨Z1112,(R (R Z5778 u96 96) u127 127),Z1112,Z1112⟩,⟨Z1612,Z6853,Z1612,Z1612⟩,⟨Z2628,Z7656,Z2628,Z2628⟩⟩,⟨⟨(R Z511 u78 78),(R Z4812 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1186,Z6136,Z1186,Z1186⟩,⟨Z1939,Z7044,Z1939,Z1939⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5223,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1344 92),Z6440,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2243 43),(R Z7324 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R Z5544 u96 96),Z1025,Z1025⟩,⟨Z1519,Z6756,Z1519,Z1519⟩,⟨(R u49 Z2505 49),Z7484,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z384,Z3824,Z384,Z384⟩,⟨Z1133,Z5960,Z1133,Z1133⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6921 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),Z7779,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,(R Z4865 u96 96),Z559,Z559⟩,⟨Z1203,Z6200,Z1203,Z1203⟩,⟨Z1988,Z7098,Z1988,Z1988⟩,(R Z2995 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R (R Z5306 u112 112) u127 127),Z927,Z927⟩,⟨(R u92 Z1387 92),Z6508,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2300 45),(R Z7348 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z285,Z3639,Z285,Z285⟩,⟨Z1065,Z5626,Z1065,Z1065⟩,⟨(R u62 Z1538 62),Z6782,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2528 49),Z7532,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z400,Z3880,Z400,Z400⟩,⟨Z1149,Z6012,Z1149,Z1149⟩,⟨Z1782,Z6947,Z1782,Z1782⟩,(R u120 Z2772 120)⟩,⟨⟨Z606,(R Z5015 u96 96),Z606,Z606⟩,⟨(R u120 Z1231 120),(R Z6264 u16 16),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z7181 u16 16),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z5366,Z969,Z969⟩,⟨(R u92 Z1453 92),Z6612,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2322 109),Z7400,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z320,Z3710,Z320,Z320⟩,⟨Z1096,(R (R Z5716 u96 96) u127 127),Z1096,Z1096⟩,⟨Z1581,Z6809,Z1581,Z1581⟩,⟨Z2575,Z7583,Z2575,Z2575⟩⟩,⟨⟨Z476,(R (R Z4706 u112 112) u127 127),Z476,Z476⟩,⟨Z1165,Z6070,Z1165,Z1165⟩,⟨Z1866,Z6978,Z1866,Z1866⟩,(R u120 Z2867 120)⟩,⟨⟨(R u109 Z663 109),(R Z5090 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1280,Z6330,Z1280,Z1280⟩,⟨Z2178,Z7229,Z2178,Z2178⟩,(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (R Z5151 u78 78) u96 96),Z776,Z776⟩,⟨Z1325,Z6406,Z1325,Z1325⟩,⟨(R u107 Z2229 107),(R Z7304 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z190,Z3555,Z190,Z190⟩,⟨Z1002,Z5473,Z1002,Z1002⟩,⟨Z1497,Z6729,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7440,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z353,Z3795,Z353,Z353⟩,⟨Z1116,Z5790,Z1116,Z1116⟩,⟨(R (R Z1621 u96 96) u127 127),Z6876,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R Z2653 u56 56),Z7668,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4821 u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1190,Z6156,Z1190,Z1190⟩,⟨(R Z1964 u40 40),(R Z7056 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u62 Z2958 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z5236,Z894,Z894⟩,⟨(R u92 Z1348 92),Z6452,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2247 43),(R Z7329 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z244,Z3610,Z244,Z244⟩,⟨(R u92 Z1029 92),(R Z5578 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1525,(R Z6764 u16 16),Z1525,Z1525⟩,⟨(R u113 Z2511 113),Z7496,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u104 Z388 104),Z3842,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1137,Z5970,Z1137,Z1137⟩,⟨Z1754,(R Z6927 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2718 113),Z7791,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4889 u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1212,Z6220,Z1212,Z1212⟩,⟨(R Z2018 u40 40),Z7138,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u43 Z3015 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z5328,Z933,Z933⟩,⟨(R u92 Z1391 92),Z6524,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2308 45),(R Z7365 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3653,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1071,(R Z5662 u127 127),Z1071,Z1071⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6790,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2532 49),Z7537,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1153,Z6032,Z1153,Z1153⟩,⟨Z1807,Z6954,Z1807,Z1807⟩,Z2787⟩,⟨⟨(R u92 Z610 92),(R Z5024 u112 112),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1239,(R Z6280 u16 16),Z1239,Z1239⟩,⟨(R (R u104 Z2097 104) u112 112),(R Z7186 u16 16),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,⟨Z980,(R Z5375 u96 96),Z980,Z980⟩,⟨(R (R u92 Z1460 92) u96 96),Z6636,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u109 Z2326 109),Z7408,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨Z1100,(R Z5755 u96 96),Z1100,Z1100⟩,⟨Z1585,Z6815,Z1585,Z1585⟩,⟨(R u49 Z2587 49),Z7601,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z484,Z4745,Z484,Z484⟩,⟨Z1173,Z6088,Z1173,Z1173⟩,⟨(R u104 Z1875 104),Z7001,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 Z2873 120)⟩,⟨⟨(R Z693 u16 16),(R Z5106 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1287,Z6340,Z1287,Z1287⟩,⟨Z2200,Z7244,Z2200,Z2200⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z5186 u78 78) u112 112) u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u92 Z1334 92),Z6420,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2234 107),(R Z7309 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z194,Z3569,Z194,Z194⟩,⟨(R u92 Z1017 92),(R Z5522 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1506,Z6739,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7457,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z365,Z3811,Z365,Z365⟩,⟨Z1125,(R (R Z5810 u112 112) u127 127),Z1125,Z1125⟩,⟨(R u64 Z1629 64),(R Z6901 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2662,Z7724,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z545 107),Z4838,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1194,(R Z6172 u16 16),Z1194,Z1194⟩,⟨(R u104 Z1972 104),(R Z7065 u16 16),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3401,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R Z5257 u127 127),Z906,Z906⟩,⟨Z1352,Z6466,Z1352,Z1352⟩,⟨(R u107 Z2270 107),(R Z7335 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z258,Z3616,Z258,Z258⟩,⟨(R u92 Z1033 92),Z5600,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u62 Z1529 62),(R Z6768 u16 16),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u113 Z2517 113),Z7505,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3861,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1141,Z5980,Z1141,Z1141⟩,⟨Z1771,Z6932,Z1771,Z1771⟩,Z2731⟩,⟨⟨Z593,(R Z4927 u96 96),Z593,Z593⟩,⟨Z1222,(R Z6242 u16 16),Z1222,Z1222⟩,⟨(R u104 Z2028 104),Z7170,(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,(R Z5335 u112 112),Z953,Z953⟩,⟨Z1397,Z6582,Z1397,Z1397⟩,⟨(R u45 Z2312 45),(R Z7370 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3672,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1078,(R Z5692 u127 127),Z1078,Z1078⟩,⟨Z1573,Z6795,Z1573,Z1573⟩,⟨(R u113 Z2552 113),Z7562,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4207,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1157,Z6044,Z1157,Z1157⟩,⟨(R u107 Z1830 107),Z6962,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2811 u56 56)⟩,⟨⟨(R u45 Z622 45),(R Z5058 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1248 u96 96),Z6298,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7197,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z162,Z3519,Z162,Z162⟩,⟨Z984,Z5384,Z984,Z984⟩,⟨(R (R u92 Z1465 92) u96 96),Z6676,(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u45 Z2331 45),Z7416,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨Z1104,(R (R Z5763 u96 96) u112 112),Z1104,Z1104⟩,⟨Z1589,Z6826,Z1589,Z1589⟩,⟨(R u113 Z2604 113),Z7625,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z500,Z4772,Z500,Z500⟩,⟨Z1178,(R Z6108 u16 16),Z1178,Z1178⟩,⟨Z1879,Z7006,Z1879,Z1879⟩,(R u120 (R u104 Z2882 104) 120)⟩,⟨⟨(R Z697 u16 16),(R Z5119 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1302,Z6356,Z1302,Z1302⟩,⟨Z2204,Z7263,Z2204,Z2204⟩,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5198 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1339,Z6432,Z1339,Z1339⟩,⟨(R u107 Z2238 107),(R Z7318 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u1 Z211 1),Z3575,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1021,(R Z5537 u112 112),Z1021,Z1021⟩,⟨Z1515,Z6751,Z1515,Z1515⟩,⟨(R u49 Z2491 49),Z7471,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨Z1129,(R (R Z5856 u112 112) u127 127),Z1129,Z1129⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6917 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2671 120),Z7772,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4858 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1198,Z6184,Z1198,Z1198⟩,⟨(R u104 Z1983 104),Z7073,(R u104 Z1983 104),(R u104 Z1983 104)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,(R (R Z5272 u96 96) u112 112),Z921,Z921⟩,⟨Z1371,Z6484,Z1371,Z1371⟩,⟨(R u107 Z2277 107),(R Z7340 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z268,Z3632,Z268,Z268⟩,⟨Z1042,(R Z5614 u96 96),Z1042,Z1042⟩,⟨(R u62 Z1534 62),(R Z6777 u16 16),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2524 49),Z7517,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z396,Z3874,Z396,Z396⟩,⟨Z1145,Z5994,Z1145,Z1145⟩,⟨Z1778,Z6941,Z1778,Z1778⟩,(R Z2757 u56 56)⟩,⟨⟨(R u92 Z599 92),(R Z4969 u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1226 u56 56),(R Z6250 u16 16),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2048,(R Z7176 u16 16),Z2048,Z2048⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z5346,Z960,Z960⟩,⟨(R u92 Z1443 92),Z6592,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2316 109),(R Z7388 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z308,Z3683,Z308,Z308⟩,⟨Z1091,(R Z5710 u96 96),Z1091,Z1091⟩,⟨Z1577,Z6801,Z1577,Z1577⟩,⟨(R u113 Z2556 113),Z7570,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z465,(R (R Z4572 u96 96) u112 112),Z465,Z465⟩,⟨Z1161,Z6056,Z1161,Z1161⟩,⟨(R Z1858 u40 40),Z6969,(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u120 Z2819 120)⟩,⟨⟨(R u45 Z634 45),(R (R Z5078 u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1275,Z6308,Z1275,Z1275⟩,⟨Z2155,Z7208,Z2155,Z2155⟩,(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨⟨Z167,Z3533,Z167,Z167⟩,⟨Z989,(R Z5409 u112 112),Z989,Z989⟩,⟨Z1469,Z6692,Z1469,Z1469⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7425,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,⟨Z1108,(R (R Z5769 u96 96) u112 112),Z1108,Z1108⟩,⟨Z1596,Z6848,Z1596,Z1596⟩,⟨(R u113 Z2614 113),Z7641,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4793,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1182,Z6120,Z1182,Z1182⟩,⟨Z1887,Z7020,Z1887,Z1887⟩,(R u49 Z2902 49)⟩,⟨⟨Z755,(R (R Z5128 u78 78) u96 96),Z755,Z755⟩,⟨Z1307,Z6372,Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R Z7294 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z773,(R (R Z5143 u78 78) u112 112),Z773,Z773⟩,⟨Z1316,Z6396,Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R Z7300 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z183,Z3550,Z183,Z183⟩,⟨Z996,(R Z5463 u127 127),Z996,Z996⟩,⟨Z1490,Z6720,Z1490,Z1490⟩,⟨(R u109 Z2360 109),Z7431,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z350,Z3773,Z350,Z350⟩,⟨Z1113,(R (R Z5780 u96 96) u112 112),Z1113,Z1113⟩,⟨Z1615,Z6854,Z1615,Z1615⟩,⟨(R Z2649 u56 56),Z7657,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z512,Z4814,Z512,Z512⟩,⟨Z1187,Z6140,Z1187,Z1187⟩,⟨Z1943,(R Z7053 u16 16),Z1943,Z1943⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z5224,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1345 92),Z6442,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2244 43),(R Z7325 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1026 92),(R (R Z5546 u96 96) u112 112),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1521,Z6757,Z1521,Z1521⟩,⟨(R u113 Z2506 113),Z7489,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z385,Z3825,Z385,Z385⟩,⟨Z1134,Z5964,Z1134,Z1134⟩,⟨Z1731,(R Z6923 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2694 49),Z7787,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z565,(R (R Z4867 u96 96) u127 127),Z565,Z565⟩,⟨Z1206,Z6204,Z1206,Z1206⟩,⟨Z1994,Z7109,Z1994,Z1994⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z930,(R Z5317 u96 96),Z930,Z930⟩,⟨(R u92 Z1388 92),Z6514,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2301 45),(R Z7351 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨Z1067,(R (R Z5646 u112 112) u127 127),Z1067,Z1067⟩,⟨(R u62 Z1539 62),Z6784,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2529 49),Z7534,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1150,Z6016,Z1150,Z1150⟩,⟨Z1784,Z6948,Z1784,Z1784⟩,(R u120 Z2773 120)⟩,⟨⟨(R u92 Z607 92),(R (R Z5016 u96 96) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1233,(R Z6268 u16 16),Z1233,Z1233⟩,⟨(R u104 Z2088 104),(R Z7183 u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R Z5368 u112 112),Z970,Z970⟩,⟨(R u92 Z1454 92),Z6616,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2323 109),Z7402,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z321,Z3712,Z321,Z321⟩,⟨Z1097,(R Z5737 u127 127),Z1097,Z1097⟩,⟨Z1582,Z6810,Z1582,Z1582⟩,⟨(R u49 Z2576 49),Z7597,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z478,(R (R Z4707 u112 112) u127 127),Z478,Z478⟩,⟨Z1166,Z6072,Z1166,Z1166⟩,⟨(R u104 Z1869 104),Z6980,(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R u109 Z664 109),(R Z5096 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1281,Z6332,Z1281,Z1281⟩,⟨Z2180,Z7231,Z2180,Z2180⟩,(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R (R (R Z5152 u78 78) u96 96) u112 112),Z808,Z808⟩,⟨Z1327,Z6414,Z1327,Z1327⟩,⟨(R u107 Z2230 107),(R Z7305 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z191,Z3557,Z191,Z191⟩,⟨Z1005,Z5475,Z1005,Z1005⟩,⟨Z1498,(R Z6732 u16 16),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7453,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z354,Z3799,Z354,Z354⟩,⟨Z1122,(R Z5791 u112 112),Z1122,Z1122⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z6885 u16 16),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R Z2654 u56 56),Z7671,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4825 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1191,Z6160,Z1191,Z1191⟩,⟨(R Z1965 u40 40),(R Z7057 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u62 Z2959 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z898,Z5247,Z898,Z898⟩,⟨(R u92 Z1349 92),Z6458,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2249 43),(R Z7330 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨(R u92 Z1030 92),(R (R Z5580 u112 112) u127 127),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u62 Z1526 62),(R Z6765 u16 16),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u113 Z2512 113),Z7499,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3847,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1138,Z5972,Z1138,Z1138⟩,⟨Z1755,(R Z6928 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z7846,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4895 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1213,(R Z6234 u16 16),Z1213,Z1213⟩,⟨(R Z2020 u40 40),Z7140,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z5329,Z934,Z934⟩,⟨(R u92 Z1393 92),Z6572,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2309 45),(R Z7366 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z296,Z3654,Z296,Z296⟩,⟨Z1072,(R Z5665 u96 96),Z1072,Z1072⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6791,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2549 113),Z7541,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1154,Z6036,Z1154,Z1154⟩,⟨(R u107 Z1818 107),Z6957,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2804⟩,⟨⟨(R u92 Z611 92),Z5030,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u120 Z1240 120),(R Z6284 u16 16),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7188,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨⟨Z159,Z3505,Z159,Z159⟩,⟨Z981,(R (R Z5377 u96 96) u112 112),Z981,Z981⟩,⟨(R (R u92 Z1461 92) u96 96),Z6640,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u109 Z2327 109),Z7409,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z331,Z3721,Z331,Z331⟩,⟨Z1101,(R (R Z5756 u96 96) u112 112),Z1101,Z1101⟩,⟨Z1586,Z6820,Z1586,Z1586⟩,⟨(R u49 Z2588 49),Z7602,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z485,(R Z4746 u112 112),Z485,Z485⟩,⟨Z1175,Z6092,Z1175,Z1175⟩,⟨(R u104 Z1876 104),Z7002,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (R u104 Z2876 104) 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z5110 u78 78) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1293,Z6344,Z1293,Z1293⟩,⟨Z2201,Z7257,Z2201,Z2201⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z828 u96 96) u112 112),Z5194,(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R u92 Z1335 92),Z6422,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2235 107),(R Z7311 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3570,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,(R Z5531 u127 127),Z1018,Z1018⟩,⟨Z1507,Z6740,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7458,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3813,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1126,(R Z5823 u112 112),Z1126,Z1126⟩,⟨(R u64 Z1634 64),Z6903,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2664,Z7725,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z547 107),(R Z4839 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1195,Z6176,Z1195,Z1195⟩,⟨(R u104 Z1973 104),Z7068,(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2975⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R Z5258 u96 96),Z907,Z907⟩,⟨Z1353,Z6468,Z1353,Z1353⟩,⟨(R u107 Z2271 107),(R Z7336 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z261,Z3617,Z261,Z261⟩,⟨Z1034,(R Z5609 u96 96),Z1034,Z1034⟩,⟨Z1531,(R Z6770 u16 16),Z1531,Z1531⟩,⟨(R u113 Z2521 113),Z7507,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z393,Z3866,Z393,Z393⟩,⟨Z1142,Z5984,Z1142,Z1142⟩,⟨Z1772,Z6933,Z1772,Z1772⟩,Z2734⟩,⟨⟨(R u92 Z594 92),Z4946,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1223 u56 56),(R Z6244 u16 16),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u104 Z2029 104),(R Z7173 u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z957,(R Z5339 u127 127),Z957,Z957⟩,⟨Z1412,Z6584,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7372 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3675,Z300,Z300⟩,⟨Z1083,(R Z5693 u112 112),Z1083,Z1083⟩,⟨Z1574,Z6797,Z1574,Z1574⟩,⟨(R u113 Z2553 113),Z7564,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,(R (R Z4569 u96 96) u112 112),Z455,Z455⟩,⟨Z1158,Z6048,Z1158,Z1158⟩,⟨Z1833,Z6963,Z1833,Z1833⟩,(R Z2812 u56 56)⟩,⟨⟨(R u45 Z625 45),(R (R Z5063 u78 78) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1254,Z6300,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7198,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z164,Z3521,Z164,Z164⟩,⟨Z985,(R Z5385 u112 112),Z985,Z985⟩,⟨Z1466,Z6680,Z1466,Z1466⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7418,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z335,Z3758,Z335,Z335⟩,⟨Z1105,(R Z5765 u96 96),Z1105,Z1105⟩,⟨Z1590,Z6830,Z1590,Z1590⟩,⟨(R u113 Z2605 113),Z7634,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z501,(R Z4783 u127 127),Z501,Z501⟩,⟨Z1179,Z6112,Z1179,Z1179⟩,⟨(R u104 Z1880 104),Z7007,(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 (R u104 Z2885 104) 120)⟩,⟨⟨Z724,(R (R Z5122 u78 78) u112 112),Z724,Z724⟩,⟨Z1304,Z6360,Z1304,Z1304⟩,⟨Z2205,Z7276,Z2205,Z2205⟩,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5207 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1340,Z6434,Z1340,Z1340⟩,⟨(R u107 Z2239 107),(R Z7320 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1022,(R Z5541 u127 127),Z1022,Z1022⟩,⟨Z1516,Z6752,Z1516,Z1516⟩,⟨(R u49 Z2492 49),Z7479,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z381,Z3821,Z381,Z381⟩,⟨Z1130,(R (R Z5867 u112 112) u127 127),Z1130,Z1130⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6918 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u120 Z2672 120),Z7773,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4860 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1199,Z6186,Z1199,Z1199⟩,⟨(R u104 Z1984 104),Z7079,(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R Z5274 u96 96),Z922,Z922⟩,⟨Z1378,Z6488,Z1378,Z1378⟩,⟨(R u107 Z2278 107),(R Z7341 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨Z1045,(R (R Z5616 u96 96) u127 127),Z1045,Z1045⟩,⟨(R u62 Z1535 62),Z6779,(R u62 Z1535 62),(R u62 Z1535 62)⟩,⟨(R u49 Z2525 49),Z7519,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3875,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1146,Z5996,Z1146,Z1146⟩,⟨Z1779,Z6942,Z1779,Z1779⟩,(R u120 Z2763 120)⟩,⟨⟨Z602,(R Z4981 u96 96),Z602,Z602⟩,⟨(R Z1227 u56 56),(R Z6252 u16 16),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 (R u104 Z2078 104) 120),(R Z7177 u16 16),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z5352,Z962,Z962⟩,⟨(R u92 Z1447 92),Z6594,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2317 109),(R Z7393 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z309,Z3684,Z309,Z309⟩,⟨Z1093,(R Z5711 u96 96),Z1093,Z1093⟩,⟨Z1578,Z6802,Z1578,Z1578⟩,⟨(R u113 Z2557 113),Z7571,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z471,(R (R Z4586 u96 96) u127 127),Z471,Z471⟩,⟨Z1162,Z6060,Z1162,Z1162⟩,⟨(R Z1859 u40 40),Z6973,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u109 Z657 109),(R (R Z5083 u78 78) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1276,Z6314,Z1276,Z1276⟩,⟨Z2175,Z7210,Z2175,Z2175⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨Z172,Z3540,Z172,Z172⟩,⟨Z990,(R (R Z5411 u112 112) u127 127),Z990,Z990⟩,⟨Z1470,Z6696,Z1470,Z1470⟩,⟨(R u45 Z2336 45),Z7426,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,⟨Z1109,(R (R Z5773 u96 96) u127 127),Z1109,Z1109⟩,⟨Z1597,Z6849,Z1597,Z1597⟩,⟨(R u113 Z2616 113),Z7652,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4794 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1183,Z6124,Z1183,Z1183⟩,⟨(R u45 Z1892 45),Z7027,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2916⟩,⟨⟨Z756,(R (R Z5133 u78 78) u112 112),Z756,Z756⟩,⟨Z1312,Z6376,Z1312,Z1312⟩,⟨(R u43 Z2214 43),(R Z7295 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28395 ok28395)
