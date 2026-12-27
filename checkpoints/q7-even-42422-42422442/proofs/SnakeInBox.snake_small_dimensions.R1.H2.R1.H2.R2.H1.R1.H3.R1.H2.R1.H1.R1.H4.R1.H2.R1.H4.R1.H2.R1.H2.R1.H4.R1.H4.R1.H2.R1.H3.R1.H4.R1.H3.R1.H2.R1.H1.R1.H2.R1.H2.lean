import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s41726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007675) (lf 6494001589552452780046) (lf 57349)) (node (lf 15503646887) (lf 107213927612460) (lf 9445777908613570691140) (lf 15503646887)) (node (lf 12953575611) (lf 8264898033328603856920) (lf 12953575611) (lf 12953575611)) (node (lf 1007699) (lf 8265042170506912530496) (lf 1007699) (lf 1007699))) (node (node (lf 110511187370119) (lf 1157564758855778496) (lf 8781415881189735350308) (lf 110511187370119)) (node (lf 59926672416811) (lf 1144021518340046878) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 6715389548831227346974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 950356289404665892) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 3178801) (lf 7674638261661448142890) (lf 114910844559497)) (node (lf 12953460881) (lf 1117002671837872200) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939109294114947140) (lf 7084369471799921393704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255266859) (lf 6494001586253917896712) (lf 8255266859) (lf 8255266859))) (node (node (lf 1269787) (lf 3318163) (lf 8707718984583891894322) (lf 1269787)) (node (lf 11511056563710617518104) (lf 954857688666898476) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 936838887815544844) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597579) (lf 14020102023849020457020) (lf 1071934784022216718) (lf 1597579)) (node (lf 57727649128485) (lf 123154966773795) (lf 9003083092232709718120) (lf 57727649128485)) (node (lf 17114325175) (lf 7527091320773662916632) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956932425629850) (lf 9372062987713613070400) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3178761) (lf 882795691481989156) (lf 1138699)) (node (lf 59927477723149) (lf 900827139401121836) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259986953) (lf 8264961087021922041886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1062965522885083192) (lf 16443580645) (lf 16443580645))) (node (node (lf 1243006692703223812) (lf 3391803) (lf 9445615764733333897258) (lf 1243006692703223812)) (node (lf 16308986035) (lf 1008922877850550356) (lf 16308986035) (lf 16308986035)) (node (lf 1695823) (lf 7822320299542938452008) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 9002803816279254106120) (lf 7315497005) (lf 7315497005))) (node (node (lf 14765211796) (lf 3309929) (lf 8707746009480191049784) (lf 14765211796)) (node (lf 12416524441) (lf 1116994971833925690) (lf 12416524441) (lf 12416524441)) (node (lf 974937) (lf 7379562420672666271798) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 1062942977795899404) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 9445881521099734106334) (lf 765693304540315668) (lf 13221568645)) (node (lf 101716705222821) (lf 864780748853870616) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362543153) (lf 7822284261949826400280) (lf 4362543153) (lf 4362543153)) (node (lf 1040479) (lf 7822347340931912024140) (lf 1040479) (lf 1040479))) (node (node (lf 1207006484530044938) (lf 3195157) (lf 9003056033251550101540) (lf 1207006484530044938)) (node (lf 11879637135) (lf 954870335600754742) (lf 11879637135) (lf 11879637135)) (node (lf 128107668906181) (lf 9150449838557864919070) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1153051255569743955) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3260741) (lf 936845484885508144) (lf 1237015)) (node (lf 134152365310100) (lf 954846693550620696) (lf 134152365310100) (lf 134152365310100)) (node (lf 8781650092016033906830) (lf 6863008545114027376684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1152996279987961864) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 303139) (lf 3449251) (lf 1153025966801928252) (lf 303139)) (node (lf 34638576050203) (lf 954875280852942924) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023647) (lf 8265069186607118663734) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 1153022668266995724) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355835527) (lf 1056889) (lf 6494001601647080685604) (lf 13355835527)) (node (lf 1400875) (lf 774708756708950046) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 8265069170114444247064) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 9371954912317672259668) (lf 942181) (lf 942181))) (node (node (lf 9731956871) (lf 3260709) (lf 8560118003799113007142) (lf 9731956871)) (node (lf 1071961176731369638) (lf 927847087293972544) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5167996939) (lf 8265096195010743402526) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 6272559592575707807752) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3825410069) (lf 3440975) (lf 8707800048277673082928) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 774711504548495400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858284177) (lf 7527136367765052981292) (lf 114912858284177) (lf 114912858284177)) (node (lf 7315726385) (lf 9445831918823750402056) (lf 7315726385) (lf 7315726385))) (node (node (lf 15369314469) (lf 3473791) (lf 1153051255569743932) (lf 15369314469)) (node (lf 4094124077) (lf 7084261376612771282968) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 8265042167208377647162) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283609) (lf 1099005860212703244) (lf 141303956283609) (lf 141303956283609))))) (node (node (node (node (lf 155659) (lf 17114816699) (lf 6567833601843698991118) (lf 155659)) (node (lf 26940786663461) (lf 107214867136570) (lf 9445831951809099235396) (lf 26940786663461)) (node (lf 106115691372703) (lf 6862963498122637312024) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 7822338327135587500096) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499205) (lf 3187075) (lf 7010555471708161441828) (lf 110510650499205)) (node (lf 33538124898317) (lf 878307491728326696) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198343) (lf 7527046288075924013086) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 1153037514090479652) (lf 1597603) (lf 1597603))) (node (node (lf 114361021636750) (lf 3326257) (lf 8707664936990316838954) (lf 114361021636750)) (node (lf 106114751733905) (lf 954875282128011340) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323595) (lf 9150404808059149271080) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269907) (lf 3473761) (lf 855785088431390776) (lf 1269907)) (node (lf 12416639145) (lf 837769595913191478) (lf 12416639145) (lf 12416639145)) (node (lf 64327135043605) (lf 8265096202707324796972) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1153011673150554124) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 115457138711704186634747998) (lf 8781532962685419290638) (lf 872488965)) (node (lf 31339370061833) (lf 136349106503715) (lf 9445804952201567518828) (lf 31339370061833)) (node (lf 1581121) (lf 9150404799263056248856) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 9150503904843137646664) (lf 794717) (lf 794717))) (node (node (lf 5033271307) (lf 3326217) (lf 1071946878650122276) (lf 5033271307)) (node (lf 130303739125925) (lf 954870334929666092) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 7379535385880762466334) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 127550328823868) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268876947) (lf 3244349) (lf 9445777894319919530026) (lf 10268876947)) (node (lf 12416606357) (lf 1144037461594194016) (lf 12416606357) (lf 12416606357)) (node (lf 61028197556239) (lf 7822338313941447966760) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307833233580) (lf 828737102253850632) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 4228112399) (lf 3375473) (lf 9445669815625443835960) (lf 4228112399)) (node (lf 136902151184537) (lf 927847086018904128) (lf 136902151184537) (lf 136902151184537)) (node (lf 581655) (lf 8265006136212335362102) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 96761050169356) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 828743699323617300) (lf 1105927)) (node (lf 128105521160357) (lf 918817891967852568) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 7527172385566955733016) (lf 141300197744817) (lf 141300197744817)) (node (lf 2089183) (lf 8265096220299510841420) (lf 2089183) (lf 2089183))) (node (node (lf 43432789794827) (lf 3375385) (lf 9445795905419894161444) (lf 43432789794827)) (node (lf 16040468623) (lf 900827140340645946) (lf 16040468623) (lf 16040468623)) (node (lf 119311039013001) (lf 7822320294045380313118) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 738665108095467528) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671562903) (lf 3375433) (lf 1098975073886765104) (lf 10671562903)) (node (lf 31339772796967) (lf 756691608480841758) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465229) (lf 7600878308063751618604) (lf 5436465229) (lf 5436465229)) (node (lf 7449976937) (lf 8560226073697495678984) (lf 7449976937) (lf 7449976937))) (node (node (lf 1351843) (lf 3219847) (lf 1071964470836232252) (lf 1351843)) (node (lf 105015911276715) (lf 954876380364570702) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 9371900852629469298742) (lf 2023575) (lf 2023575)) (node (lf 70926621122665) (lf 127550328635404) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1122313) (lf 1056833) (lf 7674593222366639472676) (lf 1122313)) (node (lf 10994736873683535806474) (lf 837759151492251678) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 55530505183301) (lf 9150539907251877609496) (lf 55530505183301) (lf 55530505183301)) (node (lf 942187) (lf 950373879711924232) (lf 942187) (lf 942187))) (node (node (lf 13892722831) (lf 3211559) (lf 936839987327369254) (lf 13892722831)) (node (lf 1071961176328683662) (lf 1008911880586788928) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13758980235) (lf 9371954882630858309662) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 8707529810309797806088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84122774184073) (lf 3391829) (lf 8707908134668730171440) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 918826692624613416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556881) (lf 9150449846254446313516) (lf 123709085556881) (lf 123709085556881)) (node (lf 8657903697) (lf 936826793187459084) (lf 8657903697) (lf 8657903697))) (node (node (lf 1368103) (lf 123158389325859) (lf 8560226103384309628990) (lf 1368103)) (node (lf 35738356244535) (lf 7822131139562495524888) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 9150503897146556252218) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185273) (lf 1153051255569743884) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1204357) (lf 8255348797) (lf 8707655914397899292686) (lf 1204357)) (node (lf 31339370061863) (lf 109960827043907) (lf 8781713142954398154832) (lf 31339370061863)) (node (lf 140200686117023) (lf 7600833261072361553944) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 7822347334334842257472) (lf 2056415) (lf 2056415))) (node (node (lf 110512261177481) (lf 3252619) (lf 8707655926492527198244) (lf 110512261177481)) (node (lf 26941055082509) (lf 1116985077504344104) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 9150359766565317345310) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 122607358148656) (lf 7047258181) (lf 7047258181))) (node (node (lf 82814444134824463330082835) (lf 3277107) (lf 855777391849996330) (lf 82814444134824463330082835)) (node (lf 11289668611578869858322) (lf 1117004870861127756) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130306960662733) (lf 9150422822457658785832) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 7674611221371986198536) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579275) (lf 3195235) (lf 1062950674377441336) (lf 10671579275)) (node (lf 106115288719513) (lf 1008906381753581622) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 9371954890327439704108) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 1062940778772611084) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 9445669792535699652622) (lf 1409392645)) (node (lf 97318121824421) (lf 139647641436227) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228145) (lf 7600896311467144855576) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 9150512912042392404040) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3293453) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 129754184655018) (lf 1144008874291871788) (lf 129754184655018) (lf 129754184655018)) (node (lf 99135754527527676485877768) (lf 8264979101420431556638) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 140746078969916) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253525) (lf 3375425) (lf 828759092486406192) (lf 1253525)) (node (lf 16443138197) (lf 756688309945958424) (lf 16443138197) (lf 16443138197)) (node (lf 100949364644900102929465358) (lf 8265069178910537269288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9445561702846107680776) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 3482023) (lf 9445777902016500924472) (lf 999903581552459926)) (node (lf 34638710399027) (lf 1144019868133081152) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 7600959378354602573878) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 1062946276330831884) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764852231) (lf 8658083937) (lf 1062930883168141332) (lf 4764852231)) (node (lf 128104984289417) (lf 927848735823216664) (lf 128104984289417) (lf 128104984289417)) (node (lf 140750441922744) (lf 9150485864056349065240) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441489) (lf 9371954907919625748556) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1216014781350232070) (lf 3490073) (lf 8707628905994274553894) (lf 1216014781350232070)) (node (lf 12819193999) (lf 1008908582051905594) (lf 12819193999) (lf 12819193999)) (node (lf 7969930299079227113608) (lf 7822338308443889827870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032807) (lf 936823494652559368) (lf 8121032807) (lf 8121032807))) (node (node (lf 12282159251) (lf 3490121) (lf 9445588746434104508464) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 864777999537930270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750395977) (lf 9371765739143089799212) (lf 53331750395977) (lf 53331750395977)) (node (lf 8657952873) (lf 9445669789237164769288) (lf 8657952873) (lf 8657952873))) (node (node (lf 1351717) (lf 3441021) (lf 1071971067906097212) (lf 1351717)) (node (lf 138001260109995) (lf 1117009265485086804) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385289) (lf 7527136375461634375738) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 140746078781452) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 9740205143286557491204) (lf 70926620958785) (lf 9445480653445977653284) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 900809546275553310) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 9372062965723380514840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 122606552645644) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 3326247) (lf 1153012772662378534) (lf 10671480967)) (node (lf 4362477613) (lf 1144019869408149568) (lf 4362477613) (lf 4362477613)) (node (lf 44535388921925) (lf 7084324435803647606824) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 738665109706276872) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119309428007061) (lf 3359063) (lf 8781713125362212110384) (lf 119309428007061)) (node (lf 66524816023607) (lf 1116985076229275688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008921229322158224) (lf 7822320301741961707564) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577380159482921549904) (lf 1062930883167813644) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 88859811120682653817520134) (lf 83572547936280) (lf 8781713133058793504830) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 6346436649659320827928) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885001) (lf 8265096210403906191418) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 7674512145478718750734) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 1204359) (lf 7852499005) (lf 882783596854083598) (lf 1204359)) (node (lf 57728185999399) (lf 113259361976387) (lf 9445831958406169002064) (lf 57728185999399)) (node (lf 12819325087) (lf 9371720692151699734552) (lf 12819325087) (lf 12819325087)) (node (lf 1728667) (lf 9150539929242110165056) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 8707691955289546227748) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 864785690750451747) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 7379517371482252951582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1044932977064828978) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403111059) (lf 3178809) (lf 1062942977796046890) (lf 10403111059)) (node (lf 12550856883) (lf 1008919579315667022) (lf 12550856883) (lf 12550856883)) (node (lf 1062963875027697860) (lf 7822284270745919422504) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893029) (lf 7231916385199915925512) (lf 893029) (lf 893029))) (node (node (lf 1261716) (lf 3342691) (lf 8560145035292481929272) (lf 1261716)) (node (lf 136901614297241) (lf 900822189719748666) (lf 136901614297241) (lf 136901614297241)) (node (lf 9002984002601856041108) (lf 7527109351664846848054) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662549) (lf 93462515236876) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 141304358953151) (lf 9445804900524521013262) (lf 4630683653)) (node (lf 128104984289447) (lf 878296495538143256) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575929) (lf 9371783742546483036184) (lf 4362575929) (lf 4362575929)) (node (lf 1810645) (lf 9371900862525073948744) (lf 1810645) (lf 1810645))) (node (node (lf 42334217674763) (lf 3244303) (lf 8707800041680603316260) (lf 42334217674763)) (node (lf 12819243179) (lf 900819991971561526) (lf 12819243179) (lf 12819243179)) (node (lf 114912455614601) (lf 7527136360068471586846) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 1044939574134595646) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220741) (lf 3547567) (lf 9002839867066505691184) (lf 1220741)) (node (lf 16443023509) (lf 864774701003046936) (lf 16443023509) (lf 16443023509)) (node (lf 8781650092566125297862) (lf 9371900844932887904296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 1044909887320457224) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 4362330137) (lf 3252619) (lf 9003083065844430651448) (lf 4362330137)) (node (lf 33539064487963) (lf 1008916277358231624) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728711) (lf 7822338321638029361206) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 101159096745996) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208302727) (lf 70927023808577) (lf 8707908119275567382548) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 1008913529116033048) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1597507) (lf 8265060162915189489688) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 9150593980134220103758) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3490079) (lf 8707655927592038826022) (lf 87420906365067)) (node (lf 16040583335) (lf 900825489529700416) (lf 16040583335) (lf 16040583335)) (node (lf 8560262142083443753096) (lf 7822347315643144585246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121032777) (lf 6051171642093026263048) (lf 8121032777) (lf 8121032777))) (node (node (lf 6715326495144419672198) (lf 3457357) (lf 8781532981377116962864) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 954849992085504030) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 7822257251347178405932) (lf 114912858317001) (lf 114912858317001)) (node (lf 8657952817) (lf 8781713103371979554824) (lf 8657952817) (lf 8657952817))) (node (node (lf 10773348921001831055364) (lf 3359103) (lf 1099005860212703292) (lf 10773348921001831055364)) (node (lf 1126004372998013082) (lf 1144050654458658936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120967257) (lf 9150449853951027707962) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 1153029265336860684) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 9740205152083657170948) (lf 141304358772929) (lf 7010528450110397169700) (lf 9740205152083657170948)) (node (lf 1417261) (lf 927848736225869854) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 7822176178857304195102) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 14160461836) (lf 1990887) (lf 1990887))) (node (node (lf 7600770206283894702214) (lf 3309867) (lf 9003056034351061729318) (lf 7600770206283894702214)) (node (lf 12953460909) (lf 927851487487967304) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162629) (lf 7822194198753371848744) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227))) (node (node (lf 972878684850667668) (lf 3359067) (lf 9445831940813982957616) (lf 972878684850667668)) (node (lf 35737953443865) (lf 864785696119324716) (lf 35737953443865) (lf 35737953443865)) (node (lf 680003) (lf 7600977387255553949740) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 828752495148040204) (lf 1990771) (lf 1990771))) (node (node (lf 15503532199) (lf 107212988088350) (lf 8781587035567761784900) (lf 15503532199)) (node (lf 69823216705567) (lf 7379454317788934766616) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 9371954898024021098554) (lf 761939) (lf 761939)) (node (lf 9445854496202495295672) (lf 7674584203072756809742) (lf 9445854496202495295672) (lf 9445854496202495295672)))))) (node (node (node (node (node (lf 90117) (lf 8523833403) (lf 747675607495917582) (lf 90117)) (node (lf 15503515783) (lf 100065222352950) (lf 8781713136357328388164) (lf 15503515783)) (node (lf 106115691405471) (lf 9150341748868272947224) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 9150485886046581620800) (lf 1007691) (lf 1007691))) (node (node (lf 110512261111943) (lf 141304291655872) (lf 9445498667844487168036) (lf 110512261111943)) (node (lf 33538124898341) (lf 774711505823563816) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670170696942895236) (lf 6862963501421172195358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1004399484933111844) (lf 1925283) (lf 1925283))) (node (node (lf 96766755192968) (lf 3211569) (lf 8560081977201117233194) (lf 96766755192968)) (node (lf 106114751766697) (lf 1144024267454660680) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 7379517376979811090472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891))) (node (node (lf 3959676955) (lf 3375457) (lf 8560226096787239862322) (lf 3959676955)) (node (lf 11511308769138242404392) (lf 1008900884195442732) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990867) (lf 7822347323339725979692) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 1044925280483049484) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 14020102020550485573692) (lf 1152999578522845198) (lf 1597587)) (node (lf 31338833158153) (lf 123156242235488) (lf 9445804950002544263272) (lf 31338833158153)) (node (lf 140200551833759) (lf 7600878297068635340824) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 7600977402648716738632) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3211529) (lf 936838887815741476) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 918841537910636588) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 9150404802561591132190) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1153037515432656952) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981044251920580612) (lf 3440955) (lf 8707800044979138199594) (lf 10182981044251920580612)) (node (lf 16308920467) (lf 1117009268907638868) (lf 16308920467) (lf 16308920467)) (node (lf 44535523106831) (lf 8265042157312772997160) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 9445525674049088651272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1802388) (lf 3342697) (lf 9445615772429915291704) (lf 1802388)) (node (lf 16711622825) (lf 1144016569598197818) (lf 16711622825) (lf 16711622825)) (node (lf 680007) (lf 7527136373262611120182) (lf 680007) (lf 680007)) (node (lf 1117027414004498644) (lf 1071950177184858124) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 792714902304587796) (lf 11074183301)) (node (lf 97318121808009) (lf 878307490654584856) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241712) (lf 8265006119719660945432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778271) (lf 8265069198701746569292) (lf 778271) (lf 778271))) (node (node (lf 9887797121270128132100) (lf 3227925) (lf 9445777891021384646692) (lf 9887797121270128132100)) (node (lf 16040468647) (lf 1008906383028650038) (lf 16040468647) (lf 16040468647)) (node (lf 119310502109321) (lf 9371810767442782191646) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 1153052361456877678) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080579607) (lf 3342661) (lf 1044931877553012784) (lf 2080579607)) (node (lf 134152767963284) (lf 1008889889079164952) (lf 134152767963284) (lf 134152767963284)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 7674701293364533772296) (lf 17114718439) (lf 17114718439))) (node (node (lf 319523) (lf 3473785) (lf 936856480001851452) (lf 319523)) (node (lf 94905178124558541550665754) (lf 1008918476381487180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 9150512902146787754038) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 104457765879820) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 8658034785) (lf 6789149506826970382372) (lf 11208417415)) (node (lf 58827831877675) (lf 878296495940796446) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663171) (lf 9150512885654113337368) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 9372062998708729348180) (lf 827427) (lf 827427))) (node (node (lf 113809185431687) (lf 3309861) (lf 8707691956389057855526) (lf 113809185431687)) (node (lf 1071953479747289230) (lf 927848738507571264) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7181295691) (lf 9150539910550412492830) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 6493920521460625080328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 31337759285257) (lf 3457359) (lf 8781587024572645507120) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 819747500822282280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573265) (lf 7600923344060025405484) (lf 123709085573265) (lf 123709085573265)) (node (lf 8657936465) (lf 738668406630367244) (lf 8657936465) (lf 8657936465))) (node (node (lf 11611185285) (lf 3506559) (lf 1153052355081388092) (lf 11611185285)) (node (lf 4362575917) (lf 7379409281792660979736) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 9150485882748046737466) (lf 15101272277) (lf 15101272277)) (node (lf 136905641238745) (lf 1153049056546455564) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16846315707) (lf 792711603769704462) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 105564056191040) (lf 8707908152260916215888) (lf 31338833174565)) (node (lf 140200686117047) (lf 7084324427007554584600) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3195139) (lf 7231916400593078714404) (lf 110511187370117)) (node (lf 59927477723179) (lf 900827139132686376) (lf 59927477723179) (lf 59927477723179)) (node (lf 6912811079) (lf 7600833264370896437278) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 1004399485335765034) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114361021636744) (lf 3162419) (lf 828755793951522858) (lf 114361021636744)) (node (lf 864788446778294416) (lf 954875284275494988) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886871749) (lf 7084387486198430908456) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3490145) (lf 882806686598266936) (lf 1269899)) (node (lf 12416639129) (lf 864791193677463606) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 9150539918246993887276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 792724797103849484) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1409359877) (lf 115457138711704186634616894) (lf 9445615749340171108366) (lf 1409359877)) (node (lf 57728186064937) (lf 136350381768824) (lf 9445831973799331790956) (lf 57728186064937)) (node (lf 35738356260921) (lf 7084387477402337886232) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 9371864833728054919240) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885804043) (lf 3178765) (lf 1153011673150750756) (lf 2885804043)) (node (lf 130304007577765) (lf 1008900885470511148) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877828) (lf 7527109338470707314718) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 129756532932668) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220755) (lf 3277117) (lf 9445795908718429044778) (lf 1220755)) (node (lf 16443187379) (lf 1144037463741677664) (lf 16443187379) (lf 16443187379)) (node (lf 61028197523471) (lf 9150503887250951602216) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 7674674271766769500168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86441664369572064459407374) (lf 3408241) (lf 8707908139066776682552) (lf 86441664369572064459407374)) (node (lf 136901614182553) (lf 954868683783176256) (lf 136901614182553) (lf 136901614182553)) (node (lf 974871) (lf 9150449851752004452406) (lf 974871) (lf 974871)) (node (lf 8121147495) (lf 882802288551657484) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1006706695) (lf 2105473) (lf 8707691946493453205524) (lf 1006706695)) (node (lf 128104447385737) (lf 918823944382414872) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695665) (lf 7600959361861928157208) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 9150539935839179931724) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794823) (lf 3408153) (lf 9445804912619148918820) (lf 43432789794823)) (node (lf 12819194023) (lf 918841538850160698) (lf 12819194023) (lf 12819194023)) (node (lf 128107132035209) (lf 8265042151815214858270) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 792708304429219848) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3408201) (lf 1153018270220517424) (lf 10268893319)) (node (lf 34638441930791) (lf 774706006990356510) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412361) (lf 7822239236948668891180) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657952877) (lf 8707800026287440527368) (lf 8657952877) (lf 8657952877))) (node (node (lf 1368227) (lf 3375485) (lf 1153029265336860732) (lf 1368227)) (node (lf 138001528610995) (lf 1008919575893114958) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002143725928598) (lf 9150593966940080570422) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122617) (lf 129749620326412) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 40133852209157) (lf 8657838145) (lf 8560036937906308562980) (lf 40133852209157)) (node (lf 90068884532266470469812234) (lf 878304192522305566) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 55531042054213) (lf 9371900836136794882072) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 936823495659749384) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 3227943) (lf 1044926379994873894) (lf 10671480971)) (node (lf 1450033) (lf 1008913531800387648) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 9372062969021915398174) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 6125057697579801018376) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101715094462613) (lf 3424597) (lf 8781695110963702595632) (lf 101715094462613)) (node (lf 1515577) (lf 927833891879370792) (lf 1515577) (lf 1515577)) (node (lf 123709085524113) (lf 9371810775139363586092) (lf 123709085524113) (lf 123709085524113)) (node (lf 8657903665) (lf 1062927584632881164) (lf 8657903665) (lf 8657903665))) (node (node (lf 10846928731713944436742) (lf 136352529055779) (lf 8707908142365311565886) (lf 10846928731713944436742)) (node (lf 35738356244511) (lf 8264852997332330070040) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 9371864826031473524794) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 1153052355081388044) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 1335429) (lf 8658001981) (lf 9002803819577788989454) (lf 1335429)) (node (lf 26940786663433) (lf 109964250185800) (lf 9003074071839315427408) (lf 26940786663433)) (node (lf 12819325111) (lf 7822194189957278826520) (lf 12819325111) (lf 12819325111)) (node (lf 1826971) (lf 8265069192104676802624) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3260675) (lf 9445525689442251440164) (lf 110512261243017)) (node (lf 59926672416805) (lf 1116999921246863400) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 9371720695450234617886) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 882802289558454320) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3309875) (lf 882798990016872490) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 1144026466477916236) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 130306960629957) (lf 9371783751342576058408) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 8560054936911655288840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550660251) (lf 3228003) (lf 1071957873766400056) (lf 12550660251)) (node (lf 136902151184567) (lf 1116992772810670134) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406084) (lf 9372062976718496792620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724918087124272316500) (lf 1153012772662198284) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 2483134469) (lf 141304358985975) (lf 9003056021156922195982) (lf 2483134469)) (node (lf 101716168335525) (lf 139651064135806) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592313) (lf 7822257240352062128152) (lf 4362592313) (lf 4362592313)) (node (lf 15101305037) (lf 9371873840927309676616) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476885643) (lf 3326221) (lf 8781532974780047196196) (lf 11476885643)) (node (lf 129753983303844) (lf 1144021519279570988) (lf 129753983303844) (lf 129753983303844)) (node (lf 99135754527527676485861384) (lf 9150422816960100646942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 140751649374268) (lf 1892455) (lf 1892455))) (node (node (lf 14295441557) (lf 3440961) (lf 7010591507102250238000) (lf 14295441557)) (node (lf 12416491669) (lf 774702708455473176) (lf 12416491669) (lf 12416491669)) (node (lf 100949364644900102929432590) (lf 9150512894450206359592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 855758700152324104) (lf 7449960527) (lf 7449960527))) (node (node (lf 999903581552459918) (lf 3506545) (lf 8781713129760258621496) (lf 999903581552459918)) (node (lf 34638710399019) (lf 918844284810657864) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 7822320307239519846454) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 1071953475719790604) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4765048839) (lf 8658083905) (lf 1153002877057728532) (lf 4765048839)) (node (lf 128105521160329) (lf 954852741401444376) (lf 128105521160329) (lf 128105521160329)) (node (lf 140750441922736) (lf 9371846792941266337816) (lf 140750441922736) (lf 140750441922736)) (node (lf 9445746397716005191888) (lf 9372062994310682837068) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1216014782356905994) (lf 3359007) (lf 6789194543922755797030) (lf 1216014782356905994)) (node (lf 16040583339) (lf 1008913531397734458) (lf 16040583339) (lf 16040583339)) (node (lf 8560226109437932765320) (lf 8265060166213724373022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 1044909887320064008) (lf 7047274569) (lf 7047274569))) (node (node (lf 10671546503) (lf 3375437) (lf 7674728336952530599984) (lf 10671546503)) (node (lf 105015777091763) (lf 900806796556959774) (lf 105015777091763) (lf 105015777091763)) (node (lf 5436448841) (lf 7084387488397454164012) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 8781695088973470040072) (lf 7449944145) (lf 7449944145))) (node (node (lf 10773096719422698307588) (lf 3473789) (lf 1153035862406725692) (lf 10773096719422698307588)) (node (lf 855786745484361882) (lf 1144030863249358932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 7600923351756606799930) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 1062953972912341004) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 9740205152082650513412) (lf 8657838145) (lf 6494019616045590200356) (lf 9740205152082650513412)) (node (lf 12550758539) (lf 900827138461597726) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115941660810297348) (lf 6346436652957855711262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 122606955347980) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955783) (lf 3162411) (lf 8560226090190170095654) (lf 113810124955783)) (node (lf 4362477609) (lf 1144021520621748288) (lf 4362477609) (lf 4362477609)) (node (lf 59928551710789) (lf 7379472340983537303592) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 7010501413119470108680) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119309428007049) (lf 3408215) (lf 9003074054247129382960) (lf 119309428007049)) (node (lf 31339772715033) (lf 1144006673993547816) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008921229187940496) (lf 8265042159511796252716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577380159482921353264) (lf 747687700647411724) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10847144912192639614982) (lf 107212585435160) (lf 9445795919713545322558) (lf 10847144912192639614982)) (node (lf 69823350956063) (lf 6715371531134182948888) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 9150539925943575281722) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 6125057700878335901710) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1335431) (lf 14020102023849557459036) (lf 936826793187835918) (lf 1335431)) (node (lf 57727112241161) (lf 113262785069134) (lf 8781713156148537688168) (lf 57727112241161)) (node (lf 17114325179) (lf 6863008534118911098904) (lf 17114325179) (lf 17114325179)) (node (lf 2056395) (lf 9371900858127027437632) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 9002839860469435924516) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 864785697394393132) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 7527091324072197799966) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 116010825252920) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 1071950177185005610) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1117005970372755534) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472298815690) (lf 8265006128515753967656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 893005) (lf 7674638242969750470664) (lf 893005) (lf 893005))) (node (node (lf 14765211796) (lf 3178857) (lf 8707718987882426777656) (lf 14765211796)) (node (lf 12953526441) (lf 918836588229263418) (lf 12953526441) (lf 12953526441)) (node (lf 9003002017000365523092) (lf 7822257256844736544822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 855777391849848844) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630814725) (lf 141304358887615) (lf 6272631656766815633428) (lf 4630814725)) (node (lf 101716168335497) (lf 878301993096364056) (lf 101716168335497) (lf 101716168335497)) (node (lf 70922862567481) (lf 7379562404179991855128) (lf 70922862567481) (lf 70922862567481)) (node (lf 1810637) (lf 9150593976835685220424) (lf 1810637) (lf 1810637))) (node (node (lf 1206988890263601156) (lf 3293455) (lf 8781587017975575740452) (lf 1206988890263601156)) (node (lf 11879669903) (lf 900827140072210486) (lf 11879669903) (lf 11879669903)) (node (lf 128106595147913) (lf 7600923336363444011038) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 1062953972912513086) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295408773) (lf 3178821) (lf 9445561724836340236336) (lf 14295408773)) (node (lf 101167016476820) (lf 900803498022076440) (lf 101167016476820) (lf 101167016476820)) (node (lf 8191291231262545068174) (lf 9150593959243499175976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1062924286098374664) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6509813785) (lf 3375481) (lf 9445804923614265196600) (lf 6509813785)) (node (lf 67624059232307) (lf 1117002668415320136) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023635) (lf 8265060179407863906358) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 1044936275599491084) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355786375) (lf 8658083937) (lf 9445777882225291624468) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1116999920173121560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 565315) (lf 9150503878454858579992) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 9371954909019137376334) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9731956875) (lf 3178789) (lf 9445525690541763067942) (lf 9731956875)) (node (lf 16040386703) (lf 900827140743299136) (lf 16040386703) (lf 16040386703)) (node (lf 1663051) (lf 8265069173412979130398) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 6493893499862860808200) (lf 8121032745) (lf 8121032745))) (node (node (lf 1253401) (lf 3490125) (lf 9002893910262034235440) (lf 1253401)) (node (lf 101717107859607) (lf 1008893187614048286) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573325) (lf 8264979109117012951084) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449747505) (lf 9003074032256896827400) (lf 7449747505) (lf 7449747505))) (node (node (lf 10773348923200854310916) (lf 3383707) (lf 1153049056546455612) (lf 10773348923200854310916)) (node (lf 1126002723126591642) (lf 6198817661073102192664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 9371810782835944980538) (lf 6510288921) (lf 6510288921)) (node (lf 141303956300009) (lf 1062963868517138444) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 84122371432583) (lf 141303956119745) (lf 7674611236765148987428) (lf 84122371432583)) (node (lf 26941055131685) (lf 954870333990141982) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 8264898036627138740254) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 14965768204) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015049) (lf 3326251) (lf 9445777892120896274470) (lf 97316511015049)) (node (lf 11879686289) (lf 954873085252239432) (lf 11879686289) (lf 11879686289)) (node (lf 44535388872717) (lf 8264916056523206393896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822186296669536392) (lf 3391835) (lf 8707691962986127622194) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 900814493138354220) (lf 66524816023593) (lf 66524816023593)) (node (lf 942163) (lf 7822338316140471222316) (lf 942163) (lf 942163)) (node (lf 7986913395) (lf 90163980304396) (lf 7986913395) (lf 7986913395))) (node (node (lf 100616656707719) (lf 107213659177000) (lf 9445669822222513602628) (lf 100616656707719)) (node (lf 69823216672799) (lf 7527028270378879615000) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 7527172407557188288576) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 8707601871202370748430) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 17114816755) (lf 9445480641351349747726) (lf 90119)) (node (lf 8486322021408760414342) (lf 107214598701110) (lf 9003074065242245660740) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 9371702677753190219800) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432581) (lf 141303889002688) (lf 6789194542823244169252) (lf 84122371432581)) (node (lf 24741897609229) (lf 878296496611885096) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 7084324430306089467934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 116009483075620) (lf 1990851) (lf 1990851))) (node (node (lf 114358941237384) (lf 3244337) (lf 8707655929791062081578) (lf 114358941237384)) (node (lf 97318390276241) (lf 1144024269602144328) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947084) (lf 7822239234749645635624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 747672308961034248) (lf 16040960235) (lf 16040960235))) (node (node (lf 3959644179) (lf 3408225) (lf 9445777898717966041138) (lf 3959644179)) (node (lf 11511308765289750265880) (lf 1116987275252531244) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728659) (lf 8265069181109560524844) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 1062939679260966924) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 8781505941087655018510) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 123154966773827) (lf 9445831971600308535400) (lf 57728185999397)) (node (lf 17114325151) (lf 7822239225953552613400) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 7822338331533634011208) (lf 6510321749) (lf 6510321749))) (node (node (lf 1812045835) (lf 3227913) (lf 1044925280483246116) (lf 1812045835)) (node (lf 97318390292645) (lf 927836092177694764) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1153044112502423608) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243039678052057092) (lf 3506491) (lf 9445669807928862441514) (lf 1243039678052057092)) (node (lf 8929061901273685835922) (lf 1144030866671910996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028331806735) (lf 9150485872852442087464) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 801715504489578504) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3285391) (lf 8560226100085774745656) (lf 1302559)) (node (lf 16711622809) (lf 900825488254632000) (lf 16711622809) (lf 16711622809)) (node (lf 974931) (lf 7600923349557583544374) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 1153014971685486604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 9445881521099197104318) (lf 7674638249566820237332) (lf 13221666949)) (node (lf 128104984289445) (lf 900809545872900120) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 9150449835259330035736) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 9150512914241415659596) (lf 1843423) (lf 1843423))) (node (node (lf 1207006484530044932) (lf 3277077) (lf 8781713118765142343716) (lf 1207006484530044932)) (node (lf 12819243151) (lf 1008913531129298998) (lf 12819243151) (lf 12819243151)) (node (lf 128106595131529) (lf 7527172388865490616350) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1153055659186454644) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691192343) (lf 3293511) (lf 1062946276330930224) (lf 3691192343)) (node (lf 1499191) (lf 1116976280136253464) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 7379517379178834346028) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 7674728314962298044424) (lf 17114718415) (lf 17114718415))) (node (node (lf 352291) (lf 3506553) (lf 1044942872669356092) (lf 352291)) (node (lf 94905178124558541550600218) (lf 1117004867438575692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 8265096208204882935862) (lf 2023623) (lf 2023623)) (node (lf 9372063017957968363702) (lf 107756703416332) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13356032135) (lf 8658034753) (lf 747687702123823140) (lf 13356032135)) (node (lf 10994520700901422022666) (lf 819744752982736926) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1613893) (lf 9371873814539030609944) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 9372063005305799114848) (lf 876647) (lf 876647))) (node (node (lf 10671497359) (lf 3326245) (lf 9445561719338782097446) (lf 10671497359)) (node (lf 1071961176731369614) (lf 954868685058244672) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893214411) (lf 9371900839435329765406) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 666607515668217864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825410057) (lf 3490127) (lf 9002947953457562779696) (lf 3825410057)) (node (lf 9076626847213796245654) (lf 864783497096069160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556937) (lf 7822284272944942678060) (lf 123709085556937) (lf 123709085556937)) (node (lf 8657936433) (lf 792711602964119564) (lf 8657936433) (lf 8657936433))) (node (node (lf 15369347237) (lf 3539327) (lf 1153055653616320572) (lf 15369347237)) (node (lf 1423172670715281452) (lf 7526983234382605828120) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 9371846811632964010042) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 1071986461069115404) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1106053) (lf 16846250171) (lf 7010555459613533536270) (lf 1106053)) (node (lf 22542605918217) (lf 105562780491840) (lf 8781695128555888640080) (lf 22542605918217)) (node (lf 12953575583) (lf 7379472332187444281368) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 9150503900445091135552) (lf 2056413) (lf 2056413))) (node (node (lf 92919001391241) (lf 3219847) (lf 7674638258362913259556) (lf 92919001391241)) (node (lf 59926403964941) (lf 918841537642201128) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528711) (lf 7822194193255813709854) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 122606955495466) (lf 1876069) (lf 1876069))) (node (node (lf 3422724115) (lf 3195187) (lf 8560118005998136262698) (lf 3422724115)) (node (lf 1466419) (lf 1008918479804039244) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 7822257249148155150376) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 6789167505832317108232) (lf 16040943787) (lf 16040943787))) (node (node (lf 1532059) (lf 3514795) (lf 936849882932019256) (lf 1532059)) (node (lf 16711622839) (lf 900819990696493110) (lf 16711622839) (lf 16711622839)) (node (lf 102762089264516544363790356) (lf 9371900847131911159852) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 828753594659684364) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483101701) (lf 115457138711704186097745982) (lf 8560226076996030562318) (lf 2483101701)) (node (lf 57727649128457) (lf 136349106503747) (lf 9445831974898843418734) (lf 57727649128457)) (node (lf 35738356260913) (lf 7379535382582227583000) (lf 35738356260913) (lf 35738356260913)) (node (lf 761941) (lf 7822347338732888768584) (lf 761941) (lf 761941))) (node (node (lf 5033287691) (lf 3195149) (lf 8707718976887310499876) (lf 5033287691)) (node (lf 96768634470564) (lf 1008913530458210348) (lf 96768634470564) (lf 96768634470564)) (node (lf 99135164195684672269221896) (lf 7600896314765679738910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 129757338239036) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408787) (lf 3244351) (lf 7674647272159237783600) (lf 14295408787)) (node (lf 12013838485) (lf 1144050657881211000) (lf 12013838485) (lf 12013838485)) (node (lf 100949364644900102929465414) (lf 9371864816135868874792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833036972) (lf 8560117987306438590472) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 105014031999119) (lf 3441009) (lf 8781695115361749106744) (lf 105014031999119)) (node (lf 9150449853405433495704) (lf 1008911879311720512) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 103367511432038938879508502) (lf 9371810780636921724982) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 936845484885409804) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2617319431) (lf 8658083961) (lf 855765297222090772) (lf 2617319431)) (node (lf 101716705222793) (lf 918817891968114712) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115624272048) (lf 7822320290746845429784) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 9371900864724097204300) (lf 1843297) (lf 1843297))) (node (node (lf 1215988393071165446) (lf 3424537) (lf 9445831934216913190948) (lf 1215988393071165446)) (node (lf 11476983951) (lf 927848738104918074) (lf 11476983951) (lf 11476983951)) (node (lf 128107668906121) (lf 9150485867354883948574) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 74770817318920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282175639) (lf 3424585) (lf 7674701315354766327856) (lf 12282175639)) (node (lf 34638307680295) (lf 819742003264143390) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436465225) (lf 8264961094718503436332) (lf 5436465225) (lf 5436465225)) (node (lf 7449976913) (lf 8781587002582412951560) (lf 7449976913) (lf 7449976913))) (node (node (lf 1400995) (lf 3391869) (lf 1044949469739221052) (lf 1400995)) (node (lf 105015911211163) (lf 1117005966950203470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 9371954895824997842998) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 130849266171916) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 40134926082057) (lf 8658034785) (lf 8707610890496253411364) (lf 40134926082057)) (node (lf 12550774955) (lf 864780749256523806) (lf 12550774955) (lf 12550774955)) (node (lf 46734143692805) (lf 9150593950447406153752) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1004417075240370184) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955787) (lf 3260711) (lf 1062940778772791334) (lf 113810124955787)) (node (lf 35737416605737) (lf 1116998271643877440) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893197963) (lf 6715389554328785485864) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425608) (lf 6493992579054663139336) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 101715094462601) (lf 3473749) (lf 9003056039848619868208) (lf 101715094462601)) (node (lf 35737953558569) (lf 954855489643642920) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008921229322191048) (lf 7527172396562072010796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7047094321) (lf 792714901499052044) (lf 7047094321) (lf 7047094321))) (node (node (lf 10847144912192706764834) (lf 83572547674136) (lf 9003056047545201262654) (lf 10847144912192706764834)) (node (lf 69823350956091) (lf 9150296712871999160344) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711950553) (lf 7822347331036307374138) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 1153055653616320524) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1597573) (lf 8657805373) (lf 9445525677347623534606) (lf 1597573)) (node (lf 57727649128487) (lf 112159850332227) (lf 9445795929609149972560) (lf 57727649128487)) (node (lf 105015911309471) (lf 8264916047727113371672) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 9150512907644345892928) (lf 1728715) (lf 1728715))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 828752495416639524) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 819749701120606252) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503843527) (lf 6863008537417445982238) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 882802290363760688) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3424567) (lf 936842186350624810) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 1144026468625399884) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898132676) (lf 7527136365566029725736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6567833598545164107784) (lf 1941613) (lf 1941613))) (node (node (lf 12550627475) (lf 3260771) (lf 1098979471933276216) (lf 12550627475)) (node (lf 101717107875993) (lf 1144014370574942262) (lf 101717107875993) (lf 101717107875993)) (node (lf 8117540287063797563540) (lf 7084387493895012302902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 792726996127137804) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630618117) (lf 141304358985919) (lf 8781713106670514438158) (lf 4630618117)) (node (lf 92919941079177) (lf 878288798956634136) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592305) (lf 8264979098121896673304) (lf 4362592305) (lf 4362592305)) (node (lf 1843421) (lf 8265096218100487585864) (lf 1843421) (lf 1843421))) (node (node (lf 13624500363) (lf 3162383) (lf 9445615761434799013924) (lf 13624500363)) (node (lf 129754184655012) (lf 878304194132918326) (lf 129754184655012) (lf 129754184655012)) (node (lf 128106595147973) (lf 9371783745845017919518) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 140746079068220) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268876933) (lf 3473729) (lf 8560118009296671146032) (lf 10268876933)) (node (lf 16443187365) (lf 819738704729260056) (lf 16443187365) (lf 16443187365)) (node (lf 131405666967755) (lf 8265096200508301541416) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927759) (lf 882780298319200264) (lf 7449927759) (lf 7449927759))) (node (node (lf 999903581552427150) (lf 3178869) (lf 9003074058645175894072) (lf 999903581552427150)) (node (lf 34638710399003) (lf 927851484065415240) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 8265042165009354391606) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 1098975073886666764) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 9597689991) (lf 8658083961) (lf 7674728321559367811092) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 954870333587488792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231119024) (lf 7600977376260437671960) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1013431976714764496) (lf 8265096221399022469198) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1216014782356905990) (lf 3408159) (lf 792724797909237798) (lf 1216014782356905990)) (node (lf 16040419471) (lf 1116999922454822970) (lf 16040419471) (lf 16040419471)) (node (lf 8560262138234951729288) (lf 9150503881753393463326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032805) (lf 1062924286097981448) (lf 8121032805) (lf 8121032805))) (node (node (lf 12282224791) (lf 3391821) (lf 8560172052492199690288) (lf 12282224791)) (node (lf 101717107957927) (lf 918821195066474526) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 7379535393577343860780) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 9003056017858387312648) (lf 7449944113) (lf 7449944113))) (node (node (lf 10773348923201055662114) (lf 3506557) (lf 1062977062656868412) (lf 10773348923201055662114)) (node (lf 1126004372998078634) (lf 1117015862554853472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 7822284280641524072506) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 936856480001851404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 79791760605869319544422404) (lf 141304358969569) (lf 6789167521225479897124) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 918823944785068062) (lf 15772115115) (lf 15772115115)) (node (lf 97926681115943859833552900) (lf 7084306415907579953182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 116010288283660) (lf 1876131) (lf 1876131))) (node (node (lf 13892706439) (lf 3195179) (lf 8707800042780114944038) (lf 13892706439)) (node (lf 1369129474381414440) (lf 918844288233209928) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 42336231399437) (lf 7527046293573482151976) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129196200) (lf 7231862342004387381256) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 828746454143238280) (lf 3424599) (lf 9445795912016963928112) (lf 828746454143238280)) (node (lf 66524279136297) (lf 819749699845537836) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728595) (lf 9150485875051465343020) (lf 1728595) (lf 1728595)) (node (lf 13577380159482652917808) (lf 765702099425329164) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 12282306727) (lf 89620802043934) (lf 8560226106682844512324) (lf 12282306727)) (node (lf 34638576148511) (lf 6862945483724127797272) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711884953) (lf 9371900854828492554298) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 738668408241160206) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597575) (lf 14020102023849557459004) (lf 1044913185855340558) (lf 1597575)) (node (lf 31339370061861) (lf 116559172468820) (lf 9003074085033454960744) (lf 31339370061861)) (node (lf 140200551866527) (lf 7084369463003828371480) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 9150593972437638709312) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 9445561718239270469668) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 864785690951942188) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 7600878300367170224158) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1044936275599712312) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3277113) (lf 1153014971685634090) (lf 1220629)) (node (lf 16308953267) (lf 1144027568137027662) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 9150449844055423057960) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 892973) (lf 8560081958509419560968) (lf 892973) (lf 892973))) (node (node (lf 14765211796) (lf 3211625) (lf 7674728341350577111096) (lf 14765211796)) (node (lf 12953526425) (lf 954865385248292922) (lf 12953526425) (lf 12953526425)) (node (lf 729171) (lf 8264979114614571089974) (lf 729171) (lf 729171)) (node (lf 16712114405) (lf 936842186350477324) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10000343173) (lf 140204578889919) (lf 738671706776043540) (lf 10000343173)) (node (lf 128105521160359) (lf 837759151089598488) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362575921) (lf 7527136356769936703512) (lf 4362575921) (lf 4362575921)) (node (lf 794719) (lf 9371954905720602493000) (lf 794719) (lf 794719))) (node (node (lf 1207006482449645572) (lf 3424531) (lf 9445669804630327558180) (lf 1207006482449645572)) (node (lf 16040468651) (lf 918841538581725238) (lf 16040468651) (lf 16040468651)) (node (lf 128107132035269) (lf 7822284265248361283614) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 1153044114113036368) (lf 6912794663) (lf 6912794663))) (node (node (lf 1745045) (lf 3195205) (lf 855780690384879664) (lf 1745045)) (node (lf 134152768077988) (lf 918817896531591192) (lf 134152768077988) (lf 134152768077988)) (node (lf 8781650092566125297806) (lf 9371954888128416448552) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 1071931485487333384) (lf 17114718443) (lf 17114718443))) (node (node (lf 6510092319) (lf 3408249) (lf 9445831945212029468728) (lf 6510092319)) (node (lf 33539064422427) (lf 1144024266179592264) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728663) (lf 9150503894947532996662) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 1062950674377408524) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134610055) (lf 8658083905) (lf 9445795896623801139220) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 1144021517937393688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 581699) (lf 9371864807339775852568) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9372062995410194464846) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3195173) (lf 8707664934791293583398) (lf 113809185431691)) (node (lf 16040583311) (lf 918839888039215168) (lf 16040583311) (lf 16040583311)) (node (lf 5302231115) (lf 9150512888952648220702) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 639585917903945736) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910025) (lf 3359055) (lf 9445615768031868780592) (lf 1677910025)) (node (lf 105015642841255) (lf 1116979578671136798) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858316945) (lf 9371783753541599313964) (lf 114912858316945) (lf 114912858316945)) (node (lf 8657936489) (lf 9445795890026731372552) (lf 8657936489) (lf 8657936489))) (node (node (lf 11611218085) (lf 3408255) (lf 1071986461069115452) (lf 11611218085)) (node (lf 35738222026797) (lf 6346391613663047041048) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 7600959380553625829434) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 1153035862406725644) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 92918464454791) (lf 141304291852512) (lf 8560054952304818077732) (lf 92918464454791)) (node (lf 33538393350187) (lf 1008913529518686238) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670172896167502018) (lf 9150341752166807830558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 1071979316391034894) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059465) (lf 3391789) (lf 9445795906519405789222) (lf 114908697059465)) (node (lf 12953460905) (lf 1008916278633300040) (lf 12953460905) (lf 12953460905)) (node (lf 59928820162573) (lf 9150359772062875484200) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 8781388844198808289288) (lf 7315742763) (lf 7315742763))) (node (node (lf 972878684850667656) (lf 3440987) (lf 1062947375842558002) (lf 972878684850667656)) (node (lf 66524816023577) (lf 918828891647868972) (lf 66524816023577) (lf 66524816023577)) (node (lf 679955) (lf 8265060173910305767468) (lf 679955) (lf 679955)) (node (lf 7852679219) (lf 855774093314916364) (lf 7852679219) (lf 7852679219))) (node (node (lf 127005875314855) (lf 94568939913260) (lf 8707908145663846449220) (lf 127005875314855)) (node (lf 11732417495893935570974) (lf 7600815246673852039192) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1007709) (lf 7600959383852160712768) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 8781388847497343172622) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 155655) (lf 17114816747) (lf 765690006005432334) (lf 155655)) (node (lf 1384489) (lf 102264245608506) (lf 9445795923012080205892) (lf 1384489)) (node (lf 12953575607) (lf 6715389545532692463640) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 7600977398250670227520) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454789) (lf 3162371) (lf 792723698397610020) (lf 92918464454789)) (node (lf 59926403964965) (lf 878304193193394216) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 7379472335485979164702) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 122606552842276) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 3309873) (lf 9445525692740786323498) (lf 936845489248256136)) (node (lf 106114751766673) (lf 927853686511222860) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114897932) (lf 8264961092519480180776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 7674593206973476683784) (lf 16846266603) (lf 16846266603))) (node (node (lf 1302683) (lf 3440993) (lf 9445795913116475555890) (lf 1302683)) (node (lf 12953526455) (lf 1144008873016803372) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 9150512896649229615148) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1071946878649925644) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 70927023726655) (lf 7674728318260832927758) (lf 1089541)) (node (lf 57727112224777) (lf 123158389719136) (lf 9003083094431732973676) (lf 57727112224777)) (node (lf 9371810785588751548574) (lf 8264961083723387158552) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 8265060189303468556360) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3293449) (lf 1062939679261163556) (lf 2885787659)) (node (lf 130304007577771) (lf 954857689941966892) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 7084387480700872769566) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 116012436029500) (lf 16443613413) (lf 16443613413))) (node (node (lf 1243039678253408260) (lf 3178813) (lf 8707908131370195288106) (lf 1243039678253408260)) (node (lf 12416606373) (lf 1117015865977405536) (lf 12416606373) (lf 12416606373)) (node (lf 43435743043599) (lf 9371846801737359360040) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307833233612) (lf 7674647250169005228040) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080595983) (lf 3342703) (lf 8707800052675719594040) (lf 2080595983)) (node (lf 136902151184553) (lf 918839886764146752) (lf 136902151184553) (lf 136902151184553)) (node (lf 974919) (lf 7822284278442500816950) (lf 974919) (lf 974919)) (node (lf 8121147507) (lf 828759092217905164) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 13221798021) (lf 9445881518900173848766) (lf 8707655917696434176020) (lf 13221798021)) (node (lf 101716168319113) (lf 900827138058944536) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 9371810764144247308312) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 9371873843126332932172) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3326229) (lf 9003074047650059616292) (lf 1171471)) (node (lf 16040583345) (lf 878307492936286266) (lf 16040583345) (lf 16040583345)) (node (lf 128107668971721) (lf 7600959365160463040542) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 1153055659991761012) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691241495) (lf 3342663) (lf 1071953475719888944) (lf 3691241495)) (node (lf 34638441930803) (lf 1143997877900525592) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750412365) (lf 7527091331768779194412) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 8560172030501967134728) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 417827) (lf 3187075) (lf 1062957271447273532) (lf 417827)) (node (lf 94905178124557991190806554) (lf 1144026465202847820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 9150539923744552026166) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 114354578489356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 1056865) (lf 7231871364596804927524) (lf 7305658333200028598407)) (node (lf 10994736881380184383522) (lf 878301993499017246) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734412161093) (lf 8265096191712208519192) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 936823494854443016) (lf 942183) (lf 942183))) (node (node (lf 113810124972175) (lf 3162407) (lf 882796790993616934) (lf 113810124972175)) (node (lf 1071961176731336846) (lf 954870336271843392) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15772262603) (lf 9150593953745941037086) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 7674512142180183867400) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84628054252196339615170568) (lf 3375445) (lf 9445669811227397324848) (lf 84628054252196339615170568)) (node (lf 9076653869361651826838) (lf 900812294115098664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912724066449) (lf 8265006130714777223212) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315529777) (lf 78069352218636) (lf 7315529777) (lf 7315529777))) (node (node (lf 8412490009117514285188) (lf 10939924547) (lf 8707746012778725933118) (lf 8412490009117514285188)) (node (lf 1564735) (lf 7600770210677578252312) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 7822338323837052616762) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185305) (lf 1099008059235991564) (lf 141303956185305) (lf 141303956185305))))) (node (node (node (node (lf 1138821) (lf 1144052310303654074) (lf 7231916388498450808846) (lf 1138821)) (node (lf 57727112241189) (lf 107215269789760) (lf 9445777915210640457808) (lf 57727112241189)) (node (lf 17114341567) (lf 7527046284777389129752) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 9371864829330008408128) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3227907) (lf 8560081973902582349860) (lf 110511187435657)) (node (lf 33538393350181) (lf 1008913530189774888) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 8264916051025648255006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 116010288382000) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422773267) (lf 3227955) (lf 8707691958588081111082) (lf 3422773267)) (node (lf 32439284424723) (lf 1117004868713644108) (lf 32439284424723) (lf 32439284424723)) (node (lf 130306155323589) (lf 8264979106917989695528) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 765686707470549000) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579283) (lf 3162467) (lf 1044936275599523896) (lf 10671579283)) (node (lf 106115288719529) (lf 954863186225037366) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762974726248130400632852) (lf 9150593961442522431532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 91263491948556) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4630585349) (lf 115457138711701987074490430) (lf 9002947934765865107470) (lf 4630585349)) (node (lf 57728185999369) (lf 136352529252472) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592317) (lf 7527109335172172431384) (lf 4362592317) (lf 4362592317)) (node (lf 761933) (lf 8265069196502723313736) (lf 761933) (lf 761933))) (node (node (lf 10403045515) (lf 3244301) (lf 7674728330355460833316) (lf 10403045515)) (node (lf 1062946280693907620) (lf 1116999921515298860) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754491495030974873608) (lf 7822257243650597011486) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 130856044576828) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268876933) (lf 3350935) (lf 8707664940288851722288) (lf 10268876933)) (node (lf 16443138213) (lf 711652313672171544) (lf 16443138213) (lf 16443138213)) (node (lf 100948774286038799349235726) (lf 7822347321140702724136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307430383788) (lf 8707691939896383438856) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 999886538786652302) (lf 3457393) (lf 9003056044246666379320) (lf 999886538786652302)) (node (lf 1531963) (lf 1116998270368809024) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 7527172402059630149686) (lf 1777875) (lf 1777875)) (node (lf 8523800691) (lf 1044931877552914444) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617368583) (lf 1056895) (lf 882786895388966932) (lf 2617368583)) (node (lf 128105521225897) (lf 918841536568459288) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231119024) (lf 8265042148516679974936) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 106390194929471084095537232) (lf 9150593979034708475980) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9961593097067773902854) (lf 3473689) (lf 765703200144965670) (lf 9961593097067773902854)) (node (lf 16040419495) (lf 954870335869190202) (lf 16040419495) (lf 16040419495)) (node (lf 8560262142083443769540) (lf 9371846796239801221150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 882780298318807048) (lf 1908841) (lf 1908841))) (node (node (lf 10671546515) (lf 3457353) (lf 8707718983484380266544) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 837756401773658142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223439) (lf 9150404810258172526636) (lf 6510223439) (lf 6510223439)) (node (lf 7449976881) (lf 9002947931467330224136) (lf 7449976881) (lf 7449976881))) (node (node (lf 1466531) (lf 3416479) (lf 1062963868517138492) (lf 1466531)) (node (lf 138001528610987) (lf 1008922874427998292) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 7379562422871689527354) (lf 6510288981) (lf 6510288981)) (node (lf 70926621024313) (lf 134148203708428) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9740061028098481635332) (lf 8658034753) (lf 8781397866791225835556) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 878307491057238046) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 9371954879332323426328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 116009482878988) (lf 1925349) (lf 1925349))) (node (node (lf 13892706443) (lf 3309863) (lf 1071947978161750054) (lf 13892706443)) (node (lf 3288703017) (lf 1116999922857476160) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 6862963506918730334248) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 6789140484234552836104) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 101715094446217) (lf 3490133) (lf 9445777897618454413360) (lf 101715094446217)) (node (lf 35737953558553) (lf 1008898685172187176) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008921229322190992) (lf 7600959372857044434988) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8657707057) (lf 81367887151116) (lf 8657707057) (lf 8657707057))) (node (node (lf 10847144904496058220550) (lf 89620399390744) (lf 9445777905315035807806) (lf 10847144904496058220550)) (node (lf 35738356211743) (lf 9371657641756916432920) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 9150512904345811009594) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 6493920524759159963662) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1138823) (lf 7852630077) (lf 7674647253467540111374) (lf 1138823)) (node (lf 31338833174537) (lf 112163273441356) (lf 9445804936808404729936) (lf 31338833174537)) (node (lf 140200551866551) (lf 9150359763266782461976) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3293443) (lf 8560118002699601379364) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 878301994438541356) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 7084369466302363254814) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153044111965552688) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3506487) (lf 1044928579018129450) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 954876383787122766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990906280989769924) (lf 7600923341861002149928) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 893035) (lf 792708305234821128) (lf 893035) (lf 893035))) (node (node (lf 12550627467) (lf 3309923) (lf 1153022668267028536) (lf 12550627467)) (node (lf 136901614297257) (lf 864793392700719162) (lf 136901614297257) (lf 136901614297257)) (node (lf 9003002018649834406036) (lf 7379535399074901999670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 828755793682972684) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2483200005) (lf 141304358953199) (lf 9445795893325266255886) (lf 2483200005)) (node (lf 128104447402149) (lf 774708756306296856) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738222010417) (lf 9150422813661565763608) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832804045) (lf 9150539933640156676168) (lf 14832804045) (lf 14832804045))) (node (node (lf 909820593553129611) (lf 3211535) (lf 8560226089090658467876) (lf 909820593553129611)) (node (lf 11879669927) (lf 878307492667850806) (lf 11879669927) (lf 11879669927)) (node (lf 128107132035271) (lf 7379562407478526738462) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 140752454680636) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295441557) (lf 3522881) (lf 8707691961886615994416) (lf 14295441557)) (node (lf 16443187349) (lf 837753103238774808) (lf 16443187349) (lf 16443187349)) (node (lf 131405666967695) (lf 9150539916047970631720) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 936823494652952584) (lf 8523735119) (lf 8523735119))) (node (node (lf 8191210140077751713934) (lf 3277173) (lf 9445795916415010439224) (lf 8191210140077751713934)) (node (lf 33539064487979) (lf 954873081829687368) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 9150485880549023481910) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 1153018270220419084) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10134560903) (lf 70927023808609) (lf 9445669795834234535956) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 1008895936929988632) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140750441873584) (lf 7822338305145354944536) (lf 140750441873584) (lf 140750441873584)) (node (lf 1153045214564942040) (lf 9150539936938691559502) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961593097067773902854) (lf 3440927) (lf 8560081975002093977638) (lf 9961593097067773902854)) (node (lf 12819161231) (lf 1144021520219095098) (lf 12819161231) (lf 12819161231)) (node (lf 8560262142083443769480) (lf 9371864810638310735902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258185) (lf 1152996279987568648) (lf 7047258185) (lf 7047258185))) (node (node (lf 12282159239) (lf 3440973) (lf 8707746005082144538672) (lf 12282159239)) (node (lf 105015777091751) (lf 927828394321231902) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 7527109346167288709164) (lf 6510223433) (lf 6510223433)) (node (lf 8657952849) (lf 9445777875628221857800) (lf 8657952849) (lf 8657952849))) (node (node (lf 88255274378863047984037892) (lf 3539325) (lf 1071984262045827132) (lf 88255274378863047984037892)) (node (lf 1126004372998078618) (lf 1144037460319125600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 8265006138411358617658) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445145505848) (lf 1062957271447273484) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9740205152083657170950) (lf 141304358969537) (lf 765702100633337892) (lf 9740205152083657170950)) (node (lf 8633913990596238000266) (lf 918841536971112478) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747322053) (lf 7379454321087469649950) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 122607358050316) (lf 1925351) (lf 1925351))) (node (node (lf 13892837519) (lf 3244331) (lf 8707908129171172032550) (lf 13892837519)) (node (lf 11879686313) (lf 927851485340483656) (lf 11879686313) (lf 11879686313)) (node (lf 59928551710733) (lf 7600833269868454576168) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020815994978472) (lf 7674584199774221926408) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 972861642219094152) (lf 3490135) (lf 9445804919216218685488) (lf 972861642219094152)) (node (lf 66524279136281) (lf 837764098355052588) (lf 66524279136281) (lf 66524279136281)) (node (lf 696403) (lf 9371846803936382615596) (lf 696403) (lf 696403)) (node (lf 13577380158383141290032) (lf 792723697592205324) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 11342766215) (lf 86871082819614) (lf 8707800059272789360708) (lf 11342766215)) (node (lf 69823216705591) (lf 7084306412609045069848) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150593986187708924056) (lf 9150593969139103825978) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302006923448) (lf 7231862345302922264590) (lf 9445854497302006923448) (lf 9445854497302006923448))))) (node (node (node (node (lf 1204363) (lf 14020102023849557327932) (lf 1062927584633257998) (lf 1204363)) (node (lf 26940786647049) (lf 116561319952468) (lf 9445795942803289505896) (lf 26940786647049)) (node (lf 12819292319) (lf 7379517368183718068248) (lf 12819292319) (lf 12819292319)) (node (lf 2056347) (lf 9371954901322555981888) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 855774093315112996) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 878307491996762156) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7822239229252087496734) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1062950674377629752) (lf 15906709733) (lf 15906709733))) (node (node (lf 46730922074131) (lf 3359035) (lf 8707718980185845383210) (lf 46730922074131)) (node (lf 12550824083) (lf 1008922875703066708) (lf 12550824083) (lf 12550824083)) (node (lf 1062970472298815684) (lf 7527172394363048755240) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315497005) (lf 8707655911099364409352) (lf 7315497005) (lf 7315497005))) (node (node (lf 1802394) (lf 3260777) (lf 8560172056890246201400) (lf 1802394)) (node (lf 16711688377) (lf 1008908580776837178) (lf 16711688377) (lf 16711688377)) (node (lf 729159) (lf 9371783759039157452854) (lf 729159) (lf 729159)) (node (lf 16712114389) (lf 1044928579017981964) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074084997) (lf 140204578824383) (lf 6789167512429386874900) (lf 11074084997)) (node (lf 128104447402121) (lf 878304192119652376) (lf 128104447402121) (lf 128104447402121)) (node (lf 8657575997) (lf 7600923333064909127704) (lf 8657575997) (lf 8657575997)) (node (lf 778319) (lf 9372062992111659581512) (lf 778319) (lf 778319))) (node (node (lf 9887797121270128132100) (lf 3178773) (lf 8707908128071660404772) (lf 9887797121270128132100)) (node (lf 12819243175) (lf 927848737836482614) (lf 12819243175) (lf 12819243175)) (node (lf 114912455598217) (lf 8265006123018195828766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 1071984262045827155) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408773) (lf 3227973) (lf 882802288551755824) (lf 14295408773)) (node (lf 134152768077972) (lf 927825095786348568) (lf 134152768077972) (lf 134152768077972)) (node (lf 8781650092566125265038) (lf 9372062974519473537064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1098953083654209544) (lf 16040943823) (lf 16040943823))) (node (node (lf 6510092313) (lf 3424633) (lf 1062953972912341052) (lf 6510092313)) (node (lf 34638576115755) (lf 927853683088670796) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 9371864823832450269238) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 1098979471933243404) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 70927023611969) (lf 6272640672762163413028) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 878294296917508126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1614019) (lf 7822347312344609701912) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 9150593983432754987092) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3227941) (lf 828753594928267302) (lf 87420906365063)) (node (lf 855780697633505422) (lf 918841539252813888) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 7181279307) (lf 9371873817837565493278) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 7674485120582419595272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677893641) (lf 3408207) (lf 8560226095687728234544) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 1144001176435408926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573321) (lf 7379562415175108132908) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315726417) (lf 9445804897225986129928) (lf 7315726417) (lf 7315726417))) (node (node (lf 95119098552453) (lf 3441023) (lf 1099008059235991612) (lf 95119098552453)) (node (lf 4362575931) (lf 6862900447727854010392) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 7822320309438543102010) (lf 5973286937) (lf 5973286937)) (node (lf 141303956283625) (lf 1062977062656868364) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 110510650499207) (lf 141304291852480) (lf 8707628904894762926116) (lf 110510650499207)) (node (lf 26941055131661) (lf 1116999920575774750) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 9371702681051725103134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 1153002877057916948) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3506477) (lf 792726996932493354) (lf 114910844559503)) (node (lf 11879653521) (lf 1008916280780783688) (lf 11879653521) (lf 11879653521)) (node (lf 59928551661581) (lf 9371720700947792756776) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 9445471630853560107016) (lf 7449960491) (lf 7449960491))) (node (node (lf 972878684850651272) (lf 3490139) (lf 1153019369732145202) (lf 972878684850651272)) (node (lf 66524279021593) (lf 927836090902626348) (lf 66524279021593) (lf 66524279021593)) (node (lf 1745107) (lf 9150503889449974857772) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 882795691481792524) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282290311) (lf 94567664214060) (lf 9003056050843736145988) (lf 12282290311)) (node (lf 106115691405495) (lf 7822176175558769311768) (lf 106115691405495) (lf 106115691405495)) (node (lf 680011) (lf 7822320312737077985344) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 9445471634152094990350) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p41726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c37748eb912223aa44cc66b1132266295dc6fd04cd4ade39392b18e0e1c2431052a3800e3c6c768929f814e09fc132529391d2246e4e488f4800f001c48d82bf1e85266e1db8f369237001c48d92931335246e0e2891aa527246c1d98f3693374a7c00392931e563b4479b842b056e4a3c788491b856e3c42003c0071e6d0c460868310800f246c7a180071e9e4a8c1d8899aa5474a7c783891b1e864a8c78892931e5610ac1a580071e9e1abc0e18ed1057a0aec7a68edf0d76013c0f988e71112249c1f282a125663d2a488c89512214a8e94f92931e56246c7a1842b1e0e070c1d98ed1251f029c14483e504ca4ad4493491b800e3d3c48d8f371e960ae4788828b0dfa3c1c0e192a31dce4a7c9498f2b065e3c9c0868349076e0c44487889111ee4a3c135491b9e6e001c7a786af253e246c9598f1105123b4248dd29f000e3d3c357891b1af74acc788491b800e3d3c78392a3253e4a4c795891b246205d41978f2706920edc60383ff1811246e951929f2526246a4cdc32f1e4d001e783899b000d26d605d8269133f4ad4455499ba53e4a4c795834b1e863cdc951881710263d2c7a886ab08921ca43858f1112373cac768923102ea0a2421c8c0a9183117c02386b109011cbe918812689b3161c2c48f450877117c02386b10905001e78392a31dce4a7c9498f2b0e5e081c1228f490d1e1f3435c80070b0e16247a2845f008e1ac4241849b0dc2267c44a891d2561001e783872f048a3d2435c929f25263cac3e6868f040e1e240e192a31dce39a44da8f4508be011c358899b0dc2126c24184810c6e165c2f385e308760e0c48c891b1112223447388c109b200040038d7a887710a4442843a9337070c4cd899d1112223447388c109b200040038124936b4a8c77380390e5e09147a486b9253e081c0e189b5256d4ac69588f2aa573179c2cc52b788b61a3c95c472fa5463b9c94f929325223d1422d8699007216243978f49256e239c44492b9927611d4277871b0e5a3d2a95bcf2b04321ae494ec1c303d935ee9188122936b222447381ec8e5f4a8c773929f25223d142c48699136a3c9c3c486a51da23cdc6bd92b31e22029c144872f09de4a726bdced11e8a39a47a5851909fe0a846bd86390b354ad64e388f2a5671c2c39449b583864a8c773929f25263cac086877d06920c544858889127626d495992911e8a116c34c80390b121e4c23987c70f9a126c37a8f48a5674a7c9498f2b0692070c3be92a31dce043418a890b1112246410382451e921f34958d23107094a8e94f92931e56072402192a31e961aac0f382070462091419683391e0e3d2479b8f271e9e070c35c83490efa1ca43858f11076e07b418992af91d24ab64e4890ca54b001c18a52a3a5463cda28fc5b706cd146628f860b0a314a8692b81a0a53f4a7c7a286b105563d2c79b8ed1054a3c440f186fd04f24a8c77392a51e4e0cbc95052ab930222c2954c5e5254f18e42cb52a58062117c05381c5076e043413588f3111222ac45f80c3024a13bc2c38484a5470ce4950c8171e9d4a7e76882a51e22029c1558f4b0dfa071479b82790d2a13fc01a929d1e4e0edc135928ba51623ca94ec03508b60cb41978ee71e9e16240618475253722bc94cc9b9127d4a2e444928aa52709049488f452532009c0218ee7064e0cd47938f4f1e6e071c086877d0b12049494988bea53309040e481e7066a1aac94bcf4f1e6e4a5640b8f4aa52722244858317076e0ec478882b91e854a460e480470d62079a947c0a71da1237e4dc88dea51b1a5c01b81da8e231c4405a8276a51722ac06149939122264c335528985d6041c5be52878c62178c32a472d8e5a19bc3975285838a013c0f748d393b6234a941c6bf0dd94a06356847ca4ff187428b527ba4fe154c93d527fa4f615245da4bf386f60dc41be8bf2a4fb0dd41bf8c1c88773cdc7a8843b1e5548b693e922d243a1d2c91251ada35a1f343e491baa35b488c3e591aca4fb48b4910527b977e15345d95279809a1ae40f7527796762e940dc8b52a4eb04e40d1527399fa1b746ba522da4e61d743a4922ca4e7489c3a8922aa4e3078c09c8342a4df0e6c22b489d937e270449946f78dee31dc36d8ccc9137270c4e2889b113a253c46884b10b52059a936c57f0b2e16543c484650fb212cc935c9c324d326c44a752678c8a17ac2b58654a4cb037c92146f78dba1b6463e46f58dee19b437a52638c8a15fc2f185caa4c308541048ef8a4bf19142ad84e50a75490e0c381ae8983191c92144b5898212d42e5525da4ba1db43b391aaa4bb44d43af913690172034405868aa4b7064401244d98d7207c2269c4d90b66134a92cc45f0b221ab424252578312062c01252558be605f2929c98524a3273c4b4524f832202da926c9cf1309492e0e481cb04b520f632485cb107a1882924c73713c6491e2968965913a2592922c647092213942ac853aa487124429f5241892219142af853aa47f202442243d58c8a1594319865282ff23644c689e282eb05fc2db817487a70f5430f83d2a47b1a84376523b832606c291cc5e106ee1f5291bc7530e9a4752919d233198238740dd8c44a46748cc67381b918d948d60c381b0a46706fc0de8beca4633b9c0b08f2aa45f3d347a5874f1e353dfe0e081d69d9f3dfc019802d1d9d3dfe7bf80291de9) (q (ReplayFast.packedGroup 6 0x2676425887519fe1cdc3fe882c933701cc473c8e7138e22824ccc8090d971f0442141ed83961b2c0f648d1931a2342495c69f0ddd24a635086ee924f0a9c959491984f21ca2487c1c1077e0a1c95d41d983820762486c0b30c4123d634f86c504721bba479c5f50f6a1fd2458c6ff111922b602e85ca91232694495488d815609a2444c6310b2d1fe634f87268fe3260445880ba8ef34af446d41db8382076a359c60b033d19a62498024886f029c061432388b616242394311814602ea119c1c10d26076a0f6c0650409048e0229258800f048c0ee800683c71fc42da87f8800f048c0f080071e36078c11b8f490eaa1d847a68f4b032f1c143944195832e065401241e386460c9c7938f070246081c1198f11038a001c19182491e921ae40f188f5111a23a40f6834d1e864a1476f8f1b05ba0c420f1cf0702460c8c1248f490d7208cc78881e3040e266c0e2826704ca19a4002800903de4abc18b432384663c1c78881c503c6048c1038f2b064610dc793834903da23a444688f5121a3cdc1db83130cd2099a21bcf37065e3d3c94a8123000e097435284370e0a24a439444379e9a08cc09181e3040e3c4478383230dfe1de40e288e711e607bc00282688703272445643238246077479b83230246001c78386651e5608cc78881c503c6081c78d8437070209a4002868f03d50e060038f1b1e5610dc19181231e0e08cc78881c5040e23cc47a8889111a2464474838103d600144488f27065a48c2191c1c90246001c12e86a51e0e1aec7a686b31e560d24793832f1e6e3d3c487802306461a2c3829294921f08cc79586651e0e1aec7a6834b1e863c440e281e3121e2224479826901560b7476f490f800e3cac091825d0d4a3c1c1a48f271e6e0cbc7a78345124e001c78d843703c607241f283af102e0c947a588958cfe1ca23bcc88911560cb43bc8ee6912308cc7838f11038a078c09182070cca199c35c82691e9223d447b8249111a224479588e9121e0d2495281ea910f221c0054233800e3c6c1198f2b112a10dc79b4895912a3d0c00382d3133248ba44ac2331e56048c103899d1112239c4da88951e0d26d609182371e92001c78d82cf0621267648081e30246081c00382f51e35266609181e1256624a60ee81228627070c1a483128d1f239c4e3890105e908ce347870d04651a3e09182491e92001c78d83118eaa3d32119cf370d1e0c9c79383b11e860ccc773810d024607741d782491e9208cc78386b90386078c1038007039209dc18882d1014223a476f81071da2223402789ff0062222e445800a8d1f24a4347493f8d561ca2494c929024608cc78381c3066a0ccc7a78ee70efa043418b49298246081c1198f0704923d2435c890d111a23a4188c1c303da07bc1a6804f1e860b4476f41e3800e3c6c18881e2912b070c1a581ed03d61aec0278f4d05aa3b7a0f1c0071e36078c44a8ed09217116c34c858908e9225613c80071e3609fc6bd46618a26142c3104123800e3c6c0918ed1052a3cda188c6ab03c73d2c14c8ed082470c447a781231e56225433080431dce0c447a780471e8a162479b8027001e048c79581e3064e3c9c0e3810d024a22fc444890b062e0edc9448f108cc7271c4854661800e3c6c3308f4b0cc61d947a848958efa1a3e1938f268cc7198c330c6611dce048c7958f3706223d3c0e486ab03ce0aa41938f111e4e07141db877d021a0c5c951890f137223da331c0071e363d2c33187611e91198e0918f2b000e1a943f486ef0d7e48ba330c12306663caa091cf3706223d3c0e48e691cda3b4494b86ab0246197c33086630d1e1a647a48f4525220aa478880a704d223cc47b8889112222ac48787791dce0cb479383b710260c4c7a883450692227c78347799da2029c1dec0310175048e73480071e360c447a783bd00863b9c0238f450b1226647a48f3708b6009c00a88131ea24a5c3558437039239b44ce82111e0e227c36286f10dde126c3e38473127e25040918891112a3c9c49489b706ba0f943c98f430ef20ecc345870b1e212676021804703c633e439686370b352666021804704561f340f18998877b3cdc94b80071e3610dc95c82a91e2207141de832d1e4e0edc95188f31112249c1f2489f8d8a0814377806300ca13663f387db0b950ef6768929725720aa478880a7038a3cdc0038f1b086e3b9c018928f077a13644da472f91e6222495f44d99da23b9c0188f37014e0c447a788131032204494b86ab0e2a0dac7358e670cca1be437f87030c0a25e4393889f09de26a406188ad115e2234448899d11861cbc0038f1b09b21e3c24d877104561b82242c45f09094b1635f86f0a52f0c4494b52c38d7e1bba960c9a5136d4ae60038f1b0392079c35286ab1e921d847a5499999f24ae467e4123821a1df40e3893b1282222444a890b118a26dc18a879306ee048a188cf3725821abc003831105522662188d2c10d5e001c78d81c92522079c19c8335065e003c0138ee71e563c9c21b831125133b447a280071e3607241d783b104ee3d0c38582d11e9614649444311838e04341f2892712522224448890b11860c44090834706e63d0c677840119e14b060038f1b1e22071419a832f1e563c9c79b8ed1086e0edc94752bf915602ea95ec9c711cd4a2627f928893333d2c78d87610eca48bc7a48f510d7e) (ReplayFast.packedGroup 6 0x4b9a733ce670c524bdc67f87fd1096190499f8c7326564cd44ec85f113b633cc4c1933aa67f399c31492f719fe1ff4425931d0c8206ec95c8bf116c227644ed8983267633cc047933d826205d299dc5d70aae193a99ace670c524bdc67f87fd1096190499589d913b6260c99a8bf10bb6193c5b0854f0aae155467b8cf319ea039c9225335a63a4cd299cc4670a014cde36286f0a5c74b8c6785331807a01ec994d257033d4c860758024a5c74c745418a85037a06fc6398bf116c2192c2fa814924ca05e492180d90251399e9908c7325c64a2467d931d1cce06ec5f885f50fe61724999532196c24b8c9448cfb266e2fc42ed92f719fe061c9738ced0f62192c998931d0c82399c99487f30b6e179c2f89327248648d467c8cf319de039c1f38625100633dc415854b26414ca6971928919f64cdc5f885db0c964cc497b8cff0c821724994924313b2039c4ed8cf7130618a42a7864ea66f4c742fa933582924cce0988178a6634b8c9448cfb25ee216c67f52e3a5c633ec94bc6450bda4a5a997c5a709614b8e6788a83150a06f40df8c7325c62fc2996c7b90fe54cae32586410f6220ac41483e707ee1cdc6778cf7032603dc0d95329a5ee33fc32087a50f7217046768cef10060fdc41553278c964c9a2e0c5c10b924c9e201923a911315fc44453258c6615a432a5323882a48ea990d2d70c9d4c7e1f380e503654c761cf899c922b270448a531b930e4c664e088cca5f31c6c91547b78f6e1ecc3455249825a00924ceccf1249231cc97b8cff07e606e40de8bf119f62d842fa86450c6a195c4ce8654a49333c497b8cff0c964be498c931519f618d432a931b246a055467683f124914c6e1f3924996c226762a192f719fe19042b192670ad233dc6798cf5133a122426e92489cd739ac4ec53198c964c5494b8cfaa62b33c498881bf17e14c465418a8525c72d840c3864b029206bc93292e2a5ef399c3da92f719e221dc98a87f30b6e17d42f68bf119f64c4498bc6490822210c30f81b0a62b4bdc1cf8cf0a62719242089234a62306ec639530f900e2014345530d8b0620143c3530b8c92202420e8848a613039c29d53078afe18dc2cb53058afe165a97bd2f710ea33ec32481bd037e31cc5f88149084a48d2981c63b0aba4c062728516a5ff1a7c39452fd89b614722c9c57f0b254bee4c6898aa5ef4bdc97cc5f50bda2fc40df8cfaa5ef1ed473387f325ee33ec0df83a517e14bde3da8e670fde2d8432486570cb615ac2b4860d0c6233cc67a872d108233e438d84670d7e21a437886a3240d027e24985ca813b0274006809ea5eb1afc979c69f0de14bc608e813319f215dc2e7858ea5db1cf43a1868aa5bf1e5c3ce868a9ccf399c67f864925be33ec2f68875252d4ba618c83d2a5bf4b7c63992ed25d233c2977c80107be207a976ce6719fe4bae43b8411073e1142974ce6719fe19245418a85037e2fc45b0814924ca061c92192e381b204a40cc52df837a33c40dd8bf107524b8a957c5f502f1399e3c492af19de1e7c67c8e6719e24a2467d8851100618b41cf85cf0c824b8c639818725be193c9738ced0f624a8c1fb8f4310554a8e2e785770b1e162c08e92a2a5cf192c20492e582aa06c296fd2af19de1e7c67c862d0f12399c678928919f6173c428880325be0e7c9718c73030e206c2bb8985139e25a42c7811d033a18ec38d8cf4a5c72a0c54281bb17e22d84098817503324b8603d808524ad4b7e3c492af19de1e7c67c8e6719e24a2467d88510b9e18b42bb88030c8227344ea89cf131a26144ee896f0c9e163c2c5811d254631cc95c81bb19da2fc41c992a58bea3b42951c5430c96061c0ce860b0c7633d4233854716c233cc67b80e7092214ea733c62d0aee0fb41ef8e671e9627542d0898d12de163c08e862d254a33b49518cfb037a31cc0df815517e217d41cc8178a5bb18e40dd8c7325b7061c0cf526582a64992963c19101b206ba957d2c718e64b6c67892dd17e2063409892af0c6a067296ed2db19e24b1c0dc8c72a5b74a2467d818d258e31cc0dd8bf125b304c40cc4f439e8625a2944c6450bda4a2296bc98325ab276c4ec52d386320d8a968c7b902aa4b3e18c838d06c54b3632087b107e220aa963d2c70326067a965c13103394b1e3cf8cf90c5a18d467d8851032615dc3c485cf258e26144e789690b1e4b2608e8198a58f173c30687fd0aee19043c4864f25924b1c4ec89db12ce272c31d858b103613e467a52c983260f5c1988198a58f19041f3841510561ec467652bb8266067295cc6410f620fec41552af837a33ea952c7b107e23d2a094c12f02520092951c62d0c8a18d42f686550cae21d467f92a307ce0fc41f98ced18e6055491a52a390ea33fc73389d5131a25bc4e689cf13ba19042bb8f4b133a168467b858b0abe156c679846719e94a5e31a8656a52b124426b528f939e27324b5c96b103e27044e852898c6a21ec32b5287896649664b489cf129549364e0896aa45f10540aa923a9e9719043fe88531cce20ac7a2c9cd1e87273c4ee4f2b92d2273c4654f2790121ed43248877080a210a788c14902f13c1e35f88409dbf49344e64ed1829a05e246cc98d11b139b64c5898d138939ae4ed89309cd305343e083629ccf214c6bdc7fd103d27fe0a4923a936f191494349b58bce1fca0ebc03b03ad))) (q (ReplayFast.packedGroup 6 0x1fd436784b2a6af122426e873709624d5c29652c78c964b1a9c1c4bb0b954dde322937692b726344ad53818c8a150c2a986550c6635829bfc96f13a94df635286f0a6f7496425553798e36478206fc0d901be00929bbc6330aca1952940cd611aca35a403d86db153e357c37a8467243a4a048fe53758b8e135a9b6c5d910c64db29b9c361103d4dc6319936f8ab614529b6c9cd103d33c61c58cf0a6d7152c997489d913a110a9b4c9c112994d9e0a4808f02ed4d963eb89bb26c7276c32089d910554d86401864107ee1ec441552fd8ee214b438a92fca613192c248856126114d7e1ba935d8f5a1f5a9adc64b084a06c29acc0e71ac51b2e32584230d954d5e4ae8948a6ab139428d458d8aee16329a1c6450cad4cd64d48774a667119c900532f891212c2991cd6324be358298fc1c906794c563da87f2a6231cdc6b152f19ac2119c6b252e58aaa155c2a78d611abe49146b152dd867a4b7419f48978016260444b49998c92266296ec04303cd4b663d287ad0b9605346a152a989624a8e93488ce92df26344b752498c8a17bc32b495d93b62572923d2d5135126be4d889aea4771b6c3eb49ff883a19244ff522f8c9648ea4e6c7d506c30d844e64cff810a1f5267ec12b19f704e4012413f827e492267cc6d9095533de2bf8639027a4c5267ac62d0ae90d864e789bc86bf0d7c2e483608aeb1ff43d485770ba61e3c2ba4cf3a65e1f42678c133029a17a40bc4cef8c1a183c1eb4c738aee1e3c2c74bf18c9648ba4ccc41713312d862f78a85829a0e2c9994a8386320e2c19f499d8c1e181c972407b933a33f46778c73254601ec5f881bb0bc233ec54185e319f215dc316878f150a273c4b4858f023a068a542c99d19fa33bc639807b17e206ec67d92a316c2499c67981b919e21b6454185e319f21e3c9a186450bc226f44a587d10fb2169c3d4816519fe12c443c85430cb12a0e9a18cef18e601ec5f881bb19f64a8c5b0926719e619140dc8cf10c86195c32a88790a8615a42b18cff19ea33dc99a84dd09121cdc92389b28aeb163c4b4896f139e26344de89dd13aa1f444148749103501ee03d92d8810b49444de407b8aea4a8c6778c7315062a140de8cf116c20e449548175010a01ec95052a9933a33f496e85e919f21e3c31285f319e633bc63992a90c864bc44b489cf130a4cea96eccef18e606f467885750722053499952a9933a218c67e52a399de31cc321899d19fa188c31a86390c7633ec67c8cf50bb206ec2bb88630f1e2fc495185f319e6119c2a8858b24a6193a951ccef18e618d467d81bd19e215d40dd8bf1072205345b0899d19fa18e467c878f10c6176431d8cf50c46190c0bc817d25e2023c4b48cf3139e15444c2864e99df15d44ce8cfd0c96061c9738155036233c499183e7084633bc67f86410f522164401882b13b2276c4dd92a319f618d49888bf10bc20df45b087d724ce1b6467952a38c9615d40aa818703620f9c2118cff0c82267467e87a925ce33c442c932319de200c41589d913b6260c0d78a83150a06fc5f88b6124ca0364073812919ee066c4ce8cfd0bb2188c31d864f0a8e33d2676c7a91e9524e62bf92a89243273c4904575a54633ec31a8645127231cc9a18575133a33f467687ad263e2fc42f08b6124ce33cc9aa861925ba48e44dd89bd13b6273c4ec8969269e33fc43c86590cae15a42f18cf519f218bc2bb84670b154b7631a899d19fa1e243c792dd19f2178c2cb5355a54633ec9a9c635033d4d3e3fe92b8a63f4a8c96cccfb0c6a4d3a951c93918e606ec5f88131034624e463981bb17e2183c96c49398aea192c9518cff262616dc49c8cfb0c6a21e432b49398aea4a8c67f931302922fc43258187082206cc06385c916c2039c67b863d1272067c4ed860d0c7625744248cf50e62151c26e8530a5474a8c9a08cfaa5bb267467e878f027a33e2951c7fd0c82061c9a1899d19fa33b43d692a317e22d8496e882b13b2276c49c52dd8c964c7a49cd343133a33f467687ad137648e496e8938a54718a44ce8cfd0bb21ff4320864b268633b43d68149246a0f9c41589d913b6259c4c1864f030e4a8c67c92bb8c724aea951c629133a33f43c792a2a6a31cf49a3534f8262068a9a6c7d510564d2e96a89baa69312244b8c9db12e216b29a3c7bb0f7e1a2a9a1c99d10c233f29a0c63525b54a9e2bf92a6a62b17a42cb49398f1e33e249bc939126d253e08e819c8aeb4d0c676899d19fa33c41b887ad262a31cc3218147037206f45f88b6119f617bc32286350caa499c2a1856319e633dc2ee86d909121f5c4dd89c313b626c44b8894f0b5a12ac2bb857508ca33e40998594a62b4d0c676899d19fa33c41b8931519f64d045b0534593c2258e4d88962a68318d40c3864b133a33f467687ad24ce33cc2ee9341136e195467c85b70bde15dc9218bf101ce051467b863f091216b44b889db1376399a9a0c99d19fa177432585430ac615a467b8cf50db218fc24484dd0fae26ec4ed895d0a5e14b40638737268206ca9a1c99d19fa21bc6785341884a33fa99fc39d02e94cd64ce8cfd0a8615a42b5856319ea33cc67b871b0db21cdc3b8532b8db2487a98ec6d90e36475297bc64b083a48ea971c5dd1ccf1b643eb499d9cce33ec944899c9ccf4b8c98e8e6719da4b9c63981bb17e204c495252e7830e) (q (ReplayFast.packedGroup 6 0x22c28d2c64b24c93bde32592429093192491f447d88be11f2241c45f09051e1e2c187868237161408d41e78392079a102c1cb0409196632286588cab191432a46538c8a194a2cdc57f0b3516562bf85948b3315fc2cc447f88be11fa240c45f090114ee323853a8cb7191432d449988c2126213bc1cd04ed14f6323853c8a73191c29c453f8c8e14fa2a0c6470a81211e32488489083192442048458c922112003c0071ded0c960e78324836b192c0da41af8c9606ba0d8c64b0361210e32488428f771924423473d8bd64dda388c7bb261916a60e6871087ab17ac1ea41b3836616a46b488610e7940b631a86578c8a17ac32b4ea190964a5a4ecc6450bda195a39ec5a918161cf45bc8d6900f61b6c31a8645153e195c93386590bc6357c37a85691aca01b47ab8d6108ce40b4900473d8e7a2de244fc99d0fb11cf62d48d6900f61b6c605837f0c6a499c6af86f500da1cf42d985b70bc619444ec889f075a44d48d28f2d0aa6153407d932293b318d49338d5f05d627646b28c0b00f6357c0368a9f1e923a846b0846723ea40b6020847e9d43042402a809b007a01046a9d27f2735227e31a92671abe191444f89d98aa615346b088cd9ac603a492f489f9e92457c07d902d248632140d491e908420b1c6b5853f2622483239ecc0b00f618d49338d5f00da16a437a8d690db617841bf8645264a4e046b0872d0e36267494091ab243a0cdc93645a98bda18d43228c0b00f6195c43a8d6b16f2190432286550a864c9493385631ac2357c6b185df00da1b749ab435380aa025400780f883670d4c2d48d6710ce302c6b381bb190a192c03d81b306e623346a141b39ace302c5bc81bb190a192c932818700f6262c6a1873d1abe01b40d98f31013600f4020938b27364bc48d1473d9ace06ec6428b791316350c9ac81870bb618f444f91a90ace3584313864f1306276c4ec8d530e7a35aa44fcd67037632144c58d43113e06ca4c5c64b119b055420f92348367359c0dd8c8516f205146b39359030e192c2ed863d0c52220c3278987138223340b3811d27363584396871b234e3cbc07e84250365227e6b38b79037632149ac85db0c7a01a49d48d610c4e193c4c2898b139e26344aa89b3113d354e32593611aa6039420c81b2913f359c03493a91ac2189c2f89359030e192c03d8a9b0e36220c3968ea11d464d6c2e393990d9e1b9c44f93a6a753159c0728104a74f3584396871b0eee084c87153a5a5be078a9d1c1872743055420f81b78c9606da752c64b2469165e2f385968e7b3a942f88a9b153e1ed43f987f70d421b8c96f930f0e7a21022cbc6390afe04f42cb45a99ace219c2d450578c1a06724a6c143028a32147518d428b53359c1a98c0b0376321482b8d5f00f6302c1b58629030e46ec6b2806d0bb618f42ab86dd2676261c4e0894d119a12cc25884670b5235840b39391823a4e6a82bcc0b1ace06ec642818716f24e4431485db0c7a4d6432789871382233482b838d06d6302c6a181452592059a9cdc63b0335415e6b385db0c7a18a45bc81bb190a4d643278985139e25543259265030e2a6c54f806902be4e6c82b812b0272009406c819f020606cc305939f8572493a82bd0570ace3584396871b20b94e6e6b386292736220a9cec5550e3648529ccd39d1ac6135c26a856708ca4e646b0539d8922158426b53598a9e4d64972539b8fd24d6c2e384d709aa150c2b3856108ca35846b193998e36137428045978f3e165a9cac18703354e4660585b70b6206ec6428b79030e03940d7538f837632129c6d2c700494c06072896983261064440c64b03650d4e6b38c0b00f62a6c54f8d6906fe22041d689691abe1b7c98081bb1aca32145bc857f027a192c0c38155246a4994963938b06a6046c012496986fe25a44ce934d90c6176c31e81bb190a192c0aa923517e23a8c1f38d531ad620043d4934ca70f4d2c3ea499d8f1e35942bf938c92d317946b2878f0aee16c4431862906fe176c31e899d1ad606ec4b487a9190a2de49c787d51cda193a751c6492721220603d8c0b1ad20dfc6b38ea30b6216dc9c38d5f0bee01b443181bb190a2de40c3923524ca4e2c04d842511023cc29c3c07b181635a41bf8d670bca4e1c4319394a70f17946b28d691ace302c03d884b133a2202751c07b181635a46b393871d46212c440899d272f35940dd8c852377061c9c4499d8c9218a41bf85db0c7a15dc3c781bb12d232145bc938f0c9e262c4c689c50faa1eb46a1842313393a8e03d8d6906fe176c31e862910c63a8c36d91b1272a4e348de87d90d4226fc37789c10cee1afc4c387292376193c3a691b6a72b35a403d86db236235943c791bd27271a843d186790ddd4db631487fd0f524db29c7c60b0c764c246b085471ac525a63c781bb190a061c43186290bb64e3c6b58969139e26f43ea87ad1a864e460aa8423246925a64b4894f0b1d4e3e3c788630c521ea43ea89bd033a273c08e89690b1d4e3631c8789027a165a783c7bf1e0d4e1e6b393871aca302c03d8d5f00da35a436f837f037632145bc864b030e49949c5809b0dea3cb29c5c6390276066a9c4c639033d4e1e605807b1abe35a436f837f260318942bb85db0c7a218c3c787d9137a26fc4e789c112d2261c2c5864f08ca119c2a1854b1ac2358c31d9300a70b05e40ba85c900d2) (ReplayFast.packedGroup 6 0x11a43ff897b1155242638d88610c5e1b6426e84890bbe05840af84b11292252c9b4926912ba25544d689c30a5a14043bb87d70e6a1ccc23487a712120bd2642c31b129a15a46b085631ac615ac6428d5e92b3119c2c6850112b225b2642c71b0c5e17b426e84890c6a4d0c42588751ad61ff439b852d12be255494785011036119423387890b2635924a6cc0b1ace06ec64292c9272e302c6b381bb190a0c6c94681b301224b246b385db129a35842cb8d6526f615b2946cc0b1ace06ec64292c9251a4e5e9d68d68a70b4d14416528da592302c6b381bb190a176c18d81b3129a4a346b08d6726f635846b184dd1ace18a42b688670be21bac3278983130a25744aa93990b8e121c9c28ef6a6f718a42b093b51abd48c69bd858c929b18a40c391a50bb618f454d8a9f0ace15749cd8d5f1ac61224433864f130626144c392d524a24da498c894d0b2e35942bb92310b1e4e5c4b887890962059c3d286cf06d604e43fa80250b6e4b1a9cbc5db0c52219c3278989135e2614928898312ba12240c3939b0c76469454d8a9f2462163423284a7134e04e439b80251ad6036c2128880a593302c6b381bb190a061c964537ba4a2261432749b38c56119c9bd858c92cb14b43b8896513654a9609e87a2a33b18d49505055829e00927a7c7a91a871ff4415494d828216ac0a1894d190a35ac752873710b60f9c41749db8be21bac95284d4863706cc605919d06d60c6c9d78165271635a41bb89db1a853b9e2d689df1061276e4db8d6515362a7c31a92670caa16d42db8ee70272276c7a7807d26513d3e3c78f4e9dcf2a6c54f8ee700fa021c92b905493b704e4198836503f64ca218dcc0b1ace276c9cb411b8636046a67ac6ad0901276e6058d670bb64ebc9d393af1ace302c2ed81b31ad206ec642862519ea02446af89db0c7635849dac467276a16324edc18719ea021c04890551abe469431289db276b49444c293b493b72a6c54f858d08ca119c6b0812b13b6145a82acd5f0b0e4e6c6b0847f08ce415267ac62519ea4ed6433864ea763031c08253afa33a0584605519d981646749c58d692762467460589b71aca17549c58d69023a18d49338d5f276a26dc6b2878f0c5a4ebc9dbc0850b154ed623284671aa635829d9c4e50a714ec64db8d650baa1e3c316858f24a226f431a93afa4ce19646af884b0db21f629c5c5ed269b18d432a519d9816359c8ce8d69269a4e2c64293ada75a46ec6b253ad8bb64e9a9a6d19d1ad2302c6b385db023a06ec64292791aca1894431878f0c9e4d344c38d43275725cc99d53a98d263dfa9d3c62510c61e3c32792530b1d4e2e0dd8c0aa33b4674946c5971ac949e60c38639033548c60c3812b273546766b39279181606ec6428187233a18a42ed81b310ce193c4c3931902ce253444183a3235146762c381b3181604749cd8d61074648c404380911abe11fc233919ca4f301a46058d670bb606cc0af81bb190a061c6b3862910ce193c67a93891ac933d64c1898512ba49442c6846524f233d46b08d5f0c764c0c28b928d020a358c26d9385818e14ba9c0c59b11820d0a1ddc3bb125d399e4368e66a6ef225c4bc5367900620aa9adc6a309014c960fa82e6a6474c943e8531192e64c4499184650f12166a9abc70d04ed4cee431878f2471242644c8908a64b169c25553238db221b43ec5311a6d225cc36c886d0956169c3eb530d89ba14b297ec32d046e0d92978c31906bd4a962e287f4a53f0114240528d890e12246b180e709ca14ea940c4db24ff1c5428d527d83ea0d7a93cc46508ce33d46af526d8a121882930c7370a5933d637584d293b713a401249cf91c64aac06249c980b6172a4e3c6a70d521fbc2e284ce938318c432949bf82a200924dcc5490e3626c6280852d12ba254a4d3c63f25f926962fa938493471c14395457590aa15d244dc5df1135265e42a8cf483af1a740eb488d838622324cac37b24f926461099260931f086c93c498d838a4a7a4c0c1c1251907ae0e181ea862b071c18a4317838e0c5a0f7c1c303dd07ce0e181f284d307141344265838a0992135c1c504d5099e0e2826688e3116c238447388b611ca237c45b08dd11d622d847483ab07040ea452f8c7e14ba2c7c5770b1d162e2bb858a8c9f18f4327482b8c8220aa0d5c643035520b6320882c9053190441448318c8220c2299c63f0a6514b631f852c8a6318fc29841d38382074a4bac98d12e925164c6894492a326344a8488f9372223a461c9b9118522964dc88a492ef27244bb488b9392222a49ec9c9127923764e488dc92b326c44ac45ad938216b2088c9c1022125ce4e089be928f273c4a34955939e255247ec9cf11f924be4ed8972923f276c48f4893925e224a4bfc92f134d25f649789a2928724bc4a1448f9302123a45dc9811175229e4c088a6923b269448e48c5934a23124bdc9c712f5221e4e38886916b271c45a466b932a19aa4bdc98f0cd525e64cb866a92ef2644335460592fa18124bac97f0c0925ce4bc8604928f25ec30245ad92ea16b24a2c9770b5922f64b985ac891f25142474893928e123a088c8bd0221002e449800a911f223c00541f1838607c2932c63d2675497e0c39243829206c2417c641105d48e63d692389e0f1924783523f8c8a4c9291ac5f326cd47d61cc92a4921700e448548b1838a)))) (q (q (ReplayFast.packedGroup 6 0x1ec41a748e591ca11c2a68c14f264d170640485c11085533e29b856ea99b137429854cb90aa2f5aa64c26d07a5531e30d8844a8cb0514a32505582a64152930c55309ba122493054c581ca2202a5bc633296d530e2b18658a983174c2ee8c4ca62f21e498b54bf86061cb2a5ec40d01ca06d298bd3bf268616d42db9316a80350043eb53bf8c1e183420893bf2977104442153498c7e4d22a5cc5eb0ad6196aa5bc5690cb152d6400871b104152ce07b8880a96306340ce54af92ea2752a56c7ad28b552ae13b82d5100e211aa54c8df115d529e3908820a94b16dc9a1549fa93e529ca5290ff05363e52a53c27b05220a3c7cc54a585060a147d4549fa93e421c7bb828920e5527ea4f8f75052a41daa51c27b05260a3c88c54a185060a1c8a2549f84fe09f47bd549d82260562a4dcc37037632caa48c5d9292152664698103018e06aaa4bc0450909525631584dd13661d744ac4ee789123b9a96bd2d70c9d524e0a3814517d914ae2958830a923174c2f08c66a91f131c25b85ca8d871b0c36085caa91b1d1c171548b8c4a163aa44c553250d521e63485db1cbd52160dd8c709947328c0dd8c28a90732440dd8c16a903215ca3d547f8ab2145aa3ec55526c74d8c327547b8c4a4f3aa3cc57709124ffaa3bc4670b1951d69bf8d7aa8e71ff49c3882aa8e31ea43d68dc8a8df4bec327546d8faa39b6736864ea8d71ea43d68dcca8d31e3c9e75467968a2d740dd8bd4a8cb050c651426581560992a31c40128c309b41ec545f8c76067aa2ec3030569516e2e994598f1e18b49e754578c3e067282bc61f20ad51569a59360a8a7246c4815451831a507aa1fd43f099d4d8e9b18982a89f1e3c3ea544d880e113a996c3932659512e2e88958a89313d4497544781620092a22c083004951061ff9440927725ec49d54438e1624faa20c7b907264b4c18c87f506be0cfc19e80430d4a08dc0f3543f80821212a1ec4630c4150ee35787a2a873162ca1bc4650a2d50d637481e2a867103c3a287baa8631fdc42187bb0f3a50be35f930ea85b17240db542ba61e2102969c5b70b6a0ffc969542983ea095aa13c1f704a95096382868aa847103c4215421831a0c64a0fc80907ad50763fe87a910361f443a48828a8374a6c238541986fe1b6c3ec54178dd61fdaa0ac27507b1504e31d8620a8230034102540f843e44ea472c94311c9503642593da8e8317bc9ed473b8e821cec345540b8d52120224cc4990b954f6e31a934280d74f6c03554099396206aa03c95b13c5501604287d0a8072004497406b80d618d40d153f392e64da42d687d7096205041b593f2a80325144e253ff828e4d3c9fec7b127f716b44ef53f990ea4c52484c3a102e901ae484806b27ef04cc31c81a2a7eb202442353f380d205f29f8c4910a714fbe0a6817ca7db25cc9b49322a7771c6c9dd8500a7d7137449747878f661e1a9f4c61d0a354f9e244930ca7b318942e7855108ce48c2970c0e3004935a602284829acf18ec98184e51acb120c354851a9ac706dc6b0c0eb01e200926afc6df26bd2de60468174953f052496391a5025126963da88409213359c6b18d5f0aae359431285cf00d6219c932898712e626946b486d90f1e4e9c48487d9023a01a41b58174953718ec9ca49a59ace358c6af855710ce35943129265130a49442e7898726d226942338d6115362de24d2c06b0b1a162c08e8789074a269254dc06b15362a7c9ed939b25c24f629f2c7b11a854f8e374868a92134da44b98908a7c31ac424253df82923bda9eec5c902f94b964b189889ac7359c6b28d6316f14b6696a895d0ffa1cdc41485a70a65358e03585f3011e358c9ee8d6910da4b626b1c06b15362a7c2a792e50aaa358c6b081b381c6037409481b2a5b31e3c31285cf00d6193c9d38987023a25cc0bb81750b7a170c2e3836b25b21f529eec06b011e4f649edc13100d54f661d28174a7af11943c48592a7ab17142a053d3884606c29e8c96313c220ba943c4670c564a1c2c653cf99fe163a9e6c73110514f2e09e819aa79304f42ca53c78b164f169bf881aa78719040a287b1128a278c414406b80d62de29e0c52d268a20a29dfc5c903614ef63da8882a777180c40d53b98f82108c42353b5818e06da9d7c055012d4d7643087fd0f524d729d6c41d27332024421539793be05142d6538f8b0e119c4a69206813f017404f537b8ffa20a29aec73710514d662e287f6a5934b544a4528d8f7a0c743c352538c0620a291ec27307b127062f189c0a33b064c0db4d6b807a025a642c8090c41302e350923d0cf21e8a54ed2590b15046e0a8811a8e331c6440d4a9986ee4d724dfc4910a7513a62748516933b1224297494d808211fa484c78f0db233ca3ffc6a70e510c6e273862080d70c6c03587ff1ac2154c6af88cd8c6a499a44fc157137d1ffe18d806b247e16cc39e8d5f0a9a2332234d2530b150c6e6058d6700d64d649c741b38c764c0c0cd847924ad01ae18d894d0ad6357c6428d690ad235842b18d6309ba302c2ef81b3040e2a7454d8a99153e1cb4317871b121225646b2806b00fa021c09e919c80d7177c26e862f0e3625646b2806b02ca04f4774406b8bbe1374317871b12b235942f1899d10c21b642448a9d1532227c4dd89bd113625744aa928f00d614b429785010a0a206c18887350e66) (q (ReplayFast.packedGroup 6 0x5c40b5563b944e06ec4f95565aaca2102a97ca5b0db2291a784c6272a5d2646776963b132241ac10f8f08ac8b117c23085f309a9590ea6d9254aa6f153c83dd53720f559060e8951b053a54c21e6c3cd0c4105ae2c08461072205ac3e285caac7f0e9c22b55178bd2545ab1ec45f08c2023c2f984d0ac773bb478e908f041a435ab15c8672c5558e612292dcac6f187c0cf563582622972b19c41108a158c62fa858108c21ee40a685caac5f0a9c395562b8d1658ac4348aeaac571a2c4308b272c560e7c4258450ac5b1004229562b881e213c595562995be119c5735627962a2c142338b24ac4b0374276853aac47557c3938707108158862e7864ea78b18b49e2858eac3f18c42ca45918b22120aa18c26d03ca0ab2966c85325994fe620d9398a7c71b949f148238bda21d43da943127f1207640e85fd1045587638e8772a74f17649d3561b9096115ab0cc1bb166551562f094551531585ea99833cac2b0fec1fc8d40ac27143c460561183ea0d92b07d5d714dd583668e878f1a31582e1f0951eac130cb41eb560798ea346c0dd8bf6ac0b073c0e683da931f070c4c747798ef20762b01c059012958060dc8c0097b706fc5ed55ff986206e465655fdabde0762afdc1bf17b957e60dc81bd18293a1e3be83169ce33a1c73b8e7b051e39c2743d5f91d060a5474355f985220a6c74855f780665762afac6a5049657ce01f81e6ab9708fcae555f180e657be45388e2abdb19dc39555eb84a20c2aaf4c6490c8a220aaf3c6c5125552a6a548310abcb132c04c55e3933e22c2af0c37f06ea2cd2aefc4070899577634d95db8066028caecd5b503b5575e0dd8a42abab1b1410255d380b2015417155d1997a119c65b55cf96be0fac5d155adab5a330aae6c3f91b29572e36295c980b20812ae3c6fd04d1571601e8098ab87012c03755c1860e1132adfc8df2b1956f624d856cab771de4ad443bb87720eeaadcc5d71bfd56de1f983f107da3252adad4a9017556ce1fd83f7194d56c60d480ccab5f0134ace55ad87ea376a94ec34b253907c602681f0ab571bfc13455a9809e5672ad3c059004956961cd844cab471afc32386492b431c143a3559f82ca01baacec6bb03dd566e391868aa8530e24a145599809e565e35c81eeab2b25f44785593969256465b781bb1661514e055945305e9563e0988198ab1b00cc0e9558b8c26181c0cf55898bea1fdaac3c5f10bea026aa4ec1692939561601a84712b074a6c05e5581805a3dfaabfc0331efd55f625f88c0a8a7514c134557b928622a2abcc0a704d155de20694c4aaeb17bc91f55738912152c2975571837606f4620556f96162c24012556d8f522154414556b8bde05e2ab4c3010899559e2e4884105b2210aab2c68128461d1aab0c5552ac1558e2a4854d1c4d55862a785571c45557e3828726aabb03f42b9539d90ce4e72aadc05702d254e2aacc0ed249d3d3e4268f4eaaaf131435180410905555634f86a70fdd554e2eb854b0c9d554608a80af0049553e2eb954d8c52193a204c155081206d2aa5c54f0e6e552c41485a10b4e193c972852caa9727844f1896325f614b42cf864ea7a31cdc93087b127a155262eb855726c5551e7d49087053e4512189c77d0625551602086a3098a1202aa1c70b0d565506154872aaa7f0be422955178266165277cd517212e41ac10b8ef8aa2f545c10582231e11545e796820d21c13c064d789889ddb3bb41108215045a3baa776ceed044e083c7804eedaa2e3bb2a9ed09305363edaa9dd53b214a3f241489142aa7754ec7d7828f1f0554ee14d8295211d49ce03d86db24e554e601e809aaa6f54dc85182851f8d54de14482831f0141ee88a8f9d053641eaa9ac3432a67045c192551baa66546c7cc82871ef5546e146951aaa673f2c8538285223154c6a988289053641faa98cfa105063e12a97c5d90aaa549a888c20f042a421a7e9d1112a5e447c1448fd2aa5f0a2c1508f9aa22346fc888828d1f8554b659386d915fd54ae367801d002a117c549809509aa1b64545514f803600749a350ada2220a147e15089a112453c8568297213d453e1478293237d4226844914f053a44f2a94ca7f2a4f21b4a3655258ab6194aa91cfd1050a4472a90c6d923b5547e5cf8b3703762d3aa8ed0a31f8e0a448a0551b853e41daa8cce6d0fad545e10d9060aa2b18c42f19342aa27155459e5511908a1eec3df930eaa13171c0a781532a1214ea9b3c7a926cd543e313864eaa1b104406f550b8c4e1554327550981da0092a83c6390b2554162ff852caa0706340cf53d78c5e4f5aa80c6030a59501e0da861d0b8e15029ebc7fd0e36178c3189343109626dc2a184dd26ba27744aa928f0a024f5c40d532189ba1cdc2829407105149e6a6a92791d4a061c440813b02a64c82a7fc60d0c1e0f62a7ec84d0ffa1f549a58828a9f7171c0a9853b29f313b401241a38c7204ec0d154f792e61f5a06fd4d501bd53d692b938881bf037c92dd4d5036a22040a9925aa9e74d1c3dd54f181b6038401254ef820653b60c5818929d7021c03e80248333066430781a2a9d3200440f54e78ace042aa72d30f26a3210c9a88844a9c7039c08454e18a9e4d8aa6fc80326c553760c98880a9b716dc2e384d4a9b3125c071853aa9af1a4c7bf877903dd52063d49480a9ab063c0a781b0a9a7) (ReplayFast.packedGroup 6 0x299c01252cb831a4b2ab55c133254d5a761f683df2d3948be20c922ea94b22040da860f29495aa63d483f31e954e1e3c785d30f520fccb4e8f4f08724e1ab53d3a72d4b04740cc53cb8c7206349e556a381d226fe2b089bead431ea4401873727815a7e1ee82f108855a5e2a484dd0e361b64b4b569d8f5218ac3c78f4aad3717ac2af8654ad331e24b4556978bba18bc3c7846727da255c280568b8c6a5a2ab4ac62f0f1e119c977937fa6fe162ab48c5632d225a4e2d98654ad2303a43a2853ead1f4c14b0f878908ca1f6493584aaad1b0e248c4568b8bc604f498256898e6e15243b956878ac619542d985b70a7618740d754778c5651da089c15302260092b42c6db0db22fe2b41c3e907da3292b40cb2f037a2d0ab3dc2ff01c201f4081554b90b6552aa7ec7a929f952062ec9480a96b18bca5a54ab816252aaa44c5d129114b6642792d8a8331784a0c4e678bae399a943c5d1250d26ce2e889b2938f1a7c4e3562f8e1658baaf5c1012bd556ce1f895b2acdb09fcabc55638a9e558ab10c14f035d170620e85c0a94309eca505487a922521a54cc5e1153104462be811091271174449448f88ba123a42cc8592cf55566324966ca98718d4a6146ad8c4a58822c8c6ad0b214b363fe92ccaa4b18cca92549d80ae5272276c4ed2ab153062f094c0a5a70e1c96944e98c7613a2a10c41728414f4e0aa93d283af07040eb567f8c82265ab3ec149264d587e2f1961eacf7200c1f69676aad70e440a6956aacf31cdca80882cacef1ea441554f98a7e14f424b94f8aceb49942ab8989135e1dda67fc78f19fe162a6bdc54b091214b24e6c7a9139a35ea4d8c4dd136126e626e862f137159ce0c981aeace3117c9e4c639279159be435886315dd59b62c084610bea1ed42e5566b9006552ab34c3070561599e1ef94b4a98b061ca625665830e55dab31c109020602442b656618376298ab2fc3070569597633d86730ddd596e34086730e5255baa37d46f13a959662e7862d0f1e218c4b5858eaca7179ca8356278e361c74551556f8c76592aa0fc18d080a507aa8bc63b0a394dbe09891f4a6571e3c915522793ba47f6947881a95f318e4a8b457588be1a1433992892ca615d457c928902d61a0433d863526de47f438d865710f21d1c5178a1b14664cac91353718e7a285a9b7c63515f205ac22f84630a3a285a2bacaf9251205ac33d86732caa1bb49b79659265615d29b7d65523f947fe22f846326e115d6430845f2cae00540118021003a190c31a936f2ade2bd431685d30db248948ff88792c4e1ea42ba87d1023a26eca5892d515960fe47a7536f88be118c9b7565988be118c9b88b10a3fb2be49448a2f15f24cac8fe56558bd6157c9a6532b88be595c3c78a1ea3fb4a24339867b0dda1c6c57c816b243a3afe36c8a12964b101c1734af9a51205ac99588790cf61a0458287472ca219ccac486ed1096190c57c8b1115ea2c5458386d90f5217742a6873709124d7475f920d13be19449b493f30b5a4cbc0ae8a4e95f319ec34087470ce61bb422f871b15f25954b2b8b2315f62c9458b86d923f9595e2f186310b255956339845f0d0a594eb1a87a2a3fb1cdc90d4af98d0a19cc2c387a315f12c1623184610ac603a429d4af98e3619cc33d86ed08be1a043a38af908ce47f490186d9165a1cdc58d4af996022c1457c878f244f1cdc913565188be118c31985690a29593e22f96358bc618c49e4558988be118433d86730bd615ac26784d101221bba995c6850cf619cca8a94b729721e8c37680150046008400e932b162255bc57a88610db255963c79224a6571c6cab2932b15f62c043c7886124554cae38d846716462184995556588be481c8fe876b10c2455c58083090dba2a4a9fdc30708ad27a643d85ed0c664d0a4d3c3a90f6a21dcac447af88be545a36bc5690a2d138e407862082d719cc340872708be118c33d863b0332067c28b861f02d64a242b4873d0ab6138c43c93430b6a5592271c4e3026227ca271c67b0d021d1c33986ed0c86050c5198a2f1426286c39b85e10f521b649ae84891d7e4fea0b5c45f0d0219cc393863b08c61ca428b8543033e063430f819904f21c5421484590d0a1a2433d864302d6056c0a181bb2c7627a456993030ace58ac4008b1915fe177c244964f2c6a2cac1fc8737105a277c4f08963135e269c29687730dba1b4c36b85ff09c60bd42d689050f5e264ab27c8010d021a24342867b0ce658ac08e8b27027a2c84a3cc78f278905ae22f86810ce61c9c31d84630a2e150c0cf861f033205aca3c93032b1e58d452d8a59023a4e9c09e8a54ac6b19ec3da88772ac951e6a3c819882d706640b59479826258ea0b5c45f0d0219cc393863b08c61ca428b854303324c0c18385672c6a067c30981990d021a14344867b0ce605acb15819f031a1ff430981810332160423094791306234c96a92b92c9e1e942d5965107f220b40d580c70206594c2fa81690b95594e39b8a50aca328fcb188ab4ac9f20ac95c83e707f211341c98ab4a8f3117c321964f2a2e58c4b288b1915fe2c8456285d128f15946314954f2c422beab27ca592a9e291a0b5c6850cf621f422b845302d60f9c52d8a59109e1ff431485d90f524d8ab26c9af0ee1592e22f84630a395926905915f0e9e4832b23c5670a2d05c612181e682d7))) (q (ReplayFast.packedGroup 6 0x38e463589d513a205944a8897319e53a7e8c8913721320a3c6c694791aed048ebaf81990e36047431787c72366048c74f959110025c8c8dc922b10fa111cbab51b98c5e066408e975f23661c6cac888012e463a7c1b584ef23721014babc32928a15c8ea488df1186a343c6398085810a5062ac8cb791036319c69a89d112e650628dcc72d0f8e21f48dc959107ce0ffc913946b28b63982ac8c18d0e5a114c0cf82a729fd46e63e3887d29225644183845307ce489cb918e61227320045bc4e9f824646ccbaf949103321c6c08e862f0f8e3a7c91591b510fa5cdca5f942118e62de49288801137a30d4a0c8d0e9d3f048c8d9871b0c5e13bc3e3872d1d3e5d5c2059737237a20ec22491b922721d548d7976f8d3e5d4449557578c5e066438d84ef0e5a3a7c8d9975f023a113415383072eae5d860c6880907b15d5e38d862f2b2252fc5bc8801173d52fe633837f1a693a7e3e3887d27f65d5a091d1b32ebe066438d862f09de1f1cb9f9393066e52fc207862f03321c6c8d987c709de5d7cb9f9393066e52fc1988123023a190ca289761030620045bc881b18ce34d44e5837f1d3d5d8661a8d0f0db65ce61bf91aaa97f1f1c43e8451243e0f9c36d92271a7946cebaf81990e36047431784ef0f8e0e6c8d994bf10fa5d8439691b52eda102c2029738aedb0e6cbb557618f8e21f41cd949106061134205840510765ce489c91b90eaa1f4c4de9251251e31cc40d88011be152fe1cd8457297e48aa8d9d75f0736066438d811d0c5e13bc3e3973f2ec25d9cbb5840b080a5ce48db844923655dae17e844caed30ecca8f576787360c24bb1c40f08995ce6b9c97632ecb20045bc8dc4aec75ce41bb880116f2319abb0c7c710fa115c1849757aeae2f5abafc13d03315d7635487090e4d5d6e36c89730fb15d661818456aeaf489c1f3845099e7177436c855319e55d563858726aea71a7c37697518cee1c9aba7c3072e9b103c22956eb8dea4894277872d2dd649cab65cb8107c22e72a24c2f92bbd47ae466848111821aa4b2f508997fe0dd46124e9fa3423a7ca248fbc9b931e3c3e38dc921120fec1fc96caa1131bd4844927323d537266e48df51b1a0fd4844574b80aa025282ccee92bea058482c52278ffa489aba4c66f0cfe1e8aba3c8010ffa344a774c16102ca3ba2ba2c2ab0e595d0ea7f94b0ae830694a8f816110022de45e751b38e36524431781a5089a102c41d91b32e822d0a8d9d1372366547c5c8875510021eb4b63574186ee2e42b9fd7352e395cf636d921eadcf18e419a96e6ae771f043dd5739986a0ddc6ce54099002500ca045227a44e3d3aac8c1a52a3e564440086db2db6206ab9bd733184e0dd460057358ce219fc393573386ee0dfc683504ba096057c7975731982a5cbe1f08c34a807190ca01572d8ba6177471a572b827a3382b94c6df11355c9e2a3950eae4352446398c66922f060c48b88d12e414b86b6287d481bb03749705725831a540c3069462ae4737e46f88f4f1e8631cab90c8d902ce06ac03480c702055c7e31c96e792725b9ab8ec6a70f450d3e1bb87ad12e6245491c834f0f120c3419f571b892e1502b8cc6390c415c5e13682e4ae2b02c4173571381ea0092b88c6390b355c3e2028848ae1b30cca538c12addf5bbc4e5570b87ce3d3ab84c7150569529e40094a68a3f16d428f411b8312046ab83c1bb16815c161fc9366a94f0f84a53542983ba50a2b81c18d063233bc0d05701818e26fab7fcb4d03762cd291aca9f24695bf60738ef6adf71ff49b153998b6a4e62b7cc5f315095bde047933f82624cfab7ac6a9292d5ba602c80988aa34a3c928862f0ba61e3c2c596e9153911a62a8846708d2193ab79d6a528b55bc629e8541092215cab77d2d51e9d5bb617c844eadd71c8491553818e422072982d38126095ba6279881aa70317949c056e79182166ab72c4072ad15b8e2a1810aadc35a942c656df80fe135ab6ec3f929bd4a8688492a0adb70d843e956d98f1e51e2b6bd10908fd5a0e36c86db16cd367e1f783eb1b3d56deadb968319695b563c4878f2d16309294ac5eb0abe4a52b69c2f316615b463c4878f2d163432b67c11d027a516c68656cd85e60bc403d56cb8f121e3cb458d9aad93104c97856c78fa25b161b0881aad43137424496a0ad874244a509104ad83106c404911ea91b0bdc0fa889f04de0b7a88fc18d28c1442609c81988cfb19f40e6868329190efe0c5819e876f0e240ee825487670ecc88f9181076e46fa1d9c3b322320ec488443b3877e0ecc8be56bf88c216042e556bd8e3e1dca9dbc5d3276d5aae495869f2bd917a657c85e919ea5aaa7dac2b9056e0d9a7b6cfb50b123db2b5dc14b00cd45260e781cb06c9410e89f91490b12410ab5cd6b9087211048a556b9a27610f48cb513dad7210e4219844122795ae6b5c9133087a4622b5cc435085e44c2b5bc08f2cba5912b41c3eb2d055ad626b84d10d461212b59c88527f15ac65ac96af837a2f3ab56c5550a922f2a54ec5770c56251a488c5dd0c5e119c3c78a9d095519ae09b8a6680f32444335407780ee000403c47d38fa616843ec54cd8aa61b6494353458e6e20bc9a294cca8f318ac2e986d908ce4ede9db87d8a807060ca014395829a02341ca817c96f3174ca3c4a6787422de23c0c34306761e041924a6594ca) (q (ReplayFast.packedGroup 6 0xfac1fc8e1ea8bb06e461a544580fa042a9f0d6011a3543de85f91ab041643da9e7c66d2ea14e6633d86850f8a5afa33ec1cb0cf9138e342868108c6138a9c9c6730cf61bb29bbc5d3279d048eac781228aa3190c0c188010aa14d6e153872ca6430e6cbac51ed808e4f828f5c333033146f608e94b0a36759ec92b51af82c20594a6646058b5a18128cfc11f26ed42263d4880307f24d92819c66f0cee1bba774c71f0eed3a7626586f49beb54d419e4ded8cde19c44074dc9835214ba6cdc1a319eb04f42f1888919ea587a6a5c5e10286059a69cd1ed035240ca697c70b04ed348603e81fb04a9141e0e481cd0559140e28185fb0a0d3416774904a86bb077415641e98b6a16dc1b241238332048cbaf835d03d1340e43c840527324d0a679d08906fe0ddc682435d8c6a540c31a878f0e3604743e3835d1a5e33cc681836b070e366c43c86570dea5cf45b64d038e3618d43e38d2110f2340c32b86f49a431c6c3c78d391d3a1e3c17c8dec99e734bc1ae878f0e3604743e388cd0dea348419983872cbe33cc43c844708963722679d1e119e6487a690c4ef119a5b5c69083011a9533ce36c8cf29a5f0d7431a878f023a13bc3e3872d1a5e467c1b58333070e366c43c86570dea02745b686db21863d5c10f82f922dd366e3c7871b16821e3ca3891b31bea0fe41fd8d9aa33f34bc277973506ba1e2408e919f10f2115c22897450816585a8cfc4ef0e5a0be469c4df59e9e277c4b98df49a731e3c22683e71a723a765a0878f06fe2db269cc78f1a721ea47a789df12e62d046fac5e10fae356636d8b6c9a731c6c8d94d2f827204ac277872d0c6a0efc1ae878f023a233418391eb1a420dac1998387055a073438587270cda19cc01280e10212040c2a1856300d2016469788792e9d34bea6094710e8e0b9c1f38e9d18d634e471c972925c5348631a819f03020c1c466878f27f6113443c83e71ab246bc69096e5211134867a789e311b223343c7814306fe06acb688d21018e154cb5081090ac634ba6acd4c11d3a37d46ac8c6a9d3b1ea47a789df12e64b8c3eb8ddf8db634826acc1430f8e1bd43178d391c721b6c0368e9d1f76467c0b384f5280623221aec7890e3604741cd835d1ab2377c18181dd08ae113419e82af10f20c3413083e70f1e46f45ce83c7830620041e351bd924227747a791b29bbf35641cd82fd0f1e1e2438d844d07ce37b43e68b410e362e746ef8b809bdb5b2c8c84d5987360c246868d4b889a0f9c22b8879119a1e3c3178d591a9631acb77970c9a971f343c787890e360ddc6a58ddf2dca366a6efc1831bbd352eb728d4a9bbf200431783e1294e47544e58165123e3cec1e195f5061a0cf26acc78f0e3618bc89b9191102233cc2a991a70ac6377c6fa8d591bda1ea414a93209bbf154c1f08d8d2d42360a679cddf07c235c21aec39b0c6a1e2427787c70e5a5cd418183bf06ba11320f4d75f02461e3c0cc87c7292207a46798d35179e1b6c8de8329070e37149af89bb25aa4d3ca0f8e60a37b0c0448b4cf383d2048cbaf878f07361f1c48b8309179d245e22b844d080a21f20f4c1232ebe1e3c633949103321c6c3178df119e634d4a5f86db179e07a448b8333070e597c6e28d8926be0d84a534917a37a46441f08d8883d3050c08e84ef0e5a0c1c8de8333070e0ab46e2870b0f5a0fd49af8727122e271434f835111a207a40b38069132146f63e38e9fa7f60c1c693d76310f934360ee945c99e7048c3c7975f179e1f1c0cc871b2ebe048c3c78c6709de1e246798d0d2ece21f2686c39b08ae46dc184974099e70e6c3e3872d2e6a0c0c0ee833d2a662d9e22b844d081621f24acc4bd26b50da60ff836882470664baf8123237225624cbc32907b525666798e9f0c6a1f1c4ac88790cae1bd4b7592250db21b6cba78b6692b318bc08e871b1a1a0dac4ac86430f521ff44cb922707f24b842f08c3292b334341b5871b023a18bc8d988cd298225641c38b7928e24b82686ccf31d3e18d438d811d1a4e48ac8da88792a061c6c31786431a19349e2778cf31d3e18d408e872d237a21e4a818d26a37b18d43e38657237a4fec37a809d244a3d840b296849a4f13bc396871b0c5e344c1f392271a4e46bc5bc88012e8e0dfc61c51af9a720dfc6354d278e361f1c8d988cd29821bd44ac91af16f21b6c69c4d1385f21132679ce9f0c6a1c6c27787c72e7e4e4c19883371a06540c6794d0390f2195c22891b7243e5a1420586d90db60ddc6814cf38e3604743178d1307ce489c67991ab23661b6436d88cd1a4d344e38d811d0c5e190c6898d0d99e6265c91383f918660dfc6864d13a322466c8bd91ab07621b6c68987a92d9d3a7e31a871b023a0e6c74f9445245646d443c950307361c6c3178cf3244e0f9cbb54cf38e3646cc46694c119e55116277839b1d3e18d43968303089a540c31a84ef0e5a0efcb9a87c706bb04ac09c81dd067a073ca99835d04aa095c34f87270cee1a04a2286eca8f3174c6394e9f823a13bc3e3973f06723a7c8dcc6352a053a7e1cd8e9f10f20bf422b4e9f8e3618bcbb683e7244e3a7c18491b29d3f18bc38d976d07ce489c1cd8e9f2cbe46ca74fc62f0e36489c74f88cd23672e8c4008b7917a53a7e38d94c11d3e33ce67989598e3618bc30188011bea37942a9895899e71c6c3178b791036) (ReplayFast.packedGroup 6 0x1dda499cbfb185e5ad41bd83eb07be110c49989730fa65dde3c4878f2d165ddab66c1b9037a31bca10968d986a0f7c400819912d704f44b5862d18cd4f86ac7843d086a11040dc96cd27c25a345a353e1ad9a4f840dc84290f8e5e24b6780c90c6a2334bc6cc6b298231743c7961d0ad24edc61c5789887a10d4220968d88425a32b66c1b92da64f840dc8429019218d446697890ad25b34bc5c1992212067c09e861d0a36145c3928482af130bcc5fd53e1837206f42148b4314ae29640918c5905e64f8469082f12bf13486690910924ae517abc3c26d055935966b28516af0b15a44db57838c164902bc0c78f25dd4b2e31d92caada31f0421096d0aeff13942ae851aaefb22fc0904ed187163b42bbdc63525955dde0918c56ad235a44bbb57798f1e4edabbbcc4d0a9a317abbac63529615dce20994c8aee30474a2d57578a025d5c40d53e78a8a4f9abb5d2ed270d5d9e0fa87c108420d9aa3cc11d287318b4a3c5259837231620bbc78f0c5a12242ee81770fa60dac0bc817d023a01a4a3c9259096105de31685dd137a270c928926928f24cbc08e806902ed4ede316857725de272c4ea940312de136ca1c53918f1e18b43e993b7137a1194928851728f218749c857638bba1b6424485772801227644e87d2aeb718b497756b58db61b6468f56938c66156cb4993b2ad2f156c32a56558ad626da23dc47b2cad58760c6945eab9b18a4a36c5d928d952fe12786f486d31f041b4543f9676153459f540985e258729afc62f1042180c28053238aa6256a6efc26d29fd2a0e36c8dde92db0fecae6495b8c56119c27b495182622a0a27bc6d909ed105e3e0841727e9225e354847c89ef177427b47358db64d7a36ac4910ac25ad22bec2ed16dd048eac781228683136c4a34123824603241a0457b91d622ba282c5eb0abe194a27bc58b12da494493489bd2645032e36d87d2819313dc466862f2db213cc31a89f113da032c5a085d30f1e595459f871b0192254459b8b47031a5084a1f8b34819713dc46696d909e6595459f9699119a27b44f880c927962cda064c5490e3613743178643030620049779409139627544e8859d0b4616942bd857d12ba52fc4ad89730fa214bc39a87330a02141436a80c9019625e401a8896acab595427b543f8f5a0dc4a1f569587e63d3a6cdd369095525461f9922689ef18bcb6c84f30e36366c27b975b12a2313462585770f1e1374a0491b918592546a608951237230ccb4b8c3092a31b6438d862f2cce5a544a88c5e89ef53043178b411676119c3c786d90aa64fb427b575b8c6a1f1ca61969110fd5d462329634a6ff4dfc40e4951891213742a989cb13aa274c4ae8951135e14bc9978777018e01a41758102adb346e4279871b185620040cc811d027a2de462055918db22a62444c5e3111119a62308668a8d31e3c5b6538187c64e02449c1ef112623c2a1fc62b129e51a2279d1b909e550a61c481f52d914a562af84910bd650fc94a53bb8702228a279c1b909e54e1e3e08421108d366e2778d9aa5530bdca1451af85ee0eda27bc95713a24eea279d75f255205842798b97270e2eaa279c16106ee0dfc31a88cd09e613dc035819922120efc0959751235e4e1e400959089ef05940b085e10e4213dc5bc8801235f46bc6e744f79baa37fca5385530db227544a8932f2d223842279c8cd0c5e18d432184ef0f8e4e1cb6c806b033244241df96d70256067c0c097510aee2de4a3c8967125e13cc27b887f1fb15d465738ae51a32369c6908024adb34e1c3908b791c3637541fc94a71e8a59da954d75f0c5e18d49548b97175615dc3c796d92d362ea438d84dd28115b665d596d917494aa60a188cd2ea220040cc811d255256446ff52a98c6a067c30e8199023a442446685e12eb61e3c5738ae524ae154c36c94d91c221224b3d8d1900da4aa40b354d98ac65362badc62f0bc21c6cba057598db21f4ababc4650f12595aba8cdd52db2373aba0c81b16f22744bad8dfeae7b0114a055729823a2de2b67c87f2a294e1e3fe88011bb50d061a081232d9e4f2c6338c43270e0664637811d2842309c3d6837128b55c8e4b996ef8f5a0dc43ea56eb8d3e1bb2690c38903ba0c1469056cf868230d40918c430c5e0f7c400819912d7047409e8c672e421e3c4b5561789ba2a72a53c62f294d54d61f983ef1b9951c64c7804d13350ede0fa83b6868306e41a047a1827a1e8273fc78f103d0d06091961706ee36a41bf8d1b06d639fc18c94211c3e0d041f3927c868313bc1a0862f1e9e489c4ee872124a201ac9e581dd1c2e0cec08e94789cff585c0918dd7100218bc1bb8da90f8e0584b75806b2a6a1c84a5389dd16f2272c70b813d28e210843e096cf110a39fca015471a8e23d3c70f56eb86fe346c0ee8161175a0664182813d056a385c38a8b78ad97038c24b85cb137e17dab0bc1232d9636a4b0b96eb1bad1e863d092a6add71eb49e596f31c2d5b2e091862f0bc213bcb6583192842387c3d487fd06821f5497089bb0e424b540358f4f07ce53221a0c7890f1e385c09e971f06815b464428842ad97048cb6556cf89ba384c3a288850f755b2e6eb96179002048c0cc811d027a385cac8c71b16f154d609185512ebe385aa99c41305cd53de2b084c0a99b1dc44b289ad0b4e53daa5fc4dd12ba24bc2d1930ca8e3))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4a1c9257089a259c03e83e7293116c61b596e481930dfc1bb80792ebe06ec6eb8e0b1b522ba45758e171a362004316878f1a4201ac1f0881f13aa25bc0b09438813f01e43e380c9013e58749e585b1187a315c4f694e68b63027c9e59491019201e43e3862f024616c44f6969e8b6318bc9e5949118821e3cb659421188e1ea43fe92e0813f032403c87c71a96357cbaf809f18ce30d44008199023a25aca2d97310f5a4edc613409f8b6203246a5975f292218a4a4097210c76517c0cc861d023a027c3c793a728f650e42a187ad249a146c60d89d10e2a200440d409fa8be06240c5861d0c26186431d92750c5229545298c2524ae59ec529863b0f8e2ffcb428c4d0ace19a403f851b09ae041404f86c112555a1623589c525f64992a73d3e11841520603c80c91a9629246af53b7860e2d9a6afcc2b188630f440085d90c765d7c620968d1abe0f840cc806b023a5e2c2a193a69abf5a94b2c4d4b819201e43e3862f0246176458f85550c9e5a9c4c18985130e234c94789732ebe30ccb868183060e2d9c61287ad028e0fd43eb8e6703561b6c62680c717fe02440814b67870e2d9a58fd75f276d032603c87c7019258749e5889d0f5606ecb4a89eda8420ffc1c3887d08a103262f085b100f222744f681bb2ebe52040cc811d025604e4b429691100218eca2f861d031603243c7943928b64f1492887ad0e2a26f428d87d30ace1b646da40c9ad0a060c0a18dc507ea03244dd89c511a623440d58d4b018e01a4180810281932c8458f80251b8a2a64367967b1a6a03242b386692dbd27b603c81bb2ebe29242f08e1713da1e3c7008199023a50e492889bd2eb116c603c975f1abe539c2d8961d2daa5c8661093e118ad5b5603c975f1abe539c2d885cd0c5e048cb4fd69f2d9b1554b5356cb8f1e3074b54c7ad1e115a7e09180790f8e310461287ad0aaa193c4c389730fae1b6c5ff839b2a6f0c2448b45b18f8e17dc2e685b70b6a16c42d7969f2d1a54dc63393e1184d54de3e386292a6e15dc3c78199023a51ec9d394390f5a150c4b3924d18363084a0189d1100218ec26d927f103554de62b8a5514a618ec2b3945f24ea187492b851700fe54dab4fc7c70bee17343178123276e155432796a7130626146198c2511a64a3c0c1814707ea5c340d58307018e04242648102ad2b5a94b4854e79abe1f1cbaf85f700f22274a4081bb03320474b48863b0ace517c30e851709860c04a7356919b7652b472456859b3a52b46f85481837636a470b93e18f5a5bca6afd75f0b9a01e46af93e1284258749698c47188630f462087a90ffa18a43c792e199fe51b427c92e0a7c3357c3e3975f0bee173403c93e12902319c62c9685186952062db85b50b9a1f1c2fb968d070e45242d885af0332047409c96911002520431d856728be187428d85170e2a117c2618b7924ae54dea7381052d960c1c18482bb18be304c9489536a903200462b878f2cb252041f08c5d181e102cae05691a2921f1c6198a3f185e4e9ca2f861d24ae5b2c2a78c30ad1b30ac61e8c412d0b200431d85670f1e066408e93c50e2a513e9f4945ea7c3357c3e3975f0b9a01e43178123276e0e1c2aa8b670c9e5a9c1838985251e5c329dbc12318563104991c551130a49de2aa86ac9abf01e46af961d25a622743d54d5f8f8e5d7c2fb85cd00f222744f68a49870e5b924f6c199023a06ec7058dd71c2e18ec2b388010aee18b43c79439278a24d64b387152806136c28d489d8376048a3d5c1bb1c151e9e91f85b50ad226dc46686350f564e6c82b861d0a2e146c354872909061c14020884702160b140824079ab1e06f4091889d0f4e01e4b4a89df12e61ea441281b908521f1c59e93e10e7a5b3ca608b410faa18b421c96a89267174ca27489d8f8e10a403c88250f4e5b3cb4a89dd24a206e40de88cd2b1e53040cc811d0f56048cbbb8c570c5a163a3d5c87f296d1e9e03c969513ba49440dc81bd03320474098813d18ce18b4b9047038f1e4c8a235c5dd1abd01e6ac7807881935cb46e28d5f1c6901e603c846b037210a40d280c90c6a1e9c59a8b3d27c21eb41b883ef0e7a49dc36c92e3137a4a3c381889d07be540c59b470385d610f417896d3103a1c0c59947a788d618d40dc88cd0f4e58742b4923f136e5e2c2e6893306e21eac635977918711eae0dc8635119a48fc2e68569136e292436c87ab126924ce31a8c1b2daa4edc61247ab88820bc49c88c128f4f11ac0dc81bd237224ca381c71503ba0ad2235c1b9037a048c62c961d2d190dee3c796ee80f3563cb668345037210a40d280c906f62d1c4f889ed167a508439e8b3724ee060c1f583df1002177436c93e12ebe2d042bb862d25de272c4ea89d1123e500c4b78973078a0f0c381858f0b161f44086846b0f561e9c03c8314a7c31e243c7968b16810deeb668635085203249f081b90f8e23341bd96cf2f190dee0dc81bd28420dec1c48933247e16dcbb34a4d8e625a4a524cc2d2ef23132499c8cd185e29245268c4903060fac1ef88010bba1b64bbb975f18ae15dc31692ef139627544e8891f280625bc4b983c507861c0c2c5858f0fa211ac236810d0f561e9c4bd977c86f7233431a89330ad248fc4db978b0b9a5a1449a837b17fe5de45fa49358ad226dc4668635272230cc60983eb2d3e1c7449a89af2d22) (q (ReplayFast.packedGroup 6 0x5cc47bb82a12a8d5cc614b97309f0b42447c28295214d0d463d88350af1f18fc31393eaaf1b1ec442f9362af131f0442345318a6614c42d39252ad0f039cb43860b0c1e14ec2e381aeaf0f05240da42678dfe099abbec4a708e15de62f6887526850cee19d833eaeef21e4228534ba6964b32bb9c5ed10ea4f6abb3c11d2ee95b6607a96d8aebb1b9c371930eaeb31cdc6ed572d90d6214470d55b78c52219c0644d9f9b3e56da9eac86927a9271e2f889c6a917173ca45566b8bb25cb2b10c50b2eb951de2e89476831f063cb1053f38bba4fcaa0ec84d28394c462ee9310aa571184a9554958a9a52529c7c49b271d552642d9548aa4f1764a9354f5834653d2a7dc14f29f54fb62ee93eca7ff19049ff566790b659aa9eac62f2ccd2c7e58f85168e274f543dd44e789ce1c4a9e6c4870b4e4f342a053598b664d62a26c39328995d06439885b17615cde0c6939aa7eb106c9fa57338a9e5022b98c2991ef55ca613682fb05615c863fe8820ad2b1d14b4a482f905e169cb3c52fd871a4bf2b8bc7fd10595c4e4288e20892b125429d570d90b631c2b6fd24505925332b6cc4e52e3552062ab9480a60f179c98352fd8f720cf40f187f30d4a16dc2f8836525fa4cda4bcc78d0f2225e20bdc09302f5068609c81a082f717cca6d817aa87b1604a1e56d58512441aa1dc62910410ceea1d833aad97495c31056c78aae2e92b4fc6d90ee15a56074855d2d23139429e4941918a250267dc5850b060c92064c8010e3a0322139c27319f55a3e8e9881724295a360fc8256ad0b03bcb895437a86e1632b2cc89f06cd58164c1950e823704ac08d55378c761c9415a86b10a3954ce3c787d0a9cf1d14a66c4e50ab24fc2a55d4ab05c143ce20d93509aa718ec2c5858f08ca04746a94ee98db63ba285bd2e52aa53d267a490b7041a43caa4cc2ff291b53c40815405a80a163aa40c54f1bf905fe0bf81aaa8f70bec0355445826605d29eec5b527b948f63678770832b065491e8024a76f119408e858ca7230e24bb346018aa6498439b84dd091225849e086010b594d962ab85551bf54b863548484987706ec61d52a3831a5812774c2ef1dd149ae466926aa51b07d4a99528188ce319a93fc543021149d62f78394a4d715a4a2f861d1ac916460228590a3670f4c167835e9e9f104cb8b4f438f524d926b3c55d1acd3a7e17d97869b3f0fcc6cf4dc59e021dd26ddc1231891352e18c97729a17084cad7436982ae0da2533c1cf039a0f4a3d3c1b9189d17e60988a6682ef12ac93592e2826f1834421409f826e342c2fc807902ee04dc04f85690e7a18d43e3961d2f1630ac03587a710021c74b944177826e05dc685d575013d05de09b85f900f23104bc2809e826f17e403c8643013e04dc6858c3d1c1217bc2bb878f0ba623346fd86d902ee368c0a387ad0fa226ec4b884891c0e33c62b1934c82ef1b642f7814d269a17bc2a1856302ee381a335c4890a8a12b209bc09f0bf201e46858c3d136e15ac6fd85631c0e12242ee86d90a8618c42f1866b19e204dc68a8da306ea5a3a685c09f0c9a048a424c41b109131ce02f8204926b1aa4353859291a3059c951932e8fb35bac34f8a528bf31f64b0e87d90bf218b42bb87c7013e52dc43f923f0bc615a439e86330bc201e4468836b06ee0dfc0b08c7312ce24d4400940325022de249ad23f0b6e3654bb38d0a91a31e3c316857727221b646e788010332047463989352e8117e63e3809f0fb252dc43f923f0bc601e446885f92c3a3752468d23f0bc616dc1b5837706fe369cbb38d188bf3200403c809f247e178c39e8dff0db21f1ca5b887f0ad218cc2f081430c865e2c03587a707c21c7408e81391ace38442a6848911a220842fc85fb1a4253346d38731270e186c40385170a362c7e354872891a327544e988d1135e059c3bb806905d6042a3ecc079013e056c3ec91b9163d34363fe87a92d8d1f6603c81bb013e23340918dfb0db25d7c686878f0bc2056c4008dc5137a1f64a0c81611a9636ec5bc4dc58c5a178492896a518e536ee38a871d00d6357e0ee83050569352eb6c8d149a4317841bb87ad280134360918e0897f7077413682ae963f5b646e843b785f65d9c1db808729192b0e0dd8c3c94a719dc39449ed93be25cc3e8496b8a96390244ed2fb12de193c2c58543286d027eac7809e8f573d3c7a194388b6318740cf40c987c2208204fc0790f8e027c1b580c90b6258743d58c3d13da30841ba953717f51eae2d893cb013e0dac3e381231586048c2d893cb019201e4b668c408b63032404f80790f8e1eac6af85b1186a20040cc811d027a25ac633973116f24edc38a8d0d2e6d16c603c809f01921eac6af85b12ebe066408e8139163e2004690863b28be187444e8a5528be294c8d98cf2915b01844564d219002308462b83752cb22de45fd83e10e2a34346074b1f947a30cc51f8c1b185e4e9c1ba945f0a862fd492b8309288916c603c809f01921eac2d88d5e913b4e9c5bc854324fd1e663cc928c8f57032404f836b00f21f1c31781230bb22c7c2aa864f2d4e2614947975f1d3e5c32064c09f0f8e0ddc064961d113a1eac4f681bb1b751eaeb0e80790f552b0e4f68555122e5a9c1848cf28193027c0a1837706d62274064975f037616c46dd8d9d2e6606646e28ac3158a517c0c18309023a) (ReplayFast.packedGroup 6 0xe845e780eb175621e4498840f2a7d2e062da9342926324c44b2886117a125960758bab07425f8a498c3a1179e03ac5d5893125122f42498cb8107422f3c5ce80eb1756287c50e89650bc217745a08bb7073a1cf44008bc1294e54244e58b5925aa4c5c0a4893117a60f9cb3b4bc98db23d0a4b2cb8107422f3c5ce80eb175620041f08b6716b2060ca848bc10e7a2edc38e86d912ca2f4c1fc9705211227741b58921251e0f0c40e830d0f120cfc0988b4106ee0dfc5c78b6d080e49f24b2c3a1179e1cf45db80eb17561b6438e8633173a21e432c93430a86156c2da8bc90912103c3dd87312d3e25944d585fb251e0322a84c3a102452d9e1d09341179d0e865ce80eb17560e845e997ed2e0e212c43b862917a21764bf58b5916ce2e0406489d525f6542cbf78bc096cf5fac5ac83a117a603ac5d597ed2e0e21dc5e885d90c52212c50f8a1d16ce193ca8585430a9e2f04989910917921394a844b6781d62eacbf58b5907422f4cbf6970710ee2f442ec884b130e25cc5b3830316da1cd4bee4b67930e25cc1d08bd301d62eacbf6970710ee2f442ec884b0c9a2f440758bab089a2d9c1cd8b8f0e6a2db2bf6c3a117a603ac5d584112fd95c1e1d08bd301d62eac9df8b592e0e5fc61ce8450a77f4efc96d43a190b62e741d08b8f26c2278c97d97ed2fde2f04a8585d90bb62f449578b40afdf18ec96d57ed96b25fae0dd958f16815f66206844c874303ac5d5958f07415abe76f950e87432d040dd92e716b103ae1d08bd32d6203aa365c6cb0c3e4f4a1d0d6af16b25ac45e7818727a60e845ce89ff2fb15abeb5896aeafd307d417157e7874607749f18256af0f4d045ac977300f22f4218dc31b0d1524c62f789312f0d4b3e3dc92ceaf57064c9a956b1ab1e2d040dc934116b124c6bd581b087430e845e78629171e0fa440096b1037e2d040a4925f026205e477b85cd0be62edc21280f717a62f242a5978c87432f3c1ef836b171e06fc5a083a116da5ac443583e912625f9617984429263497c49892d526c210945e957e3a5122f3abf0c5ef26994abe0a4813101e30e9495740ebafc22e3c1f88bcf171e217c9f289dd251e5ac40df8b41029248bc0a48ef7030e287c50e8b9d27aa03ac0788bc102524e6abf0c98b2d615f7e0aa8ea48103052c0409254afbb4b9c5c74e6b9cd64d82bedd1e121560a1c88e57d9837e2d02a16d42d108d5f5e3ce869f03c55f563fe884f10515e3e2a3950f2f1e260abe9c40104ed5f463da87baaf9f219c4278e1eaf9b1a8c24157cb89f21294238465b8bde196a395c2790e555f26a4786f486b716dc1ad81ecaf8f19dc378487390e621bc43688551c3d09ae37e826a83db07b410280630b955f16b3797b595d6219459355bb898a5ed20ecd5bb03b15f0e3ac876f0eca4842be0c489122154c643195cc80f3219403c551b855257d2a65cc6f109a31b27bac8632995231600b800f012911d60b781988383546ca9882a105163dd20b9c173099a027205cc58903821a6422d97c103b602e4005c8c5001502e605c847502495f062c497bf91c223164628124898f1fb426386f48ccf00bc3338072af7b02ac45880d1117623e2bddc00f04de079a0f8c34903e15ee60f7800504d15ede4299720af6b1a8c37954b38bd6194a63ec10b0212067c0cc808900fe5542548c40d296520be5b8882f1a76563c6018a911a3a06e463e88cd2d0e349469997b51a565edc2a284dd091249842978d3f018e1094aa357b7905e34ecac78c031522347446681b918fa061c31a819b023a5ed46958d2512be4944a3b813d1a6d5ed64178d3b2b1e300c5488d1d037231f491f85b72f67039477b54958ad249aca2f81990c3a011428b547d87f64f42548c82f1a7618d4884926b1a565254a3e8d0925ce2a42a4ad58f180620bc69d88cd1a4a177c42594c32a2a34cc69b84892d4a5252a3ed109105e34ec31a926b28fa2a465488c7ca4d75e149354a91a21220bc69d8635119a34945498a911a56154c38d819f0c3a495ca6c8d3309ba5ecc67a8d36a8fb44244178d3b119a34945498a912d0e4c5c0c380df1a6634fca2f83e727a234aa417d58f18062a4c54881bf0376176c68e8c7d16e24b9c0c38d0910ce18a4884945f01be543469583e7080634fcba387b128f914c696a895d0e6e14c40d4882eaf67119c31685772896140408e89532962500c68857b181ee4e8ab43c5632d0d4d16094819a928315249a24475928211d2bd7cb3303722d2a090c10d02415eb603581bf17055a06b408b38ae273d0425391caabdf17c42f68572aa331c7c23844eb89d61502439d51910ba21cc7325519ae263872a57c4dd0aee52ba333d5ef03ad0c562ec951883e34af433181f10cce0c52abdd57b08e15eae0be817900aa00f4aa857a9af5245bc3a99166af531d6c3aa920eaf4f060c0a383f503555e9602597a3805201cabd0c691131e3e16238893d11d13dde7c28f76ae2b5c5413b579f823a5e7631a9394a53b084494e470f8e1e09dab65c17502fa04bc2de85c302965b2abcdc64b030e50f2bccc12f033114c64ae92d50a615e5e43c9514af2b459c8d4821d21795e4e110957eaf23013c0f7573180b208d404d5085a10a425c10a9062aa8f061c4404f859f0a551c14782911f95551e7c28fb10536551a7c2c29d053e0a4c7d44f779f0a))) (q (ReplayFast.packedGroup 6 0x1ac8258b7d0e362dfc317961b170e1ff439b8a1d1352272cb44843d2f6d586e03597af209621d47518b8516ea0df43d696f323765e1a9ebc07917b947f6b0d93410bd61cf48259819191218d494493db0c5e5a6c648871b10f2322c64993d726ba1ff464689dd0f1e47f2c0cc73d303223345be58198c9a412c94488cd02462e12b0dcc0d0c9a412c9448d750bc22dec9a08c87024635b4a5b961d2f0a21e46aa8d711aee59fc1fc816128e5412e430983b2096213c6c9504bb032586cc1d98313036212c4308b85296e52e4a8a872d1afe6094c13871b08ce4684c15894d307e412c60b583fb05625340ba561bb0762184c18983f0bde305cb0d981b10966104c21cd4f06e601ec1848b84b08316dc2da840b2e760b0c1b3583fa81a60c2c1ec633249160ee7509830b06f18b4c1b583190ce60c44278d90ac7358e419e58398376304ab0cd61916955df6017977caebb007401181592d7d43863da85f12eba1fda869d0e10442434ac1bc5d10b1d60d65ce8f04ac37606cb0d58338ace146aa17c7b52fa250bc421583190ce606c425886900d6103c22a83011705606ec0d839f303160be0dd8c8a94c328dc0dd8a60b05b06ec646582b808a11fac14c1bf00d5608e0dd8c06b03b103493c581bb03a606aa5dc1b51102172430f94bab03b212cc0e9823296e21845c2582390965454c1386350cae609493986590e8201ec4308c171afe01b4c11582790c2362ac12c8611ae9608e2a196a5250d60862338f469e573cac0b3581f837201aac0ec39b3031606e43388611b1d6066434806ab02f18d432c58158372305ac09c1b9192160460279285301b0334bbdc8bb11dd5c7e38287fe8057058c0158074864700e419141f1821a07c20b6c05702da0252b67c239266d546603a88a3127a54620b8c03f02e147e6020940a8b8b17143f74f11805213ecbbe4deb827a5c7a58ac75508852c4e43296cf1c9a01e466b977b16263c447284b13aef65b3c726807919ae052477b862d0f1e21942148b1516262f1c91a80e71c56391caa98985251e5d6c8fc8deaaef701e466b818718ba0df40df8e510c6a253cb678e4d00f2335c316878f10ca4ddca1c87ad249a36fc4e88bf12eb637aab67c7c708526044b678e509e2317bc098977b301a3c428fcce0f2b1e31742f0837d10ca4f2c5f88e4d1b7e1eb4a2c811d2eea47e2c06d80d1ca260460df81bd18ba335c5e3980f81ca4f7ac06cdeb06d610a4c068e530ba61e3cbad928f137a5bbc3e98dbf071234b436f980b1c5560361d28c5d03724d0466b580b8bd621fc9ed51f9837e39427a6cf4d094e47e2c04c86f013d259e4b39476a7734f4c30f93b8a74703949d1567790de048aab9c5f5075605f22fec8570bb2152cc04957312ba258c4c189e10c9e17f4b3b58098bb21ea430185fb26c54e5631c8133272951ce3c787a928e5494e9298d7a92cf259c4ae93e6a98f1ed49d64713a98e1c4a3cfc79f260d601e319855b0a2d601637597f4b00721ec4ec58018d861bc2bffc2991e754a9e09e92a6affb48fca5b85b70bda4bdc43f57fba99a0b7492257f9a212037abfbc63b030e2a7c0cd57f58be2135abf9c63b0b621472bf6d4ff2a055fae4278b72826f1ed409b9778afc7073c0e5835eaefb1a44bbe57dd8326202420e83d8af731aec37f97b88b7f4af495a92850cca223225dc5bf0b66171c2dc86c304a212ec3785771849e1bc2767c02f1d9d06de21280f7108e186c30f85410b8e06da676c62d0f1e33b2ba1cbd910a22f52b83d49f055a01aa486c5a90e16243413b499f933e09a2b4bc7ad2ee1256e64f8c990f1e256a0bcc14d06ce05f40bc95c580b25712b39c42524bd577e5a88123174d24260988908abb35a0caec529ba536030a536c18714de29b492b55d9905e54fe36e8bbaaa1338642338e02a9a3052c4e454a1ad6a20bc36e8e28a5a3028c14f86972bb13ece3a48fb294a719b452952a1882a4b4283bc2530de91b0636086c3096a120c2f386f49ab3356491b91cd0e92473a6acd1d123ae1d7c8ee4bd397a6528ca5090fe97a7421c853828120ed2f468cb90ab041643c25e7c28905063e0a4f6c7a913da5c125e0c01106492ede196819897572eac3e787cb23b12eae8f287cd23b52e76111821720c92e3e35f87052c552db6874820b21452d9e7788f0f050a3b325b0c2450de12d662fa83ab282d09360b7803d049a03ecba54b418d2e0a7cabf4a1f829259ca50ec95d25aa4c344b2c5a710510e861c987b906c506c6319969681d7563c0758bcf23720e82075c3a101d62eac5a08a1f143a06ec5ac84030332044e0c981b12a8e04e4089819f016253fa498c3ff06320f4c1c392f1056e11323ebd58f168203ac5d5839f07421f5c5e78a1f143a100422681bb16b2551ca688d61057604e4ba147d781d64a245d543a1aa122f4c427896517a22e7449889df12e654245e987a907422f3c0758bab143e287431a8b610fae17842ee8b41176e0e74098808125412d865b38b6d07422f3c1ba837f171e2d845a04b9d96ce3562498d50917a625945e887a9173a200c0758bab12624d844158b8f07ce0e1c6894b6796ce2e3c49880eb17560c0c1cd95de96cf2e74a848bd301d62eac498932110964d844ef897307422f3c43d8bd10f622d9c5ac81231782066439e8131176e2d041bb92e2aa13) (q (ReplayFast.packedGroup 6 0x188c20f83af100614ac5758a43141e176c2ce8a6f27462adc3d883f714de2bac412833b002a1a0434286890cf619cc00e8a6d117a2b7c31388d4917b192c2c0863b09c51676ac7841f0a56290c31181bb15d514ae00a802300420074295859d117a59947508a64917b281497389f88b3b16749b588bca76b165c075536b87ee1ec42ed88030c460cec34086850d1219ec339862911ab58aca7048bd8a56188c513966514f914ae2ce862306764dac9da81bb27fa2c3452884dd0f62050c1fc8183100618fc2bb85d5153a23544ee88bd0a565e9a9fec16b2add4ed631181bb15894dae1c9859d0c4606ecb728a268b3b563c4f9958f06023a8451d859d2cca28d22ced58f0c462964401833b030618a4428934f13ba278c97d88d92aa65e9c52380c70b3a60ac527459d8c7e13742ce97269d430e4cb724b1b881e5bb20e0d6410381024e04986eb2c8916762ce8946960f21dcbe84623883e188c94483af163229ba311c41f0676188c94484dd030618fc5078b0712be18d4466977915b649845794b079002117c54e89e9ac6a2b9a311c41f0c4615d456f46238bda27a491f8a0e883f107c58d8b070c460cecac785ed1d42293c91f89f29d4321a41ef86810ce613bc26e862f0e4e586c9ea871b14ba272c43a8ec12805107e20f8623163b563c52c4b1b883e188c1d792af14b22c662f6864b0b0218d40c393db10ea138a58bc36d2fc92c1e311958f1469107eac7841e8a5f0fb453c441f883e188c0de8a34883f188c19d886b083e18a41ef8801159a165c52a852f130a4a3c410871508be118c9ea9517149d14be2a786ac883f21ac31183af06761a0434288010c52203c9578a5d07da061cbcd86390c76295452785cf0a8e1374b93978d26c6260c51d85a7083e25742974acd82925562528c5971641188e34286890ce6188c340867b1d4258aa311c33b14a20f7c3118acd037206fc4fc8a7d0bda48fc53b862f2c352b360dc8a808c471a1452883af0d02203cbcd8635159a0cec5288685075e1a04407979b0c6a18ec31183df037e586c586452f8a5e05549da4ae3828a4ff49b04acd837e2caa53cc8030e6e20b2528c1b914a206fcbb98a7c94a32944bb981bf14f12afe22f84630c76145253ccea315892946bb986810ce60fa41ef81bf030e517c58687270e3610948df433b960e2c7458c833b2ee62c6a19dcb07163a2c64b19958f14a20cec571845f06fa2c5c53c96bf159a3a8c55f87ad2c6a4daab5fcb07163a2c64a45c809287b191431a818d28792c5eac78a51067606e45714b07963258ccac78a5106762b8cb5f8b17160e272c4e892d512e64b34c278abf16361ee42f6948a960f0cec5718b19160e0f7c8dc8acc960f5afc58b862d06762b8cbdb8b190c6a1c5438d964b160d5afe22f96351631522eb5f948a9633563c528833b16322b8ac27c37d0f5224cab19d58f14a20cec5719633163306fc58c563386762b8cb19885d163958ce19d8ae32ee6219458d548b837229e29bac18d084d4dae58b89330f1e26f4947975a9437192c0c9943c86770cec9e596a514362c6c58b878f26d62c6419d818d10c61764a459251130a542ca2f8b06a6d70cec50d8b1b08be1a1433986351a0652c458e811d254a595cb3f8b168c6318c43d7433b94362c6c9b58abf0f5a008c3428325067629441bb93752c6629e48dd96f3162d58ce50d80230d0a4dac192833b14a215d40dd8b18a6eb286c58d8863109a2c6458e8575262e29e219dc45f0d0a0e7457c813106754daeac78a5126d62c6497381bb14f14dae973857514f1286e9448b1914364dac53c4a1ba6ea2b3420194c514354dd62cb8b1725122c6431285cf073e16041d7880126ea29e432592e7030e2afcb198b1d09c61ec41fb88510c764d8c2aa8b06ac6721dcb195375a5124dd2c26c7b92d7f192c0aa96bea6eb2c649b5c1bb2b1e294292ac5d726d5194e31986529f7f3efc3e78fe092af49542f99374895b175438d862f09ba15242448467289614044ab936902be12b24dcc48908ce26e2c25c4ff1fa1612615281708dfb1bf4b3647398dfe1ce2c23c8610e0554ce2e886d92a65611601a80c2b0831744795947681e70cd43f740ed953603b40798cfca5bb4c7c96e583f82c21eaaa5ec84d28e522660e186bb11314d5e778821320c941261cf845685cb0b9482481651dc90b960b0815f1e51064620683450c9603949809577297a0c049ab8619032216dc2e481ed0cee1b2413b82e4a6af0394980957706020b7c173819126ad60ee36d983aa1b7087486d583b8a9e0c52ad2c3092b4960c639b8a1caa030dbc1b88c16a54712242a687372a0255b289ac20b226906569518194b057159c08458258aee3482c0dd1092a194fbe1c893ee92b301144ac53f3a7e6277abfec6351a0546ce202841706320e1c8d9572389961fd2b0dc5490e361ff4bdb8737143a272a917cb8516fa048c96d8b4aa3fb05249174d75ab1e586c5bd961b23fa01acc0d8d6d247e17b46ba9809190e5e146b885cd296e412c3c797fd10fe3554751975b1a8a5c8c4e8581bac366094643981b23fa01ac98093a31aaa35149ea89cb25aa4b346bb9827884a5312c12d61b181a47f4c0f581bac362dea4b4c0f712d1586eb0d88cd1665586e8fe961ab0330b241639546ac3717ac31a86550a865a6c32b88cd0e7a) (ReplayFast.packedGroup 6 0xc0e1d9958f146a0cec1d98a7d0a9e21b42ec83950a5e0e3c40086290c9e261494780c914c60c0c0ee970910361e243c78469068521c643685d90c52193c4c3897308be54a473389330f1229cc38b8a7a8a5f0cec1d98a7d0a9e21b41ca83af002a1a140118021003a0c9453287ad06ee0e6cae687890f1e0cfc234c13d14f50ece1ca958f07661044bb683bb0ce619ec3778395076614bc208931308d20ebc011868525ce0c9422f8015003a21c404a94db0ae22afc93d88bd23d2460c1d891cc917b1b6ca954871acca0e52297c6810ce65fbc39343b3872a4b9c1dd83af00461a1419281870c961a042c0867310fa138c31d87270a5e551c22982f90576589c1d9452f881a0e52234c3950b6e103475243dd873621f422b4395877611a41ee852f072a21c443789112b1222f450287ad06e2602cb2796f32f0d2446513865b0b3a21bc3408673110a1c9c1ef9378917b56244c589f890e359dc32d958926e1196e513859d16190e561ee846907760e5432d883d0be61ebc318483d837e27ca32dc52f08d20f741dd833b0b3a20f432d854f0bb221c4a8781bf149d196e45e8ea90cb522f64c2928f10e21894bc0483d811e2424b5b43958a5e11a443883dd07760ebc19d83df0c5201e40df883d072a28d40c38ea3117a2974b0d8a4e907b262c31847af8c96052492f8425273118de31b97808e2f1794a8343958be60e54b5b463786c224ca297c3bb08d218dc593833b07ba270c7548b230be62c9c23186810d0a160434484610cf619ccb15854f0d5a260c4c292d5251e14bc59681bd14fe061c0a4925f107a4f5431d8b108da72174297463787760f744668a2e88b31a0434286890cf619ccb1543dd92220eec9c984690676116434086850d1219ec339888507ba58ac31b8b2713d62c043148b230a9e553c40083df130a4a3c977882101921e443c68717155e348436e86d30ec22a4c4bd81dd11b6075417b90928c6f1a14344867312221a0433d83bb08d222141ee962b0f464e4c31b952d2aca2c8231bc33b077611a4488888507ba153cb3586850d1219cc340867b2c564e4c1ef86290c9e261494792ef0f1e548457d43dd87760cec34086850d1219ec339962b07ba2c9c580854f2a9e20041ef8629130a4a3c9ea882116221c5431b964a87bb18e41ee86850d1219cc340867b2c560eec9c987af2a5e34861ef91da87bb1a1434486730d0219ecb15858707764e4c22f837d0c7204f42cd8d2107ba46c2690c1bf2a590f76690845f24021a1433992a506560cd482d918523b6430c01c810d07ba5efc0ed4d2188be480434c869d244a0cd48614a47828a3482488c645075e160431a8911148e2aee0c384e2948f244423483bb0676291c5808b2d14fe217429789e112c649840dc8b1114b655d45174a478d0219ec488874707764e4c234833b10de291c5398a810a9a1b6439b96a1241a29dc2b489f8948f11a44888a47301206e419d89f30db21534244886f0c7e117c2f78af914665ac442c87a90aee4fca523c64d2cee2bd40dc8a472aea284a488c46907762444580886f2b1e291c58085e12c9e2bec0dc878f2eb629cc4e88ea312e65bbc55d4911877611a419d84891d724d04b27854d0dae59447a398090db229ec4888a769e8f18fc53f8b231622200431793d5030652ba36bc63508be118c34086730dae1c9a75cc33b0912563c1dd863f1d72262cb2784251d4a16dc0a093db13e6212c51780eb140a1b64c124eb9ab1e27cc74cc1b913f1270e0df8a5a8cb706fc52a446b88d603aa318c1bd13f1188e88e914b05024782235c13d2e2111a6507846907762bbc3118aeb08d629bc430809f15dd11ae5448aef0676196c425958927461b6c56d8ab70bba12242a6846b138649a499784ab00da290caba86312c51196e5448aef08be005433d8673003a196ca5c94b72a2a290c56d86f3013658a436f806d1e8d188e1dd8aef0bb211a4544833b10c2153c31186290c9e261c4b987351d31188e3118aee9d531794b3845f98f1e2b9a234ca0f08d217e45214e99a7462ada32dd57515be196ca5c95150a862b6c57386d92f8111a650783bb15de188c1dd8aef27562adc1bb81450f5a0ebc0118685064a11a42f08a0f067618fca70939315b612240729517294a500475c8e9907623aa2a52c6810d0a1a2433d867310965294b15551787ce1094579880310aa3d0aa70c3bb15de0cecac48aeb10c2153c3148314a757283c1dd8aef2746188a9b5c855013d188e5378861013d14aeb0f83392cad11a650783bb15de0cec22f84610d9e1b6456d958901222bac43084d529b6134c2a785e50ace2b9c56f862509ba599c579846927222ada234c6ad2756261a22ac5cf08d10eee1dd839f077614ac9b58a3310ee188cac789f329c227e420897d130321152a70c1bb144d4dae1dd852b2b1e188c5368a5d165606ecb328a809d430e7c9fd4a6d90ee103c1808452883f269430f945e877714acac78623083e005400e8aeb1486283c57983bb037629b4a2f43bb8776107c56f833b15b6563c52184ad11ab165c57343bbab1e107c521862315d6176c1d7833b0c7e1a0434280230d1219ec33985f12c56153c40086290c9e260c4c2928f0b3a2b7c39384dd296a1c6c0dd859714de2b9cc268577153a0c941dd83b5084a46022cec45f08c618ecb23452bab1e)))) (q (q (ReplayFast.packedGroup 6 0xfba256c395067603e453e854f012621842ec816b14d612b4540862925ae4d72256c7c708be1a04342867315f20ee453d872712221e8c9954395867603e453e854f0126117c1ca8af92d4e29ea1cac16b14d60cec07c8a7d0a9e024c3e38a35072a21f43e380150046008400e841707df29943d6837710e10e5619d80f914fa153c340809310c205ac53587c7002a008c010867b003a1cc43a3883b077229dc4f5887106ee514418c8a6481f3593c04980f914de05ac5358a7b0f1e18b42e986850f8e19cc3d18865002a008c010801d287a1fec4048a810f520e544999473137a0fc49478a65103e0f8c6a58a62872b00540118021003a0dc41be8a6512a228d207cc16b14d6024cb27863514f652c4681811d2cfe2a02049c53302d6024c07c8a6a8127024c1f78a3b095a0e54a458af2872b024c9448394895b024c31a83ef01260e5419d8a5d13b2212c5078645095a58c49339575156e2b6ca3e8ade895b17b422f89e91486233491f8adb095a2b7a4ecc39513b2024a52ec3953006024a51dc3ef072a024c0b59289158d18c60dc8a3e87df024c1ca816b07de1914b1881b9237228fa1f7c09302d60fbc8dc8ab487df024c299839502d60cec07c863115ae0fbc2f688530c6a1954504856b247e2b249e88aca8c6317b432287b510ea1d04bae40f9a372024e2998093072a05ac56980f9165629f47938a3b15d503e6049853314fa05ac56983950d02008433d8673003a209452e8aeb15121d1c5478631152603e4b0e9569161a1c9c1c9871b158a0fec8f846318d0219cc5368ac52c3a0fec58687270c612a4e73e902507f62b141c99631151658ea547c09314ba2bac0b5840115a52a2639b833a94db1a0433980c7144e0c047a7928d155a1ca4547871d05de45c252ec0930a6629f451dc1b9163914ce0498533144e14cc0b597ab141128ce0c995768c631c6c8f8453381260e540b5930116322b4a049c3950c62024c299930102d62b5c5198ac7082221dc07294ba94672b3445ec1bf147d14ce29986310126297445e49eb8a8e189c2d085a70c9e4b9498648bd82d64c0456540938a660e5445e8093037628ea049c3950a6622f40b58a05072a14cc51987b5104a0cec45e816b1e4e4fd43988a6d0e361a1434486730c9a1a0433d962b0a8e117c0de89eb15f22b9c35689b913122b6c4d780930ee60bbc5444a8b880255a2539c9830d5929b60de95d694bf06ec52a4a33917a29740dd8a3294bb1f5c19d48bd82d60cec53b8a6b117a29dc19d8a6f0fae2a0452e816b14d61ed49fa4a5d8d0a1a24339864d0d0219ecb15833b14ee151c0b58a6b08be1cc43a38809083606fc51a8af9223e29ec53186ad1e025cca45ecf27117928eeac78a4e9467563c52e4a058376563c51f49eb958e01acb608af292231c6c53b48bd8fae2a02318c3950a6618c2407c5f1099d18c619d8a1702d628243eb8a331e4e283c0b58a09117a18c23ebc62709ba1ff4aa54533872a14cc48887d70c62283a3ebc533122227e4407864d06763c9c51987d7140a58ec1ff814d259d1f5e428845f269e278c97d81bb13e62be42a786ad0fad24464078533117b47f4314833b107a27cc50785db1e4e100c51994dd10a2031c2a7864f25b2260a2d1c7b10b4520a639b87b11051203e299865b82d62822299d61d02d614cc2ce8ac88a670cec0b5961d0a9e1a1434486730c9a1a0433d962b0cb6563c51f8a6d15ae14cc4ae89832a9d14ce244880f0a9e1a1434486730c9a1a0433d962b0bb614cc6bd80c70c0617fc9e18ab508124ff4535480f8e621cdc56b840f160d196eb0e816b2b1e28fc0df8ac68b471cdc929452f8dba4cba1ddc7b527f10ee6404864908c616040c69412872b563c0b58ad523720e5459343b58b1241421caca5b145e05ac56a81bb260229fa0b5c16b077614bc59388010676117c34086850d1219ec339962b0b462c441ca81830376296c57c8b230aee173cbc7439582d60eec400852f164e0cec31485a316221374aa58b2d0e3619cc34087270d0a1a2433d962b072a0ebc31f802314fe4b9cac7841126260c9452d85b70bb659c4b938b23130a4a3c54e94b5076a0ee48c045a382d60eec1ca93fd2fde29fa297c39502d60eec29783bb02d60e5431a83af0d021a14407979b060514be98b83038aea29fa0b5c65b0a5e563c181839507760cec45e891102d6176442586810ce621f439381bb0306293c51d83f510021c6cbc7840f1d7505ae488833b117a153c2ec865b109614bcac7830303060e541dd816b037621f4527840b10021c6c26e950b2f1e260c2d18ebb12ba3722488c30327fa0e5232dc65b0a5e563c1818861117a1764b1d833b0a9e060c340867313d6167439381bb122127ae1ca83bb2726270e90793fd0ad922f6297886106060e5409193fd1619196e2978303117a21844e181230cb5270e19d83950606563c43081830bb205ac0dd956f12232004527871b1d825e3a45ec3bb0606563c297952d037654ba297c3030aea0e52234c6d90db62a2a1d9d31709c50c0e1ca83af0b020c0c322863507664c5c55d43b387760e54181964f06761a04342867b0ce629ec3d188610f1e0ecc53993930db2489443c874715021cdc91043b3ab1227e2181c33b076629f42ec886d0a9e0c0c52f958f146a5534436898712e650643c7975f14f5) (q (ReplayFast.packedGroup 6 0x460e155843b2522091426b51818d26089c7bf517b809a083403951358cda57b2882c02928e143ce2f38482a1af0ce40cc4b618d4a2d82869c6a5048a1bba84dc5f109a1421604994e50e8d41aea4394910b9e17546364f6d90ce3db2831c301021541861578bd32095416e1668102a04b201440392ed29e53e560e581cd05c13db62aa96af29693aee75d8f048f370984142947b2e0d1a862f386a10f361fba76fcedf10353d3e43c92488d431a8c35085929e93004404c4f47855a3c06a4f904a9d773aec8754ecf8dba234258fcb1f0e593b0678b821b22853aee1139064904710844114eb98ab64d526b1c4191ac53aa66c187371b1939f61be9501180d399e10a959883a752a40e94dc9842a15ecacc4d7b8d36076a690c72f2b55340e37f928b04d133fe4a188b3018916be2de85af02f92fee02092e0965b01cc58ec0050175160635f858096331fa44424b13841a0762531c4a714c516062c185810d3e5092582c04b00e52be630c8af38c12067a56bc04d2b3d07ae02781ea959b0e0405e4ac78a4a2b16ad488ef11760342560c27d1f952afe55f8ac11f2a0a2c7d44ac185420a3487f4abf9f624414144914495272a4c7074abd83ca0aca55dc57f2e312ade31d8d64956b2ecc2aa8bb895272c4c7294a8f8936502a544c6ff2b5e4a4c13443cd879e0f32540cfcd21520a7c8ee4a779eda3eaa536c4a708e529ae38d8b7c86b717241ad40b9901243ca01bc0370171299601992d094c700bcbd049118c5a2442389c03b0e25297e01495c294bb1044a5d4a3f8d2a5f2a51dc2912f2528d6319926a88ab189c22a4a338552510a50dc70525fd28160348ece826f21d409b417384a605ca191c699064527ae01f973086d310841b449e9960a024a4ecd1ff01250ede1c483b6913b173c44e434f828a0d3a300c6410c0123462ef88d09387155c988496d8ba650124b0c63b2f1524462e98cfe91cb13bc9c748bd90d25022271c58109c521c64269226906718aca25481f87e625b23d7c13d2dcd1c5e31d863909091c4e34e88e503ad1bce34b8f7e8cbb427484b87c92135196e84b821b20c5192e8bd834d233518c63258631210a084410c908e8c97192c869821d044a435a325d06320c208ac83546318412083c89a45c18d2e56022bac20905ea241446f88eb0a973dfc32e979088d303341d9c8b511550dee65e878f19810cee20180e729b906de17b8bfa82d71d140db40f9884a1d1407b8713036e20cca164093876603e49fe816b2796024c07c837b2b1e05ac19d84690f1e297a234c5d910c611a45858a552e4e261c4b9923912622b02234d6a5274e151c0dd8a4e86f70dec07c80930d021a14344867b0ce658ac1dcc12316190ece0b580f901260ecc1dc8aeb287a2024579936b141d0ee607c807901250ece04987c72cde03e404f81bd141d05ae07c809307660ee40b587c70aea21f20b5c3b9076603e40b58879140a2b4a1dcc3b3109603e4049809f0cb50ece0b583b9076603e45698ac70e8218c21dcc16b07662b1c0de80f8876703e42ba809302d60ecc56486d9067615343e3939301f221844e143b3833204740b580930f8e0cec22f86850ce640b4569854f254a4e9c38b8ace86f715d407cc0932b1e05ac1dc8a3f0bc20dec56980f9030e18d41d98ac706fa11a49e9964f156a219456787ad129e5162234c0f9030e05ac1bd83b915a618d42c0864b09c50ece07c816b06f60ee45698635030e192c2c083b28773563c1bd80f9012611a452c83b925ce4c9c56285b70f5a0ddcb388b2103320474a2d884b109a170459543b988d20dec07c80932b1e29642f087c715d65ed41be854b158a1eb437987af16421e3c49989bb137a4b5494792cd16560ee458693812d822ab23d7c45f0c72166c50d878910125bbc9a58b2a8de7296456287ad15d60df43e397b5023a516c09e8b208a972fc407c44cf8f1e53f2234d7ab01f10e564b089df25450dee07c837b2b1e0e54049816b0676133c2348a3f15924b9c55a87ad06ee152c31486d9062917f63d6814512e116562c983390b2911a620194dd14662fc4267801d002a025c32680930f8e0cec33d86730bfa0bf416082f90de627ec23485710a9e079c7a445fd802a007404b87c70cf619cc226839b040a1bcc4fd8991064e53240f344cf812617f43d7840329ba4c9c2db84cf0f8e19ec33995a50ddd133e22f8461099e03f426a47af8f5e1e2422f87170f5e024c3fdc78f01d51ebe75485fd01260cec3d78a552c3a293c2a396a68f5f17f4973839501260cec3d78ac10f5a0ddc314946d0a8e21c23d7c5fd01264b9c1ca833b0c4a1764b52858f24a226f44c292392e4e587455e45fd872a024c0b5833b147e17f43148ea9159e061c9738ab50f5a0ddca3693770a8e04749cd8aca8bfb05ac04985fd0f1e2b3a2fec78908be1c5a1bdc0f902d61fec56388bd02d603e43fd8ac7072a024c2ec833b08be05240c38af924be3bdc56783e7018e18943d78ac92aa617f44c38ad712e64f4c1bd8ab48f5f03e42f980930f8e262c3d747fb8ff6207a438d61d1615207e20c94c5141d1fee20c94c524be20f2299c78f15f50fbe1f7930a895b4eb41f7c5c925ed0e56431809281f312b451a8395067603e453e854f012621842ec816b14d61f1c00a802300420074314864f13064b549ae8a811332) (ReplayFast.packedGroup 6 0x4b5e29c94f89f6b1ee47da442388464b5a5f9c42917e52c662258b1894db1a4453653eb81fe533a9c7c62d271d16f62e994bc86b716f41ad53d390d25f3a1c8c40b0721392e43b8e4aa30300b48c04d0989fe342251fc02f147d28ee3498a3a876f10841db46c18cda1b02089ca6702252276312889c8b47216c2d1463790ca18da9e8c8532c352e3e34f8b8e8bfb17842fe53c190c254ca9c7c8652f0107c610b81f0a6a302acc08530780f22cba93ec42124f942de212883099bb33ac66a961b19b93d7e39b8f5e933b42dc26e899ca04b11842318c56906340949a841fba60e20c20abc15703f60d924cec54513390db69c7836ca4971f7c92553ad90a64eb29dcc74501254ece388923e8637202c18d52b78f720e343fa49358afe24d495b53adae5a39829d5c1c120954e6629d80928c97192c871538f86de0de46834e8b8e363a2a9c0d2b10e514de696a8d42a6e7024ca78537188ce472a9b5c63f27d54d561f883ed1b394d2e8e690a3041e43a299ac85310d63732995c86b18dd4c4ebc18504a623156c9d9435d85ee0d72735c1930832518250fc0f7143d2c5e7358b16a5934b24997530d87d22c5a12bd4750b1d07f60fe8256a5db1a7cb6752e38dba522293ac7252b35497e2448545136510c68e08431232d25ee4bd88a09d7318cc75c5255884a05aca6a80931e1905ae212816b01ee17240da4c019d1a452a1b6c36d184d20f641e8a2686db0db4600523f8e8a024c976513ba61e2692872c2f316dd436e2f887ee8037153400d50898ad2194a745c5550ee5208e1c68822970318345c047bd8c7e1eb41bb86d90a9a4b8c24489bb148e2574a8243638f7a0d8a734c5f3011e1b521c8c3911cd1393630d861d28c5392e3da94329c935554b114e41ade215ba704c61b0c3a0f5a0bfc18310060fe40bf4de78ea6450a6dcc54d2d3d0e8620383a09a53183430d851682a3054406d94ea99a33a2c3184c578a82024a585c6dd24a92c2613882b092d71ed4423485f9c9638247208e4d21ca392c704913b19a239047268d291c92217c6dc87b10c5206fc62b80eb24be0f9c0a48e411c9a42246f388031a5239245858b09247e48d4b7e896b26c5392e7258cd12cca03aa844d08916162c247258cd101d6100cbfc50899c1203ac89d930119a139067208cd11c9734a472481bb21b539067258e4122122c2c584950d01d5392eb398c569c8334a472481bf1c1134a6694934119a1389607281089a53436c89d8e091a524a247254d2981d64224a5c8e2524ea34a436f837f00da050c0cc86352986047432c8e410a862342844d2751a5244ec704884b10f221ec7268e4b0ffa17841bf86db1e8642241fd8de7126236e293ad13b1c1203ac1cd8309251223347258e250db221842f0845710f239343fe844d07ce3d0c1bb84071b7148fe5858b090bae176c712923518ad25ae4b58e249f6b05341cc8fb4a27706e486d50e5a1ca315c0758853274633440de8e492fc249d446685430ac634a47128e4105e61b7439b8531266943960dc80eb27463342139c413071a046c91f970304e64ba286dd58f18ad427684e90db214a0a847c150db853a0a7c7e4509d9fbe42fc14d91d49e07083c7814cf5a2125954bc28cf48bff4f042ff93c2943b1cdc3fe862f0e36137450e895313965d5a297c3f914f1006e2ef806d0a5d004e009801b0bea17c404b50918d0619d4394507f841e437a839cf412156089c8ed503f9fa24784146911c9f43064454a4f31988e21446214f23ae5a385a18ac7ad06293bfe305860f016d3a4688481e698e708dc6394e8d9d1a447414a8fa49d1b09fc13e8fd098e71b146394e8b9d1a3a2cae58e91227608248724e918416436a746d09d212608a41088eff2b9641c2745ce8b1e6208747914e8b8446503a29cc46108c614e40494bd397a63a2c746827d052e41fa746d091051641ca745cbd329460a74b614e7b9cf63a2c7d382971f793a2e1508295226d39ee8988fb90532464273bccdb0912332a2e2c5b30b8924b6475892c9ce739cca9e828f052a3e22739cfd121560a448a54ac18c7e585a55fcabf1d2239dc1448e8a957f2afc74682951ce52afe13f827d1cf50a0655f82811f4209fc5604fa18502446414a8fa085030a5c14c82811f313c366b0925a8a07154c23385029dc33b840af81611e193b867708165207d4c2e2ec864e84f709ec1488fa4a5ef424c88382851f6d4bbe3dc8366a5cb3e24849827f2105126626e88328233006408c8498a5c31a9437752d98e861efc9fa52d78f8205541b393b905b606d23bfc8050efe211a968c69f30014b3e075967f16e54a4e63f967f18f14a36091882ea517563cac9526b828a6102929c55516d149263da8842a48f21844338d3aa4870e741cd809ca47f0c640ff835e907f186c41f8540a44f195432c85ed10fd48861d48456906312042cc417f8a7214ec39880c702fe20c24edc3a30122276a906c3f12f1947fe2069242a3e35f549238770a3d3156c3198658985318b43fe885306fa1ea43c7937312652fce6808bf3185139f673e95011a9d30a61bc836d185103c60a480f0a3635a048d881bf03722d6a8d8cbad03762d42684c695006a11c2680cd0117ee2fcc6014d019a1234041bb8d1c9a130dbc5f98d08a3071aac15581710a1e460a473c06f11ce56ba8c2cacd1145))) (q (ReplayFast.packedGroup 6 0x5b5c94091ca89db13c48d28561165214d4b7e815501ce061c44083e7029e0524a2582ff229611041789109107e2ad44498ad315a213b46ad48938bbe200c5e48e4f1126372a594cb2b16512ad62b096fd029e469457f8afd09da35ca41fd6fd029e05248d28a5914ae3054276c02504de13b229ace0b15d22bac70094f52dae49621d9c561204617242e385211d6e20fcab3884121e214d40278abb2dae34948e582791fa200d405180bb0766033a368d7b10da12a6655a8bc28da305ac9fd8a9923a62eb40c380f727be1b440d785b71786505c55ac55315691b460b593fb1532474c5d680f727be14840c386d10aa62f0a54cc16b27f6061c2b980f727be5ec454c94892bde505a9aad35528d637e2a0bc881035e0f9c2e49417232e2e7c5eb8b91162e0e8c5b7541786d6505c1b65489a7f605ac2b9849b153203dc9ef97b10a42061c368546b87d23732368d0231d623ad444081af17aa0f9c0a0946b168617845cf8bd7172221644ef8973122a16b402886d095335ec47058dd71b52387c449d36113ba4a3ca5a46d1828a0ddc54c873506a21b4444953fbacca5222594cb291ca253d4b6b93fb23955226a389487830e2a42a3ac20d21e151c62b791d32d5a2f0a6ddcdbb18a1512e5f983ad232d4a0662c9281189d510e70581231c3950ce3069636a7f739842338e3ca6e32f540918bc2a64330f40918c44a51b2d140918b3ca4b34dc470b4e49a47e0b1c2834bc7aa4642aa4f5c2851fa11c0e0918bc68aeb0b0c87844f1ab1e15d438184f113d639245ad44f18e0615d44f584f11c935d3c692c72d1ac64782278d51f1786048ca338eb10c5e1c6ca5a91e1139613c4a0149eba05a4f6c94485b513d64fec8f0872d2ea6588c69293210d564a32692c72d2ea64c8492c4a938ae6474a535c7b52bde3922278c7b52c46555435495ef239613c48e947038aea1c0c5498a6b1a4a32c4a2588011fa2066408e943324662de4b955433a896478466987b52c461a9c35495552396594c2f884fb09ea33844198cca9a4b5454a5c96d71a4a472c5f28be908ce2f8a692d4b92a2a18d4b6b977923963494a19984b23c150cea61809327b616d431a977929725d4cb1191db0cea067c37b818929da4424a4c4d259956217c6628cd5271e1b641be8cdd8f1e5b6a535ca930e0615d4758809f037251d49198c59186a1ed49ea871b0c5e272c53591e095271c0c5499433197d2a4e381857528663ac47058dd7024650f431794b51c3a47844e587b514d7500cb1186a91fa213d48e547038aea46c4a8a8a6b152618d4816977916aa2d74075870316a52a4e0dc93072ee62d12535d1b12a2a29ac81696d728e129ae5d395150c6a40b4b6b97792396048ca8445758aea34945359515297250cca4393db298617b45498cdd19d733ac6724cdda88618bc9e88cdd19da3362549ccd715263354676885ea90f027c0dc9475a97254549ed96d70bda472c6288c5b08ce31a2a19d4b92a2a5b5ca3a91cb013e50caa3dd1e1112e472aa3ad4b92a2a4f6cb6b85ed2396380c70684671c3151ce1f68b4ea8e350cc8e554638c5e5c82a30c71b1971510e9e883ed19592a4e549946119560fb465c4a6b8aea510ca8a8635205a5b5c9a191cb0bda29acb9f91e501d61e3c5e28467177529ae31a93430bda40b48f08a6b23c2452c3b0874f23b6478c35f86ed0d4a0ad2a21c5750c6a40b432c93430b6a16dc2f6946323c21cb4ba2975328860bdc946d1db013a1bdc839928ca8c718d49a185ed0b6e16d4a8a902d2dae472c32c8a6b3096510e17b9442a8c30fcc1fc8dd0a8873acc75b97c924b352848ed4d258aea34944f5d2592296115c1cd94b90c6a4f6c9448659098e476c37b94a1024620bc1168221042a3d0485589eb21e14966a5c8cf5060e0c24396925923c134962ba93fb23c2510c8a5872d2a2a4c8481692892dae5d4c04e91db1e821bdca509713045a048c69253fba7f629ae38e8a6aa7f75454990902d24b34a24b6b86f52396476cc2594a08aeb49649fd94610e5a0c1c22b8453085206641998fd1229609e485582ad00660b4416590230aea43c2a30cbd72a3e510c229840717224d844ee928f296a2f0aa21c2f90e594fee92c91e11ac64feca21545985862f42a25c71b19a5510e38d8bc2a7f74fec8f5965ea4b346c492c975f0e5a09e417d8fd12296510cb7a91cb006a348415690ab0e161fe48ed82211476238c46e92ab12060c4417a9023086a0b448e054439fa21cb482980311a420ab438587270d4e1aa48f291cb0b12385c67081b918cd348639682792a861aac88e955f014e34848f15259a3c2358cbaf9258a87b1c6c7055259a3c246c417d8fd1056a47b48e584ff1c1649646694d638e3a1c6c6be4ceb9ac633aa44ac671112950ceae88cb892cb137439b854912c950b64018ac113ba14ba4b2c641128e257c4ee89650a5950967dc9095050a442aa09cfb9212a0a7c8c8540fa1523f34142911aa81303740844d9b872a1b646cd540796ca01b45d25405aeb2374a2ffc54d0bbe1ec42ff4a1d8a9228722ffc737091217faa00c73d174d4de62068a9101ee501a2d0c5a126f2272a6b1ccd7308e333a0c9c1931ac51dd62a686d90ee94ff6355955ea7eb1eb431b53f38f5a4a8e1b886368eeb1cdc3ba89a912ba4b5495146378c5a18da9e8c62f27a1) (q (ReplayFast.packedGroup 6 0x11be237974508de3d047e88035019e126c8f084ff1a12250c45988a9018a09e4146911d056e43c438991db04365e94811874905aa478a389c6a50d67091474845e980860662237cf411fa200d4067849b21561a7423791e104ce17a48e9839904ce1acc8ed95b523011ace1338eb31d6e02ec45788df2b02081c106822321e2465c47a86c506b61f74a4745e989f65612237d0ab1e8200d427f8d09053e1c4c4a1820d116643c418882c12045033e7e880cf229611bc41f91cb118225340209545215639cc2f491db006628ec47192ab06221acc81191d301fa4eba44bc0fd0131224e88e80a72b55221e855869d006a076a41fc83f1fa200d423780cf1a423f4401a914b011219348558e73110e238c955831120461accaae91d28d671acc062488783ae28ec103820923b643c434f9336907f3f448f084ff0d2a033c8a58299006a11bc06288af11be1d3c8f1883f0e7222063b091da8e731afc39c483f9fa2452c8f0829903b642aa39cc24b26f911be41f91cb08de3d04067914b107e472c46090ab043e39cc22f87391fa200a48f085c111c64aac18880bb2046029c88e81992dae0734022812d29e120fe7e880cf22963d0441f888123c2474c01480890c9a15b429088872a86447474680a7017622ac95a88b52b56478c29b902300960342443c4651fa23d04014914b215639cc10f869d1efe238c95588a7017600140538073223a5c4c38587f923b522068e980290112193414c84ff018a22ac45a874f23c615b429085372046012c05180d0907f1ce406796e28e7302243268a930da3155436845b18c1616c22bec475013909ae251826a819f033c7e880890c9a15cc8e995610d6615f48f086d104ce03ec0cc9745007a42aca0591cb0d3a561425191db04a21a7c97a84bb0a7d15ce08085728afb033c7e88495011213f436880fb2046028caa291cb0d2a155cac2426b89f6047e3489584819f3d047e880890c9a033c08f91db04d6474c2b980ff0332408c025857d2e7a472a2bed7451e82129c7a090ab0afa199c1ccc2790e5909ae7e880cf04ce047c8ed8f410e7213ec1cc826b23951ce601480bd0ea622bc8f188df25323c448e588c10d5242ac4d182792301099e05380a304ce447208fcf4100520224326869f2c5e5b3c88e90f1014e013408f91d30ae615b407f85212046034445b8381062209e4142913516c242aa08fc0890aaa3d0434f96cf21e20134b17911d014e071401480bd115e22ac94c88a5023e472c237c89704d7068ca05411f9e82116c252846f110e11c40398071023e1a642be905306724792067cf411fa2022432691e10e7209ac8e9856d01fe14840cc9023107e033c27f91cb027a5b5a067d1db01463d040258029011202f445788ab2532229445a977d019e472c0dd88c120e6297a41fc0890e7203fc811864d0ada148441f84ff12b2472a41fc0a31e82012c01480bd115622d4068426ba3c209ac24ac75f23b509ae04495610a864784135883f04f20a7c14690ab223a2d8415d85a9092920fe27e8029018a22bc46f9299147e472c46086a321565b3c34b94752afd09ae8f084fd01120ebc13585570e3a35b2135d1e109fa00a413c826b018a0a9445790ab11be4a6434b957f147e08348e590f10d465b3a39cc64d0ae6474c27e86d18aae2eca359c4fd09f647848fc91ca8cfb13f427f91d3097e472a2becf41215641cc106869f2d9e43c229ac7dd03d909ae88e91e104f2029c159826b118223e48e592ab09fe6112278c2d52045049e0b1812683d70d2c0f544eda23a0a347e840d78d8a4df2044c0892372035a119cdbb17c503be2be8b8281af03bc0448bf1011203bc9808d2528e2148413c81a5031a0ebc7358419143e03dc136860d233a408c88e815304ca02ac0d088f711f2237c45d80d70002012c0278f4121e2572c04a91db03ba08cc855439989fa13eca3d42678576408a077c089031a0ebc75b8d2504f203bc7e88267229609b4b948e9f223a1aac053898d11f24aac05d8027006200a401a90531e82472c94f96f509861c5c49a426794ae03ba07ace0b1c2e119c70040ef811203bc07a91b116b6452c1339371175a0eacb5c4267a1ca2eb207ad62d01df3494136911d2d8251c42908279031a0ebc17c91b109da470453394ff0a6a03bc07a82c90582478c87886bb04ce23ec4bf87390cfa13c41f9814d28860e64977467d94fa4d1229acd2509da447c30d826d23820be488e96c128e2148413c83af20465bc40558265058623e487888bb009e035c6a584f1aa6a387c1fd8da889db3494136911d28e2148413c82c5058e0afc81191e321e2013cbde448d86520662185c27906150226278818726a602220a4c11b00490226278814928e2022452b8e2486db33f40cc414faac638bc2a98e42811305242b684f128e24694049818706da5ecc0a780e514ae19f40cf81031a4a022401283b384de3bfa1b6c14909e2609ca38414989e2061c36896fd01ce171c359853b09e21b44073818711020f9c81196fd02aa05240a091a50a424fec0d28eb11d6a15841d98535165213b441f88930bbe0db48cb8a5722960bcc52c848d0746343a52cc3a31a0d12363d8936113be24542d6835109161234bc8977b01a9295e17d8d2486db0dac1b682ff2d71224e6da8de1162e0dbc69183a3232d20fe52c8a5729ea) (ReplayFast.packedGroup 6 0xa4c34b95cb047e01ec10e919706ae0d548e0917f03b6236c47192b52556243c1e0c3110e9e13c2190d14b011213bc7a083c108e611bc25a91d31fa23a3419091db045a12a42df9023059a441487845bf8052028c8c297a486433d04044914b078211cc2378279096a474c7e880291d1a13bc19090f1009a084c3ad91e305aa408c05180bd115e22ac45288b52f46153406843218e161aac0e486c5046e16fcbdd92910a7234bc165868b0642382467785168b830cbc8bf44b584f21aac0e4808909de143c8e58fd11d1a00bc38584b523c60b54811804b014602f445788ab253222d4bbe91db0d7e034429082d3210912d6385875525fe476a237c47307823d048a5846f23a612d427ec76d23b512d604483c108e6452c7a0846f1fa200a427780c5115e23ac45592b5096a13f488e95790cca16fc878804d042607ba2dfc6bf0e0a1aac0e482db046e4bd42b9d2450ab30b6484244fd88e628cc1e044b59fa23d048a591e31a1643c444991e323a60aa41669023020e5a442928b7e88df0224277850f23963f4401780c5115e22ac95588eb2532229495a89072efa476c25a90f1009a084c68591e308de4474abc866503dd12d67e8850f2396072427786c5046e4bcc495849b0ab211c4049865f0d3255e48f2911d0e164b7a239cf412296022427791e11fa200a414c80c5115e22ac95588a5256a241c37e911d05321d3c8f1846f916a00a416a90230096028c16790f1042601bc17a81b901990f067a0914b011213bc855802d043e3f4473980c52b7e22ba1add5fd00e5049e4528070819f132c2b94089819e0f048e5835b0d52022425f954523a6476c093895908dd049e1e091cb011255148ed80cf097e474c1ad86a92156049c13c89a30ea6478a093c3c123960224aa291db019e12fc8e9835b17f618e4020845f024e11be3b6914a824f1a4c7e8803304ce02ec45788df1efe083c87881cb00b24ca2044c3c123960d6c354846f024e452c2398e8d1fa2033c1ad83c123961aa42378473223a029c7a08127229600a424d808923a612f48ed80bb115222ba239c70b2a8102267a08fd10782472c23791ed0052022425a85550189049e1e091cb08de47b40238fd11e8200a41ad86a90556079c6f582310482049a237cfd11e8200a41e091cb06b6033c24d90ab08de452c739821f08e642acac68fd089eb00a424ac31127762c12237cfd11e821aa424d846f21560a14b17911c88df3f4413390ab005202ec45788ab114a4ad42379023058245ec878446fac5e44748558fd12f4a22c4106857523c50d6e1e091cb019e47841ad84bf2a8a12548e9435ba3c20f048e580cf08de452c1ad91d3097a22021adcf411fa2033c1e091cb23c20d6c237914b053213d48f6446f819e0f048e58fd106b647b42f286b1008e3d04014846f04f2079c1188241254e049e09e812721e2465c1979053117e07c48bf446f8782472c7e880cf06b63d04044864d09fa474c25e91db08de0f048e591ed1fa200a425a831089fb0f048e58fd1019e0d6c8f68f4109eb00a427e80c5096b22bc46181278b0e1ebc09e9197024e414a1adcf410052126c855829f06b6452c10f85c108e7238c95588a716590d6e855829f1e8200a4044864d06b6474c25e91db2302238c955831108df408c9f5871286b742ac14f86971e8200a47598eb709fa1d3406291e3115e237c7bf820720e60834a2c86a325861afc878835b0fba12d21e0c0cf1fa216fc33e914b131a478446080cf08de126c2df867d1fa2452c4c691e1143e132c8ed854301121934aa1911d126a1a4405388fb09ea189c01a8eb11d6a0c4445788ab11d64a6495a8e6708e609a4ad5826521e21ab438091e313060b6449783c12381287e7e891d3118220fe27d8035107e031432f86911156476c95a951b2af244724c6c49b0fe119f62df846f0cfa47844bfc6ab12b30aac0b8467d8b7e11bc12180cf09363f4433e895923a6132c26491db12fe09e41468171223a1abc3d082b723ca217c878858920a60ccc8cb81e304322eac695497f8d2a022432688fb0e92028c8f193eb204525664ac8279051a57d488e91db0576408c135c0a304d5256634a88fb0e9a029c05184f1a3c613c488e45bf88de3f4401a80cf0936022432690ab0d3a16fc8a58e73107e474c26591db1476238c9558311126b1d5481191e301fa533a41fc03509f6506c06245bf9fa2033c237883f23c242ac2df828526b644722dfcfd1019e11bc41f91e104ce42ac34e80350936022432688fb09f6474c26591db26b644742df91e3126a408c39788b0926b24d410782c121e124d637f81d711b64ad413445bfa7d60b0c81190f1041e16fc46d81d691f700d494d8470907f42ac01a849b0cfa342414f8cfe8e271d248f1446f819e126c7e88f4108de452c38987f123c220fc460d543180120fe7e880cf093611bc8a58f41006a20fc8ed88a9115e0c4405d9023014e447416a875523c522a611688a50eaa01cc58291e3009a408c16d90f0907f3f44067846f2296126c7a08713107e150c3f891e1006a02243679543223a029c05d88af11564a6495a95792b56197c23986ad2c9a262241fc49b0fe2478401a91d309f6031445788ab25324ad4238865f2af2550c88e47f1806a0a6427f8cff1a111c4e7e8914b006a42ac739821f03ae199c47180050fe1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103cbe846fb88425cea379c5b30b6a1b34a154697a866269233ec33320ad197e8f584568b8321ac4298e508af7383c4288e0a8aeb0ac4140904a8187030c04445739eea5d0a2a5c741205a027229ac099013a17d4a6844fd845a084c87544f1a56a5ee225ac86510d62f52240cbaf10c62eb20a4c1ff029111c62388f390452463a238c22d04563ca221bc6c50fda14d2149c29323a90f06165845286570cac778822d21490cae110821f1e710c869ab821f04123c12133c6b50d7643aa11fc46118ad087624d848083b73ddc15a904a824f0734405870e81871d943ac91dc8113076c061823f0e0a022408fc2ab127d022606181db047e022427790ab023e081c1338f41058643c410791db25ea126c26291cb024e00ec34e8471223a250c4598fd1050a0872133d0ab041a15d208fd0ab047e030c0ed808909de047c7a08127223a3f440198285043a22bc46f8f7f03ae1a4c8e591db04a2131497a411fa156030c0ed823f011213bc034802d023e43c40268267223a3f44142821d078222bc8ed88a50d3e1afcbd1849b15ae5dc48cb4267847e030c0ed82a70576408c7e88a1b09e108fe06181db011247847e884ef05920af4811911d01460a3419095c6824f076c15e80c2823f030c16181da8187076c04484ef23c6030c195897f1e82049c8ed811f21e2086c7e88267005212d4ad7411f824e476c0ed80c3065625fc155808909de08c49488fd123965c4c133811e824f076c061832b12fe3d0435582ab23c6022427782451fa2079c94882670052010c8e5905308b610dc88e81c50dfe049c87886bb009a13f447495af042e465c19a832723ca45fc34c823e89fb071422d893d1116242c08685c123c9049e19580c303b60aac355824503ce010c829800d12fe3d047e8802904ce022427782c111ea5b3caea9023071a126c0259197017a058c09388ae886f0cac51980c28657076c855832b086e408c15d9522886f42ac21b91db09fa43c410791e303b6022427795a911d20e047e88267006602f227ed0ab065613f4a9145378166517a278d1db011213bc7a090730b7e12a4b89850f23a513b634e803b041a01342528f852b3910de06190ab09da0cac2789522865742ac21b911d23c61bfc0ed808909de0caa1e0c08909de46041e088e2886f42ac21b91db0d26478c0ed82bb204613f4878820f2b5223a446e957f1fa113f615b81da886f42ac8f181db011213bc27e843686573f44133832a87834aac1e044fd818642ac27684f18e164bfa276c0c323c6076c04484ef04f20a9c21bcfd1223a099c37f832b933e0872061d1e301860cac13c91e109e257d421b432b818609e48f191e109fa13b47a091e1086e076c15b90f1009a070c04484ef0d4a09147e881e7252200a402191cb20a6116c15d9023014602f445788eb2532223cad4890b021a085c8f2917f0656465a27ec0c309e347848558473853e3f42061d1e323c2030c21bc74923b50f067e8821d806610da061d1e123c6076c04484ef043a1a947e880c31e82612488e80a72b560c8647c92ab0181030e0ed8fd123c6022427780290186091435286fb056e0a9487881e700f64a440e186bb0086085c8e59053232e116c34a8335064e47948bf823f92161df449d421da3c2022427790ab1fa200cc10e80c3a23a029c06188ab256a571a10ed0ab0112076c8f191e1043a3d047e8803304a213bc15b82bb2046028c3a680c323a622bc08084cb11be02745a08bd102de2604829421da1561a5c7e8823f043a43c211fc02d011213bc10689cf2b01087685581db0582299481141dba2960f048e984fd043a11cc1e091d303b60c84afa824b04f24bd47e8849b098a20fc8e5421d9ce642ac8a5823f23b60224277821c847f42ac739914b01120c840ed8473047e43c410484ef09e244747e88033018a22bc45588df256a3dfc32f966c847f1afc34f8705039608fc97a82db0ae513c6239914b011213bc7e88033018a22bc46f88eb05aa408c16790f10412152a239c3c123a6452c218c75b23c50f060ed832122960224277850f23963f4401a83c1007e1aac23982791d1a57d40f391db046a43c421891e305aa408c05184b51ccd10c619083c103b61aac01f847304f2079c11a90f1040e02247e8850f239600d427784312046028cad484b58af602f2218c3210782076c355803f08e609e40f38247232e08d4878914b1d1a03f405884571a5e0b44a1491c108620d2c5c5447383b60f043558321007e02247e8850f239600d48a584ef08e6478c382835523b61a4425a911d014e030c47d88af093623ac27890f11cce408c07e8537275e60f42b844f1807e072402c82350d92026416c855d210912d619083c108e6478c1aa91db03b61aac01f80891fa2143c8e5803522960aa416a81e7204608d41888dc921e111ce0ed83c1064202247e8850f239600d48a584ef08de4474a8d875523b511be0538d028783076c0448e731fa2143c8e5803509de273c44341dba296478444081db03920c8404486a52bea092c15883c10d7e0d54386851908be555cadd868b0f2a1e7c2f387b706661fca1e0d1e323c21d3c8a5435780aa225a1aac4cb0e7108767e88033139e28ea0edd1e1229642ac7e882b5043a43c40ed8880843b00cc8a5829304121bcc46d88e3256a4aac37e83c083b70c8485580332296) (q (ReplayFast.packedGroup 6 0x33c00980c3049624ac37a8e9d098a21cc7838d292edd033e41f80cf0e1f1c3c8a3875122851c3e3ac876b23ad13f644b84fc819f20fc0098bd10fb228fc38780c312561bd49e78567019d1f66439883f0186004c35581c921aa43fc8a38f171f52029c5b08207151256bc13c88ef114e1d2c24d87d896c359745b04873802620fc32f887297a328fc0098bd1049220fc22b4bd18186004c35581c92cba15cc5b0d511081e28fa27ec4fd1e092d0632f8012960f3dbc7e285891f9d209e4138f0521be08a486a4a93952643ac11590de9527084410a918e907f295c1808a3e8eaf030c00982ab0dd31aac748401380263d1a067c6e9019d1bce02d854087570eac374c7570ede451a1d5d141019f1d648e84013819e030c0098309060a4f4c51f841f0e590b16433883e8027033c17e8013058a1bcc12dd7d1147d004e12d82e9204a033c17e80c30de6109450f86e90756004a379c0cf09770bf49e9425b819e0bf451f40138f6a096cbeb87f700261bca067c4bb019e491c37e88fa931b1d443cdd0a51f920a1488b456fa15a427a067cf470976033c183904b0ade22fc06784bb060e412c2b7898d0eae41ec061869f160d033e25d879b127e1e6c25d839f1682273c25d80c308a2033c3ab8a92819f0b140674b41a1de42a410591928f3712ec5a088bf115211143cd82e8968312ec061892b0cee0be497f4a5990da5c3241fc84f17ad1d8e41f90d52222450a25dc4bb055a2962190c7630642435252cc4bb1e011e6e1268198897712ec67f456f820241ec3ab940e897721a42b740cf8d3e12ec067456f8f3622fc52c8ad702021d5c9a540cf819e132c284856e8f372b5c5a090a922361e6c7e64b4181861a7c56b82fb20961d5c83d8b078e5a1ca42b3867725e52b5e4338bac9503401c7fa82851ecd296687791d7041e42a2238c471228644c41178f1686570cac8438f17044e450a11ec23d08ad22ce11b84cb007e5ba2079d58701e51b0e129845682e7015c4e4416d82e605b436147dda442027229ac7dd0fda05b49c18534912f3b0410a82131e71209e413821304223ca2413cf17042e44c23b1c3211166421a3a5c04d2f4505c60b895f50d5e078a33ec17515ad15be2a0857089d71ed44d282c71085139e30793e8896f040445f40c38186022441384b704722d0225bc82701860b0c33e808914b2225c4138bd101861d2c3b186c5058224ec5b085f1096e0be481286c50d4a072c0f3800d0086575482b932d25be13ac273856e94b3209c15b80c2936b1474720493b8d4a0c1c74848278cfa030c49d82c7104e47ac228493b8186209c33e82fd05f2022449d874a91f7213c5fd48278112225c33e8bd101860be417e830105720af48258a590e961d8c5838a8111f6209c5fd89b51a13132c04e4bfb90ce34f233ecbfb17a2022406193d30d2e4ee433e4d0390d2219c6d44cff90d2219c68d4c578c765dfa5fdc089112e2f4406182b9057a5f449e94b4185861d2a205c40b0f822d025e8c089147e030c1808a5701112f2616182bf2fa12ece36290d296db1a940f14b41a866210a596c6a525892cae7878f3b051a3b3233ec7b503920b1c33e4b2999de540a56bc2e515a7219c4278c6e95a32184433884f1cc91d2e56891d50e96475a374c6e915a608fe3428463247e08fa569c6e50dd250bc163913a95a31d443ae91dc956b429c876820b23212a4e5b6918c850f442c8c88287212929661d4845094af21844338bd4947f219c43088691c39287e434886715d1273e4e7983521bd273e4e7820d173a42524e7cef104163ca24dac98d0e96429c876820d1e75263687790a9041a3cf23b1c76323a21d2c8e747638eae1d8c8ee493f873e22a6454893f231e082c8524981a4aa46c24acc959238a12a479a49598946129479c48c19182475249fc93f1151250e4a190a51de208bc84a49439286088c1128f389287463c1138f28927f0864107909492771a947484935a75a3c8a45fc8bf1d75243e80f8f67053e3fd247dd09f237e0a7c7e148c1a14a0a1c88b48bf917e083c10d8ef0917f429479c820d21d522a68759065044a437a44bc2b327551e168e790a3053e3f1a386c2d3106115d6898844f04320b6486a41db864e1c42061c78520920224386914511520224061878503b61a949e988930ae9220643488671c151e16386808901861e148a28897110222a244bd26f112d1e1644b878520c122ce1068f1691531d748a14897a28a225c439875d22865f140ed86a510620b4c2ba48978392073483048938e8a024c0e682d3285d003e00b800f01351e563ca89b4907f20fc1048215214920fe832822121d51d964308bae8cfb210c41886a50d5e19f40f144cd83924e940e48739099a4b7c98a43ab875646c2386c0c3011220fc2ba870d03b6072416987450e8642143528764907f030c04481db107e4a5c32f93d2910f213c5d8483f8aea076c3b2870d0d7e1a94376874705a60b54989883e81e703cc3fb48818d4a4b0a41fc45327a51d963b2876b23a91ebe5a38851168512d682a8ef6890312d42404323a5320c8a3cfc2dd08a51e16169845287a30f443c283248e2700fcb0140c381864514044874b228d170681686f486cb227c1b2457b8b8215ea387c24908ad031698885b32a490306060800301891c062dd8617108107e60fc930e8dfb) (ReplayFast.packedGroup 6 0x59fa3d7c15b132a0dcc6d5479f9a3a027c63a47958246217a3b7c6d904073374101451d8b5209dc28e866f1ad11d8e16689908e1f01b4c2047019c1a027c65c46fbabbe2eba374cf452e41186e30d95ad1b591b265d882d985b22d4230dc81f0c351b0e61583f917c119de16a94dc8c7f18fcbb1465fa9aa3c3230dd5b3192d15d63c7885e8ab306e4659453fad3203aa29ecc3700f22f7a284d38901d513f60dc8b4e899b0fcca3944bb92aa4a3c9af44b7a60e2d12238d3d7182d10de0dc8b5e87831c6ca3143ab966a06e45a6432181d2158c0fc42dd837232aa16cc3f9172d0b5e32087b1272e4b3212dc62f10bd095e2e9878f0c5a095a124c9951a0108f69908be0847318d475285b70ca9080e3168e7e83f314fc29e85b30c1619520efcbbb00da2d120edd28d165d047e316878f0ba62732016c02d044e12a4af89180818715545d340898112004e00980c30582004c061811f05ae0b6c12d93d2823f0b5c22940f392b21b0a061c0c30026077c16182bf01e6096c19040c383be0be482582fd00260b0c15b811f01861ba40ed41df83be047c38741df80260b3c061870501e63d1c35581df0589047e06181f9023e004c362892b179208f20fcc0c3023e004c362892b0d3e03cc0e5820303f2409411c42038026072c061869f0d8a047c495944d2baa0074101913b047b03cc1624203abaa0074362892b0d3e1bc42f881cb0e0a1604ad187b703d9047e08f80f304061204812801301861a7c36280f3039608e689d83208407047c00980c303f31a7c38282d8823f004c11c823c81e707e400980f3023e0c0415f825a823f4f4c18080f385ba07e408f801301860eac12d82cb1e8e03cc51f86ab0df61c043249025039644ec21b867704061ca4439810281e7030c00981f905ba0eac12d82cb1e8e409408f81cb147e33fc12487b504061b14079847087574f4c16ec0130782197c7a341f980260b0c00982cf01861c147a386ab03f20b660ef93d283f3004c16c845283b72634a07411f85fe047a0a5c02f14d9047e009811f03b640940a580130396030c22b8a3f134a5f5c0fc4249afae44ea0edc14b0026030c08f870503b628fcbeb81df8d92072c3a2855883b70b64227414ba7a658fc568411f8476040a009c4bb0492077c0ed814b097633fc51f811f0026030c38287450e8613ac16382fb0c1a186c1d584b7163d076e08f84bb147e1ed40a58cff143e030c00987050ec613f43558a3301e61ca400e80550e860b7c72484cd25be076a0efc0c30026286c17d80130186052c97a87050ff2159c25d8a1b023e28fc35f869f0e0a1d140ef889305be392404981071e8e13343f281da8297052c25d82ff049321a456b414b8186004c08f814b03bf1d143a182dd05aa0eac7a3414b8186004c284814b143615d20a5c0c300261c1428484bb0f3e15d43fc811f019e1a7c51f8a1f0dd62e3c3da876f112642dc7a3824903be1e54be691b12ae605d40a584e902511e7e28481088edf1a7c12588931e8d142625d8a3f023e030c00987050a121e7c3d787ff0dfa1dba3d7c5090186047c25d8a3f14d61c94284811f097628fc3da80130e8a1c3416f8571084a2d648d8479f823e12ec51f80130dd61dbe3a285708a1312ec51f80c300261c14284872907465f5a284c4bb143e030c081876f0e4a14442ae85090126047c32480130e8648fc987858329da18823b7c4bb147e287c06180130e0a1c9cb9a86732fcd1c363a28093039a1c323abc6ab0e4d12ee08f80c300261c1420787450e860eac25d830105920be450d87290eae295c18082fd0186269c4e38a5d013a22fcac94757823e030c25d82f900265c7c50d83010e8a15c452b86fd8f6a436a25dd74d023d0eae38281c90d56421208fd3d307562b44b1f811e875712ec08fc013023e0eac3cf93d28d87473479b84a7238515d62ba876f0ed2450a2bad1410ed647320a7d561029d0eae47d857527a6047c5688013073e0eaa2bac0c300261c1434f86bf25ea1d1c9228726823f030c0098ad10aea4f4c382811f127e23ea359cf8f1f923b345318fc48cfb445c14290a48aeb030c00987050d3e1afc97a87472dbe1c9a1d5ca930aea450a1d3c27f1f8d09560c39374819f118423193988027030c009870b019e09541d3970f07560aa437e840f16361eec3df839b248e24ac3b143ab881e5c521d3c0cf0d2e28fa12ac0cf0186004c38582a704aa5c3c13b80b328be4d6a12ac013019e0ae412d40cf819e1c3c00980c3054e1c2c9e98ad104aa1ca2190d741175a21745eb4255873e5f5a067c013018628cc12a93d3019e1b0c19093d315a23a8412a93d3019e2b441d584cb0fb90c86061869f2566004a12acad1019e4f4c19083a704a90c86067832111f50a467428e8f052239e2067c0c30d3e249c009c0130186033c4bf8b41107d033e067867d0186004c41f87d90cbd19f641f80cf0d6619f427e88fb074e097233ec83f019e030c00986ab05561d5c18481e700860e7c33e475780261acc41f80cf0eae0e9c0f1833905ca05d43d746b3907e033c359963f0d6620fc067882711f51ace06180130d560aac3594827873e209a439c7b503ba03ce01f80f2907f030c00986ab019e4f4c4d2861f0f6a517cb1144fd912e13f486a47d985561aac3248701134a183430f9380819f033c41f870e819f))) (q (ReplayFast.packedGroup 6 0x38a23b1cef11be51c3e10f82ad0a0e41ac72f8d3b1bee15dc31687631c7601b436e870f02ce393c46789611ace49a42a1932f1cb11d8e4008b271a76211c727976f10da23240b380690ec6040a436c1830c86234c9b5892f2f4e396426d9700908f18ec2b38c7c843f300c6348c6d119a28d437a8c5118b65b5c36e855308ce4a1c8aa821f216119662588b9309620c541ce949317aa211c425839b0c6a19649a184c70b9a152c816836b168a20bc0ef886d2dae226c075486d8a8606642ad811d02ce233c9348bbb1ca24cbc5e6484789622d741cd84b1105e3aec1ce84b1062a2f5442380eb073621b492181df0dea5b5c44dcbc517763944c10486d8c6a40b4b4d887917422f145e687e517b1211e75d839d09620dac1cd831517aa2d14a4981990e7a047492181df01d61bd42ea816711924b54aec867710f23d5a294c40f15a112c625881990666597c1838715025604742839109062a3aec1b5852910c2211c4668a350dae21b4a78812324fe256a436c85f22723662423c8612eca3bda294c4b1073a066408e9109062a0e6c1b5886d0a522184a568c790bc252b467088cd146a1b6c39a8cc910be01b42a9889a8a530dac1cd8315096244240cc811d108e2184a5681230a5234d2423c86106d60e7418a84b12212066408e886d0666597c18382ad0e160cdc24685071d7652b4091885f146a517c3928ef71642187c5c78e610e224d1c207923f108d21b643094ad17d2319c0918529946a217a258c8610962066408e839b06d603ac3c7943916c649444de80ca89631eb41b596f301d50c561ce839b1d760dac326831510da0c1c0cc91090666597c15687150962212cba68ad08963328c08e949b025621b428386290c9a41aca4984b114fe2fb429489872632059c034948c8a5329fc327950b0a863acc66a863b18f912c609585070c52193483581830376300c63488010aee235c9b48a550b4e296c35689831312234ca0189af2f4e136c063810300d212c436e8c51305626fc62d978f18c512c6063877109621cc42948c5129ee318a52dca5b0a9e49fc06e8c6294ab06ec52d812b0a0e09bca788cfd24fe040c35696dd00fe521473f8c5091af235c4c397a70c9e031c93f486d8c9a519a18ac39d07363aec1b58f01060e06648848507023a0ccc095965f10da1c5418a8a5517fe44e464f4bff900206ec5bc8c2494ab306c0dd8c94862b29540dd87ad0c5252b463c8a7b0db660ec18a8f0d19b129563d68629295a2ffc52a86db30760c5462f8f0d8a865022780c86d2dfe4f840754eff87f616f277bcdf71b3a37c443093e09de337a43878de2971f21545c7436186c2032a773c8611bed296652c94ca899f174c267484d8f522134a2d4ec18a1e0ad22c7c5d50b1d3aee200826d29fe0f4c19494b08227100c08981989cdb06ec5a648638c52218c73687349d6f1234a0f4eb58f521ff4426878f2d8a24ca759c55719991c0e3818b5e9d635ffc78b423f812603a411f4ea18db24fb44c34e9f853245021d0c14d07412c2658482b49d2300647a448178f12205c91e87f49d171eb49e04b0983ca2c243454e858f1e507211fc673047d1e4619682ac826b04d43c881749cff260c2bb85cf0c7a25c4243898512aa155c9a48c632d2a1d142a08c5b09b61c6c99c4791807e00f41a1427588020e7c9788d4b25d208041679441059a09d481292de82f71b3c0bd47198f221c6273cc43b0b220cf20e7c1cf263d371693285570dba371232fc40d0cbd39ae5d087ab17453946b41953e9c871d248b146879dae3f041178fe28ceb073c33a81c90d0e1e8c19e4c558aaa153c62a4dad90a236b2712c41d07dd0d8e18e836294d73f043e68fec927f2eac8cb4677927e2f621f7c3ef0cee5f7249fcba126c22e4a20bc41714d51616430893e899b1524c1842d9899a0b62237c27f08dd061642e85848233184c08c40cf819e53ea088c18502211ebe1bc87ae823f213408f4257909a095a49dc30912752c5e01483108eeb21543ba4713846a1c4a2c2c3ed162d04662c281189c13213c8f84a1d909e28726f5c21b220936ee8c191ec9ac303dc0498d609ad32034a0a4d2ba93e34bc7bb4d29873e2b42692c30706120642691c8671d1534862268453073e21f2009c01322953476425801299a706e46694cdd87f21ff431681470f6215dc3208cdd1dcd0ede0de83b684f74bdc13d92e49a1706fc0dd8cc2861f173c0754111861e044266ec1470aee060c2e884890b5a181446b85292f4d2fee95180ea97a303a4a7b4bc986fe48ea5c7c6db28a92d861d1879d28690ede0df8bde82a30edc8d7815127212d6682391570b1245ca5a0c5cf2b7129b64338a6c95c7059c98d864e95af15dc316894695271eb41bb945a94db18a4adb854f28dd29ae2108a6a929f18ec0c3894e94d71f040fa94ab2649298e37a904b1aea49cc9994a5d90c22d124e6c86102451c0670688610e010f0642783c0938f21a444349a7909e38fa4cac869127d26360af866a92b3119c9b58e30927f213c71049278f1e18b4499836129d1186e6cf861a84b718b412d48978ac647da449c6dd250d0d968a495a706c921ce09e80ea907f44cc8cd87612331209e02c809a9043200c1e2481f80ae016c93147e5830650b2301c62f28ee20cc926860313a220823eec64115c51f6607587bf823a) (q (ReplayFast.packedGroup 6 0x2b5c98c88d902ce06ac1b985271a61169e6748dcd1c7a396c69e81430dba0dcc4684503986a2fac6378c67184e313c66e8c60843f014418380cb089a0f9c0cc811d0a0e068422b8877109618a4b92958f2212165c09586d12dca0be408481030a86140c2ed81bb0c9e260c4ae92d5043e1ff49b193e50b4e326c64f967927b232742b08c98843f01a466b8ca519ca05149ec821f199e0dcc0488c7e8a07042431487030ffa1adc3fe85430c521f5c2818c5f184a15843d895491899140e3eb871b0ffa18a42e793d90d5a4f149b1898513121e943d8928f135e308c60f850307811c0e61c8c6b18ba2fbc40081830aee173c9ec978f18a6158463246d180a2066409585972212562c3148307019611341f3850708ae21dc425863b0b3a517c33b89611ace0efc30c861d004a150ca9b84832fe61c8c3db96e505f259ec081955b00d2016c2e585cd0c9e260c4c392d526d21b440dd87030ffa4f94416873719391c0e63f8ccf0036337a368c6d10ffa4f94416873718451b466298c651616301235bcc21149e217c3d885cf26c6150ca048c548b431524266873713521dc2281c5f129ee1cc440b42f981d24dca0d0c051060e032c22b8199089a141c2d081a110da33d4466887913d218d41df819f2b1e44240958cfd0302186430e8a3529b25b944f4864507ce047442594f12cf6040c0848069293a016c2a1865105f2172c3d28503100620ac4ee86b70da2519441783730ec51b466e38dc3158236f235bcc6918b62b0463145039a22140c6f941a180a20c1c283819910da27a431a83bf19fa59ec028886d19ea442431a819f0c3a032c183845710f227a40cc8507077e33f430f86b7022a186422696e5119a28d4a6089e90c8a19341f3811d109653c40818109293a016c2a186510b961e940d0812312b633ac94986f706ea1ff47a141a1ad6a217c12d81a08d6f18d42f793312d9516762ce88468cef117c98180928b43014418380cb2372245a281cde325c637a2270c8050f31122e3688a9887b317845e4431fafc60c7a1a7c18d07b10c7e0a49658815b21dc228405180a2032ca244051815a01449448b93015a014446b8199023a2e54b3f887280a302b431a92db00a10c56b52947685f3394c7318e3f112634fa0d0c78f12d9014605692890c9a0c5418f958f0b42235c464864d251206843fe87b10c82051431a82f9145228b45ae8bc5174219dc317871b030627744f1895524a24a3c46c881b2f4e1e24b4580eb0aee17543f28ad70e321e344a28bcd09c2137c028969b1776140ca3b848b0062467a17cc0cb06ee0be422683e727ca16f44ef834f01d5168652e81da863f0c5406580ad2512517c0cc861d063e168446486b705f211341f3811d0e7a04f488480eb156e15dc73585d50f56156c3ee8bcd09122eea35bc11d17b21eb41bb945b10e5168646b80ac863f02b40cc811d01964a2446b8b6905f211341f3958f168a1eac4394315a37202b20d0c70317b102b653f80ad172202b458d4111878216847b640ad94fe21b42cb83150342232c18f811104b61ff43d88641028a28845128b5b058a2f0c075934f0e3615dc2ea89dd13c2278c9ff928f135e2364243871910361e34b928b9f03061f94bd38a9d1796031c02880ad09b6137c0bf96f101a2150c39888b90ee21adc4c94111863e21b42cb83150342232c088446d83121e02088c7910ffa19040a280cb144228945ad82c501d62e7c9a785770c5a17540c187dd13ba277c4f1897524a223640cc8d132f4e04740288527015a163408880d1179622e4bfd888f08da2ee23c8c63b05f21e4218fc1a111962f5a18aca5b03432fb44368b8f14fe165c5ff85db0f62214431480eb0aee06845a783f726c2537c4ee85430aaa153c9288b5516ae18ec0cc84e5023a50da0d0c9f913ea05142ed87fd0f62214431e818d2c3a2d5418a87d708023934a64898316ae377c18f92d512e20684b4293cc8f231004136879129912ffeac78b2e97db29fc5c788cb16bd1e463c894b0971f06ec436859701d6173c3128577028e18f44658bed171e5874ac78b37168e4d8440081830f624ffc4ee8ad72dba121c2a784db0a8605fc59f4bed90a22da25c7c59701d6173c3128b690f621ff41fd93632b1e544a5b4d58f168d232e465886c869f04f41a74b1b9cda563c59a4ae3b07e16f253fc0cb05f25f6252dd58f168521b643680cb10fa0be422b4a558e363b7ca854a2b8f1e21c24acc343022e0cf246bc0cb10f22c6a467c37f06e62e4a465c0cb10ee2c6a464c861109e2f6244dc6330ca921b6065840f1a251c3e4278df88daf213c6e646598c4e189442f44b190aa048a1cec3330569032e1cf80ca843f18a42ed8ae28197087c88480cb2cca28ac517865e8197087c9a0821f2cca087c1cd91bb2fde032c973836b16c62dbc5b494692d51032e10f9665043e46ec430836b01d61e3c06589bd24a25a94a1c421f870e087a18ad50b16a9087ebaf839d1d760dac1cd831509621964183819922120474199965f043e1c3ca3286d71b951c3e08e821f29261b5c3878ce68daf04ac08e85070c6a233451a86d7077e067c67e81810c3a5364a788103021201a42a1882f0ec71d8c46485d502ce233c934886d0c56200444d48c99c6e3b3c72b489b8aee17540b388c91196233c92892690b1a2564436ce450036) (ReplayFast.packedGroup 6 0x2ccc5c287a5080e17d41d4841702f10f5e07783d7104a0f663268301080e34821ebc0ef0c4a412c932898325aa2094326966507ae4f941f383011a410f5e640958f03250c66b0c80ee8327608c0774155837603be0aa80ef032601ac6ba92890ba217742ef80e727ee305a0aac3d901de35d40aa86352096107467a80e726820c641eb878f02461b646c089ed2cfe46f46ab441d87b203bc0c9806b251218d4825922e87b303bc0c9806b1aea4a240aa8791170e2e143d487fd0cb24f044dd897325aa0e54ab68a4d16fd0f5e077819300d635d49448c911912611c32c431981de064c0358d7509364a240aa8d93170a1e4467a8d7f0e5a5b5c07385530e36205c23388971b0d064e1eb81930632563cc0a431986320f5c07785ed07b21e449a68d750ac6563c0dc8c11102e303a1ecc3d9082b563c59943d983720f5e0778319032618d4ac792db1aea18d464885ed0caa5ebc3c885631912205c645436da9aa3584aa3431982aa0c64ac78c18863303bc0aa863503724b6c649419382aa064c1be831906da35740dc818d01de19640aa86352096324c5f8819d2d2e35421b6c319032603bc32c81550c6a06e49c78c9313aa061c4b7947903390c660c9837d0cb230a421785bc8327064c8dc80ee8327563c0aa8c1918120fb41ef879482ab03bc0aa806b032621d49a0958f08e2604c6ba865900f2611c64487911695064e077863525b6064c0aa806b01de412c18c836d192219641be83d719021eb4a568637023a5dd464143d78cb2412c4cc8c8307be20041019197071201ec36f8d7486db5dcc077431983260554c0f419382aa01ac07781932b1e18d4bbc84708327563c31a8e250d96302460395152ef2039c60b8e7d27e905560778879262e4a24ac7904b02aa2f7460b8123181e52dc599415581de21e4205928902aa0dac22b984306ee0dfc03d830916e905560778879205a5e5c0738d752512412c0aa81931afe5b5c23391a30736298a0c9d4b717090556077887908164c5c82581551902048c6a394b716e90556077979701ce21e49ed85b50c6a412ca56811d033a187ca114113a21246940aa811b271903be5c1958f022601acafc8c8f030e517c60a80ef1ab60f7c8258d630e5a4784c13888282272aac55691090226197c64741139706044c1cf91092b1e30540778d5b1002165c07385d50aee412c3218143030602b46c883f910da35343ee936113ba278c9288ad711b2136c0d580c70a4e36144df8d731ace35f46b1872d08fe0db2089d58f182a2e0c5558aad2096363c0c98c8f2bf2050c091806b1afa58746ad81830226517c6c887a907f24d9c4ef89e312e623640d580c707b201ec18494ee8327066408e8b83234a563c60a8aab155a412c09e8cfd01ce4b1c0aa8a931a99044e8258113191e048c6be961d1ab6066409e80e7033204742d8945f0c76412c400862d0f1e2de438a84e72fe660cc2a1846509ee35ca089caab155a606c5c140ef81de323c825961d1afa048c1eb8d8e81df2aac55680ef03263532077caab155a044c88493cb01be039c1f3841d08063644035831906de16f46c7888301dd044ebd68aad02250f5e0ad95f900d60e7c423436d88ce51dc0b091a081df01ac82592a1298e35346c880ef07465ae2077c3f1209610648a894c501dd0c66bd68aab155a442418c80df20aa06b42d8939e86334694963836c815b10a41cf840f015a01aa0c9c319023606340aa841503260f5c09c905690db3054c0f8393080e55a45c1484795162e0a415c20b21d5205e50e87371372039a3ccc6292df51e5667686588f034694a7a4659aebe039e0758781085219640738d890c6a1e5464692271aea36341f987fd20961e442b1885f1b063aa49c293e68f2b039c9a08d888f03039c6c4806b0f024d04646478181ce1e0232cc0e71b1219640359317191a1e063ca80ea8cb3039c6c486350cb24b6c646465981ce362431a977900f2362a073c0e7182660a43c080e781d61e6464693df018e2aa4553904b246a5fdc0738d7110be19644ce8d828f33563cc1c4795a096362494487910f2a362a3c0c78118251e4631a94948f0360b48848aa9154e197a2cac2eb0b2a169a3b8c62304fa0a5c8954763afb61d8c864828b21051d8e141829d22551c66bd4917724461db490b4703a18645bc10490fa8de71b448af91690e9a45aa368c6d10ebe1d4c8b846d19c8645822d3d6490eb61d9c90d45958eaa1db490845038a063d8c1508ffa8a070a7414d8f6a882f101cbb6440d854245d21d9cee11a0a0a2c1724307a42a0a848e9421fa47e105a0d0d2910b29055e3529282822b0af415d902481970cc40ab405180a2032c08a840d2b8104560d09289022a0ecc02885b1060e141c0cc910902560be4084810302ce409410f8cfd0de615b21d9c11500a20c1c065844d05a659a49fe82ac843f158403f809319f9059e1d983be822b5c94ac7821f00a20c1c065844d07ce066408e85070342115c43b884b251218ec2ce945f0cee25841df81810c32184c30e81152212165c2a1855d19fa54dc24197f30e461edcb7282f92cf6040c034949d00b6172c2e685030b4e190436887b10e0605149f2857702ce277c73b85ac8e0737c469a8e350d6e3952368cd9d1b6a341c6e086b78dba4b2453c41678aee050c3fe8641269e4ffc4ee89df13c6)))) (q (q (ReplayFast.packedGroup 6 0xc162c382b306321cc40c9802305d619dc312840315ea155c9328dc513122a344d783052c4e1dca201c5cf07dd0ace01181930cee024c00a846305650fbe18c873100460bac0c9950b0aaa26244d796bd07bb0bec035439d86321cc401182eb0042064c33b81c10d021a14344867b0ce62bac56f962b2b1e290c2ed950b131226bc69143198046064c29c80ff20490ace2f889bf01f61b52011c023032619dc34086730e4d008e1598193004619dc0e0871b16190ace0c98023056619dc0df958f0e36293a159c021032619dc38d8ade8047008c0c98199023a00840e0809308c60ac457582b315b61584b1e93092c1d0ace0e081930cee008456f867b0d121a1433986812c562bac9ec88d48047008c1ce819885630ac421e84412321008e01081930cee0704049801508c6008c344846101de08fc17c85412c4e220c9e982d322ea478481b94c523e610b40d48a6e8563451421c9136838327a40c9c1932b1e27ca0c9c1c10c6a5de40e086350126191c0c981872a06138a0c9c1931d32283a140c09308be118c31d947e8383064cac7883d141d064e9448191ab1e064ca438092804306440104193ac7627e20c8c051002a1a0433982fd03ce1ca408a4021a512014404986810042064407797d31c9634820c8c0510d0219cc39441799d1a5b547db411580d601ec08a8f7681df0a04158806a81db024c22f8463300d039e3b88623220e0a2c8ba40d9887e3472056c1a926a1023e30e860f0aca145a03dc2b3038201ae056808f01de412cac7806b0632061c9c480e70c4a064c9738415170e2e145ba84110f5a0ddc1f789330f1e2ddc4dd89bd28da155c2a78f0911a649442a180ec80d702b4ac780ef01b201ec03581bf037a305c5ee8e251d4646ec6048e7d180e4fd4073407baebe036488480ad2b1e03bc82580e702f2064431d867728be5874a86861d0332105c08e878f274e22742a189c509ce2adc38a859d16f20c24400807b283230220bcc0ad2b1e19d40bc839b070e3e820c8c0e72212563c077904b03220f7420184550f1e2abca86841688072a8ca86840287bb03bc6068aa1037654346434191ab1e03bc326906b01ce44241ee950d0806105c3c78190882f520c077440381de303c0dd8c8887bb03bc231809314724c24b304191832203bc0dd83dd180e412c99185551812218c20295a500f50f7607781bb209650849918c0883234424a8680ef20962f740c88c812842320c40083a8832303bc3d683771e110366056958f011e03bc3268c19037606fc64980d900d635440c88d2507b902b6ac780ef0b2e039c2e78625011e412c0568c19037606fc64980d900d62e1c0c38d51073e3494a2f8191089a3604a858403130a357492888012d4a0ea42c693d90f1211944ed8d76815b03bc2cb80e70b9e02b403581bf037a2f740c38e2528be302460783d987be3db20bcca6101dd055617c810281b3023c5598ab1170e044c64940cf830e2a44049981c811f19640cc813902f205545f8958f031a023c03580ef0b9e412c0df8a39146e301c59983f10f62469467e945f0f324b1c06c8c0f0a86151c0678c1082ab563c0aa808f00d657ec077433b99da10e42de419380d603bc0df8b3282f30554047806b01de06fc0bc8c831812603c5bb41799006563c077808f00d606fc0aa85cf0c4a28e451b8bdd1666061c884811328be301cbd98c0f241a171c82a85470a8658946084155811e01ac0de80ee811f05e419d808f01de06ec0c9408f82aa5be404743a98b9e189452a4155811e0e1c19d81552dca2cca19dc08f25ce2d2c047882507b203ba047d04b07521ec4047898325aa0cec20b934f26f61cc45e887372cca322a20bc08f13064b541d4904b269e2d2c1d487b12096023c4c192d526f61cc49bc873716fd0cee0bc8b7b011e260c96a83a902f2412cb32934f190d023e047961d01de412c356833b0aaa2df219dd04b01de105c0dd86ad011e173ca85854f19120cec6bc4417811e05e420b904b01de1ab42e7950b0a9e1074b0e8d6c883b161c9658b7d1af25e647344417811e412c07786ad2c3a155460743a987522dd21ebc98712e62614947898325aa3a121d4c3a9011e58746a381791a8a03bc2e7904b2a16260c96a80ef20961f5c9bd8d490e622f421d4c08f0f52353c200839f2ad106ce40187b103650d0646c8147030606ac29189448367051c0c1834102fd064eac78c0c811f0ea45ba83a902f2351404796651901023e6a0880301de173c31285770c7a412c0c996150306023c32796dd130616ac469892f0a6206ac26d97011a91023e0478a97152a03bc2a185550a9e04146a381b31a910ea60bc80ef0b9e189482587b1075235543fe8b772cca320c1fd81bb26c630242a1808f20c50ea63d8817901de173c312904b26c20fdc4ee89e329be494446c85430aaa153c076c3a913fa28045be8b7f16f6491406397a701da2d2a1d4c0ef22120ea46b78aa51af25bdc2ce8c111a4a60ba1d4c0ef0b9e18942c383a918ae35b47348c0f0376322469294e287531cb40cc93b7260505e61d4817907ae2dd40778625209649944c192d526c22dda1d4c3d701de1894825926513064b544ae818d07524d3c2d18b4b15222dfa1d4c17907ae2dd20bcc93125ce0f5c5a580ef0c4a412c932898307ae4b542ab849b0b9e2ddc0dd97052dba) (q (ReplayFast.packedGroup 6 0x29246de40dd802a4a2467a879110be530c425805100d61c7412d838f22124d0466a8b0f0ac64d342d9962501ba27749a797d51b7a1cc418080e902922c9206ec015251233d43c8885f2986212c028806b0e3a096c1c79109268233545878563269a17442bb863524a24a3c0648de929624b4c08e812b1b7a163406e93ff093a127c0fc87311c110e3e3fe87a90f1e5b149e0432187f20c84c2383f900a201ac38f8321062a252c233855319ea23343c896d72512563c1c78c7108e239742b1872d23ed11c623385d10aa60144035871f131a12621c7c31512be4984233855300a201ac38f838e862b494418a438f99ea23343c896d725120144035872d238e47dc1f08563237237ba190c3f90aa60144035871f268218d4944879119ea0c847318ce3109e1cb43fe838f1cae158c8e783e12a0637ca1c7c05100d61c7c2d0947d0dba371c69b838f2dc90c861fc934119ea193419089cd19c90c8636c855300a201ac38f934119ea19343d4885502461ff470485a10e620c8466c43f9a6822334944879119ea19341fc8e3710be38e42588cc887f32334944879119ea563c028806b07f231247148e2b0e3a096c237847107ce569468f43f9a6822334944958f00a201ac315871f07f22f8c6668ccf08de11c41f395a518ed0fe632689cd00a218ac3c8872d0c6a23349448e3f134e0fe4a818de287f30144035871f07f20f8406491bf1396101c96a93e51b6d11c61bf8eb488df18b451544638542426483682171df5118614e84611e5e082c785446184460834871445f88be0a7476a82231f79117e7648f73042e3de222cc459217e0a0c8934459853a0a2c83e445584323dca220c225041e3e32216c42d044a41fa216d0650432425220ed18f10564292140c2810f09105e90590f50432469a140c281053a0a847c04293882e42941499142882f105c147829d22d1105e85f8297211d104689b841122d110568b4914305423eba208c21921b10e461c8887c88070a741508f7887df01ec15e8f7681db045402880ed00d50ee624d86f0873b5204700854d1c250c66b638bac860b219c3874303802a294c39486830e0a44ea17dd08105363e8a159c2b3050627aa159d0ab05123e22157c2af21563e2415090c8855f0abc23991e0855f0a7414d8fe8850342e414d8fda847f129c6f540ad8d7202b20e0c8671dcd06deb5681b70a9e2f0a0dbd6ad177d064e8818f9f052a445a0c8c1cd0392141ca4f806a822b0abc5e9806a81db11243b14097ad8201aa049c015039a511a011c29b20f9008600a9353033204bc92b401d9bea4b745e081e6802b5d7c0118869002a024c0c880ed2986045200ac093032203b4a618741002a007431a8505012e19cc33d80210dda1a143d1845f244a3d8490484a7142503b60c981910ce61a0407687268327064401089d9032606dc9c94193804610a4010887f0322276434286730f46024c94a819303822c0438d85332916477c1ef8ac8838306444ec80230852008443f81932916008c010845f03820f7c38d931d238e119c59141c180422b54c238ace832719cc0c88093252a008c34280210f460bec5888af50db247641ef948b1595045601087fb145d008e0c886810ce6008c08a80510e52276417d81c110c2064a0e0c1910042024c11f96870605064e0c8864d0f1e048c9a08a7a822b008c01085f915dd008e08a8191004627a450b819101261a04339863313b2156c3948051244d008e0c880ed004604540c88685004219cc3d1868115be1c9c02888792c4e48aa011c1150042212c01188611621008e0118190822b13bc34280210ce61e8c00a86810e4e06dc0c9805100d6589c8ef8fe7022a0a540f382fd22e506de33986810e4e064404984630abe490429c82c905aa03ba0c9c02115de2b9cc238ada832306440db802115de2b9c3c7819303822b7a0dbc0210322221433981930d021c9cbe286850f46024c2318281036e45e491587610e36489450b96a3272506de14082b300420644442867303261a0439397c505f61c6c0db42fb804215d458841b7a2ea478417983df05f6357c0db8a0885f727ecb948a8685030acc0c98280856700840c888850ce6064c34087272f8a01acb1383e323c10a0633986810e4e1a1401087a305ee0becb2e89fb145e285c07586db0e361e3c90e4193aade1c54277809308be005423193030c760a046b28193047e1a1401086730f4619ec3768191110a5f1475f92248327150c339867b00421bb40c88885032618a4be2845f047e1764159853323b648047f180350c9e59d44c489af2d3e1cc4237902522520b448f7842d0bf108fe0108a2e832700840c897c51642064c51341c1af8a1a1433987a30d021c9c44292f883270084593809308c619dc0c98b0d2612611c57f419180a20644b2d96268323064402886810ce61ca422c80210d12070411f887c85671b6429941c180a201ac33980151fd2478408a829503ce0bf48ba417982f230020c9c021164e0ee453e4023a3d2024a010c6810d0a1a2433d8673038258ac2cb82b30042008c0c9867710be2bec2eb83ee8047008c0c9809308be118c2308561137e03ec84d42b3804207045284021873a0c64398802305d600840c986770382117c34086730b0e0acc1828aff161a154c23387270e361dcc90389ab110612ec41d842f23cd) (ReplayFast.packedGroup 6 0x3b4a0d0c6330bc6068401141b58eea20ba0a9c409036a054c102477596e61dd40b28f530e6e2daa3bacbfd0eea2fe24d4c30100a226a44ecc3990c7608061f095032a3d00763368679040200724d4c2c10892551a211c2b705fa0c04224844b00a221e443689a903964954211941093535d84b054845908a3e7c1509126908b0a2c1448fde8ebb44348c782891f7519fe38a884b0f8e01441bf8375166a102443e873d2d2620f4b8e943f0eee26a496a867f17de2f8c3ba8be68cff34e433f935d0f1e31aa33fc78f18bd1706028867f13b2170422583990f3517064ec867f00a22304157807b0f36170484e875d0ea20af44ed47bb8f762e0442245c18f8e093c2e0479b8806504a011c79b179e008a4f4d0751f2e0a6c885467f8cfe27660288399056919fe02883990cfe01ec15e871d13b519fe31a82fd00a20e643e3950300f6067c0cc818b04ee19bc33f9033254a42743e6874913b1276e7f291dd053643124ecd0c71fce0a6c8ef48c18732014222cc4591181272676a82171f211f263e48fe11f761f2c7f147c994d61f247df49c585423b2a49fc27d1f5d100e2018fbd05364262487cf9705063de2426c93f1756463c3e491948f3321b4b754503813a0164ae2956b0409118e39e839887eb0fd44e7402380463e7a22fc503121d004e009840d1f6d0fd622f846108c50d061fa863d0f624d84b6e834113c5044ebf181128753219c1d441fb8bce07ea3a7c8510f311b961038e508a8b5f0c3a741fd8dca07f20bac33502e912662a284988f5718b475a47858f0a0142156d49f05591e561c7819e8a3b1edc28e416d84a605b229ac2530a6910ae0e787948293072c0a442b59eee0ad212bc7ab04ae10ac42649a797621b2457147afad1603aa124c24917e634043d78c449347501c59c4287850e268c83a829d221d268e141828b2131267602a80929327130474892d6931b04e4095802492eb06e45a449618f6e0aa23b3cfdb052e3eb21ddc3bb27a51d3e3a7875b0ece48a23a7d2150e9e485a0fec39703f9257685984a71df9256e0758ba508ce2e9a4aad5392ab627224a2cdad1b5124ceada8f7e925f154c700491790ce375a486c51124d923666b084b491af06fc59d454f975a153c5d448d585760ae4aa348d19586382a465cbe9037e338244fc3b7196106ce2a39604828f1ec40a389dd0366277a42dc85b0a9e14c4539489d8c521ea47a5843326d91bce35589188b4f1aac0cb44f7874613dc0f145958de616543b085a6912f1b3415946d590f2102a342c9df122a1b52243c0f7036d06ce2d68487036509e613c868482eb09e40ba401d84f200720cbc279032d0c0e13c830282cf09e4848406b82ce01aa44ac2791a55068613c81a0843f09e410f48939d8201aa028c05100d521b613c8a528a3b09e428e417184f205c2431c2792be5211e724806a907b09e444a412784f2049a1aec35d00d517e62fc806a906309e49c0482b84f244d2411c2791219205e13c92fe90172af403547ff84f22c7a3dbc2791a5d1e9613c8a1a8f4709e44d1479584f258e2293c52700d51e1613c97d28f0309e43ff415182a201aa3b8cd4b00d51d068d7806a8e774aa4035472d84f25aaa394d43100d51c9613c95f48e4709e4af5471f84f24a422d4c2790b511c3e938806a8ddb1c8c03542ab855601aa154c2a900d50a96152806a854f0a9c035427184e201aa137c26f00d507760ee806a83cf09e40f3427784f209da15ac2b500d51b7e392806a83cb079403542ad855a01aa17bc2f700d509b6136806a8cb3196403546d587e2534a365c0b3033d1a2e1f08df68d131b1497046858dea0f54b55468183be2dc233dd1910f9a4752339c6730cf60a5414b8fd71fce16247b8467b96b20a8453b417586721abcaf981748cef0d7c28f832d1da113c695e84f08ceb085cad74673a0862c1c14c9051238e16248ef43679a3a4782089c7b90a0a0d9a00ac0150225197e00a8780863f005418f4659802a2c22323c0152d09188e00a865e86cb00541b24149802a052230ec0152a21049e00a8126896b005425a460f802a44ea18dc015063517e600a92748baf00544114273802a09ca2d1c0150f6d161e00a88308aeb00548704539802a50ba299c01520a902e600a80b88a4f0054bf34195802a0652291c0152ed5054600a81508a0f0054a76413f802a04fa282c015113d13de00a93e289c70054aa844bb802a53d206fc01501bd12c600a925a893f005493c449d802a2a7a239c0150e7511c600a92de8253005409443f9802a4d1a1c7c01524ad0c8600a880a856700543454025802a0092149c05100d6527c22581f9856644747d2829b21050376ac7805100d633d43c89289119a5b5c1fc832110be037462e8e530db21cb438e878f03f2391c2b194c3071e0c241cd82931816484c8ef920522e612941478f5b2bea431a149c05100d6482c90e829324ba0ce482c438f9ca6014403586f51a5a0dfc17791ab089645a20fcc32125121e4406e8e5319ea217c430934119ae190c1fc86d92b1e31742bb8489148e29246df40dd87f233d43c883212512014403580dd08e2122439b885f0ba215dcac7805100d61c7412d884f0ffa0e3c62d93c303f111c642f8e450e3a096c427838e81bb33d43c8832110be0fe4944805100d6530c425871d04b60e3c06e87b103f3))) (q (ReplayFast.packedGroup 6 0x5fbc2434065803a02042a1844904710076028871d0266019443d88790102150c00e82fd06021124225884b136e03ac028862d026a052436d878f0f561f4c4de9251251e50e4064811d2eea2e8a0a4c6350caa17ac2f786f503be1b9404e8f2c826b04d431a86550bde147c4678b44826b26dc075862d0db6174c3c7837506fe34345a38b950cee17bc44d85c0826702042a18065136e21ec43c82fd060201444178b7316924b3ca3480eb0e3a18b4438811d0f560fec0b08b632ad62cc2032c2fd06020194945412fa4a62dba032c12f00ca0bf4028871f0102150c180817d06961a9428c81b709161244407412f80ca0bf4180844b00a2563ca33817d06961c7436d86a523aa46ac1f081a12bc1019609a80810a860074180844908960144ac581490266073c1a18959067a05d41028065279604e438e827521ee1f9c3ed807b057a0aec1e892d7025e06540db955702e618ec30a851482eb112c0ba8133829204d400e844b00a21f7c10040658ebe04cc15e8065050d080638e90f707de04ca0a4c135003a0bf4180844b00a221f410082e92d924b64494958f28ce578436d814885d304d400e830108960144ac78204840304d400e8301089601441a1820102620816a8f871d07c22ad2100c44b068604d400e830100a25b2410094672bc204f438e87fb236908062258174826b563c09a417582620d0a09ac051073204d419f8301003a0bf4224844b00a25b7c3d288170e161c1c174834f06a60e4209ac301003a112c02889d911510206040805105fa05f40ba958f003a0c0422583992fde18ec09a9593040222a209ac135010201441cc86a705fa05f40ba958f0e2a0074180844b05d6212c43c887b040a11ec04e83f52bb23be21facb73105e1ea4a6096830eee26b44b994690fa104d602882fd010205f40ba958f0e2a007418084490896212c88483f5107a0e6448c81970c761c1c174834f2e960664011907b0722047409a850f10f221ec32882052e8e4a94417859316f22a0a1fac05101020e86385891882eb020417e80510d3e05d41a5c5e903cd05d61a58081067e0bf40ba958f003a0c04224844b00a25fb483d84cb07230e64bf795932a3e0f844e7434b810201441a3c70b102d0cfe17e8051053b21b4979420588c601420bac05110f621b44954135885a04d414d828913d2086482f4135921e110422a4081ab1e0202045c1730129020600e844b02ea022c040805105fa17a40f386a5082e19c4337866d039211241b6958b0e3e0c04175884b03325fcc196820506be21e443d86350ca24d4c3e295030c32062c1c7827702e6018c09a8289108a434410c910e840b0144102877713564a3c0cc975f065a096c0648b292a3d08160ff83e12a3e06340cf8199065a33ba0ffd191043243b20bac71d00a104d64e48fbc81170204028844b08920c0417e801d01160664196835f16c61c74325408b826a2edc04582fd003a0c0402881ff10f221ec0ba882e83ff0724ac985e90c4505d61a2871f0f8e0ddc43e8c050a561c74679846f06960d1c86e4135976e0bf4028844b02ea04c419f408b85fa0074180844908962edc1af8b62810301ec15e801d05fa0c04225805101020a043cd83f52b1e022c684909c8267022c84c820f21c504be0288429139e11841f09099040a41b2040c13500f60aec17e83010892112c02881ff039a18ecaa3945f0332540cac980b3025e04cc28e80810369081610b8ef31dfa3b640d4834b0d76013c0f9892d07f907fe15d82bd0602014414085b11c8104d617e887b026a07fc43d82fd0e7a1bd441782fd06025a0c84e805083ff1704417413580a20a04028801d08960bf403d887b03fe0af409a909c83ff3a741fa4149a1ee107414e9096826b10b4201808b84320894836874920dd019610c822520d9007615b808b00f6019499f805105fa01942258175026a079c336801d01160adc180814880cb007404582c108920194aa382b70602014438e81992fda0cb4bb441a19262547a0a4c1ff2b9217cc768832d0341019604582b700f5007604582b705fa0c04028887b003a1cf437a80652bb21162032c2fd003a022c028871f2fe5018e8ea8f3b045e464200ec87b01160adc225844910f201ec5d980510c8a0b0416181cb05fa0c040cc85b12fda4d4c19c8043003a18640c581e7071e0524338806500c61c743e285410b9617ac328927b1ab23f6c144912283ff5ba401f807a8117072c045805900a2054c1cc41a187420e420a9c19928be04a601e838e81170b0422481290d8a551c045412988920bf416081531182072c04588f50fce1f6c0cc945f0c32184c0c581ed03fe2632045c08b05820adc17e83010892112c028812902fb10240cc41298ade250c5a481a91501022e17e830101160814ae28198811704a436781a105fa112c02885f30116255cb21817d0a1e20aa045c1a10116112c04081cb00a20e640dac63b0f2904a60d081cb05fa112c02881b50be6020421188f50d8a57541cc817d23ea132c26284e90251108e22582b705fa0144011871f12fe590a0dac2b700a24bb40da820488131aac02181e6840b0684225933c836b25fc011417d8b5e05f49ee93ef0b8607b20d0c2c105860adc17e83010892112c1758051084626a443d886d0732579c39e96930a0657643ae81b5034219fc0ef8f130512) (q (ReplayFast.packedGroup 6 0xdbc8c481b916be06141d18b48826f04dc0bac0cf02ea06e41b7934116ba0f7c43287ad124e09d6baf80ea82eb033c0ba81b926822d320bac635019e262c08f8b5d13ea20041ef837d10ca05d413a830f0bc604f43d084e128ae148a187cb5d01d65d2410186cf0db62d241c4873b0e3a1e048c84275ad1603ac3c78203232a1b6c1c48b4883571e3c3d7417596ba21941ef842916be0fb443f91c0823f06e4067c0cf167205ac5a28865023e2d1c4f784b71d46109459a849f1d4a0dc43d680eb0b9218b43c793770c6e047459b979d2d6505ae067816b023e2d1c4f791b1221249520b5c11f2ee62d1a067c051023e2d1c4f78175165e4c5c067816b168603ac59f85cf14da389459b4175823e2d1c207805102ea2d0c43c92892ffa5ddcc0b93db205a0e6c5a28b37098e2cec43083e12a4105d608f8b47081e01440ba83e1036e2cdc1b591b3073e4f2ca0f8b35168a03ac19487ad0f1e52c4784842c82eb193408f8b47081e01440ba8f2714ae2d140db871d06d64f2c075976d0f1e2cc41b0881c82eb19340d28051023e2d1c59b81ab168a17644308a6d1eda2cfc0ba8b3d29ce155c59d41ab823e2d1c207805113de1ed443b8e4b1086161c59f860d14da1a84187411f823e06ac597411f83062ce4028811f07c22cdc20089ef2fde033c59e81b701d61c841b5839f0f562d120d5c1831672014408f83e1166e10040db893127960dac1cf8b3501d63bfc5a2411f83062ce4028871d03062ce41c889ef0356272c96a8275166e4d8459a8407036e0dac1c98b452e0a047c59780cf01d509d60d58275167e060c59c89cb25aa1ff41c8893112d22cd495c8b2e84eb06ac4e592d504ea4d745a2427583062ce43fe839113de09d44148b3483571ff41c8943b2e4220742258b4283070e441fe8b4308822cd420b8b2f07e606ac3fe84490ee22cdc1ef8183074e1c5475c8b3f0da627744f28921126e0f141e18261061a0d74b69844306d61cf40cc975f1cf25fca1d3c441166a11243b88b3707be06ac1c883fd168610a4412845101d6165cb1a887f074d11461ef839107fa2d0c20b8b2f07e606ac3168ced2f6e2d144e585ed25aa14bc0d88b3e88930e441fe8b43082e2cbc1f981ab0ffa0f8c38e8079168a165c075862d2f6e272c96a882d0e621cdcb498b3e88830e441fe8b43259a27749478441166e0f7c224871d01922074225c62d0a7d11262208b3707be0ff45a1818516624b344ee892107e24d041ae8b2f04c2060c4104441ac3a06aa0edc55b244d06ae1fe8b430c6a540c59b83df07220ff45a18b3d0782272c96a87fd259a2cd420b8b2f07e620b43988d430b4a16ac0ed87b90c6a4f4459f969b1676275c49b89d3135e247c4698429104a489c2a1871b0c5e2cdc0c183c50786500c0d58261061a136c06385410b8e11043bb84430dba0dacb088b3088830bacbf496d2885b18ec59e4423a79603aa20ecea32361105e1fe93411685100e217889c87fb06f4ac78b2f030e18a43fe83fd07be517c59b8bf127962cd407585cf2a2648321fec1bd2b1e2cbc0c3945f2b1e0ff459a92cd13c64bec1c881bd165e061c9c480eb0d5a173c3fe89dd251e50ec9288629167a13e4b7043fd837a563c4c58b2e87eb18640b9838e87a30f9c1b64391828220944e3414182824a2441282c48367582c68e4141904a232207cd58f01f20e440dd89f081f30e4407c8a0d07a2050450391fd13ed05060a089f107ea28c407c8a0d13ee100c0d943f593ee0504b3989f083674abc516414181f20ff450640f981f2281c4fb83f5145a05049758a3082830e449738a030af21174428958f13e2176c3ee40f993ee0fd4516839125ce280c07c8a190c7a15e422e8f272cfa5fbc9938a3113e228540a087b10bb621444b881b287eb0e449738a03030e18f44f3857908ba47fc06789f101d617f44dd933a81f327dc0c383f501f228c21fac39107ea28b42ec89f7030e15e422e885701ee4f7c9d089f114061f744b48a068807061c42c89dd251e4e3c95d80ea87eb27dc0c383f5152228321fec1bf07210fd64fb8391255e0f460df89f08723563c4f88391141a28949a081b913ed0e465129289145a0e4450192e713ee273450a83d10daa28c21e8d289145a1cf450885dd10c24b9c4fb86430af211743d483d113e2050c2d689df072a4dec5268a1887a34fdc3ec956a874f478428789c08723289422d857908ba18d49448a2d074e03ac2e9839114624c5c7a7887913ee27c481698170c8617f45088543129233e21c8ca25251228b41d380eb0ba615e422e885507210e9e9448a2d0af21174bcb93f7146223244f885e107234ffc9a089f686eb18649a9434f8d4a10aa0a4c149051227a2141c34f20f20a6c14142e985d20a420c9c193051209fc8a1435380461d44100434f8ade0a24141433f867e0a14144903c867f410414d903a85f73e7c49f8fc8850715bc7cd82831ef90ba673a828f1cdd0a1e42687c90536197414390cd0f9e4302143c7cd0f96430a11cd14105364232102d115074e4502100d40f05f60a241418f8683bf0f8468741b7889a007422841a180fe17dc0b9419580a258741cc4175aa3e519cadb85d913aa4becaa64149921e3ee209ac75f0ea6276a099d191051a3ee2040c87901b901962a181b70982122a00ec0650892020400e83012a8e) (ReplayFast.packedGroup 6 0x11ea240d33f019d0bee0b2848105f60a5476a4481852e271223dceb11d991176ac7845c88c7007402e80ee85f73c7c0b29136836b1ec43a74061a28a47543aa91dc80bb0144460945f0c32184c31d818d0c3e208c00e8199031622542f48191036a0ccc0be805d10f61cf42d3879900c1017600e81991182517c0c680510316225430c86130c76187c41183330bd206440da817d0b625d7c17d805d0b4e01843758ab72db215c217dc01d03322304a2f818d00a2062c44a83331a4d097688082891f59064e0c982fa80c307dc231405f8c76067ca81818b12c1017603e810300be018402e84d904b911be8f6873d0875118eae9825c88c31d7c3b6914488bb059406740658a8614640324459abc62c5a18cc69106310d862dc8583112d089677c822506c11156305863b1c8111462aa892e88970adc82d4449913e329a211c8cb19790ff61fe875f0ea643121fed0b90e9242ea174c87905d105de36c85dd02ed0fee0c6863b06350fde2c480ea87af093c185419b871e066a1e8c02900dd0e5611b868887231fa4a5f436d86da0a6414a91e086db3fa414b8fd086bf0af44b5888486831ff438d85a08633129c35c835f0dc10a0e3868840847315148ba91770e9a459a0edc8d11971069e47788bb2b6105fe002866682ab212c43092971329051e4348584822b0f740aa40f7850615ba064c1c9039a0452061c2391f59006e0bd8baf175a165c07585cf0022066409891b11c4a061c5cb8f6d01ed00464438bb1002219340618b51003618d45d386fb0192165c5c580eb04b61ec41fd87fd269e15dc4ee8315174a5a6c5d48965034e2502061d3410023030c4c58010818746c40bf80c301920f5a061cbad0b9e18942bb91b116a22ec45c587b107f6051c5cb874f2596030a008c1871716221c5d88a0b2212076c20c8b9700224d846b088d913ba01ac94794a701ed076e505836c8193165c075898b16a22ec40ed8b97031a03245d4885b26a62eb2064cb51063218d400d969b0191076e5a881db06334dbc8d841db8c6a221c5d8801b174e03243f2969b1751063e2cb81db030e063c28441db975e2d440bd864d00360ff20c7c0cf175e076c0c789a683b7033c5d78bb103b61efcbce41db910e2ec45d6831913162a6c5c58391174d05fe9fb80ea81932e9c5d28553176218bc38d80c917521cdc3eb848913622eb450e895a81932e944c580c902f646c49b78bae81932e9c38d8553110e193437d85ed0b2e03ac18a89dd033217445d887fd110e282c08e93c510661e2426d811b02724adc32386cf279a26ca00dc01b175e076c13a401ba76a221c0d286350bda19542a181b117522ec439e8ba5091214c44e589490aee174431693ff17160d04067801b16ca50a45cb817f019201a43a043418bda2a120edc1a50c9a1f1c1fe873d174a2ec43d481db12e64f020edc63317620e540ed8ba8831f2ec48d8818d0c6a1efc0ce41479762200c44383f70f624d8c2a193610c7a0d040a38ba881ef517c5d340118236061c095819d171600445d68a0b0c7618e45d380eb0b9e03dc5d4925507a103de07b818e87af05ec5d743d197621ec4505854707a21d3a1c8c7b106ee1e3c3d5891109f20e4218cc873023a1f1c240878f287249444de8131019e46c491c898b171505eeac7817b08822e9cbf791b082f71f1c4428481175a0c643c493cb01d60f5c0bd811d2cfe46c42568bb082f72eb43e38481110a0c643c493cb01d60f5c31485d902f6542c8d88a9b174d0f5e31485d9026205eca8592cb174d0c661eb80eb19ee0c621ebc7c7110a12042118ec71d8a2eb431485d9089204740bd844b0c9d05ee4c2898707ae49444b98bb10b1626642328b8b0f5a48e439a8e8b0faa1f440678b65174a0dac0bd444b975a5cdc0614449831a2eb49d3967f0a9e030c5d884e50c76321218cc423019e178409e86390f8e12045d689390b360c645d284651d425532211c78f08451106ac7862f0e3621845cb8801019e17842208bad2a162614947881b0f1e09d2220c71b09de21843e38b970c9a1bec22088732f391106400979f16f105fe5a880cf02fe11242208ba888931cf45d280cf02fe5dcc5d786d90bbe1534997894b24a209d43c796a5306d11063a2969282ff050c5d88441175206c42ad84e50b6617b40bf87a9175d11065d88803110e1cf45d285df0a5e153424487370bfe27744ef89e117164a3c9b48963265e14b436785fb01921cea216c66f04ed105e20b8bbc8853106cbb042d985b2573c364441796e601b406743fd910e1bea1e2cc530372333a1e1c3ad049205221d5d1b705423f021d3c1bf07f90e5e3fb83370fdd0e4e15d807a82930524a1243918f52189442b946c86c308641178eea82670d84099828d0542442a099cf97051604ca1b0d10f1f7a0a248c8435f894e2684453874a85d30d7c8f582e9056a0ba41af84450f760af403d42e9918218cc9a185b5081e0ba4421435f881e5dda187c30f24561f3490f430f8f9e1f2c90e42e98c3e4d4a0c2c0cf028605145a6417585d20a4414a829b1d0105861698538826f05d49a0813702c221d41ef886923820fac4fa85d682c304dc0678175268217b41ef811f16be0fb40b08b4906f20e348c4416183ea0e5c8c4835f227a05840b2904d1e660cc412892b6826f033c0ba9341075e04dc6cf83ab07be))))) (q (q (q (ReplayFast.packedGroup 6 0x9b415c8fb5237e0c948be834d03e623b448e81d92322082c1c241d984a2002c2be40d380f60ad485391d503b2083c06941d980f60ad415b81d88563002c00e854b06cd076685391d50d263f2c01981d881a31cc40688d58829f264c5b540d1829e3cec80f8fcb239e149401980a3056e43b402784c7041603448c888b707020ac48e384fb01790ac62629557072212da0a7d01f1f96028c8e7814f041a034a0a7d01f098e034e15b90ec8017002c1588f3a8087012c0d4980d131d002e0058101239e1304021807b029e407c7e580a301a643b426382bd23b911ee2d8853a81a7002c08080d308f5130606991d50086429c0058227041e3cec876810108f50e5625284fb2af65e92069cfcb0086429c019807b029e407c051800b057a0ae48ee91bf05623cec08091cf0352149406988b7070202f427784fb09810ac60a7901f008601ec00582b721da013c15c91bf057a47748538fcb0146069e10681a72b5d02b60278ac480870e547e580ad1e7600a40a7901f00965a9482880430562028c00583dd05fe03440f3871f11721a948e388a523aa129c0394395815a3cecb52905100860ac47e5800b029e407c1ca91dd07ba0bfc0f3833906661c7c34686a5065a477c8c891c723aa45f40b2845b0d6a071c3be8a5f0e6625ea1cac0ad1e765a9482880431f96002c1ee82ff05861c7c0f390ed238e1a9411f91d4815b0ac40a7901f1f96028c0058101239e0e5487684c723ba0af488c83dd058e1c948df80ad23a9131e0278ac6872b002c0808243072a11ee1618d588563002c1ee800b05623cec08091cf040e3f2c0a7901f0e4a1c7c8ea826b238d0ac615891d5040e0e52237d0ed042e47ac8c843958d4a002c1a583dc856301a436791eb00c5002e00582b483b3076487641fb82ca57f403740d789360d6a005c14f203e451406b90ed0386013c15882070426084410a8f3b2322475401f833506661a947e580a30016471c262955703f61bd2158c14f203e451423d91dd2b524af4480875b0eb201848e791e1072a11bc3928e9d05ea1fa41584395849611ba06bc3951f96053c80f914508f647743ad8061239e08dc35280d70936132c79d834b09e90e5623d91dd228a081c3ad875900c2473c8f0839501ae1fa4265919104523cea23dc47b21da0b3c077447b88f60ad2260d545238d11ee0a7810308f6053c1aa810888f703bc8ea9145029e407c73388ef1176013c7e580a3019a06a416991be88df040c0a7c47b01de0b540a780fd1e763f2c014847b01de0ad48a291dd059a43b4260821308c3013447341578f1e18b49bf414f88f6053c0ab89b708de0ad20abc4c7003e055c442439d8b2206620abc47b098e007c8e7815708c247543f482b1073a114462b84d882af053c23d91cf228a03242ce81570eda47520abd5450215053e23d84c7003e473c8a2875b08c247748ea8157029e5fcc27286eb0fd20b6c8c882b121da084468a85551a3513960ab84c709c3007c442414f82ae473c23d846123aa471c0a784c689b34d94705414f803e0324bf9814f01c612ec44287e905624d9407a4157a39e11ec23091d5228a1d6c8ee88cd2716055c15a44c7b02e0d9a23dc2bb1f9603ec79d807b07ba0bfc160871f21da471c11f847b23a913060b2815f23220ed6199905080735d7c8f6400b88b60c9c19983b522fa4144086803900150ed619a8333076a477a25bc9c106cd12b6109849f859a43b205cc41b14ce02e2061c0c32a390a3e00f84568187030c14782951f010d862dd83608917563c919448790ce385a231ca3f016a287c9e98463100e201427b90570272113415a82b900f5118e51f93d30f6a02d442082d301de28fc27593d2889b079c1998b6c87770eec51f444781b25ae220acc3b196d1046222833c86330114be6428b851644ac1508fa485170a241458fe8844b089477c83191e063bba18cc2270cb50c3e7ae9207243e3fa487e830f06310f36117921e816b02d451f439b81460d4e019893286933cc4429932a863b4cd44a242fb871a11c418e833c85331c149d98746843f45046f3914682a30bfc1c4842124fa5f8c18e81510732087c0f08f76852f1a9c1d0415986a607e2009c36d0025035633886790de102d602e93d28167442406f405d909650cc924401f80ba007406a805d003a0ad417d80510532218c337801f08c61e14ac788c4810319bc3c280b3016a0f34310840f1bd9007e14c82fb08c6007402e80c900a20204ac782b50e4a00fc431866d0cde1a3431180d5088e1e141658407002e007c05a80b10166003c0ac8109033e126c57c89bf099212e4303871d0b9620e443e87470f8e0a5c20a841121b240448b886b90dc25654ad440d5856a47ac22640d381a6001406a42998736081c17d8463003a0174028844d090e1c9411a82d105a60a64040807d012203242ca8297082a0d247d8901121b245c4051804f2b5223bc45d80d10a42054c2b64299803a113423182d3080e100417d8487046a0144392805d1cf60664196829886931d248a382a11f650a6600e8051052e1c7403090d9225e0f841a48b88852f122c14c82970ec23f22245c48b052a0182245cfe50eaa3f7a243c01d00ba0ad217dc05d003a0ad48f582fa89030d2c028447b8d4a0d2a17dc01d05f6113423182d102050bee00e805100ba120473d816505f6) (q (ReplayFast.packedGroup 6 0x34415c82fd06020adc15e97f123d6018c044861d2e5e077c568837f0755018e02891eb0e3e0af433786a50d5e09dc916884d0f9223148d6972f03be018c15087512e71034600f80bf00a2563c009885523d6014400987c7089e39ec203840f1b9a0ddc52c40bf803e0ad403d805105720c04bf888d5036602b615780508157007c937409981ce1a2c68e409587c2367203bc28b207d019e5408b670b7e14947cc8f8f015602b2031d1eb00a20eac031868705420f347ae406380a2018c03382a11eba481c90f90fd061e00bc253804d067201d482e88a103e20cbc8c340679fb23fa47f18ed71f261a54253802f009a5462031c05100c60a840b28ed680c73d74187816306724172030cfd905124482021c1872c15000eac7811e800300048ee80630005006e00f887e80174d045ae40038016006c001958f019e0ba40338043000247743a2806116ca2ebc5d4886100ee1e2440e89d112e648e45c594290016006c174800110c201dc3c4881d13a626bc6dc8ba50882500203bc01b001606ac8ef40618036000c1748060800746fc00580030086002c00f976d2fd64782033c00b00365dcc9448067237e000e001801080cf00048ee8063858e0b4c077404380c6002c00d804300a2081c00091dd00225dcc5d786db23aa1afc49486f523be17ac95387fa80c70bcc8a2800123ba010c02882c700c3000c8df4043840e006c00582ef228a0c2c00e902d25121bd437291d480370d9c00f800123ba0d9c00d8003237e20ec4414003886a451400091dd05920b0c15e901f21da44640d4804f0156000c06688b9116e23ac48d888d04ca19941f481f28037002c00d40038002477400582c9203e0af488c80ab058643b4027830b040e4d4406686b91172475447583d7000500fe01993a8800707ac8c840018006473c0218001001600fc03b830a807f000c8e780d1048a48da010c16308c10006010800100c243b2000c0d100c63cec01f80211f96000c8e780010016019c152824322325d2c27888ab01825f84277812e80cf000c02191ce80c7000c8e7806721da010c06882a500c64462033c02100c30184160914480c3000c3ad91ce80433f2c00191cf00020344398800b203e028c29280ad21da008479d804b2f7a446415280438eb64512010c1c9007e08d40a7400380063cec005802108ba4642018d58f019d00860018f3b01a2002cac780cf02be0ed2001c00301de000406880211f96018487686bb0086019c80f9791014623a41c0803080cf00fc123833523be002c1ab974b099212fc0b791c720a216641fb406181a2000c398800b11660182021c0211f96000c02188e90702019c80f80a30061019e00180d1007e1cc4005805500c2092caf24043a28a1aec8c88001253a56a48df82d1203d008606880030e621c94030400381a2002c01082a500063cec12182b10615000e0688021056e07240348003003a17a41b393db0b6616dc15d8067071e4d4a001c0d100420adc876804d054a0004005830b048209148c891d502ca0aec15c8675203e46fc4778043114e000c037402180424462018c09501a1008601880211e761bfc005807706163f2c01480a7133e02ea03bc001001600741b391e102820ba45b9406380022a240538fca806303440108f3b0002002c12082450462464413390ed02ca01340f788ef114e033c0378077288a00bc24d843b238d008606882431f96002c158830b007e00040e48eab1d5a066419c91df0062407c1ab80552e9609342f984cb097200840b4867b0b960d9c9de882e8063029c06888b111f24aac04a400181a2002c1038099203e00c403182b106163f2c15280a3223222c447c92ab0002473c04ac0bb018200d4277957d238d000645888f92556028c29280bb00025ef2031c03101a2018c04a82a5223102560688099203e018c79d84591f95018e10391eb06961a940314031a28a03440e4800b01de02fc79d8031232208ac10891d521da1c9438995cb0d8a0b2c0a683630cb100c606880bf1e7600fc04c901f1f96081c00580d306660c9c828917d021a071c01880f901460c4445788c3111e0484024815b0129034e19a820700160ccc38f867308d502fe04c901f228a3f2c077820701a21cc4005804b045208b410980292322475487686a50d8a0b2cbdd8333017e079c38f82ed066a049c00686732baa03ac1c397890716063a05fd0510132407c7e580a301a20724398805104da09c41598327237e002c07c917d038e043444588b7019a069416c877f0e21026604c8f3b017e451425680ee817f034404c8f3b058211ba04cc0d101aa0b047e580d101a60354103800b05620c2c1529119014e473c01f8055013256ac47c92ab02da07fc8ea84c5238e00d427d80be82db09341de905081ab002c103803f1d563ab48a280ef059a43b410a821123aa46440b6853525c1034e7e5800b040e034401f80550132132c8ea80d3228a03bc10a849e81a7081c068800b05620c2c1529119014e0b04068820700160ac418582a52232015401f8099097e471c26591d5093607fcad58335049a23dc8ef832320a1034615a8393203e429c7e582b500f6034406980d51e75069e94482e91191035602580a305720adc8df81a721d9034e15a80d300f6429c00584cb04a20adc04e8e911d3a035415890ed02b61f1c391804f0d76) (ReplayFast.packedGroup 6 0x333c66293d107be46e46544121825e04846658161837e0566ac78be2828f06fc5f1412f8242051cac7812f1c7a05641f383f12fbe36d20accc4f06fa061c2de93891c6904be0a3958f02b246ec09741598f1e0544201833a82a306fc6294147ab1e051a0a6c7ad17f5051e09081471d4605320a7c01d110a02220a6cdb5037e307a0a3c18706e21eb471281270c6e4e2471a812f837e3132093cde1037e30b2090c121024e4d0407a837d199204bc66788650f8e050464c942119520f7c40082030dee2d4c3c8815082830df431a88650f5a52b431b811d296232a2097c737099d049eac794c110ca31345f1878f2f3a047412b943918a6494475189bd2dde307a090c13d2c3e0e74444411f8e42000207ac0f51c5e047c9a08cc6823f00746fe958f0372312a07ac01d023e00740908ddd1bfa21ac07a8cc715ee38c45da865f17e238b46d8837127c1048600e8dfd10d603d466381211c6217645da801d15ee37f432f97ef1c5a388c9c7878f2d3a274471989731d465bbc6d84121803a047e6fe80f5198e4abc0df8c4a81eb00740de8dfc81db18cc91340dd9e6a13fc76640d38dd24b32068c26f055902d600e84151c01026600e83c2812b00740a3408181a20264000401f803a28fc00e884b003e0254040879d0d3e118a040c01d012a007c9e98a1f01023474425830308c61e5c069886907c202d2069c63b0c9206344048f0715f20c6a05ac01d122d025600e801f27a61ed4040884b012a1e7418197f3033216442f88396812b00749e9884b0169007e00e80dd01a64f4c4258095003e415c2f881e3134a0d0c0ee8b2c81bb0074069884b27a6007c0f180950be2179c18c8a1f0102517cbf9861f0dbe26940b0835d25e9034e00e93d30102212c20f801d27a6020406986ed143e1d0c23840d3803a034c9e98a1f1096066419c83370b220ad42ba84ea81a75fcc04040ab803a122a04ac01d27a628fc3da884b0129020606c80ab010102d600f81e28157007451f85f11102347421f84510bce034c42596d7015602d438d91f6816b00749ce80f4815702d405540d3803a4f4c51f87b51096588c353801f2fad02d600e93d3147e17c43a2856c8157007451f93d310961a5a040c01d147e4f4c42586970102007442583ba8103007451f93d3016a34744338dd707c2212c3da8081012b007c3f940818f3a1e5c4234051803a46c200fc01d003e28fc028884b143e1b9c371860f091a4eca028c01d147e0e9400e8a3f0746219c00e8d1d087e204c40a8c4319fe380403685df147e007c3f6836b071a340c0a292a7090e5a94021cf2b0b1d007e00e8a3f0f6a347442586fd0fde17d48f583a319fe10fc4338e010dba204c860801d188638040368f55013a44244138fe121f20a6c10483dd22d9007602191eb0086014400e808106120d2c357893b01ba007c04a81b703c614a2021c095003a020418480dd0086587446080d3036e02ac47d958f15a60ffc028879b10ce0dcc36b40d3812a010c75b80951a520372040c09501ba007c22b80d30101037606e809500865874460801f0026014206ec3010039025600e82e901b9020600f8452803b007c04a8081008600741cf8eb715a102b619b8198812b025402882af024e020604080510c6a069c05688c101ab540c03240ad812a02b2040c01d012a0204174928911920a4a040c121118218ec00e8043031a52c44cb88091a520484460863b0086063400e94b1132e03b419483d2803b06dc04a808101aa007402880ab0ae60aba06ac081012a0354028876305d24f6c2f688c8818b19bcbe34081812a04bc32288c10c660204028886d05d20f54c1e82fd25e603140fc802302b21da438287470ab641ea062c3d510da4bcc04e870b052e0af415b811f050e03141128d3f0d0234cc4278f5e810301442278175055a02041d0412f808610040db40ed8086203404a8051079e0f2c076827b0f02104200ec01d024f0654021401d851e014400e80431e4e025416282ae8243025403d411fafae2462073cf051e52086479c4095812a014400f80e70bd205f41a5819900ee1abc199844d036e02ac46440e7a3d603560db82b9051d034e69480ab85d210140214095803e0bf4937406386da3eda02ec6c70e8d010e02e80630d560254021805122120c240f3404380c6017404a801d12fe022499f8af92b161aac460863b0086014204ac0ab00c60174355848080bb0174156806311820144032c5370f6d017603188c10c76014402e86cb0f6d017600e805d03f2014202ec01d00ba0c2403180511a3a562c460863b2b1e01945b08af90087010c4184065ab1e014468e8ad1277e582a02ec8671a3a01440ef83e1060a347400e80510816025402e84452b1e5cbc1b9814880bb01740e0406380ca219c031406580a2034c028801d06020bf403b82bd057616a4157871f00ca03541838fdc81ab11544da40d3803e004a068c0d11d3e3f1a068c2a10ecd02668b082951fb5018e031805101a20e7c14780510132018c068839f057206da04cc07b00a2018c068809901a600740b88089267e5cbc1d98339065a0d3c0f140d380c601441cf80d08133018c028828f003e0e7c04c40d18d1602fe38e800080c7018c0778063017e00740e487c700a247ac09980770f9e34745688845081e1a942c34063817e07243e38051003e))) (q (ReplayFast.packedGroup 6 0x59fc2de871b023a2d54b9b82d881db563c067800b05620df443080eb01da0f3ca1083ca879f0ac409b8b4e879b000c1e69341169d0f362f18635079a006c9a143cdab1e04dc076c18500164d0421083cd2b1e033c13a837d037203b21e6d3cb01d6563c43780cf06fa06e41e5cb4d2ece52b21c9c5eb002906161de958f019e1934005842508420e4c0c282c706ee1eb41e5873d002a05dcb49828882ef18fc2a6848901d65d440bb43cb88420b1c398883b0e8a0f5414487bd0029002e1e5800b2b1e033c0dc82e487972f5417281bf00610f160df80ce87870b5416482ac803b007438043bd803a1d921afc01d06bd0eee00e8448876b0074b0343b3803a108a1d6c01d1301055600e815483b700740ed42d9803a0b62008c01d00210eae00e841c82f700740bd4249803a09221d2c01d0f3d0e7e00e8d0a873b007430d4397803a1b0a1c9c01d0df508f600e823c84ab007412a438b803a51821c3c01d28790e1600e89c686f700741bd4373803a15ea1b3c01d28090d8e00e922686bb0074b064357803a5b421a7c01d09e50d2600e95e8865f0074ab84325803a2b82191c01d1a350c7600e8a0a863700745764319803a2ba2185c01d06150c3e00e8a40861300747074307803a3452182c01d1c0d0c0e00e8cb88603007470642fd803a368a176c01d1c150ba600e8adc85cb00745d742c7803a2e2a162c01d17590b0e00e8ba6856300745a842a1803a385214dc01d1c210a5e00e8c3e8527007468b428f803a374a145c01d19750a2600e8ba8850f00746d2427b803a384a13bc01d1c35099e00e8dd484cb00746204251803a369a126c01d1c2d090e00e8e18846b00745724233803a31d2115c01d1a3108a600e8c3c844b00746224219803a310a10ac01d1839084e00e8c46842300745fb420b803a3762101c01d1b2907fe00e8dd083e3007461541ef803a375a0f5c01d1105077e00e8af083b3007491941c7803a33020e0c01d197d06de00e8c96836b007465e41b3803a329a0d8c01d198506b600e8be0835700741d641a7803a109a0cac01d1c41063e00e8daa8307007470e4179803a387a0bac01d1bb505aeb47921882c32be4ac5866082b317c48794151803a0d2449a926b0639051e00e8015082e268c03681828283173c918412f87c60002093c49912ce1d2492f411f88e24ada07ac4d30029004e00e888502f2004c5198e7281db2d349fa8b4e81bf1cf400a40d9a7e20052069c01d01d902d600e88611c1902ce07787570559027e1cc83e3023d005605a801501a638940ac80152372049a00ac01501a602d465498271732005605980df0166005404f80b52ce6235a059c01501a62d4a00ac0d901ea005406980b52b1e2f8cbb98ccd0166027cbaf8141199103d606980d902c2027a06cc09f01b24d0400a81bf2b1e291206cc09f01b24d0409740d981b2037e9a0801481b3197cbf7958f013e312462685cf07b102ce06980b50166027c64c8ab901be005406c80f52fde197c6d78db30aaa1ab44c2928f1c4a4f546cb40f581662e3206fc0b301a64d0464c40d3813e06f404f80b5002a563cbb980d310de06e462840d3816a0054bb9958f013e06940dc801501ea2cea05ac0df013e563c62981b901be02d40a38014816b037c5de80df1606027c05a8ccf033212740a840b3813e02cc06f80d31bca563c5f883c481a7037c059809f07be034cac78c530372051e9a08cce81a7007444180888167027c0598079013e02cc3e388691d4629c4ac78be306fa05d400a863501a6508465488012ebe33249c7820313aa1bdc4b78389287204745a982e50a0e0672090c71b0001034e04f83df284232a2059c0b301a63a8c666809f002a4dbc0a340d3aee63a8c66640b381a65dccac780b281a7034c04f40f58f2208ca06fc12101ea06349a9958f002a048407a818d013e4f2c0df81bd074e29146268be328be442406f85cf17e231241f38c1f0aaa06d2093c12f013d048642e809e81eb063c00e882501ea049c31a92272b1e027c0b5855b024201e4059c0b318a105ae00e81270c9a563c07a8233104a21fca8a809f016633346548cc52d3a332207ac01d104a049c31a9227031e17b40b580f5032a02cc5a94195813e33c40ca40f5ab1e027c6168c4907be4f4407a8563167505ae2f6958f0f2206c40b5809f032b06e4090418fa682049e04f812707be063a093d58f013e00540de81bf024e2f8c1f681112fde31220c7d58f024d05d60df809e82df104c5338272816b06f404f40b38372027e00e80b5196e061c0cf801d016a32dc00e863b1bf6027c00f80150c722d04a85898325aa2b645d293a31b4202cc1f393e5304e381205ac09f034a563c05a409f803a18d49a08cb702de37ec04f80f502ea5dcc2f68e052686212c50e8dff0fca540c6e74175803a05bc6fd9341196e380c0b8c64d1399027e00e9341196e2e94a61856310964e2c04f8e0282df00743c88ba482db18b43c78d5282d30f84000412f837e0052069c1bd002b007470080151bc204bc6658419298a2ee2035d2cd06de05143424015803a380400a812f1995005600a8e3d304e2ee200ac01d1c02007c57e8bb902d2332c32f8e352fde389c3158015016644246da97b30a6606b41ef80d30e4201aa0b4c01d1c0204beac787a682432d4c0908ccd01ea058466597730f22) (q (ReplayFast.packedGroup 6 0x5342b697f30bf21d0c366414d88e61502009d45f021206640988017011e00f402485b10026051404d81e303d61ed43fa85b30be215b43a285408137132c062809b0ada1fe402d85410e720ad2009c1090332023ca2f800f023e005c02481910b62004c00e898d04de02da00ec4e12d72007438d83a51d3a016402d807f02da00542b681e50dba1504aaf921e801f0664098811f002e023c01e8049032216c40c384b5035e517c92788c5001e16dc2e4810909960534009826e829b1fd40a2c79d0672020a08fc049003d005e0cc808f007a01a4024811d03220dac23a813d02560ccc19482ad133a047c00b84b5029a04dc44a945f00a22ca40a2807f02aa106c00a8e7302a20dca0a6c049003e066419982ad011e00f4095899d0322047c00b84b5066e04f4ac58475009205340288155823e023c0cc803d2b1611d4024819100fe07ac27087b50fd625541fa8af2829b016415a814d02ee05547e88f8902de3e4a0bbd0051ffe408c0b7c209087a0ed20aac05700b2000c03f815520e205bc18880c1006a13bc4a690b482df3a2445788eb1cce430c83b87ed25a10556aed868d0d361a742419208829b40547db90932bba45e20a2d5030c1206641948b29007a04ac19982ad133a064400b84b5027a562c23a838d06b20684028411f811e066419982ad056a06440a9898d073209ba08ac12b0272191a087c2d10559042e095813905f2000a081c10b0005036e3538082813b25ac0f5408f801a0644001805d0332036c4c6400d800601740c8800d00320be202ec103000501269a9805d056a045431a958f0322066401e838f00aa05340478059055a1c2c0419735279e1fe4353809d0092195c2af85eb00361d1c08f825505cd02769a9818d0316563cbb9814506d210843e0848d021d01262d893530322066408a803d071e563c04e94d9002a18d402e82b500aa053404780830d4e1a34156870b0ff24f3c02c8049026e06349a081550e8e0b9c0d3816f26864adc00d416f8bda19440b786dd0e0505be1d2816f02ee075446d92bd02f65674802417bab520e6c7c94177a15610f4849416f9fd640e41cd90ca82db18c4b5c83a4811f563c287808f0f2202720a6c1090caa17ac04e4115a6a6062c0c88199022a26320a3c44b000504569a98137031206440068114828b06ac6fa405d829a06649a9813703ca0ccc0c885e9071e0634196861f2b1e4d0402c805500ba16d42f685eb03d2051404e87910212194437a814705520a0c0d3839d107d051e077955f2ba501769a9813703ca06442f4838f0c3218d432285b1268605cc00194d9028e574c0778705106e01720a3c271028d05362f49353026e06440c48115822a000a0a3d14f0b46006a0a2c5ed03d2092209bc18d0316066444a85e90812079c21680ee81f31ae410794d681e71ed40f540f18e3608a2076ccd305d903ae32681bf03b5033e253913e81973c1487384a721d5022e26980f30029014e5f281bd045100c61f081f08023472427d8fcc80174e6c0ee846c8007014c008800b0062056c02881b901162d3c00181a7026d022e029803102b646e402840038062004402981bf16b65dcc0014083856a5d54156406b81060052005c00b00a64dbc028800b26de033c008805300d603b488485ed271618d49b7838d0f72032c04e9723118a046cac5808b0a0a18641b283310339032e94b85ed27164dbc1c6958b0f72032c3ef824b09960d0c6b5837502e5032e2f68635071a1ee4065406b8022002cbb98385252e17b49c586350b2e03ac316936f019e0e343dc805300d603c407c80cba56e067c0cc818b0196263207cc5430d9e1d041f182f10e3a1ddc4d5928f2f6e10da078d24b039d01ae005801126de033c029806b01db06e44fa406b8022002c9b780cf00a601ac1bc897480d70044005838d2ee6442431a83bf0a0a17b49b7811b2b161ee403583df00164dbc067801100a605bc27e406b819e00440298e9b1e52172c0dc8669028e2d22005c01100160f3c32683ab002201e402983a716bd000e0088003079a03b2008c0f1001601acac780cf0bc2014c1588143077a03e400882c70f5a0ddc39e80152b2205dc4de828924a2156c0b68274802303c4035831d0022061407c863b0f820efc0cc810f131a0ca41b4410fa2120c7a07cc2c300a60ac4078800b139a002c326817a81e30044bb9806b858a014c158819902620f2a029c053268205ec172910926824abc18e83ad0021014e029806b2ee60f52035c2d900a601ac07c80f1144604c409c83ac81e35e745cf810f019e4e5407880eb27e6002a087c15b2f3a288c88483ac81f33894029406b878a014c16c89ff272a03ac0988a9b01e2002c1b887ad0f1e0534a9885551735014e16c8053037e0e9c06792af272a002c0a691fd1745014e1c282d9030e0f5c9a09389030e03ac1f8833b00164abc067806b0baa15dc16b836f259a277c48a814506a21af4029862d14424b344f089af13ba4a3c3fe864101f2517c5e183c10e364f5421e968910360c54247878d122625e418b84df021e2b5a1ebd34117ad0f560c381a5271203b216cc98b058e563c16c80ce87a7124400a43cf879e01e44c58b5a879f1f1cbaf807901d90f2e0dd80ce8757563c1d542d9837e4d045c8412f8e3a04ba076d34101d6563c067800b05620df40768b5f0f56) (ReplayFast.packedGroup 6 0x8341648fcd0ef256ba015c0270096005c7e280291ef61a745028065005600bc10380d7040e012c34e8015094e3f2412781fb1f7100be00b8fc50042009c017849b094e0a747e4402f8006005c7e280291ef61a740108027140a00542b3856b01120d6c11382231f923ee43f4872c80574ec40014021805201940158281000201ec3a682bd004100ae00b8029000200ac03d8027140a0194017800301fe117c02580a3053e13fc15c80bd213d01be4cd95ae805f000400b802900561a540138a0500ca000c07f845f1ef601ec00082b7057a3e3c589802080573f1414f90a0805302fc00b8065005201bc062808a8053019417581d1017e1c5401482a311fe25bc01380e71f1e01340e180171f8a00bc22d86ab0616081c12282411f923ee4359898f094e1ae434884ef11d223bc478872b127a229c4be86f9029601d401586e112ee18ac3c5858e80df150c03282eb03a202fc38a8029054623f44d5802701ce3e3c02680171f8a00bc07f8f6700de3f24253821b002a01cc2b588a11a3a4af4ad4877280df03140324029817e019401380e7005201bc062c24502f901be00b80650116000c07f9019203a08fc801402980ca009c00b80c5009600a405f86ab01ce04cc00a80cb02a2031c8c78165042e01bc45092bd2b52065c8eb41518096129c10d959911de229c037815f02ca413c199918a8267000c00b80c50116044c05f40c7848205f2062c003018e02fc0828065048a044c06286f2824b212c68e82790bda036a086c0150ad6000a073c0e700ca0adc11882bf1fa60004013810d0d4a47ac099816508660494117958f0421049688b828d1f91043603282310695039e073806481bb028c0539006804f01940138b2b16ce037478280e7846205f206ec003004e3c3c0e28b2b16ce1aac00b8f3508b63b3403280e71e4a054479f86990efa03747728409066610ac1038f2901163ce407f86b91dba4a1447492ad12ee098c18940dd9e7e1df400b8f350d321aac22d8035021a03742c484ef024a1e8c4638f3d0dfe22620a8c02721ae2d9a073c027176e2d9a06ec0171e6a3cfc05380352b06242a013c0dd068e3b3403282bb1dba028c79c82b705723c14799804f0d7206a406688b911d6009c0f988bf01ce0d341938f24823f0bfc00140dd9d9a000400b80dd00ca0adc78280171e6a00d415c82bb1e663b7402780a3017b06a423480bc804f0aecacc8edc80433f3414f90a8802f02fcbaf86a9002e10ec241847d004e011428785130a160e84010411987220222010c01500ca41ec5b384a910da1ffc0cb80232ee2031410092ed0292081c010806708c2058c19f8f6e80cf433c1428f8e804340f40109064802f005c287811e802f047c3548017032e533200bc6a9032e047c0aa8189031611e435480170c9a019c0e481e70cd260140a7406782aa062c0c687b70312184c30c86a90a2604640a8847909de126c032907b16ce08040b384e103d60e3c33481590f6a5fd43f4896b115a052415f8b9d00cd0556354851302a2058200bc6a9023e144c00b81518c2e184430f8830802f054408f8513023201940b084790d521864309818b0312061c0b3838f0cd21cf466d84e103d605643da896b002e22b415f96ba82a3047c289811900ca04dc23c850b0a261aa43ff816707420d2427081eb0e0e05643da81610c32062c0c4838f0cd222b46dd8a8120f6149410041378f22000a08fd6f503310466a59808881db135400a40eb9d1e3a9c2c0875b1d5d036e84483988027004c029c0eb00a5019603280be815f165c270406580ca0ab408181192c26046400a8065015e064c02880db094e03b208cc1030226000a057c103000602bc089c567073102be0818065055a2be455f800303220e6440b886d0f3214442b4855d256202243ed87e70232017405788ad0bd20092076cecd04fe3c3a06dcfc504fe444a067c82b0de101961a3806501161aa41d040659466000c06780db07320a4473881eb00ca20240c6890c81b715a41cc40cf868e1c2c00180890ad615a400a872b2a861aa4739953b0ed6014204dc69f0ace1caa02fc43123a5016e1b6914a80a33c5c06791428093445c2539112803b036c15a400f8332023c01e8191025604c400782f92e95005e13d81b918c1004e0768c58801f06640988049001e0144007811f002e0664047803d009206442d88109002604dc1c7805b00be157400e405f802604dc007804900b6138400b811f011e066401e8191071e01640848e9d02da079409e807f08760cb419c81310c32562c0d0818d0ada5fcc02f86ed229e0b7c0c881a72ba61f0c14c405b811e066401e819100260e3c03f8109001e04c409e8017009216c402d8113067210ec0f1809b06aa5fcc02f95d28227047c00b96b9011e066401e8191071e01fc00a8059031a062c2a181312b1601a4a198049056a0ab438597d704c2168c041828307ea15742e683b50c62334436787e302264bf41f3830d02a205541e381ef037607c20aac923124a4da497d932f2a9e09ea0a8c28b03621adc0d9405b811e066401e819100260e3c02c800f2b16005c02481eb0f6a0fd43f3805b0c6206640988049076a05345ed8c7a829b06f4b00405b8322562c0cc808f007a004c02481eb0f6a0fd43f087e7071e01fc02d8059026e042409e94330b620cb421d81e50f0e)))) (q (q (ReplayFast.packedGroup 6 0xbe072809f10d200ba072c09f04160394430802e81cb082c43080d302fa002c105820306ee1eb49a081b3024607fc0bb8199136e0474a2d826681a7065c005409f801601dc04f855900ee01e465a8199023a095c09e8cae813f082c0ba8199023a59fc09e8266805f002c06981b901ca034c75187c10016056c5348cb31956027c0cc802f26a618d40c580db308e32bc09d85e3027e058c00640e59d46043465980e70016056c069802f0c7605dc2d88199136e145c0728caf08ca0f8c0ab410d81a606e400540e78e36034c751800b05ba1c7431d94330b620664072835681a7082c75181b301a627340ff813702f9034e0058ea3030d033e31693c68017563c086819d021a07c4434864d001630bc0918c372ee630e40698737019d034e08681f110d219340058c2f024630dcbb98c390ffa0fcc2f6809f0e3618bc3228a3d2e2e27744f0928f135e206c3c480bf17ea0bccb4480cf832630c205fc0bf05ee07741d18343067a03446fa898d19f61e0c0b99426801707c40c280e70016156c069400b8016033c086400b83e2002c0be81bd00ee2f7a005cc310912153400580e718721cdc0f8885d0c760684b8b89e112c614b426d81770a2d002e61880e7187211940d78c33021a033c0d5800b186d033e07381c30726033c00d86528387033c9c5400b81ce30e439b81f110ba15342e884890c5a070c0be81a10bda5c5c4ee89df13c249449b489af0b16163425588bd0f12047436786dd256e2fd41d1800a838715340738c3903e221740de8141129e2f7a0d7c4651862039c61c81330356165c61b41ab891215342ee8d9a81cf01dc0f8802f2ee6039a0d0c1f107e606769a08bde821b06140f8406780ce165c03b958f0c6a17b40c98655021a30cc0dc8cae821b04340bb80772b1e57fc0cc811d024e0b74617419780ee061e0dd81b282170174085819880cf01dc0d9859704ce563c0f88067030e0a3c31a97730bda19541b38177021a26e40ff406780ce064e31a85ed02de1952033d58f03e201dc0334187837605f2006c17b00190616ac78077005d05f603b81ef2b1e00ba084c03d00fa009204cc1b9037e01dc658863506de0d140ad81990b62047404c80e519561c6c084816f021a32b424c975f195d04264db938b195e52b465940e582ee26dc32a851b0a2e0e4c36f804502a902669a9818b033201dc53483e301ca1c7404f803d000232ac1c787b702ee01f49c5817d0131000e0848002824b049400141198232000a048c091000501fe03f800282f70f7400141778ad2000a0b7c563000503f607e8002820304040014087810e000a074c0e9000501f603e800281c3038400140e381c6000a07dc0fb000501de03b800280175cdc005416d85720d7a0b1c61307e9018603091ca82af174c0ab409f89de027a0a0c62502810586427834082b3126c23e41558936120a0a8c49b08fd005626b80148297134400a4149897a005209ac4bf002904ce23b8014824b159c00a41198ac20052048c0910029044e37180148223132c00a41078986005203fc07f002904162f2801481ff124c00a40f78be20052077c84f02210326064865881cf14f40f840e587c6005a06ec2ad0e160ad206dc01524ce000a06bc6eb00290236046800281ab077415a40cf8aca0052066c1070005024e077809300b9018e1df802480b7018c1b6840d00b5032e102825d052a09f47ce402189a6005406580cd00423c6a066c4a309523c62065c4d3002a457c78e84a522a9031e1d9832f18ce06e412640c5826a427205fc1f505ee077404d852703fa0bea05ec55f0029026e13882ac81173e0c7b18e671ee501dec1385b12fde0394a6297b30b8e01dc2a082d30e7e60640594077a98a03940c39353003e5fbc0f5808b07ba0ae41cc80768117061c9a997ef2cc6003a044c1c70376089203ac2ad064e0f6a038c207001d00c61f083e30062019e0d981bb03dd01961d183b480630f8c0184049865e06d2021c5d5008500be1dd83b728b900ae32481ea805326340cd40278b62145a010d153094e457a00bc02f00060414024802900ea009c0018017214200840158023094e044c00a402b80ca00ac013802f005201247fa800305fe01d4051804b0042005c50280890402019c0a481650116228452f8071173a126c976408b80964af445a8675019a41940d482bf01ed019e01080650006019c1cc40898d3e1c1404d92c480eb008404480210e16005c40b808a8093000c010804900ea02261cc851101a901d6017810480cf159c2b48118809300ac14280210052009c03280030092089c111820d0cfa442c03392ed11ea17c43f480db011101260158027005e00a45408285002e444c34e8a05009205240b295fd14bd0126010807509de20ac014802b00ca009c0178a81050a005c889869d140a012c1ad849b00921a7cbb8407580ca00ac013802f00522a040018285002e444c34e8a05072a41ec02580dd004201d48858acd114601cc24d804907221a7c12780890ad2033a03ac165230a297a017c065005e01be07f8002805f00a4010806505760f0c10082c10056009c00b8a05011641ec34f800305fe04945e3802f21424194252806f139e1fa443686ee80df0134037402f850a019c88984fb09d900ae032802b1ece0b04032802b1ece005c7e280291ef61a740138a051f1e) (q (ReplayFast.packedGroup 6 0x28cc3498047024a01440198715005a001405480a3014a033401f80b111c2238c74a8e931e324b0495588a707a201cc06085df02ba1b64250815f106600748ad8793102220643bd8604819b28cc10782a70d9e089c4c882cd1db502c60518009000a1b3c10782a714661a4c023803f11c2238c96092ab018202c425386d908ce003c12f801d1e4200dc3c98ee30efa0ca478a40b1841e28cc15386671db6025600782cd04b101461958f1700a244fc0bf8352808f083c51982a7003a011a02cc6932bed011e349820f2bb6083c153802d008e402c07e9140808f00b410782a70e16085c02380330d2602c48098d7b2bee236c47080a1000a00243318891006e3fbc02c83e5085e403404a8e872011016601e820f054e073407c900100b20b2c012900d022e0ec480440b18066083c51982a7039a03f405891651af657dc46d80050012198c02a8037208a00f40128117225a1df418b810f02ad011e8a980fd201d00b63a9876d043600b410782a70e1628cc10b91591f56422c34995db05aa403a016c76d04361d7c0169157008e052a016c047054a0af43a9875f0a861b3c7f283fd0d26576cafb9035000a03ec01680e4808f011c10d87530ebe03344ed9203023e1c7a066c2bd008f086c3b6875f0a861b448ab82d5056a1ac4023871f019a061c048421b8eda1d7c2a1821b043a1b4416a901104d63ec210ec6cf08ca150c25180f504361d4c3af80fb057a40d41358fe48437083c15385430946034a10bc6a903e5084631a814681b31aa4b1081f501b1005e00b95bc828b005c0a2401d802e0072029c01700a5004e00b80128107005c04140f1802e03c2059c017016502d600b80b4841f005c1cc420d802e096a105c0170479082600b838a840b005c1c34203802e5bd2100c01723d907fe00b87f883fb005cbb741fb802e4f3a0fcc0172e6907de00b930483eb005caaf41f3802e1c9a0f8c017061107be00b830683d3005c62c41e7802e0c120f2c01710bd076e00b830283a3005c66a41cf802e316a0e5c01714e9072600b8a4a838b005c18041c3802e0bf20d9c01705d906be00b82e88357005c11441a7802e2f92097c017073204ba0d1d1bb03410616175800e815701dc0554129802e2a3a081c191001e06649a98103030a04a2069c0d3001d068606181c08337024400740cb802e08a40dd83028187005c00f82ed0246060a040c0170196030caa18080831b0b540664175907607aa0b4c0d701ff03fc07640bf875e02fa005c273001501d603a800a80630ebc01840b98172002a0b3c8490015058e214800a82b325a400541559ad2002a0a9c3af072d05261d79354828f540c005413f875e37d209ad609001504ce4a8800a812f025c0054107a7f2002a073c72900150386a28800a81bf0c8400540c59012002a057c18d001502561e4800a80d7106c0054067875e069a015d2970129008e38e8168802f00ac31d95030016008c033810107c2005a033c02b28be062c31d9503001e064444a8067021500ae0bd800f032200ac035408f82f6003a035c17b011d00ae03e8152804f452c8ed876d23a5008e31d944f004600ac0bd811f0c76205c436883d0d3e1e9438387090e1640cc1dc851701be1c7c00f81f900d607ac58c87df270e37d2011c02b023e05ec31d80af00461c142d887fe804718ec015817b023e02bc01386a90e3e0e8401140af8a321c7c1f780c5050101ae0b383a110da20f457c81f906920fea02bc6bf008b092c1dc4041892e038c29d402b8322003c081818502a500669e5800a802b05ec0a3801505c2049400c81351f2a0b9c137800f0072096402080550e2e00a200cc039024a04d40a3801505c23e54173826f01c20ad40cc8045027e5bd4aab815501cd00560a380150072026c0a48039055a073409281350082555c0aa848506c2041c04f8595008204d400f871902ea07ac0b18649106a198200ac149008218e401c80d1024a04d404d8191003200940159545043a0054007402b8322049409a802b138205d440f402b80ae0104092801f00fa00ac05787188057007c099857f024a04d41dc86c1005601aa0a4c039055a049416880cc828f00e4092814700820ab416680cc828f072c092813500721c5c15682cd028e066c02c80cc828f00e406881cb001e07dc4c641358d521a8c2ca412187be0482092c14902b204940cc81352ebe525cb7a814710150676baf80c6829300e40ac8135029205ec0cbc259001d05660bd815882a3143431c8150830f5d7c0aa41598072224c15a86a9043a068c0ac414b80720ad2096c14b043e1db43ad91d680d73af474b875b1d85005607f806b03ee005200cc019025a066a0c2c07d020505f60f188f303d500e601c81dd008e1ac4007975f28be0aac0aa812509cd03ce3fa80f303c505de257859f096505d62d183f9003505ce01a831082af44b41d8914c8297087c8e6875523a1008e10080230ea641ea04ec09d09c104eea14800a826f09b4005410d8ee2002a073c125020503967ac875f1ea5005600a80f504b204148f640d38122040a001c17b01d2000a04fc63507261952017c3d30232052a005c00b005d019e03e81c902a5002e033800a813318d406d402f82fa0614069400b81ca002c0dc802f01ce0394005809f10de0262073c0771929027e04f80771965027e00581b901c9) (ReplayFast.packedGroup 6 0xf60268199023a18d403b81db028606bc034804f271626dc0e281e5041a1e3c01e811b00860dfc0f7807d00c5013e08093530332003c0c581890211013603b815b0025012e0bd810a808f1e243c7968b03c900ee01d804700ee068201dc04b037a013c01d804b034a1554317930b130a1544ac7819c80771554028804d009600ec27080072d9a006499e832e80a30134027c55509c2001c02581a500764cf40ec404d837a012e03b862f0aaa02ac9858985251e00ec38d804b10024f5440d878906f618e409e81f6809718bc2aa80ab261626244d7898325aa00ec270871b008e001c025820f1dd246dc119813b036e0ddc48481ac809702bc09b809702f602cc0d8970b02a9011e097803b09c205ec223403b801200ec03b84e10342155400c8047038e090c356898325aa012c0c7934f032a01ac0b18167012e038415e820f064e0ad2025c0ad02660762023c55506d618bc98596cd131206d44d7804704a20e240868ee90455011e985898712e6260c96a85d90f5a1cd49a7952706ba09dc05c816302ce025c0f082bd004100ee056800900ee0684023803b048633dc044403b801201dc02381a1015a00ec0da80498376563c132404783422004023878f0751011e0c1803fab1e022201dc62f06d64a9c31c813d020a154c0d1930b1386261a01cc3e10746023a004c03903d6002440083df02424f5401d89cb13ae4b5449b803f0292470403b8066807f07ac1b5838d071207f48ed803f1a7a1b6c732403f87da2c544164009807207ac09780af02f604dc0c8800901ce01d40fd80de807304bc01c809700770f7c0de8f6d037e173c03b975f2b1e2fa201cc36b2b1e00e41ef93d513ae24dc01d967703720fac636844307460bcc0a6403b80ee053c1c683a319424c3463d4039825e025a01bc5d10e36119c0678801028d00ce50e8264804b01fc07f4021841e0ad200ed297003d002600780d5041e016a003c009003a485438e8021000e0ad419a816a804348547ee80fb033240c401082a514ca42f2010c07b067205aa00ec0091fba083c00e82a7055603ec89290bd2062029c01980bb115e22ac46f92b51af622c490c92170d4e07d200ec00f041e002417b8007048e094c1568005241d002603b810101fa06440078199040e0244046808700fa04741c79353033e054431c8009003a00840248467019500860a080c6803b01a412681b3250e119c41988e5000a4574815806109be514c890400981e208240dd8204800f02048b38fdd000e0ad411c921500721d848fd920f0fe21a9402b40079d7a064403b80072062015406985b1001e50cc0cc9817011a021c271801302522aec01d91fa800f3f740408007217a5e5401981d2800f3f740518081007228cc35591fb224a05cc45592b52b5607d490b4005841e001c3498021044200141cd8755005a00247e68fc7024a3f140eb88db257a399c1678f8e80130084003820f04421a4c00e40058042001c1108755041e0024092803701fa00148149021087a00fc0eb40058042001c1108693004a001201fc8dd12060bd2002c009006e03f4010800704421a4c1078f6700660d4c00282cf01f2400a00ec1d511ba240c00e4025841e00940ea4037841e0a9c367804680131c2c3678009009600843aa820f054e00b401b818d1e9900de3858216801300840038221041e28cc38582a7005a073410b804d00fa02440438009006e3f1c7ea802503ad00de01080070442083c15386cf1476009416a812c804b2374481820f003b10f417a40098db20884349820f0e2a3da48138a3b06a6007447088e30142001400480a9205e4b049558025006e03047f88833022e1e4c3be9016800f001c01f8091009b083c153800e807f1c2c10b80210eaa083c519802d007e42ec7c090af059e41a4026804f1ff101360168a33007e00843aa82d5217500fe36e870b000e085c0108755041e28cc07e803f216642a47fe8f87087a013201fc00701fa1b743858217004228cc10782cf007e42848338ff7087a1a3c733403f8dba0b3c01f8007041e0a9c007808700fa03f401081cd00a20f9c21a81a90962076c23384bb036901460108a3300a210f4169909e80a3001c07e8021041e28cc36780510d1e022a028c03f0042083c026c1732556241c17a403f9466083c00380fd00423fd47b18ff3087a00d417a8905120623ac1c08b1d2b2d001e0108755041e28cc15386cf007e001c092895d00ba0b6c0cb4007807e28cc385802d000e129c10b90ae807f1c2c367803f0097085c07a403f8042083c51982a70d9e049401f804b059e3bb40268ed91dea3b24775804f806a3724188404d8d9e28140268f631fe608fc7fb404d960a228445192bd07020c44045404b8eaa42cc77e8ffd1f0e00d411684948043083c15386cf0042011e02e803f841e28cc15380948043083c1538021146600b4846812521163a0c0e6819b001e023403e808700ee0e3ca1985b126a62aec009803b88ce031a010c20f054e01c41078021054e00b47d6803f1d9603f47b281251f5600ec519800f01221b64023823b1f16013c07c4047841e075c4708891123a3ea47d3843907ca0e0c1a281f9003a04fa01fc20f054e00840168fad024a3eac25382270cce01340258f8b059a3d92010c20f0e160a9c3678047007e085c010403f841e0164367820f054e))) (q (ReplayFast.packedGroup 6 0x2c38d8007000204bc0bd9141043e450c382802d0165003e001800d025e1c6c00380010d3e07d400a800b02f6450489f84fb1f51002e006800300161c6c0038001002607cc38581fb10d200ec097817b00360174074801701ae003a00dc111008a0ab200cc649270e0b8c11b81ec80170064001800d0e36001c000801303e61c2c097800b0e120494434803b01ee03cc01281990d0644244c68145071e01bc05b4019800600340cc811d0e36001c000801303e61c2434181f50a8621a403b80170c06006425d958f018d0066071971a8027000c00685430e36001c0008869007601dc353869f001605f407980f70bce031cb5286028017003400188690011001e001812f02f60034001886900120f7cb5c913d00d607aa001c003000e01440bd4003801e001c005805107460774009800b0f3a19c400187b5000e0084068813f0e1e108418f401383ba020a001c00d0006004c003800b0e362004028801902f207ac2aa801b0002485409292070b2e09dc1d484670f1203dc01c81e30fe6044c3d980c88037003c00c81eb000e014400583a32fae07cc0ee809a8033001c028800b252e000c00585ed0c8a077c0078007001602fc1d181dd0f3a1e5c3ef968d01ba0aca009c00b10960072003c007012e066400580072ee61ed410780c5015e013403581350569001e0038003042205e2003c013041e025c0cc800d0026047438a864d003e15540058003028e07ac31c8007040609dc35693d9131203dc00d89af0d9e035c0c28776802701dc0018013073e563c1094013801a004c2aa864d003e066408e814108ca006400581390256008c007809101ee05a4049402380161ed4326804c8033004c00686270c9a007c93283151309004e00c804900ee00aa005c00d0046004c014800b0c9a048c42580308047004c0d28023007e030a011c013006619340d2958f04160c6c014809902de26dc011802f033100ce014884b003e00c60b79816805f00342a9871b0052047441984db027205bc9a98041071d004e006802f002621849a081c680274d0400681c72b1e06b4014975f0046611c009402baebe06d2014c00b0056178c01482a10062090a014c00d00160e4c2f180290066611c0da4033801a05c4005402b80565d7c005864d0052563c1058023006600c41454033801a002c3268123054200c6006819901320474093402ba81a002a014d341001700bc0064003801a01dc41280290016000cac781ad005619341058193052e1f94019402b801a563c01580770006002c0a9830f104a00a410c81eb01de001c018804a8057003400185530aaa026410c400bab1e00340018825005200ac3fe8037035a002c10a92b913ba278c2cb92fb04ca0c5404c9277043100ae0ac93410055002e187800a806f003401d864d2682563c105402f803e00ea015c00d000608643eb8296803703b42e280ad26b1000e03b800d104a00a400187c7003600ec0068635069e54549a181b5308e0e4a014c84b0056007a001c029013200a4001803d001a00bc14587d7038100be006871b104a07ac01785430086001c01b4043837609ea01bc00d0ffa18bc38d80f709ba058426686cf12a6272c280881b08ca1e242e280ec805f003441281eb037609ec2a48737242a485c0fd95a08053003400188250aa600bc01b81eb007a005c7a880290376059403691a907460c8a01bc003104a011c00685ed0c6a19142ef862f0ffa00a40cc8143023a00dc02185970535010e006864109ba4984300895f0b4a251c0c09352806f003438d85530086049c01b860300da0c943c48293028e0f8405f4047801a154c00d82a10e360664a8a84dd023a20cc121402f801a154c0018825005e006c003402f80d200a40218597005d010e00687fd0e36177c2a98467062a033c4a5898513ba1e2433581772a9e4ae413d86cf050e17b495b402f801a0a6c11a87d7049a013c9c54029801a0a2c3eb8737038226e450e81b48007000c0e38825032600340f581c10aaa176ca878985000e00a418a8597036900a600680f7023200bc06c939c800720940148002807b00ec0064003802607ac0ad81d90232000c006871b02320f4c009820f0b2e00f404883b505de45d407d847a807b083c07b802f04020aba014c00d02b620942a9802903d6001c0ec81bb0e3600f41078f5d02ca01b403291b6807b003418c8553104a07ac003817b0332045402e4029904a18d40b7836280470034121834f0369004e05e809e801b00340ad802300ee004a011c0770052008c01e81e5001a08441ef88010132010c0dc81d0808721a41be876e8053008c0978635077e00349c5910900ee06e40e58028807b008c09785e3136e04949e4400d8332008cac7804303d200f49c5812f0c6a0efc0e4800d131900f6021958f03d24d0401e4043ab1e014a01ec023034e01e40e7402380aa010c1078023007a070c00c81e5041a01640d9863501b6066402b811d038a02d43d686d9008e25b202cc15b00a701dc0294057807a070c31a80db2ee64a5c0c981f11096079c3fe85fe809b03140b1816d020d010e0cc8131035601340cc8131035604e40d7863500860efc014c029001b013c006403d807a0156ac781aa807b0134108803d00a3083c011403d807a06bc0254043833204749c589b70206071405a81e505ee1e3ca1c808503dd) (q (ReplayFast.packedGroup 3 0x2400080050132000c008812f02f6000c0fd812f228204b4179869f03fe0ee4041870b046e004a002c00903ea1a7c8e686ab0022470c7e383c32036028c00580050012003c88a4011800604bc00a86a903e9003e001812f04d21be40bd80b28017000c01a812f0e5d00260018001025e05ec0c8804f0215001e108800180060034005871b000e00040fd8869007604bc00782eb05e60644004869f03fe03ac0fa87070e16026c00a805f013a07ac3ed87e70842006463980130eb60042009d1d1222a470c7e390e9014e00d427892be80130034001800f05d621a4004800b000e04b401381752279003e001800d001e) (ReplayFast.packedGroup 1 0xd0002000c2a980988007003400180050242001a002c003025e00141ef8009000218d404b8362800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41726 : (runProg 6 (evenMask 217) (s41726,get4 s41726 0) p41726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  intro h8 h16 h56 h62 h70 h78 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R u45 Z3115 45) 62),Z7083,(R u1 Z3 1)⟩,⟨(R u87 Z980 87),(R Z3992 u8 8),Z7826,(R u87 Z980 87)⟩,⟨(R u87 Z1600 87),Z4947,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2307 45),Z5756,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z176,(R Z3313 u126 126),Z7420,Z176⟩,⟨Z1099,Z4252,Z1099,Z1099⟩,⟨Z1780,Z5210,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z6302,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z3545,Z7572,Z398⟩,⟨(R u87 Z1235 87),Z4612,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1964,Z5353,Z1964,Z1964⟩,⟨(R u49 Z2699 49),Z6794,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z618,Z3756,Z7708,Z618⟩,⟨(R Z1434 u26 26),(R Z4807 u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5487,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6940 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 Z3182 62),(R Z7142 u94 94),(R u65 Z30 65)⟩,⟨Z1002,(R Z4029 u8 8),Z7846,Z1002⟩,⟨(R u87 Z1616 87),Z4994,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2328 109),Z5787,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3351,(R Z7454 u94 94),Z194⟩,⟨Z1115,Z4336,Z1115,Z1115⟩,⟨Z1847,Z5253,Z1847,Z1847⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3591,Z7617,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1287 90),Z4676,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1996,Z5384,Z1996,Z1996⟩,⟨(R u62 Z2754 62),Z6827,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3799,Z7750,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u90 Z1453 90),(R Z4856 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2213 43),Z5663,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2992 90),(R Z6967 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3258,(R Z7218 u94 94),(R u65 Z65 65)⟩,⟨Z1026,Z4082,Z1026,Z1026⟩,⟨(R u16 Z1642 16),Z5015,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5817,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3413,Z7481,(R (R Z271 u8 8) u14 14)⟩,⟨(R u87 Z1180 87),Z4492,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1877,Z5274,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z6697,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3637,(R Z7654 u94 94),Z512⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4745 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2048,Z5443,Z2048,Z2048⟩,⟨Z2830,(R Z6855 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3861,(R Z7775 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1480,(R Z4877 u8 8),Z1480,Z1480⟩,⟨(R u107 Z2236 107),Z5688,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),(R Z7000 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u62 (R u56 Z3275 56) 62),Z7399,(R u65 Z127 65)⟩,⟨Z1042,Z4194,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5037,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z5856,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3493,Z7526,(R u87 Z332 87)⟩,⟨(R u87 Z1196 87),Z4562,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z1899 45),Z5298,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2652,Z6751,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z577 16),Z3683,Z7674,(R u16 Z577 16)⟩,⟨Z1408,(R Z4784 u8 8),Z1408,Z1408⟩,⟨Z2082,Z5465,Z2082,Z2082⟩,⟨(R u56 Z2853 56),Z6883,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u90 Z924 90),Z3884,(R Z7793 u94 94),(R u90 Z924 90)⟩,⟨(R u62 Z1528 62),Z4927,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 Z2252 43),Z5720,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3090,(R Z7029 u70 70),Z3090,Z3090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3147 109),Z7107,(R u1 Z12 1)⟩,⟨Z990,(R Z4008 u8 8),Z7832,Z990⟩,⟨Z1604,Z4955,Z1604,Z1604⟩,⟨(R u109 Z2314 109),Z5762,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z180,Z3318,Z7426,Z180⟩,⟨Z1103,Z4276,Z1103,Z1103⟩,⟨(R u43 Z1789 43),Z5214,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),Z6346,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3551,Z7584,(R (R Z403 u70 70) u80 80)⟩,⟨Z1244,Z4626,Z1244,Z1244⟩,⟨Z1972,Z5360,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6801,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3761,(R Z7733 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1441 90),(R Z4838 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2175,Z5494,Z2175,Z2175⟩,⟨Z2946,(R Z6945 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3232,Z7155,(R u1 Z36 1)⟩,⟨Z1006,(R Z4037 u8 8),Z7850,Z1006⟩,⟨Z1625,Z4999,Z1625,Z1625⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5793,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z201 1),Z3359,(R Z7458 u94 94),(R u1 Z201 1)⟩,⟨Z1128,Z4348,Z1128,Z1128⟩,⟨Z1856,Z5259,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z6581 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3601,Z7626,(R u78 Z486 78)⟩,⟨(R u90 Z1336 90),Z4706,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2012,Z5391,Z2012,Z2012⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6839 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z732 16),Z3826,Z7758,(R u16 Z732 16)⟩,⟨Z1458,(R Z4861 u8 8),Z1458,Z1458⟩,⟨(R u43 Z2223 43),Z5667,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R (R Z6973 u70 70) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z88,Z3263,(R Z7248 u94 94),Z88⟩,⟨Z1030,Z4089,Z1030,Z1030⟩,⟨Z1660,Z5021,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5823,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z315,Z3432,Z7485,Z315⟩,⟨(R u87 Z1184 87),Z4520,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1881,Z5279,Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z6716 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3652,(R Z7658 u94 94),(R u107 Z545 107)⟩,⟨Z1362,(R Z4768 u8 8),Z1362,Z1362⟩,⟨(R u56 Z2052 56),Z5447,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2841 56),Z6869,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3868,(R Z7779 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,(R Z4883 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z5697,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3063,(R (R Z7004 u70 70) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z141,(R u62 (R u56 Z3279 56) 62),Z7405,Z141⟩,⟨(R Z1065 u23 23),Z4210,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1743,Z5044,Z1743,Z1743⟩,⟨(R u49 Z2499 49),Z6006,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3500,(R Z7533 u94 94),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),Z4570,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z1925 109),Z5306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2669,Z6760,Z2669,Z2669⟩⟩,⟨⟨Z593,Z3708,Z7678,Z593⟩,⟨Z1412,(R Z4791 u8 8),Z1412,Z1412⟩,⟨Z2090,Z5470,Z2090,Z2090⟩,⟨(R u56 Z2857 56),(R Z6895 u70 70),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z936,Z3954,Z7803,Z936⟩,⟨Z1573,Z4931,Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z5729,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3096,(R Z7033 u70 70),Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z3165 62),Z7114,(R u65 Z21 65)⟩,⟨Z994,(R Z4015 u8 8),Z7837,Z994⟩,⟨Z1608,Z4959,Z1608,Z1608⟩,⟨(R u109 Z2320 109),Z5768,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z186,Z3322,Z7430,Z186⟩,⟨Z1107,Z4302,Z1107,Z1107⟩,⟨(R u107 Z1815 107),Z5219,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6460 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z429,Z3559,(R Z7597 u94 94),Z429⟩,⟨(R Z1275 u26 26),Z4640,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1983,Z5370,Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3767,(R Z7737 u94 94),(R u109 Z659 109)⟩,⟨Z1445,(R Z4844 u8 8),Z1445,Z1445⟩,⟨Z2201,Z5502,Z2201,Z2201⟩,⟨(R u62 Z2963 62),(R Z6955 u70 70),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,Z7162,(R u1 Z40 1)⟩,⟨Z1016,(R Z4047 u8 8),Z1016,Z1016⟩,⟨Z1630,Z5005,Z1630,Z1630⟩,⟨(R u109 Z2356 109),Z5799,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3378,Z7469,(R u65 Z232 65)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4366,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1862,Z5263,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R Z6597 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3614,(R Z7643 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1343 90),(R Z4735 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2020,Z5398,Z2020,Z2020⟩,⟨Z2787,Z6847,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z3830,Z7762,(R Z773 u80 80)⟩,⟨Z1467,(R Z4867 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5673,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),(R Z6978 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u62 Z3267 62),(R Z7261 u94 94),(R u1 Z101 1)⟩,⟨Z1034,Z4096,Z1034,Z1034⟩,⟨(R (R Z1674 u80 80) u94 94),Z5026,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2478,Z5831,Z2478,Z2478⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3437,Z7497,(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1188 87),Z4534,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1885,Z5286,Z1885,Z1885⟩,⟨(R u56 Z2633 56),(R Z6725 u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3658,Z7666,(R u107 Z554 107)⟩,⟨Z1385,(R Z4774 u8 8),Z1385,Z1385⟩,⟨Z2060,Z5453,Z2060,Z2060⟩,⟨(R u56 Z2845 56),Z6873,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z883,Z3876,(R Z7784 u94 94),Z883⟩,⟨Z1510,(R Z4891 u8 8),Z1510,Z1510⟩,⟨(R u43 Z2244 43),Z5709,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3073,(R (R Z7008 u70 70) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3283,Z7410,(R Z163 u8 8)⟩,⟨(R u87 Z1072 87),Z4218,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1754,Z5055,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6044 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3506,(R Z7538 u94 94),(R u87 Z343 87)⟩,⟨(R u56 Z1216 56),Z4586,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1944,Z5317,Z1944,Z1944⟩,⟨(R Z2677 u120 120),(R Z6784 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z607,Z3716,Z7682,Z607⟩,⟨Z1420,(R Z4796 u8 8),Z1420,Z1420⟩,⟨(R Z2100 u120 120),Z5475,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u56 Z2861 56),(R Z6913 u70 70),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z960,(R Z3975 u8 8),Z7812,Z960⟩,⟨Z1579,Z4937,Z1579,Z1579⟩,⟨(R u107 Z2276 107),Z5738,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3100,Z7047,Z3100,Z3100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z3177 62),(R Z7138 u94 94),(R u65 Z25 65)⟩,⟨Z998,(R Z4023 u8 8),Z7842,Z998⟩,⟨(R u87 Z1612 87),Z4965,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2324 109),Z5776,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3328,Z7449,Z190⟩,⟨Z1111,Z4329,Z1111,Z1111⟩,⟨Z1833,Z5249,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z6513,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3581,(R Z7601 u94 94),(R u65 Z443 65)⟩,⟨(R u90 Z1281 90),Z4656,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z1992 u70 70),Z5376,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6822,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z3774,Z7743,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1449,(R Z4850 u8 8),Z1449,Z1449⟩,⟨Z2205,Z5655,Z2205,Z2205⟩,⟨(R u90 Z2982 90),(R (R Z6962 u70 70) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3244,Z7171,(R u1 Z44 1)⟩,⟨Z1022,Z4064,Z1022,Z1022⟩,⟨(R u16 Z1637 16),Z5011,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5806,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z257,Z3385,Z7475,Z257⟩,⟨(R u87 Z1176 87),Z4478,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1870,Z5269,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6609,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3620,Z7650,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),(R Z4741 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2043,Z5407,Z2043,Z2043⟩,⟨(R Z2813 u23 23),(R Z6851 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 Z783 16),Z3854,Z7766,(R u16 Z783 16)⟩,⟨Z1472,(R Z4871 u8 8),Z1472,Z1472⟩,⟨(R u107 Z2232 107),Z5681,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),(R (R Z6992 u70 70) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3271,Z7283,(R u65 Z117 65)⟩,⟨Z1038,Z4104,Z1038,Z1038⟩,⟨Z1678,Z5031,Z1678,Z1678⟩,⟨(R Z2485 u80 80),Z5844,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3465,Z7508,Z328⟩,⟨(R u87 Z1192 87),Z4554,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1889,Z5292,Z1889,Z1889⟩,⟨(R u56 Z2645 56),Z6733,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z559,Z3675,Z7670,Z559⟩,⟨Z1393,(R Z4778 u8 8),Z1393,Z1393⟩,⟨Z2076,Z5458,Z2076,Z2076⟩,⟨(R u56 Z2849 56),Z6878,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z907 u26 26),Z3880,(R Z7789 u94 94),(R Z907 u26 26)⟩,⟨(R Z1516 u94 94),(R Z4902 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2248 43),Z5714,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3078,(R Z7021 u70 70),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3300,Z7415,(R Z167 u8 8)⟩,⟨Z1095,Z4228,Z1095,Z1095⟩,⟨Z1770,Z5202,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z348,Z3524,Z7559,Z348⟩,⟨(R u87 Z1229 87),Z4596,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1955,Z5321,Z1955,Z1955⟩,⟨Z2681,Z6788,Z2681,Z2681⟩⟩,⟨⟨(R Z614 u80 80),Z3733,Z7687,(R Z614 u80 80)⟩,⟨Z1430,(R Z4803 u8 8),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5481,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2893,(R Z6936 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z969 87),(R Z3984 u8 8),Z7820,(R u87 Z969 87)⟩,⟨Z1588,Z4943,Z1588,Z1588⟩,⟨(R u45 Z2298 45),Z5746,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3104,Z7076,Z3104,Z3104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3121 45),(R Z7086 u94 94),(R u1 Z4 1)⟩,⟨(R u87 Z981 87),(R Z4003 u8 8),Z7827,(R u87 Z981 87)⟩,⟨Z1601,Z4949,Z1601,Z1601⟩,⟨(R u45 Z2309 45),Z5758,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z177,(R (R Z3314 u120 120) u126 126),Z7422,Z177⟩,⟨Z1100,Z4254,Z1100,Z1100⟩,⟨Z1781,Z5211,Z1781,Z1781⟩,⟨(R u113 Z2517 113),Z6304,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3546,Z7573,(R (R Z400 u70 70) u80 80)⟩,⟨Z1238,Z4618,Z1238,Z1238⟩,⟨Z1966,Z5354,Z1966,Z1966⟩,⟨(R u49 Z2700 49),Z6796,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3758,Z7718,(R u45 Z634 45)⟩,⟨(R Z1435 u26 26),(R Z4808 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5488,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),(R Z6941 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z3184 62),(R Z7144 u94 94),(R u65 Z32 65)⟩,⟨Z1003,(R Z4030 u8 8),Z7847,Z1003⟩,⟨Z1617,Z4995,Z1617,Z1617⟩,⟨Z2329,Z5789,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R Z7455 u94 94),(R u1 Z195 1)⟩,⟨Z1121,Z4340,Z1121,Z1121⟩,⟨Z1849,Z5255,Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6566,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3593,Z7619,(R Z483 u26 26)⟩,⟨(R u90 Z1290 90),Z4684,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2003,Z5385,Z2003,Z2003⟩,⟨Z2770,Z6828,Z2770,Z2770⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z3800,Z7753,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1454 90),(R Z4858 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2216 43),Z5664,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2993 u126 126),(R Z6968 u70 70),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,(R Z7229 u94 94),(R u65 Z69 65)⟩,⟨Z1027,Z4084,Z1027,Z1027⟩,⟨Z1647,Z5016,Z1647,Z1647⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3415,Z7482,(R Z272 u14 14)⟩,⟨(R u87 Z1181 87),Z4494,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1878,Z5276,Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z6708,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3641,(R Z7655 u94 94),(R u43 Z519 43)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4746 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2049,Z5444,Z2049,Z2049⟩,⟨(R u87 Z2831 87),Z6857,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3862,(R Z7776 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,(R Z4878 u8 8),Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z5690,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),(R (R Z7001 u70 70) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u62 Z3276 62),Z7401,(R u65 Z128 65)⟩,⟨Z1051,Z4196,Z1051,Z1051⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5039,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2494 49),Z5861,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z333,Z3495,Z7527,Z333⟩,⟨(R u87 Z1197 87),Z4564,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z1904 45),Z5300,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z6752,Z2662,Z2662⟩⟩,⟨⟨Z579,Z3684,Z7675,Z579⟩,⟨Z1409,(R Z4787 u8 8),Z1409,Z1409⟩,⟨Z2084,Z5466,Z2084,Z2084⟩,⟨(R u56 Z2854 56),(R Z6886 u70 70),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u90 Z926 90),Z3885,(R Z7795 u94 94),(R u90 Z926 90)⟩,⟨(R u62 Z1534 62),Z4928,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2269 107),Z5722,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3092,(R Z7030 u70 70),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3150 109),(R Z7109 u94 94),(R u1 Z18 1)⟩,⟨Z991,(R Z4010 u8 8),Z7833,Z991⟩,⟨Z1605,Z4956,Z1605,Z1605⟩,⟨(R u109 Z2315 109),Z5763,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3319,Z7427,Z182⟩,⟨Z1104,Z4280,Z1104,Z1104⟩,⟨(R u43 Z1792 43),Z5215,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),Z6404,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3553,(R Z7588 u94 94),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1253 u120 120),Z4628,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1975,Z5363,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6802,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3762,(R Z7734 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1442 90),(R Z4839 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2176,Z5496,Z2176,Z2176⟩,⟨Z2949,(R Z6947 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3234,Z7157,(R u1 Z37 1)⟩,⟨Z1007,(R Z4038 u8 8),Z7851,Z1007⟩,⟨Z1626,Z5002,Z1626,Z1626⟩,⟨(R u45 Z2334 45),Z5795,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3372,(R Z7460 u94 94),(R u1 Z206 1)⟩,⟨Z1134,Z4350,Z1134,Z1134⟩,⟨Z1858,Z5260,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6586 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3602,Z7629,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1337 90),Z4708,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2015,Z5394,Z2015,Z2015⟩,⟨(R Z2783 u120 120),Z6842,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z750,Z3827,Z7759,Z750⟩,⟨Z1459,(R Z4862 u8 8),Z1459,Z1459⟩,⟨(R u43 Z2224 43),Z5669,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3007 43),(R Z6975 u70 70),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3264,Z7253,(R u1 Z89 1)⟩,⟨Z1031,Z4090,Z1031,Z1031⟩,⟨Z1669,Z5022,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5825,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z318,Z3433,Z7487,Z318⟩,⟨(R u87 Z1185 87),Z4524,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1882,Z5280,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z6719 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3653,(R Z7659 u94 94),(R u107 Z547 107)⟩,⟨Z1365,(R Z4769 u8 8),Z1365,Z1365⟩,⟨Z2054,Z5448,Z2054,Z2054⟩,⟨(R u56 Z2842 56),Z6870,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3873,(R Z7781 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1505,(R Z4884 u8 8),Z1505,Z1505⟩,⟨(R u107 Z2241 107),Z5699,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,(R (R Z7005 u70 70) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z156,(R u62 Z3280 62),Z7406,Z156⟩,⟨Z1067,Z4212,Z1067,Z1067⟩,⟨Z1745,Z5046,Z1745,Z1745⟩,⟨(R u49 Z2505 49),Z6007,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3501,(R Z7534 u94 94),(R u87 Z340 87)⟩,⟨Z1201,Z4572,Z1201,Z1201⟩,⟨(R u109 Z1930 109),Z5311,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,Z6779,Z2674,Z2674⟩⟩,⟨⟨Z594,Z3710,Z7679,Z594⟩,⟨Z1413,(R Z4792 u8 8),Z1413,Z1413⟩,⟨Z2093,Z5472,Z2093,Z2093⟩,⟨(R u56 Z2858 56),(R Z6897 u70 70),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z957 u23 23),Z3962,Z7808,(R Z957 u23 23)⟩,⟨Z1575,Z4932,Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z5731,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3097,(R Z7035 u70 70),Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z3171 62),Z7116,(R u65 Z22 65)⟩,⟨Z995,(R Z4016 u8 8),Z7838,Z995⟩,⟨(R u87 Z1609 87),Z4960,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2321 109),Z5769,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3323,Z7433,Z187⟩,⟨Z1108,Z4304,Z1108,Z1108⟩,⟨(R u107 Z1819 107),Z5221,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z6465,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3560,(R Z7598 u94 94),(R u65 Z434 65)⟩,⟨(R Z1276 u26 26),Z4646,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1986,Z5372,Z1986,Z1986⟩,⟨Z2731,Z6813,Z2731,Z2731⟩⟩,⟨⟨(R u109 Z660 109),Z3769,(R Z7738 u94 94),(R u109 Z660 109)⟩,⟨Z1446,(R Z4846 u8 8),Z1446,Z1446⟩,⟨Z2202,Z5507,Z2202,Z2202⟩,⟨(R Z2970 u26 26),(R Z6958 u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3238,Z7165,(R u1 Z41 1)⟩,⟨Z1017,(R Z4048 u8 8),Z1017,Z1017⟩,⟨(R u16 Z1631 16),Z5006,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 Z2357 109),Z5801,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3380,Z7471,(R u65 Z237 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4368,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1863,Z5265,Z1863,Z1863⟩,⟨Z2575,(R Z6598 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z498 78),Z3616,Z7644,(R u78 Z498 78)⟩,⟨(R u90 Z1347 90),(R Z4736 u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2021,Z5400,Z2021,Z2021⟩,⟨(R u56 Z2790 56),(R Z6848 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z774 u80 80),Z3831,Z7763,(R Z774 u80 80)⟩,⟨Z1468,(R Z4868 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5674,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),(R Z6979 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u62 Z3268 62),(R Z7264 u94 94),(R u1 Z104 1)⟩,⟨Z1035,Z4098,Z1035,Z1035⟩,⟨(R (R Z1675 u80 80) u94 94),Z5028,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2482,Z5836,Z2482,Z2482⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3460,Z7502,(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1189 87),Z4536,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1886,Z5287,Z1886,Z1886⟩,⟨(R u56 Z2634 56),(R Z6726 u70 70),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3671,Z7667,(R u107 Z556 107)⟩,⟨Z1387,(R Z4775 u8 8),Z1387,Z1387⟩,⟨(R u56 Z2061 56),Z5454,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2846 56),Z6875,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z904 u26 26),Z3877,(R Z7786 u94 94),(R Z904 u26 26)⟩,⟨(R Z1513 u94 94),(R Z4893 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2245 43),Z5710,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3074,(R Z7012 u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u56 Z3284 56),Z7411,(R Z164 u8 8)⟩,⟨(R u87 Z1082 87),Z4220,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1755,Z5193,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6052 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z344,Z3517,Z7552,Z344⟩,⟨(R u56 Z1219 56),Z4588,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1949,Z5318,Z1949,Z1949⟩,⟨Z2678,Z6785,Z2678,Z2678⟩⟩,⟨⟨Z611,Z3718,Z7683,Z611⟩,⟨Z1421,(R Z4798 u8 8),Z1421,Z1421⟩,⟨(R Z2101 u120 120),Z5476,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u56 Z2864 56),(R Z6932 u70 70),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z962 u23 23),(R Z3976 u8 8),Z7814,(R Z962 u23 23)⟩,⟨Z1582,Z4940,Z1582,Z1582⟩,⟨(R u107 Z2277 107),Z5740,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3101,Z7068,Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 Z3179 62),(R Z7139 u94 94),(R u65 Z26 65)⟩,⟨Z999,(R Z4024 u8 8),Z7843,Z999⟩,⟨(R u87 Z1613 87),Z4991,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2325 109),Z5778,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3335,Z7451,Z191⟩,⟨Z1112,Z4330,Z1112,Z1112⟩,⟨Z1837,Z5250,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z6534 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3582,(R Z7602 u94 94),Z455⟩,⟨(R u90 Z1283 90),Z4664,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z1993 u70 70),Z5377,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6823,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3793,Z7744,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u90 Z1450 90),(R Z4851 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2206,Z5657,Z2206,Z2206⟩,⟨Z2986,(R Z6963 u70 70),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3246,Z7189,(R u1 Z45 1)⟩,⟨Z1023,Z4076,Z1023,Z1023⟩,⟨Z1638,Z5012,Z1638,Z1638⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5808,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3388,Z7476,(R (R Z268 u8 8) u14 14)⟩,⟨(R u87 Z1177 87),Z4480,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1873,Z5270,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z6613,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z503 78),Z3632,Z7651,(R u78 Z503 78)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4742 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2044,Z5409,Z2044,Z2044⟩,⟨Z2827,(R Z6852 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z784 16),Z3858,Z7767,(R u16 Z784 16)⟩,⟨Z1473,(R Z4873 u8 8),Z1473,Z1473⟩,⟨(R u107 Z2233 107),Z5682,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R Z6996 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 Z3272 56),Z7286,(R u65 Z118 65)⟩,⟨Z1039,Z4112,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5033,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u80 80),Z5846,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u87 Z329 87),Z3488,Z7511,(R u87 Z329 87)⟩,⟨(R u87 Z1193 87),Z4556,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1890,Z5293,Z1890,Z1890⟩,⟨(R u56 Z2646 56),Z6736,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z565,Z3677,Z7671,Z565⟩,⟨Z1394,(R Z4779 u8 8),Z1394,Z1394⟩,⟨Z2077,Z5459,Z2077,Z2077⟩,⟨(R u56 Z2850 56),Z6879,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z908 u26 26),Z3881,(R Z7790 u94 94),(R Z908 u26 26)⟩,⟨(R Z1517 u94 94),Z4921,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),Z5716,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3083,(R Z7023 u70 70),Z3083,Z3083⟩⟩⟩,⟨⟨⟨Z172,Z3309,Z7417,Z172⟩,⟨Z1096,Z4232,Z1096,Z1096⟩,⟨Z1774,Z5203,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z6068 u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z385,Z3525,Z7560,Z385⟩,⟨(R u87 Z1230 87),Z4600,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1956,Z5322,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6789,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z615,Z3735,Z7693,Z615⟩,⟨Z1431,(R Z4804 u8 8),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5482,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2895 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z970,(R Z3988 u8 8),Z7822,Z970⟩,⟨Z1591,Z4944,Z1591,Z1591⟩,⟨(R u45 Z2299 45),Z5753,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3143 109),Z7094,(R u1 Z8 1)⟩,⟨Z986,(R Z4004 u8 8),Z7828,Z986⟩,⟨Z1602,Z4951,Z1602,Z1602⟩,⟨(R u45 Z2312 45),Z5760,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z178,(R (R Z3316 u120 120) u126 126),Z7424,Z178⟩,⟨Z1101,Z4256,Z1101,Z1101⟩,⟨Z1782,Z5212,Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R Z6314 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3547,Z7574,(R (R Z401 u70 70) u80 80)⟩,⟨Z1239,Z4620,Z1239,Z1239⟩,⟨Z1967,Z5357,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6797 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3759,Z7726,(R u45 Z637 45)⟩,⟨(R Z1437 u26 26),(R Z4810 u8 8),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5489,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6942 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,Z7149,(R u65 Z34 65)⟩,⟨Z1004,(R Z4031 u8 8),Z7848,Z1004⟩,⟨(R u87 Z1618 87),Z4996,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),Z5790,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3353,(R Z7456 u94 94),(R u1 Z199 1)⟩,⟨Z1122,Z4342,Z1122,Z1122⟩,⟨Z1850,Z5257,Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6568,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3595,Z7622,(R (R Z484 u14 14) u26 26)⟩,⟨Z1306,Z4692,Z1306,Z1306⟩,⟨Z2006,Z5387,Z2006,Z2006⟩,⟨Z2779,(R Z6830 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z724,Z3823,Z7754,Z724⟩,⟨(R u90 Z1455 90),(R Z4859 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2217 43),Z5665,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z6970 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3261,Z7232,(R u65 Z70 65)⟩,⟨Z1028,Z4086,Z1028,Z1028⟩,⟨Z1656,Z5018,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5820,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3417,Z7483,(R (R Z273 u8 8) u14 14)⟩,⟨(R u87 Z1182 87),Z4496,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1879,Z5277,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6710,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3649,(R Z7656 u94 94),(R u43 Z522 43)⟩,⟨Z1360,(R Z4748 u8 8),Z1360,Z1360⟩,⟨Z2050,Z5445,Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z6863,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3863,(R Z7777 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,(R Z4880 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5693,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3047,(R (R Z7002 u70 70) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u62 Z3277 62),(R Z7402 u94 94),(R u65 Z130 65)⟩,⟨(R Z1063 u23 23),Z4206,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1731,Z5041,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z5867,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3496,Z7530,(R u87 Z334 87)⟩,⟨(R u87 Z1198 87),Z4566,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1918 109),Z5302,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,(R Z6755 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z582 16),Z3686,Z7676,(R u16 Z582 16)⟩,⟨Z1410,(R Z4789 u8 8),Z1410,Z1410⟩,⟨Z2086,Z5467,Z2086,Z2086⟩,⟨(R u56 Z2855 56),(R Z6889 u70 70),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u90 Z927 90),Z3886,(R Z7796 u94 94),(R u90 Z927 90)⟩,⟨(R (R Z1540 u14 14) u26 26),Z4929,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2270 107),Z5724,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3093,(R Z7031 u70 70),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3151 109),Z7110,(R u65 Z19 65)⟩,⟨Z992,(R Z4011 u8 8),Z7834,Z992⟩,⟨(R u87 Z1606 87),Z4957,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2316 109),Z5765,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z184,Z3320,Z7428,Z184⟩,⟨Z1105,Z4284,Z1105,Z1105⟩,⟨(R u43 Z1793 43),Z5216,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,(R Z6416 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z414 1),Z3555,Z7592,(R u1 Z414 1)⟩,⟨Z1254,Z4632,Z1254,Z1254⟩,⟨Z1980,Z5367,Z1980,Z1980⟩,⟨(R u113 Z2720 113),Z6808,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3763,(R Z7735 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1443 90),(R Z4840 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2177,Z5498,Z2177,Z2177⟩,⟨(R u62 Z2952 62),(R Z6949 u70 70),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3235,Z7158,(R u1 Z38 1)⟩,⟨Z1008,(R Z4039 u8 8),Z7852,Z1008⟩,⟨Z1627,Z5003,Z1627,Z1627⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5796,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3373,Z7464,(R u1 Z207 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4352,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1859,Z5261,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6588 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3609,Z7637,(R u78 Z492 78)⟩,⟨(R u90 Z1341 90),Z4728,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2017,Z5396,Z2017,Z2017⟩,⟨(R (R Z2784 u120 120) u126 126),Z6843,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z767,Z3828,Z7760,Z767⟩,⟨Z1464,(R Z4863 u8 8),Z1464,Z1464⟩,⟨(R u43 Z2225 43),Z5671,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R Z6976 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 Z3265 62),(R Z7257 u94 94),(R u1 Z91 1)⟩,⟨Z1032,Z4091,Z1032,Z1032⟩,⟨(R (R Z1672 u80 80) u94 94),Z5023,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2435,Z5827,Z2435,Z2435⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3434,Z7488,(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1186 87),Z4528,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1883,Z5282,Z1883,Z1883⟩,⟨Z2626,(R (R Z6722 u70 70) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z548 107),Z3654,Z7661,(R u107 Z548 107)⟩,⟨Z1371,(R Z4772 u8 8),Z1371,Z1371⟩,⟨(R u56 Z2055 56),Z5449,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2843 56),Z6871,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3874,(R Z7782 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1506,(R Z4886 u8 8),Z1506,Z1506⟩,⟨Z2242,Z5701,Z2242,Z2242⟩,⟨Z3067,(R (R Z7006 u70 70) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z161,(R u56 Z3281 56),Z7407,Z161⟩,⟨(R u87 Z1070 87),Z4214,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1746,Z5048,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z341,Z3503,(R Z7535 u94 94),Z341⟩,⟨Z1212,Z4578,Z1212,Z1212⟩,⟨(R u109 Z1931 109),Z5315,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u120 120),Z6781,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z599,Z3712,Z7680,Z599⟩,⟨Z1418,(R Z4793 u8 8),Z1418,Z1418⟩,⟨(R Z2096 u120 120),Z5473,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2859 56),(R Z6905 u70 70),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z958 u23 23),(R Z3973 u8 8),Z7810,(R Z958 u23 23)⟩,⟨Z1576,Z4934,Z1576,Z1576⟩,⟨(R u107 Z2274 107),Z5732,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,(R Z7036 u70 70),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3174 62),Z7117,(R u65 Z23 65)⟩,⟨Z996,(R Z4019 u8 8),Z7839,Z996⟩,⟨Z1610,Z4961,Z1610,Z1610⟩,⟨(R u109 Z2322 109),Z5771,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z188,Z3324,(R Z7444 u94 94),Z188⟩,⟨Z1109,Z4322,Z1109,Z1109⟩,⟨(R u107 Z1827 107),Z5247,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6467,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3575,(R Z7599 u94 94),(R u65 Z437 65)⟩,⟨(R Z1278 u26 26),Z4648,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1990,Z5374,Z1990,Z1990⟩,⟨Z2734,Z6818,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z663 109),Z3771,(R Z7739 u94 94),(R u109 Z663 109)⟩,⟨Z1447,(R Z4848 u8 8),Z1447,Z1447⟩,⟨Z2203,Z5653,Z2203,Z2203⟩,⟨Z2975,(R Z6959 u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3241,Z7167,(R u1 Z42 1)⟩,⟨Z1018,Z4056,Z1018,Z1018⟩,⟨(R u16 Z1633 16),Z5007,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5802,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3382,Z7473,(R u65 Z239 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4472,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1866,Z5267,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z6599 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3617,Z7647,(R u90 Z499 90)⟩,⟨(R u90 Z1348 90),(R Z4739 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2025,Z5403,Z2025,Z2025⟩,⟨(R u56 Z2793 56),(R Z6849 u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z775 u80 80),Z3842,Z7764,(R Z775 u80 80)⟩,⟨Z1469,(R Z4869 u8 8),Z1469,Z1469⟩,⟨(R u107 Z2229 107),Z5675,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),(R Z6980 u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z3269 56),Z7272,(R u65 Z115 65)⟩,⟨Z1036,Z4100,Z1036,Z1036⟩,⟨(R Z1676 u80 80),Z5029,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2483 u80 80),Z5838,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3462,(R Z7503 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1190 87),Z4544,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1887,Z5289,Z1887,Z1887⟩,⟨(R u56 Z2639 56),(R Z6727 u70 70),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3672,Z7668,(R u107 Z557 107)⟩,⟨Z1388,(R Z4776 u8 8),Z1388,Z1388⟩,⟨(R u56 Z2063 56),Z5455,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2847 56),Z6876,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z905 u26 26),Z3878,(R Z7787 u94 94),(R Z905 u26 26)⟩,⟨(R Z1514 u94 94),(R Z4895 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),Z5711,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3075,(R Z7016 u70 70),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z165,Z3296,Z7413,Z165⟩,⟨(R u87 Z1083 87),Z4222,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1756,Z5198,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6054 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3519,Z7553,(R u87 Z345 87)⟩,⟨(R (R Z1222 u8 8) u23 23),Z4592,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z1950,Z5319,Z1950,Z1950⟩,⟨(R Z2679 u120 120),Z6786,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3719,Z7684,(R Z612 u80 80)⟩,⟨Z1422,(R Z4801 u8 8),Z1422,Z1422⟩,⟨Z2102,Z5478,Z2102,Z2102⟩,⟨(R u56 Z2865 56),(R Z6933 u70 70),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u87 Z967 87),(R Z3982 u8 8),Z7818,(R u87 Z967 87)⟩,⟨Z1584,Z4941,Z1584,Z1584⟩,⟨(R u107 Z2278 107),Z5742,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,(R Z7073 u94 94),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 Z3180 62),(R Z7140 u94 94),(R u65 Z27 65)⟩,⟨Z1000,(R Z4026 u8 8),Z7844,Z1000⟩,⟨Z1614,Z4992,Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z5780,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3337,Z7452,Z192⟩,⟨Z1113,Z4331,Z1113,Z1113⟩,⟨Z1838,Z5251,Z1838,Z1838⟩,⟨(R u49 Z2532 49),Z6549,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3585,(R Z7604 u94 94),Z459⟩,⟨(R u90 Z1284 90),Z4672,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z1994 u70 70),Z5379,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6824,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3794,Z7748,(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u90 Z1451 90),(R Z4853 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2210 43),Z5658,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u90 Z2987 90),(R Z6965 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3250,(R Z7193 u94 94),(R u65 Z63 65)⟩,⟨Z1024,Z4078,Z1024,Z1024⟩,⟨(R u16 Z1639 16),Z5013,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5810,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3405,Z7478,(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1178 87),Z4484,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1875,Z5271,Z1875,Z1875⟩,⟨(R u49 Z2591 49),Z6672,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3633,(R Z7652 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4743 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2046,Z5411,Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R Z6853 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u16 Z787 16),Z3859,Z7768,(R u16 Z787 16)⟩,⟨Z1474,(R Z4875 u8 8),Z1474,Z1474⟩,⟨(R u107 Z2234 107),Z5684,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),(R Z6997 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u56 Z3273 56),Z7289,(R u65 Z125 65)⟩,⟨Z1040,Z4120,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5035,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z5851,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3489,Z7518,Z330⟩,⟨(R u87 Z1194 87),Z4558,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1892 45),Z5295,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2647 56),(R Z6739 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 Z570 16),Z3680,Z7672,(R u16 Z570 16)⟩,⟨Z1397,(R Z4781 u8 8),Z1397,Z1397⟩,⟨Z2079,Z5463,Z2079,Z2079⟩,⟨(R u56 Z2851 56),Z6880,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u90 Z920 90),Z3882,(R Z7791 u94 94),(R u90 Z920 90)⟩,⟨Z1521,Z4922,Z1521,Z1521⟩,⟨(R u43 Z2250 43),Z5718,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3087,(R Z7026 u70 70),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z173,(R (R Z3311 u120 120) u126 126),Z7418,Z173⟩,⟨Z1097,Z4236,Z1097,Z1097⟩,⟨Z1778,Z5205,Z1778,Z1778⟩,⟨(R u113 Z2514 113),Z6160,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z386,Z3528,Z7563,Z386⟩,⟨(R u87 Z1232 87),Z4602,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1959,Z5324,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6790,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3737,(R Z7701 u94 94),(R Z616 u80 80)⟩,⟨Z1432,(R Z4805 u8 8),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5483,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2902 49),(R Z6938 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z971,(R Z3990 u8 8),Z7823,Z971⟩,⟨(R Z1593 u23 23),Z4945,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2300 45),Z5754,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7079,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3145 109),(R Z7098 u94 94),(R u1 Z9 1)⟩,⟨Z989,(R Z4007 u8 8),Z7829,Z989⟩,⟨(R u87 Z1603 87),Z4954,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2313 109),Z5761,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z179,Z3317,(R Z7425 u94 94),Z179⟩,⟨Z1102,Z4272,Z1102,Z1102⟩,⟨Z1784,Z5213,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z6316 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3550,Z7577,(R Z402 u70 70)⟩,⟨Z1241,Z4624,Z1241,Z1241⟩,⟨Z1969,Z5358,Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z6800,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3760,Z7729,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1440 90),(R Z4812 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2155,Z5491,Z2155,Z2155⟩,⟨Z2942,(R Z6943 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3220,Z7152,Z35⟩,⟨Z1005,(R Z4032 u8 8),Z7849,Z1005⟩,⟨Z1621,Z4997,Z1621,Z1621⟩,⟨(R u45 Z2331 45),Z5791,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3357,(R Z7457 u94 94),(R u1 Z200 1)⟩,⟨Z1125,Z4346,Z1125,Z1125⟩,⟨Z1853,Z5258,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z6578 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3598,Z7623,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1335 90),Z4700,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2009,Z5389,Z2009,Z2009⟩,⟨(R (R Z2781 u120 120) u126 126),Z6833,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z726 16),Z3825,Z7755,(R u16 Z726 16)⟩,⟨Z1457,(R Z4860 u8 8),Z1457,Z1457⟩,⟨(R u43 Z2222 43),Z5666,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3002 43),(R Z6972 u70 70),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3262,Z7234,(R u65 Z71 65)⟩,⟨Z1029,Z4088,Z1029,Z1029⟩,⟨Z1658,Z5020,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5822,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3420,Z7484,Z300⟩,⟨(R u87 Z1183 87),Z4516,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1880,Z5278,Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6712,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3651,(R Z7657 u94 94),(R u43 Z531 43)⟩,⟨Z1361,(R Z4750 u8 8),Z1361,Z1361⟩,⟨Z2051,Z5446,Z2051,Z2051⟩,⟨(R Z2834 u120 120),Z6864,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3866,(R Z7778 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1492,(R Z4882 u8 8),Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z5695,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,(R (R Z7003 u70 70) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z139,(R u62 (R u56 Z3278 56) 62),Z7404,Z139⟩,⟨(R Z1064 u23 23),Z4208,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1742,Z5042,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6005,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z335,Z3498,(R Z7532 u94 94),Z335⟩,⟨(R u87 Z1199 87),Z4568,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1924 109),Z5304,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩⟩,⟨⟨Z589,Z3707,Z7677,Z589⟩,⟨Z1411,(R Z4790 u8 8),Z1411,Z1411⟩,⟨Z2088,Z5468,Z2088,Z2088⟩,⟨(R u56 Z2856 56),(R (R Z6892 u70 70) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z932,(R Z3895 u8 8),Z7799,Z932⟩,⟨Z1572,Z4930,Z1572,Z1572⟩,⟨(R u107 Z2271 107),Z5726,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3095,(R Z7032 u70 70),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3153 u126 126),Z7111,(R u65 Z20 65)⟩,⟨Z993,(R Z4012 u8 8),Z7836,Z993⟩,⟨(R u87 Z1607 87),Z4958,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2317 109),Z5767,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3321,Z7429,Z185⟩,⟨Z1106,Z4296,Z1106,Z1106⟩,⟨Z1807,Z5217,Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R Z6458 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3557,Z7593,(R u1 Z423 1)⟩,⟨Z1266,Z4638,Z1266,Z1266⟩,⟨Z1981,Z5368,Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R Z6809 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3765,(R Z7736 u94 94),(R u109 Z657 109)⟩,⟨Z1444,(R Z4843 u8 8),Z1444,Z1444⟩,⟨Z2178,Z5500,Z2178,Z2178⟩,⟨(R u62 Z2958 62),(R (R Z6950 u70 70) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3236,Z7161,(R u1 Z39 1)⟩,⟨Z1009,(R Z4040 u8 8),Z1009,Z1009⟩,⟨(R u16 Z1628 16),Z5004,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5797,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z231 65),Z3375,Z7468,(R u65 Z231 65)⟩,⟨(R Z1143 u94 94),Z4360,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1860,Z5262,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R Z6590 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3613,Z7639,(R u78 Z496 78)⟩,⟨(R u90 Z1342 90),(R Z4734 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2018,Z5397,Z2018,Z2018⟩,⟨(R (R Z2786 u120 120) u126 126),Z6844,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z3829,Z7761,(R Z772 u80 80)⟩,⟨Z1466,(R Z4865 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5672,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3011 43),(R Z6977 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R u56 Z3266 56) 62),(R Z7258 u94 94),(R u1 Z100 1)⟩,⟨Z1033,Z4092,Z1033,Z1033⟩,⟨(R Z1673 u94 94),Z5024,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2456,Z5829,Z2456,Z2456⟩⟩,⟨⟨(R Z322 u8 8),Z3436,(R Z7492 u94 94),(R Z322 u8 8)⟩,⟨(R u87 Z1187 87),Z4532,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1884,Z5284,Z1884,Z1884⟩,⟨Z2628,(R Z6724 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z551 107),Z3656,Z7663,(R u107 Z551 107)⟩,⟨Z1383,(R Z4773 u8 8),Z1383,Z1383⟩,⟨(R u56 Z2057 56),Z5451,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),Z6872,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3875,(R Z7783 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1507,(R Z4889 u8 8),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z5708,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3070,(R (R Z7007 u70 70) u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u56 Z3282 56),Z7408,(R Z162 u8 8)⟩,⟨(R u87 Z1071 87),Z4216,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1753,Z5050,Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R Z6042 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3505,(R Z7536 u94 94),(R u87 Z342 87)⟩,⟨(R u56 Z1214 56),Z4580,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1943,Z5316,Z1943,Z1943⟩,⟨(R Z2676 u120 120),Z6783,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z605,Z3713,Z7681,Z605⟩,⟨Z1419,(R Z4794 u8 8),Z1419,Z1419⟩,⟨(R Z2099 u120 120),Z5474,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u56 Z2860 56),(R (R Z6908 u70 70) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z959 u23 23),(R Z3974 u8 8),Z7811,(R Z959 u23 23)⟩,⟨Z1578,Z4936,Z1578,Z1578⟩,⟨(R u107 Z2275 107),Z5735,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3099,Z7041,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z3176 62),Z7122,(R u65 Z24 65)⟩,⟨Z997,(R Z4020 u8 8),Z7841,Z997⟩,⟨Z1611,Z4963,Z1611,Z1611⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3325,Z7448,Z189⟩,⟨Z1110,Z4324,Z1110,Z1110⟩,⟨(R u107 Z1828 107),Z5248,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z6492,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3578,(R Z7600 u94 94),(R u65 Z440 65)⟩,⟨(R Z1279 u26 26),Z4652,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1991 u70 70),Z5375,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6820 u94 94),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u109 Z664 109),Z3773,(R Z7740 u94 94),(R u109 Z664 109)⟩,⟨Z1448,(R Z4849 u8 8),Z1448,Z1448⟩,⟨Z2204,Z5654,Z2204,Z2204⟩,⟨(R u90 Z2976 90),(R Z6961 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3242,Z7169,(R u1 Z43 1)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,⟨Z1636,Z5009,Z1636,Z1636⟩,⟨(R u109 Z2360 109),Z5804,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3384,Z7474,(R Z244 u70 70)⟩,⟨(R u87 Z1175 87),Z4476,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1869,Z5268,Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z6600 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3619,Z7648,(R u90 Z501 90)⟩,⟨(R u90 Z1349 90),(R Z4740 u8 8),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2032,Z5405,Z2032,Z2032⟩,⟨(R u56 Z2795 56),(R Z6850 u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z776,Z3847,Z7765,Z776⟩,⟨Z1471,(R Z4870 u8 8),Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z5677,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),(R Z6981 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3270,Z7282,(R u65 Z116 65)⟩,⟨Z1037,Z4102,Z1037,Z1037⟩,⟨(R (R Z1677 u80 80) u94 94),Z5030,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2484 u80 80),Z5840,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z326 u23 23),Z3463,Z7507,(R Z326 u23 23)⟩,⟨(R u87 Z1191 87),Z4552,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1888,Z5291,Z1888,Z1888⟩,⟨(R u56 Z2640 56),(R Z6730 u70 70),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3674,Z7669,(R u107 Z558 107)⟩,⟨Z1391,(R Z4777 u8 8),Z1391,Z1391⟩,⟨(R u56 Z2066 56),Z5456,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2848 56),Z6877,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z906,Z3879,(R Z7788 u94 94),Z906⟩,⟨(R Z1515 u94 94),(R Z4897 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),Z5712,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3077,(R Z7018 u70 70),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3297,(R Z7414 u94 94),(R Z166 u8 8)⟩,⟨Z1093,Z4224,Z1093,Z1093⟩,⟨Z1768,Z5199,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z6056 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3521,Z7557,(R u87 Z346 87)⟩,⟨(R u87 Z1228 87),Z4594,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1953,Z5320,Z1953,Z1953⟩,⟨(R Z2680 u120 120),Z6787,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),Z3722,Z7686,(R Z613 u80 80)⟩,⟨Z1423,(R Z4802 u8 8),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5480,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2866 56),(R Z6934 u70 70),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u87 Z968 87),(R Z3983 u8 8),Z7819,(R u87 Z968 87)⟩,⟨Z1585,Z4942,Z1585,Z1585⟩,⟨Z2294,Z5744,Z2294,Z2294⟩,⟨Z3103,Z7075,Z3103,Z3103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 Z3181 62),(R Z7141 u94 94),(R u65 Z28 65)⟩,⟨Z1001,(R Z4028 u8 8),Z7845,Z1001⟩,⟨(R u87 Z1615 87),Z4993,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2327 109),Z5782,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3341,(R Z7453 u94 94),Z193⟩,⟨Z1114,Z4332,Z1114,Z1114⟩,⟨Z1840,Z5252,Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z6553,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z463,Z3589,Z7608,Z463⟩,⟨(R u90 Z1286 90),Z4674,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z1995 u70 70),Z5382,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2750 56),Z6825,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z3797,Z7749,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1452 90),(R Z4854 u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2212 43),Z5662,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2988 90),(R Z6966 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3252,Z7217,(R u65 Z64 65)⟩,⟨Z1025,Z4080,Z1025,Z1025⟩,⟨(R u16 Z1641 16),Z5014,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5815,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3412,Z7479,(R Z270 u8 8)⟩,⟨(R u87 Z1179 87),Z4488,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1876,Z5272,Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z6677,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3635,(R Z7653 u94 94),(R u90 Z505 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4744 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2047,Z5416,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R Z6854 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u16 Z796 16),Z3860,(R Z7772 u94 94),(R u16 Z796 16)⟩,⟨Z1477,(R Z4876 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z5686,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),(R Z6999 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3274,Z7398,(R u65 Z126 65)⟩,⟨Z1041,Z4192,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5036,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z5854,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3491,(R Z7522 u94 94),Z331⟩,⟨(R u87 Z1195 87),Z4560,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z1898 45),Z5297,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2648,Z6742,Z2648,Z2648⟩⟩,⟨⟨(R u16 Z576 16),Z3682,Z7673,(R u16 Z576 16)⟩,⟨Z1407,(R Z4783 u8 8),Z1407,Z1407⟩,⟨Z2080,Z5464,Z2080,Z2080⟩,⟨(R u56 Z2852 56),Z6882,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z921,Z3883,(R Z7792 u94 94),Z921⟩,⟨(R u62 Z1523 62),Z4926,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 Z2251 43),Z5719,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3089,(R Z7027 u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z174,(R (R Z3312 u120 120) u126 126),Z7419,Z174⟩,⟨Z1098,Z4244,Z1098,Z1098⟩,⟨Z1779,Z5207,Z1779,Z1779⟩,⟨(R u113 Z2515 113),Z6229,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3533,(R Z7569 u94 94),Z389⟩,⟨(R u87 Z1233 87),Z4604,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1962,Z5326,Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6792,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3739,(R Z7704 u94 94),(R Z617 u80 80)⟩,⟨Z1433,(R Z4806 u8 8),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5485,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R Z6939 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z979 87),(R Z3991 u8 8),Z7825,(R u87 Z979 87)⟩,⟨Z1599,Z4946,Z1599,Z1599⟩,⟨(R u45 Z2306 45),Z5755,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7081,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41726 ok41726)
