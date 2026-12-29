import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28686 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17480959458328) (lf 8317828309491754) (lf 3589)) (node (lf 12804953031818) (lf 16515789248540) (lf 12804953031818) (lf 12804953031818)) (node (lf 15192072781) (lf 17486992433198) (lf 15192072781) (lf 15192072781)) (node (lf 29678185) (lf 8314800089090056) (lf 29678185) (lf 29678185))) (node (node (lf 52769417) (lf 26220194862) (lf 52769417) (lf 52769417)) (node (lf 16655124874386) (lf 17063668112414) (lf 16655124874386) (lf 16655124874386)) (node (lf 65385173) (lf 8950598866604086) (lf 65385173) (lf 65385173)) (node (lf 128755) (lf 14312462643212) (lf 128755) (lf 128755))) (node (node (lf 77335) (lf 17068653080640) (lf 77335) (lf 77335)) (node (lf 8740695583) (lf 34135407656) (lf 8740695583) (lf 8740695583)) (node (lf 120551) (lf 8458844703336520) (lf 120551) (lf 120551)) (node (lf 217375) (lf 12941315307556) (lf 217375) (lf 217375))) (node (node (lf 59064991) (lf 24467500056) (lf 59064991) (lf 59064991)) (node (lf 54365831) (lf 14591636576300) (lf 54365831) (lf 54365831)) (node (lf 32407655081) (lf 28363538470) (lf 32407655081) (lf 32407655081)) (node (lf 210263) (lf 6696735035905060) (lf 210263) (lf 210263)))) (node (node (node (lf 99979) (lf 30115938332) (lf 14318905096248) (lf 99979)) (node (lf 10562741395018764) (lf 55617564) (lf 10562741395018764) (lf 10562741395018764)) (node (lf 109267) (lf 30113579066) (lf 109267) (lf 109267)) (node (lf 64349875) (lf 8316999112361992) (lf 64349875) (lf 64349875))) (node (node (lf 7118946179815563) (lf 51211318) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8739122729) (lf 8738252460682270) (lf 8739122729) (lf 8739122729)) (node (lf 114397) (lf 7895068232945722) (lf 114397) (lf 114397)) (node (lf 33616410812) (lf 12940773718030) (lf 33616410812) (lf 33616410812))) (node (node (lf 7656974857) (lf 15421659725908) (lf 7656974857) (lf 7656974857)) (node (lf 25954186911) (lf 8950596987555880) (lf 25954186911) (lf 25954186911)) (node (lf 30726757) (lf 8459670142369870) (lf 30726757) (lf 30726757)) (node (lf 208171) (lf 16789874468902) (lf 208171) (lf 208171))) (node (node (lf 10276865685341188) (lf 13214560583704) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 31329723081) (lf 8953346303516716) (lf 31329723081) (lf 31329723081)) (node (lf 62248619) (lf 15349987703844) (lf 62248619) (lf 62248619)) (node (lf 220075) (lf 8316453114640420) (lf 220075) (lf 220075)))) (node (node (node (lf 39131781) (lf 17063668106782) (lf 8390123615475772) (lf 39131781)) (node (lf 8468059687) (lf 26863505436) (lf 8468059687) (lf 8468059687)) (node (lf 45591) (lf 34143796296) (lf 45591) (lf 45591)) (node (lf 31780407) (lf 12940773193740) (lf 31780407) (lf 31780407))) (node (node (lf 73357) (lf 65111672) (lf 73357) (lf 73357)) (node (lf 16525325867) (lf 8950595645378590) (lf 16525325867) (lf 16525325867)) (node (lf 25475661) (lf 8953897938382906) (lf 25475661) (lf 25475661)) (node (lf 33350209) (lf 8316450161850382) (lf 33350209) (lf 33350209))) (node (node (lf 7616011) (lf 14588952197144) (lf 7616011) (lf 7616011)) (node (lf 17071673) (lf 17065547160620) (lf 17071673) (lf 17071673)) (node (lf 29151847) (lf 14522662278152) (lf 29151847) (lf 29151847)) (node (lf 219457) (lf 27959271480) (lf 219457) (lf 219457))) (node (node (lf 5299825683971458054) (lf 8740313239693336) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14651005509) (lf 24984450094) (lf 14651005509) (lf 14651005509)) (node (lf 63298221) (lf 16246161070122) (lf 63298221) (lf 63298221)) (node (lf 199029) (lf 15965226037286) (lf 199029) (lf 199029)))) (node (node (node (lf 70153) (lf 16518890971176) (lf 70153) (lf 70153)) (node (lf 123565) (lf 17486992433180) (lf 123565) (lf 123565)) (node (lf 102039) (lf 33344778336) (lf 102039) (lf 102039)) (node (lf 31779433) (lf 8385169370662924) (lf 31779433) (lf 31779433))) (node (node (lf 13380115) (lf 13426116558906) (lf 13380115) (lf 13380115)) (node (lf 96829) (lf 8953894180286494) (lf 96829) (lf 96829)) (node (lf 115297) (lf 8951424842508352) (lf 115297) (lf 115297)) (node (lf 198925) (lf 7329639273875476) (lf 198925) (lf 198925))) (node (node (lf 10069194215795726) (lf 11840163174424) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5840188786643076100) (lf 8949360573836332) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16270021193) (lf 14527763619852) (lf 16270021193) (lf 16270021193)) (node (lf 212301) (lf 15970877886544) (lf 212301) (lf 212301))) (node (node (lf 14107824649) (lf 12804386476060) (lf 14107824649) (lf 14107824649)) (node (lf 32132404879) (lf 17481623703598) (lf 32132404879) (lf 32132404879)) (node (lf 34288819919) (lf 11014210853896) (lf 34288819919) (lf 34288819919)) (node (lf 13421544225816) (lf 13079533875242) (lf 13421544225816) (lf 13421544225816))))) (node (node (node (node (lf 4650039322884967428) (lf 26217568284) (lf 13492926050354) (lf 4650039322884967428)) (node (lf 16105366963338) (lf 25786604572) (lf 16105366963338) (lf 16105366963338)) (node (lf 30253883081) (lf 26891292726) (lf 30253883081) (lf 30253883081)) (node (lf 12955629021876304) (lf 6907837511914504) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 3938827) (lf 26222821422) (lf 3938827) (lf 3938827)) (node (lf 7664854567) (lf 26885001246) (lf 7664854567) (lf 7664854567)) (node (lf 59093657) (lf 8739904949361718) (lf 59093657) (lf 59093657)) (node (lf 66975467) (lf 7331287467587596) (lf 66975467) (lf 66975467))) (node (node (lf 14433815) (lf 14183106911304) (lf 14433815) (lf 14433815)) (node (lf 17062723103) (lf 8457053701960744) (lf 17062723103) (lf 17062723103)) (node (lf 124651) (lf 8952250549977160) (lf 124651) (lf 124651)) (node (lf 199973) (lf 15964972306468) (lf 199973) (lf 199973))) (node (node (lf 30249665177) (lf 39884824) (lf 30249665177) (lf 30249665177)) (node (lf 14114132549) (lf 17477865609260) (lf 14114132549) (lf 14114132549)) (node (lf 8460291869348008) (lf 28369305660) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 218455) (lf 8315216164049956) (lf 218455) (lf 218455)))) (node (node (node (lf 68101) (lf 26213899294) (lf 8175856285416508) (lf 68101)) (node (lf 62216875) (lf 66649116) (lf 62216875) (lf 62216875)) (node (lf 109141) (lf 26893914176) (lf 109141) (lf 109141)) (node (lf 125557) (lf 5780013988191244) (lf 125557) (lf 125557))) (node (node (lf 9434640312965636) (lf 51216448) (lf 9434640312965636) (lf 9434640312965636)) (node (lf 16255315497) (lf 7471889933956126) (lf 16255315497) (lf 16255315497)) (node (lf 113307) (lf 16517668313146) (lf 113307) (lf 113307)) (node (lf 33353279) (lf 8314800894396430) (lf 33353279) (lf 33353279))) (node (node (lf 9857679021583368) (lf 17483252431956) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 34276212383) (lf 8458428091505704) (lf 34276212383) (lf 34276212383)) (node (lf 30722597) (lf 8953900622737486) (lf 30722597) (lf 30722597)) (node (lf 197939) (lf 13079559568426) (lf 197939) (lf 197939))) (node (node (lf 30780246661) (lf 8950045084254232) (lf 30780246661) (lf 30780246661)) (node (lf 8177644761352328) (lf 50364462) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 16247770109988) (lf 65918635) (lf 65918635)) (node (lf 199017) (lf 8317827504185380) (lf 199017) (lf 199017)))) (node (node (node (lf 51718789) (lf 17476666063902) (lf 51718789) (lf 51718789)) (node (lf 14914706987) (lf 27669338140) (lf 14914706987) (lf 14914706987)) (node (lf 111315) (lf 65073228) (lf 111315) (lf 111315)) (node (lf 66974455) (lf 15964430192652) (lf 66974455) (lf 66974455))) (node (node (lf 82575) (lf 13426115510326) (lf 82575) (lf 82575)) (node (lf 25685227179) (lf 17475986561054) (lf 25685227179) (lf 25685227179)) (node (lf 24418845) (lf 14182002497600) (lf 24418845) (lf 24418845)) (node (lf 31769153) (lf 11703824700436) (lf 31769153) (lf 31769153))) (node (node (lf 41760395) (lf 17475181230104) (lf 41760395) (lf 41760395)) (node (lf 25954187937) (lf 26888671276) (lf 25954187937) (lf 25954187937)) (node (lf 27037223) (lf 16383591111688) (lf 27037223) (lf 27037223)) (node (lf 200005) (lf 13494292351036) (lf 200005) (lf 200005))) (node (node (lf 8104935117636742) (lf 8952244107526168) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5984586550283113540) (lf 17067426214958) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17075330639) (lf 16246165788732) (lf 17075330639) (lf 17075330639)) (node (lf 213369) (lf 7331290957248550) (lf 213369) (lf 213369)))) (node (node (node (lf 9293627404848132) (lf 17480963652648) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 123585) (lf 8455815409192990) (lf 123585) (lf 123585)) (node (lf 25473621) (lf 34156379256) (lf 25473621) (lf 25473621)) (node (lf 6777679273082794040) (lf 6274519346467852) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 47000211) (lf 14594750326842) (lf 47000211) (lf 47000211)) (node (lf 8740166173) (lf 13216704912424) (lf 8740166173) (lf 8740166173)) (node (lf 7931769028452512) (lf 8742242753765440) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 211225) (lf 12939141607444) (lf 211225) (lf 211225))) (node (node (lf 5155429569463331854) (lf 7259820821862424) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 15696547384002) (lf 7471891813004332) (lf 15696547384002) (lf 15696547384002)) (node (lf 6489413298765219880) (lf 16385202773004) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 210255) (lf 16386415975528) (lf 210255) (lf 210255))) (node (node (lf 44387977) (lf 14178781253660) (lf 44387977) (lf 44387977)) (node (lf 8389164252632206) (lf 14596199980078) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17487022118118) (lf 11703821554696) (lf 17487022118118) (lf 17487022118118)) (node (lf 26212326424) (lf 6909079025907754) (lf 26212326424) (lf 26212326424))))) (node (node (node (node (lf 83589) (lf 24470383644) (lf 8175717504284722) (lf 83589)) (node (lf 14641550885) (lf 33317477404) (lf 14641550885) (lf 14641550885)) (node (lf 59089615) (lf 32260022326) (lf 59089615) (lf 59089615)) (node (lf 32409244369) (lf 12937530994696) (lf 32409244369) (lf 32409244369))) (node (node (lf 40704651) (lf 30115938350) (lf 40704651) (lf 40704651)) (node (lf 5588619149531696150) (lf 30106239006) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 47691) (lf 8741141899952182) (lf 47691) (lf 47691)) (node (lf 65919677) (lf 8316587332369420) (lf 65919677) (lf 65919677))) (node (node (lf 48050839) (lf 17069324955720) (lf 48050839) (lf 48050839)) (node (lf 8471207455) (lf 7472303592996904) (lf 8471207455) (lf 8471207455)) (node (lf 124579) (lf 16520352668748) (lf 124579) (lf 124579)) (node (lf 208165) (lf 11704633152550) (lf 208165) (lf 208165))) (node (node (lf 20003) (lf 32252157976) (lf 20003) (lf 20003)) (node (lf 5912387943877872708) (lf 8951009841290284) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29153899) (lf 31197053032) (lf 29153899) (lf 29153899)) (node (lf 215387) (lf 8175028430464036) (lf 215387) (lf 215387)))) (node (node (node (lf 18092549) (lf 13425303909406) (lf 8317006091683900) (lf 18092549)) (node (lf 49633957) (lf 13769684058140) (lf 49633957) (lf 49633957)) (node (lf 6128983214411523092) (lf 30115151936) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64349909) (lf 11015017211916) (lf 64349909) (lf 64349909))) (node (node (lf 10615537167) (lf 55674452) (lf 10615537167) (lf 10615537167)) (node (lf 16257413657) (lf 8949633572697118) (lf 16257413657) (lf 16257413657)) (node (lf 128723) (lf 7895892866672698) (lf 128723) (lf 128723)) (node (lf 17557085600958) (lf 12251140482062) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7610840062175368) (lf 17074693664880) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 34275683999) (lf 8741140020903976) (lf 34275683999) (lf 34275683999)) (node (lf 61196997) (lf 8742245438120020) (lf 61196997) (lf 61196997)) (node (lf 210235) (lf 16240655521834) (lf 210235) (lf 210235))) (node (node (lf 15690632610948) (lf 15413589088280) (lf 15690632610948) (lf 15690632610948)) (node (lf 20748875) (lf 58769454) (lf 20748875) (lf 20748875)) (node (lf 15195216429) (lf 14523744937002) (lf 15195216429) (lf 15195216429)) (node (lf 200045) (lf 6696735304340518) (lf 200045) (lf 200045)))) (node (node (node (lf 10231303) (lf 44123688) (lf 10231303) (lf 10231303)) (node (lf 14910508559) (lf 33317492764) (lf 14910508559) (lf 14910508559)) (node (lf 111255) (lf 32266313806) (lf 111255) (lf 111255)) (node (lf 64874167) (lf 6274107029604364) (lf 64874167) (lf 64874167))) (node (node (lf 82573) (lf 15419383005238) (lf 82573) (lf 82573)) (node (lf 25684694683) (lf 8458839066191902) (lf 25684694683) (lf 25684694683)) (node (lf 49759) (lf 17480549963840) (lf 49759) (lf 49759)) (node (lf 208131) (lf 13078214245396) (lf 208131) (lf 208131))) (node (node (lf 12803069781130) (lf 10878098357272) (lf 12803069781130) (lf 12803069781130)) (node (lf 35395) (lf 30109909036) (lf 35395) (lf 35395)) (node (lf 61197991) (lf 15346491738124) (lf 61197991) (lf 61197991)) (node (lf 209221) (lf 16380510395452) (lf 209221) (lf 209221))) (node (node (lf 5513169417) (lf 11566088993820) (lf 5513169417) (lf 5513169417)) (node (lf 10892383815) (lf 14594320924718) (lf 10892383815) (lf 10892383815)) (node (lf 17074802223) (lf 16247776925758) (lf 17074802223) (lf 17074802223)) (node (lf 213919) (lf 8317827772620838) (lf 213919) (lf 213919)))) (node (node (node (lf 40178311) (lf 14591657289772) (lf 40178311) (lf 40178311)) (node (lf 10774259678340642) (lf 7470927861274654) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 25473609) (lf 7471893155181622) (lf 25473609) (lf 25473609)) (node (lf 33484826840) (lf 7330050516997132) (lf 33484826840) (lf 33484826840))) (node (node (lf 11416121877) (lf 17480968371258) (lf 11416121877) (lf 11416121877)) (node (lf 50690733) (lf 17477328722984) (lf 50690733) (lf 50690733)) (node (lf 52837) (lf 15420031539272) (lf 52837) (lf 52837)) (node (lf 211229) (lf 8316450967156756) (lf 211229) (lf 211229))) (node (node (lf 7824008820896918) (lf 8737564460603416) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 15696546595972) (lf 13767000756268) (lf 15696546595972) (lf 15696546595972)) (node (lf 6489413298764681256) (lf 28361959444) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 221519) (lf 5992772710976548) (lf 221519) (lf 221519))) (node (node (lf 61166245) (lf 17065010286620) (lf 61166245) (lf 61166245)) (node (lf 10892384841) (lf 17482429013038) (lf 10892384841) (lf 10892384841)) (node (lf 17486886587598) (lf 14315161690120) (lf 17486886587598) (lf 17486886587598)) (node (lf 13425302336536) (lf 8386822664648746) (lf 13425302336536) (lf 13425302336536))))) (node (node (node (node (lf 83591) (lf 26894700572) (lf 8319478650687538) (lf 83591)) (node (lf 8199096845) (lf 50364444) (lf 8199096845) (lf 8199096845)) (node (lf 63283913) (lf 26892341306) (lf 63283913) (lf 63283913)) (node (lf 63298257) (lf 8175711867140104) (lf 63298257) (lf 63298257))) (node (node (lf 44899979) (lf 33337176110) (lf 44899979) (lf 44899979)) (node (lf 16930540709030) (lf 6556821374921758) (lf 16930540709030) (lf 16930540709030)) (node (lf 63051) (lf 7894518477127738) (lf 63051) (lf 63051)) (node (lf 62241469) (lf 8319473550413836) (lf 62241469) (lf 62241469))) (node (node (lf 48053911) (lf 32263430220) (lf 48053911) (lf 48053911)) (node (lf 17062194735) (lf 8950047231737896) (lf 17062194735) (lf 17062194735)) (node (lf 28627557) (lf 7895895551027278) (lf 28627557) (lf 28627557)) (node (lf 208167) (lf 13079022697510) (lf 208167) (lf 208167))) (node (node (lf 85667) (lf 7893826718952472) (lf 85667) (lf 85667)) (node (lf 31327621831) (lf 8951422158153772) (lf 31327621831) (lf 31327621831)) (node (lf 28087851) (lf 32804520052) (lf 28087851) (lf 28087851)) (node (lf 213345) (lf 6697971986495524) (lf 213345) (lf 213345)))) (node (node (node (lf 37032581) (lf 14594742986782) (lf 8388199470112828) (lf 37032581)) (node (lf 62216845) (lf 15418957791260) (lf 62216845) (lf 62216845)) (node (lf 8600134121530516) (lf 28506630216) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64342741) (lf 11291505739788) (lf 64342741) (lf 64342741))) (node (node (lf 41754247) (lf 58820192) (lf 41754247) (lf 41754247)) (node (lf 8471737907) (lf 8950045889560606) (lf 8471737907) (lf 8471737907)) (node (lf 128667) (lf 8741142436823098) (lf 128667) (lf 128667)) (node (lf 33354353) (lf 15962004811790) (lf 33354353) (lf 33354353))) (node (node (lf 14864921995400) (lf 11840162641944) (lf 14864921995400) (lf 14864921995400)) (node (lf 17480567057566) (lf 8953895522463784) (lf 17480567057566) (lf 17480567057566)) (node (lf 62245541) (lf 8953353282838624) (lf 62245541) (lf 62245541)) (node (lf 209815) (lf 15966851354674) (lf 209815) (lf 209815))) (node (node (lf 13838868007) (lf 7895475986406424) (lf 13838868007) (lf 13838868007)) (node (lf 10891859525) (lf 12806265531438) (lf 10891859525) (lf 10891859525)) (node (lf 12814616116631596) (lf 14525355555882) (lf 12814616116631596) (lf 12814616116631596)) (node (lf 209263) (lf 8175028698899494) (lf 209263) (lf 209263)))) (node (node (node (lf 43851399) (lf 13770111881256) (lf 43851399) (lf 43851399)) (node (lf 88745) (lf 16522768597020) (lf 88745) (lf 88745)) (node (lf 114375) (lf 32267886676) (lf 114375) (lf 114375)) (node (lf 8953906156129462) (lf 6907425731921932) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 107145) (lf 17068650459190) (lf 107145) (lf 107145)) (node (lf 8809175004832922) (lf 8741138678726686) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 115423) (lf 8951012525644864) (lf 115423) (lf 115423)) (node (lf 200969) (lf 16376749153300) (lf 200969) (lf 200969))) (node (node (lf 9998691925767188) (lf 8947708622027800) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 104131) (lf 7049404466883628) (lf 104131) (lf 104131)) (node (lf 64868007) (lf 15349712975884) (lf 64868007) (lf 64868007)) (node (lf 214345) (lf 15969267273796) (lf 214345) (lf 214345))) (node (node (lf 14103629321) (lf 21226339356) (lf 14103629321) (lf 14103629321)) (node (lf 6020121941324106766) (lf 17480549957678) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819947) (lf 11013942417416) (lf 34288819947) (lf 34288819947)) (node (lf 215423) (lf 8175029235770410) (lf 215423) (lf 215423)))) (node (node (node (lf 44372613) (lf 16518892019756) (lf 44372613) (lf 44372613)) (node (lf 32662972051) (lf 41442334) (lf 32662972051) (lf 32662972051)) (node (lf 23368217) (lf 13218587115574) (lf 23368217) (lf 23368217)) (node (lf 128635) (lf 6626912825795596) (lf 128635) (lf 128635))) (node (node (lf 14588969297028) (lf 14594751899712) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740697647) (lf 44079144) (lf 8740697647) (lf 8740697647)) (node (lf 120549) (lf 7473269960645704) (lf 120549) (lf 120549)) (node (lf 220445) (lf 11429486808100) (lf 220445) (lf 220445))) (node (node (lf 42286745) (lf 15413589072920) (lf 42286745) (lf 42286745)) (node (lf 54366919) (lf 8458016311513132) (lf 54366919) (lf 54366919)) (node (lf 33483510501) (lf 14522665423892) (lf 33483510501) (lf 33483510501)) (node (lf 212309) (lf 8385310030842916) (lf 212309) (lf 212309))) (node (node (lf 7931189803) (lf 23105394716) (lf 7931189803) (lf 7931189803)) (node (lf 15187877449) (lf 16522768597038) (lf 15187877449) (lf 15187877449)) (node (lf 15195757137) (lf 16789062871048) (lf 15195757137) (lf 15195757137)) (node (lf 14594741413912) (lf 7331841249937450) (lf 14594741413912) (lf 14594741413912)))))) (node (node (node (node (node (lf 5639) (lf 26213891100) (lf 8319477576945706) (lf 5639)) (node (lf 16105367230114) (lf 17065547159580) (lf 16105367230114) (lf 16105367230114)) (node (lf 15192072777) (lf 17488066179118) (lf 15192072777) (lf 15192072777)) (node (lf 15195230801) (lf 6626087655197704) (lf 15195230801) (lf 15195230801))) (node (node (lf 52777609) (lf 25007256622) (lf 52777609) (lf 52777609)) (node (lf 8527424342803602) (lf 24469072926) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 56994457) (lf 15417615620150) (lf 56994457) (lf 56994457)) (node (lf 128747) (lf 16236615331852) (lf 128747) (lf 128747))) (node (node (lf 6565395) (lf 17480969944128) (lf 6565395) (lf 6565395)) (node (lf 17062723127) (lf 7893828866436136) (lf 17062723127) (lf 17062723127)) (node (lf 124647) (lf 8740319682144328) (lf 124647) (lf 124647)) (node (lf 218399) (lf 13078754262052) (lf 218399) (lf 218399))) (node (node (lf 30249665183) (lf 25004373016) (lf 30249665183) (lf 30249665183)) (node (lf 8106588688450694) (lf 15416273442860) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481396905) (lf 28364587050) (lf 33481396905) (lf 33481396905)) (node (lf 213335) (lf 6907841270010916) (lf 213335) (lf 213335)))) (node (node (node (lf 83603) (lf 32263430172) (lf 15968178829368) (lf 83603)) (node (lf 45438629) (lf 58769436) (lf 45438629) (lf 45438629)) (node (lf 108227) (lf 32261070906) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 8319473013542920) (lf 64874163) (lf 64874163))) (node (node (lf 72205) (lf 48842298) (lf 72205) (lf 72205)) (node (lf 8739122713) (lf 8949358694788126) (lf 8739122713) (lf 8739122713)) (node (lf 113363) (lf 8458018190561338) (lf 113363) (lf 113363)) (node (lf 17212680288444) (lf 13078212672526) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 9855475836790792) (lf 15421668114516) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 34276212411) (lf 15415736571944) (lf 34276212411) (lf 34276212411)) (node (lf 28625477) (lf 8952251355283534) (lf 28625477) (lf 28625477)) (node (lf 211245) (lf 12254925841450) (lf 211245) (lf 211245))) (node (node (lf 10280714513697314) (lf 7472301445513240) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8177645701663940) (lf 8953896059334700) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 14527769911332) (lf 65920747) (lf 65920747)) (node (lf 221537) (lf 8386821859342372) (lf 221537) (lf 221537)))) (node (node (node (lf 43326085) (lf 17064349200414) (lf 8317831799152708) (lf 43326085)) (node (lf 6319525391) (lf 16519547359260) (lf 6319525391) (lf 6319525391)) (node (lf 36375) (lf 55617612) (lf 36375) (lf 36375)) (node (lf 33353319) (lf 13078212148236) (lf 33353319) (lf 33353319))) (node (node (lf 54861453) (lf 66668158) (lf 54861453) (lf 54861453)) (node (lf 5660817894048293914) (lf 15414394394654) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25475613) (lf 13769685110848) (lf 25475613) (lf 25475613)) (node (lf 33342017) (lf 8386818906552334) (lf 33342017) (lf 33342017))) (node (node (lf 15481371) (lf 15413589063704) (lf 15481371) (lf 15481371)) (node (lf 17070649) (lf 24472742956) (lf 17070649) (lf 17070649)) (node (lf 27577895) (lf 14525078206472) (lf 27577895) (lf 27577895)) (node (lf 220481) (lf 31180509240) (lf 220481) (lf 220481))) (node (node (lf 12529537205382) (lf 8951419473799192) (lf 12529537205382) (lf 12529537205382)) (node (lf 10891856397) (lf 14593515615278) (lf 10891856397) (lf 10891856397)) (node (lf 62245549) (lf 16383600024618) (lf 62245549) (lf 62245549)) (node (lf 200053) (lf 16240104992806) (lf 200053) (lf 200053)))) (node (node (node (lf 9808654857) (lf 17065021599784) (lf 9808654857) (lf 9808654857)) (node (lf 98985) (lf 17488066179100) (lf 98985) (lf 98985)) (node (lf 126615) (lf 34150087776) (lf 126615) (lf 126615)) (node (lf 31779385) (lf 11426238319628) (lf 31779385) (lf 31779385))) (node (node (lf 13383187) (lf 13770116599866) (lf 13383187) (lf 13383187)) (node (lf 8740173357) (lf 23129511976) (lf 8740173357) (lf 8740173357)) (node (lf 12391577405141072) (lf 8459668263321664) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 203021) (lf 6626089265810452) (lf 203021) (lf 203021))) (node (node (lf 10069198377858070) (lf 23125317656) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5840189336398889988) (lf 7049679344792620) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16270021161) (lf 15352397340684) (lf 16270021161) (lf 16270021161)) (node (lf 215373) (lf 16245755795536) (lf 215373) (lf 215373))) (node (node (lf 44388005) (lf 13216704909340) (lf 44388005) (lf 44388005)) (node (lf 32132402831) (lf 32241653806) (lf 32132402831) (lf 32132402831)) (node (lf 34288293583) (lf 6624438387743752) (lf 34288293583) (lf 34288293583)) (node (lf 13422886408216) (lf 15965762908202) (lf 13422886408216) (lf 13422886408216))))) (node (node (node (node (lf 69253) (lf 51141660) (lf 15966836650034) (lf 69253)) (node (lf 88621) (lf 26862443548) (lf 88621) (lf 88621)) (node (lf 32401366729) (lf 47749174) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 7330049980126216) (lf 32409246441) (lf 32409246441))) (node (node (lf 11278859) (lf 26894700590) (lf 11278859) (lf 11278859)) (node (lf 8470687271) (lf 41457694) (lf 8470687271) (lf 8470687271)) (node (lf 65385161) (lf 7895892329801782) (lf 65385161) (lf 65385161)) (node (lf 66975419) (lf 8175712404011020) (lf 66975419) (lf 66975419))) (node (node (lf 40185491) (lf 14595423774792) (lf 40185491) (lf 40185491)) (node (lf 8471211567) (lf 7050091124785192) (lf 8471211567) (lf 8471211567)) (node (lf 120515) (lf 8953350061613128) (lf 120515) (lf 120515)) (node (lf 202021) (lf 16239850215460) (lf 202021) (lf 202021))) (node (node (lf 59081377) (lf 27688737816) (lf 59081377) (lf 59081377)) (node (lf 10890807817) (lf 7473266202549292) (lf 10890807817) (lf 10890807817)) (node (lf 8741766846058664) (lf 28371402820) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 221527) (lf 8385584908751908) (lf 221527) (lf 221527)))) (node (node (node (lf 3412485) (lf 51199006) (lf 8316593774820412) (lf 3412485)) (node (lf 23264578189) (lf 13219120837660) (lf 23264578189) (lf 23264578189)) (node (lf 15725791765) (lf 50370624) (lf 15725791765) (lf 15725791765)) (node (lf 25579782202468) (lf 5991120222297100) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 45423237) (lf 99916) (lf 45423237) (lf 45423237)) (node (lf 16255315481) (lf 7894102402167838) (lf 16255315481) (lf 16255315481)) (node (lf 114387) (lf 17479744657466) (lf 114387) (lf 114387)) (node (lf 33349183) (lf 6626088460504078) (lf 33349183) (lf 33349183))) (node (node (lf 9857679021582344) (lf 16522790363232) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 25684700831) (lf 8951009304419368) (lf 25684700831) (lf 25684700831)) (node (lf 26511909) (lf 8459670947676244) (lf 26511909) (lf 26511909)) (node (lf 210231) (lf 13491876431914) (lf 210231) (lf 210231))) (node (node (lf 11842341913732) (lf 7472851201331224) (lf 11842341913732) (lf 11842341913732)) (node (lf 8177645701663880) (lf 52465710) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 16383598451748) (lf 61707947) (lf 61707947)) (node (lf 201065) (lf 8319476771639332) (lf 201065) (lf 201065)))) (node (node (node (lf 51726981) (lf 17480961031198) (lf 51726981) (lf 51726981)) (node (lf 14910510607) (lf 28476217372) (lf 14910510607) (lf 14910510607)) (node (lf 114393) (lf 66649164) (lf 114393) (lf 114393)) (node (lf 65400551) (lf 16239308101644) (lf 65400551) (lf 65400551))) (node (node (lf 54870671) (lf 13770115551286) (lf 54870671) (lf 54870671)) (node (lf 25685227163) (lf 7473264323501086) (lf 25685227163) (lf 25685227163)) (node (lf 59095765) (lf 15418957797440) (lf 59095765) (lf 59095765)) (node (lf 29672001) (lf 12253580518420) (lf 29672001) (lf 29672001))) (node (node (lf 49102491) (lf 6062590089247768) (lf 49102491) (lf 49102491)) (node (lf 50691745) (lf 45127724) (lf 50691745) (lf 50691745)) (node (lf 62771943) (lf 14519710525452) (lf 62771943) (lf 62771943)) (node (lf 202053) (lf 14318926078012) (lf 202053) (lf 202053))) (node (node (lf 15829951136902) (lf 8742237385056280) (lf 15829951136902) (lf 15829951136902)) (node (lf 5984022775292528652) (lf 13769684058158) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17075330607) (lf 16247776401468) (lf 17075330607) (lf 17075330607)) (node (lf 215971) (lf 8175715893671974) (lf 215971) (lf 215971)))) (node (node (node (lf 4758337233296296964) (lf 45172268) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32262674600) (lf 23126890526) (lf 32262674600) (lf 32262674600)) (node (lf 23374409) (lf 7049680686969910) (lf 23374409) (lf 23374409)) (node (lf 33484559065) (lf 11701116228620) (lf 33484559065) (lf 33484559065))) (node (node (lf 47001235) (lf 15419384053818) (lf 47001235) (lf 47001235)) (node (lf 21723960596508) (lf 15415736556584) (lf 21723960596508) (lf 21723960596508)) (node (lf 15491736383648) (lf 8953348987871296) (lf 15491736383648) (lf 15491736383648)) (node (lf 213273) (lf 13488899518484) (lf 213273) (lf 213273))) (node (node (lf 25677872791) (lf 7470927055968280) (lf 25677872791) (lf 25677872791)) (node (lf 14595424355460) (lf 7894104281216044) (lf 14595424355460) (lf 14595424355460)) (node (lf 6489131342348980264) (lf 16795909023756) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 213327) (lf 16798732839016) (lf 213327) (lf 213327))) (node (node (lf 61166247) (lf 14591099686940) (lf 61166247) (lf 61166247)) (node (lf 8389164252630158) (lf 15420836846638) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16524813913294) (lf 21510516744) (lf 16524813913294) (lf 16524813913294)) (node (lf 42807320) (lf 7331291494119466) (lf 42807320) (lf 42807320))))) (node (node (node (node (lf 99973) (lf 26220194844) (lf 8316454993688626) (lf 99973)) (node (lf 8199099917) (lf 34124356636) (lf 8199099917) (lf 8199099917)) (node (lf 63283919) (lf 33333768246) (lf 63283919) (lf 63283919)) (node (lf 63299305) (lf 15961199505416) (lf 63299305) (lf 63299305))) (node (node (lf 44898955) (lf 32255041582) (lf 44898955) (lf 44898955)) (node (lf 5588619561984085014) (lf 32253730846) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63069) (lf 8952248134058038) (lf 63069) (lf 63069)) (node (lf 64346845) (lf 7331837223405580) (lf 64346845) (lf 64346845))) (node (node (lf 41758355) (lf 17481641819208) (lf 41758355) (lf 41758355)) (node (lf 17062196783) (lf 7894516061208616) (lf 17062196783) (lf 17062196783)) (node (lf 100003) (lf 16522768597068) (lf 100003) (lf 100003)) (node (lf 197927) (lf 12254388970534) (lf 197927) (lf 197927))) (node (node (lf 22051) (lf 33325903896) (lf 22051) (lf 22051)) (node (lf 5911824443228325896) (lf 7895890987624492) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28628523) (lf 31730778220) (lf 28628523) (lf 28628523)) (node (lf 217435) (lf 8315765919867940) (lf 217435) (lf 217435)))) (node (node (node (lf 9705989) (lf 13426109218846) (lf 8387374836385852) (lf 9705989)) (node (lf 45435533) (lf 25789759516) (lf 45435533) (lf 45435533)) (node (lf 32939281045) (lf 32262643776) (lf 32939281045) (lf 32939281045)) (node (lf 65399525) (lf 6624851241478156) (lf 65399525) (lf 65399525))) (node (node (lf 9505146761122822) (lf 58769443) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 16255308313) (lf 13215365890078) (lf 16255308313) (lf 16255308313)) (node (lf 108187) (lf 8458842824288314) (lf 108187) (lf 108187)) (node (lf 17557083503806) (lf 6697281838933006) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 14864921996436) (lf 17487010528368) (lf 14864921996436) (lf 14864921996436)) (node (lf 13219823971486) (lf 8952246255009832) (lf 13219823971486) (lf 13219823971486)) (node (lf 61196965) (lf 8953351672225876) (lf 61196965) (lf 61196965)) (node (lf 212283) (lf 16790411339818) (lf 212283) (lf 212283))) (node (node (lf 15691169481860) (lf 16513104910360) (lf 15691169481860) (lf 15691169481860)) (node (lf 61710027) (lf 62971950) (lf 61710027) (lf 61710027)) (node (lf 12814822679300172) (lf 28364533802) (lf 12814822679300172) (lf 12814822679300172)) (node (lf 203117) (lf 8174478943081510) (lf 203117) (lf 203117)))) (node (node (node (lf 18632199) (lf 13424769657896) (lf 18632199) (lf 18632199)) (node (lf 14914706959) (lf 34124371996) (lf 14914706959) (lf 14914706959)) (node (lf 108231) (lf 33340059726) (lf 108231) (lf 108231)) (node (lf 66973415) (lf 11288799365132) (lf 66973415) (lf 66973415))) (node (node (lf 54870669) (lf 16517144830006) (lf 54870669) (lf 54870669)) (node (lf 33738815147) (lf 8740314044999710) (lf 33738815147) (lf 33738815147)) (node (lf 48719) (lf 7473268886903872) (lf 48719) (lf 48719)) (node (lf 209815) (lf 13490531108884) (lf 209815) (lf 209815))) (node (node (lf 8194894349) (lf 7469964983286808) (lf 8194894349) (lf 8194894349)) (node (lf 36419) (lf 32257400876) (lf 36419) (lf 36419)) (node (lf 64872167) (lf 14522663326732) (lf 64872167) (lf 64872167)) (node (lf 209223) (lf 16243339876414) (lf 209223) (lf 209223))) (node (node (lf 14103629349) (lf 11840967949340) (lf 14103629349) (lf 14103629349)) (node (lf 14919441995) (lf 15418957791278) (lf 14919441995) (lf 14919441995)) (node (lf 17074789935) (lf 14527778299972) (lf 17074789935) (lf 17074789935)) (node (lf 210303) (lf 12254898578474) (lf 210303) (lf 210303)))) (node (node (node (lf 44372615) (lf 14594746656812) (lf 44372615) (lf 44372615)) (node (lf 10774259140674578) (lf 7893140329486366) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 31769177) (lf 7894105623393334) (lf 31769177) (lf 31769177)) (node (lf 17144231350488) (lf 8174475453420556) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28628560531) (lf 13770118172736) (lf 28628560531) (lf 28628560531)) (node (lf 25819444396) (lf 25008567336) (lf 25819444396) (lf 25819444396)) (node (lf 58983) (lf 16519547361352) (lf 58983) (lf 58983)) (node (lf 212253) (lf 8176263233570836) (lf 212253) (lf 212253))) (node (node (lf 7824008820896910) (lf 8948670694709272) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 101959) (lf 7261747651579948) (lf 101959) (lf 101959)) (node (lf 33483510503) (lf 21513682452) (lf 33483510503) (lf 33483510503)) (node (lf 201041) (lf 11429459545124) (lf 201041) (lf 201041))) (node (node (lf 31317117577) (lf 17477328719900) (lf 31317117577) (lf 31317117577)) (node (lf 13040393805) (lf 16521157978158) (lf 13040393805) (lf 13040393805)) (node (lf 123505) (lf 15964429144072) (lf 123505) (lf 123505)) (node (lf 13426107645976) (lf 8175853869497386) (lf 13426107645976) (lf 13426107645976))))) (node (node (node (node (lf 99975) (lf 51157020) (lf 8600953629495346) (lf 99975)) (node (lf 14645746213) (lf 52465692) (lf 14645746213) (lf 14645746213)) (node (lf 63292113) (lf 48797754) (lf 63292113) (lf 63292113)) (node (lf 63296209) (lf 8316449356544008) (lf 63296209) (lf 63296209))) (node (node (lf 53288587) (lf 34134096942) (lf 53288587) (lf 53288587)) (node (lf 16930540709014) (lf 12528171117598) (lf 16930540709014) (lf 16930540709014)) (node (lf 38427) (lf 8457468434743354) (lf 38427) (lf 38427)) (node (lf 33618516188) (lf 11291506264078) (lf 33618516188) (lf 33618516188))) (node (node (lf 48049799) (lf 33337176140) (lf 48049799) (lf 48049799)) (node (lf 17062194719) (lf 13766463885352) (lf 17062194719) (lf 17062194719)) (node (lf 30724709) (lf 8458845508642894) (lf 30724709) (lf 30724709)) (node (lf 197931) (lf 13491339560998) (lf 197931) (lf 197931))) (node (node (lf 87715) (lf 7471889128649752) (lf 87715) (lf 87715)) (node (lf 31327621829) (lf 8741140557774892) (lf 31327621829) (lf 31327621829)) (node (lf 62773995) (lf 14522669618212) (lf 62773995) (lf 62773995)) (node (lf 215393) (lf 6909078220601380) (lf 215393) (lf 215393)))) (node (node (node (lf 39129733) (lf 15415081746462) (lf 8319479992864828) (lf 39129733)) (node (lf 25412586125) (lf 16518473613340) (lf 25412586125) (lf 25412586125)) (node (lf 8599858840176788) (lf 30117249096) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17075377129684) (lf 11428944694284) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 54337159) (lf 62998128) (lf 54337159) (lf 54337159)) (node (lf 8471737899) (lf 7472852006637598) (lf 8471737899) (lf 8471737899)) (node (lf 8811378329097370) (lf 8952248670928954) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33354337) (lf 6909075267811342) (lf 33354337) (lf 33354337))) (node (node (lf 79387) (lf 39860248) (lf 79387) (lf 79387)) (node (lf 17480431529118) (lf 45112364) (lf 17480431529118) (lf 17480431529118)) (node (lf 64342725) (lf 8953903038656608) (lf 64342725) (lf 64342725)) (node (lf 211265) (lf 16241729263666) (lf 211265) (lf 211265))) (node (node (lf 5298136284355380230) (lf 8458425944022040) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 10891859469) (lf 14592978742318) (lf 10891859469) (lf 10891859469)) (node (lf 63298283) (lf 14526160865322) (lf 63298283) (lf 63298283)) (node (lf 215409) (lf 12941557526566) (lf 215409) (lf 215409)))) (node (node (node (lf 43855495) (lf 15415754145832) (lf 43855495) (lf 43855495)) (node (lf 63265449) (lf 17072526508060) (lf 63265449) (lf 63265449)) (node (lf 126687) (lf 33341632596) (lf 126687) (lf 126687)) (node (lf 127609) (lf 7329638200133644) (lf 127609) (lf 127609))) (node (node (lf 107169) (lf 17479217511478) (lf 107169) (lf 107169)) (node (lf 8809175004828826) (lf 8952244912832542) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 114383) (lf 7895893671979072) (lf 114383) (lf 114383)) (node (lf 201993) (lf 16789066016788) (lf 201993) (lf 201993))) (node (node (lf 9998691925767180) (lf 22588444696) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 100933) (lf 7471616935095340) (lf 100933) (lf 100933)) (node (lf 60657319) (lf 14525347691532) (lf 60657319) (lf 60657319)) (node (lf 216393) (lf 16244145182788) (lf 216393) (lf 216393))) (node (node (lf 7661177353) (lf 14589757504540) (lf 7661177353) (lf 7661177353)) (node (lf 6020685853485732878) (lf 14595394670638) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409245391) (lf 6624300948789256) (lf 32409245391) (lf 32409245391)) (node (lf 217471) (lf 8315766725174314) (lf 217471) (lf 217471)))) (node (node (node (lf 52761221) (lf 17065558470700) (lf 52761221) (lf 52761221)) (node (lf 12806297306258) (lf 12528165346334) (lf 12806297306258) (lf 12806297306258)) (node (lf 31765017) (lf 8738942876680246) (lf 31765017) (lf 31765017)) (node (lf 33355371) (lf 8315762698642444) (lf 33355371) (lf 33355371))) (node (node (lf 28494080658) (lf 15419385626688) (lf 28494080658) (lf 28494080658)) (node (lf 8740697631) (lf 30108860456) (lf 8740697631) (lf 8740697631)) (node (lf 124645) (lf 7895482428857416) (lf 124645) (lf 124645)) (node (lf 210207) (lf 11704364717092) (lf 210207) (lf 210207))) (node (node (lf 25946308249) (lf 16513104895000) (lf 25946308249) (lf 25946308249)) (node (lf 60658375) (lf 8739491290320940) (lf 60658375) (lf 60658375)) (node (lf 32407669449) (lf 14525081352212) (lf 32407669449) (lf 32407669449)) (node (lf 214357) (lf 6274522567693348) (lf 214357) (lf 214357))) (node (node (lf 5372023466279846922) (lf 14179318126620) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 15192072783) (lf 17072526508078) (lf 15192072783) (lf 15192072783)) (node (lf 29679209) (lf 5992631513925640) (lf 29679209) (lf 29679209)) (node (lf 15419375140888) (lf 8176266186360874) (lf 15419375140888) (lf 15419375140888)))))) (node (node (node (node (node (lf 9735) (lf 22591328284) (lf 8389846321647658) (lf 9735)) (node (lf 16103487915146) (lf 17477865592860) (lf 16103487915146) (lf 16103487915146)) (node (lf 11829656495364168) (lf 25012237366) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 29678161) (lf 8385306272746504) (lf 29678161) (lf 29678161))) (node (node (lf 27022144137) (lf 26221245486) (lf 27022144137) (lf 27022144137)) (node (lf 93751) (lf 25005945886) (lf 93751) (lf 93751)) (node (lf 59093705) (lf 17479207786550) (lf 59093705) (lf 59093705)) (node (lf 128699) (lf 6697968765270028) (lf 128699) (lf 128699))) (node (node (lf 8139287) (lf 26886314056) (lf 8139287) (lf 8139287)) (node (lf 8740691487) (lf 6768203829113896) (lf 8740691487) (lf 8740691487)) (node (lf 118467) (lf 8951425916250184) (lf 118467) (lf 118467)) (node (lf 220447) (lf 13491071125540) (lf 220447) (lf 220447))) (node (node (lf 50676377) (lf 25809682456) (lf 50676377) (lf 50676377)) (node (lf 102985) (lf 16515789264940) (lf 102985) (lf 102985)) (node (lf 8742248285587656) (lf 41985592) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 214359) (lf 7330053738222628) (lf 214359) (lf 214359)))) (node (node (node (lf 99987) (lf 33337176092) (lf 16243057784888) (lf 99987)) (node (lf 49633963) (lf 62971932) (lf 49633963) (lf 49633963)) (node (lf 124627) (lf 33334816826) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 8389841758244872) (lf 65922739) (lf 65922739))) (node (node (lf 10346576397) (lf 51213370) (lf 10346576397) (lf 10346576397)) (node (lf 16257413687) (lf 6768202486936606) (lf 16257413687) (lf 16257413687)) (node (lf 113355) (lf 8950599403475002) (lf 113355) (lf 113355)) (node (lf 32811104444) (lf 13490529536014) (lf 32811104444) (lf 32811104444))) (node (node (lf 9857674860046344) (lf 16521179750484) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25954184863) (lf 16515252394024) (lf 25954184863) (lf 25954184863)) (node (lf 28625445) (lf 8742244632813646) (lf 28625445) (lf 28625445)) (node (lf 219437) (lf 22858985514) (lf 219437) (lf 219437))) (node (node (lf 5263725831013024772) (lf 8457463871340568) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 7614145052117128) (lf 47737902) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 15352403632164) (lf 62772939) (lf 62772939)) (node (lf 197987) (lf 8316590553594916) (lf 197987) (lf 197987)))) (node (node (node (lf 51714693) (lf 17063668123166) (lf 8319481066606660) (lf 51714693)) (node (lf 14910510631) (lf 17069305270300) (lf 14910510631) (lf 14910510631)) (node (lf 60951) (lf 58769484) (lf 60951) (lf 60951)) (node (lf 33353271) (lf 13490529011724) (lf 33353271) (lf 33353271))) (node (node (lf 42278537) (lf 66684542) (lf 42278537) (lf 42278537)) (node (lf 5660817894048289818) (lf 16513910216734) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24422989) (lf 8739493974675520) (lf 24422989) (lf 24422989)) (node (lf 31777377) (lf 8386956345506830) (lf 31777377) (lf 31777377))) (node (node (lf 15482395) (lf 16513104885784) (lf 15482395) (lf 15482395)) (node (lf 21998972991544) (lf 25009615916) (lf 21998972991544) (lf 21998972991544)) (node (lf 29150791) (lf 15349711927304) (lf 29150791) (lf 29150791)) (node (lf 222127) (lf 31717382200) (lf 222127) (lf 222127))) (node (node (lf 15829951401634) (lf 8459662894612504) (lf 15829951401634) (lf 15829951401634)) (node (lf 14651005453) (lf 15418152481838) (lf 14651005453) (lf 14651005453)) (node (lf 16524545476780) (lf 16795916888106) (lf 16524545476780) (lf 16524545476780)) (node (lf 205173) (lf 16377544470566) (lf 205173) (lf 205173)))) (node (node (node (lf 9291426234108932) (lf 17068646789160) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 63275689) (lf 22590017566) (lf 63275689) (lf 63275689)) (node (lf 8670640303869078) (lf 33348972656) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16271069753) (lf 6626088192068620) (lf 16271069753) (lf 16271069753))) (node (node (lf 39660179) (lf 26221254714) (lf 39660179) (lf 39660179)) (node (lf 8740173341) (lf 8737566608087080) (lf 8740173341) (lf 8740173341)) (node (lf 30255981217) (lf 8741143242129472) (lf 30255981217) (lf 30255981217)) (node (lf 208141) (lf 6626364143719444) (lf 208141) (lf 208141))) (node (node (lf 10069198377858062) (lf 6415395885439000) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 30791799493) (lf 12804928074796) (lf 30791799493) (lf 30791799493)) (node (lf 15194165801) (lf 16246153205772) (lf 15194165801) (lf 15194165801)) (node (lf 216397) (lf 16383194750032) (lf 216397) (lf 216397))) (node (node (lf 22726658697) (lf 13766462820380) (lf 22726658697) (lf 22726658697)) (node (lf 8389164252632262) (lf 33317492782) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 11291504691208) (lf 34288291535) (lf 34288291535)) (node (lf 11841667356696) (lf 16240641863722) (lf 11841667356696) (lf 11841667356696))))) (node (node (node (node (lf 71301) (lf 83484) (lf 16241715605554) (lf 71301)) (node (lf 8199099941) (lf 27669322780) (lf 8199099941) (lf 8199099941)) (node (lf 54894281) (lf 28501911606) (lf 54894281) (lf 54894281)) (node (lf 32409246417) (lf 8174474916549640) (lf 32409246417) (lf 32409246417))) (node (node (lf 11279883) (lf 51157038) (lf 11279883) (lf 11279883)) (node (lf 8470160935) (lf 27690310686) (lf 8470160935) (lf 8470160935)) (node (lf 56988313) (lf 8740317266225206) (lf 56988313) (lf 56988313)) (node (lf 65922747) (lf 8316449893414924) (lf 65922747) (lf 65922747))) (node (node (lf 41759383) (lf 15420057501768) (lf 41759383) (lf 41759383)) (node (lf 8471211551) (lf 13216708067368) (lf 8471211551) (lf 8471211551)) (node (lf 120483) (lf 8953899817431112) (lf 120483) (lf 120483)) (node (lf 204069) (lf 16377289169956) (lf 204069) (lf 204069))) (node (node (lf 15418974878872) (lf 28494047256) (lf 15418974878872) (lf 15418974878872)) (node (lf 14112033289) (lf 7895478670761004) (lf 14112033289) (lf 14112033289)) (node (lf 8742248285573288) (lf 28374548560) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 210267) (lf 12254093272100) (lf 210267) (lf 210267)))) (node (node (node (lf 5509637) (lf 12528863702046) (lf 7331843665856572) (lf 5509637)) (node (lf 31855040165) (lf 15418152481820) (lf 31855040165) (lf 31855040165)) (node (lf 6128983214411523140) (lf 27699223616) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13096848487663700) (lf 6624438924614668) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 23122482308) (lf 54101582) (lf 23122482308) (lf 23122482308)) (node (lf 8739115545) (lf 8457052359783454) (lf 8739115545) (lf 8739115545)) (node (lf 128735) (lf 7473268081597498) (lf 128735) (lf 128735)) (node (lf 6885977045520137278) (lf 6696457205206030) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 21649238665) (lf 17072546181216) (lf 21649238665) (lf 21649238665)) (node (lf 34275686071) (lf 8740315387177000) (lf 34275686071) (lf 34275686071)) (node (lf 62247653) (lf 8741145926484052) (lf 62247653) (lf 62247653)) (node (lf 214327) (lf 14316510158890) (lf 214327) (lf 214327))) (node (node (lf 15691170269858) (lf 7895063669542936) (lf 15691170269858) (lf 15691170269858)) (node (lf 8177645701662856) (lf 38958) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 16385209064484) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 207209) (lf 11704605889574) (lf 207209) (lf 207209)))) (node (node (node (lf 3936775) (lf 22591331368) (lf 3936775) (lf 3936775)) (node (lf 8468057615) (lf 30089975836) (lf 8468057615) (lf 8468057615)) (node (lf 111303) (lf 28508203086) (lf 111303) (lf 111303)) (node (lf 65400503) (lf 16376747056140) (lf 65400503) (lf 65400503))) (node (node (lf 107151) (lf 26220206134) (lf 107151) (lf 107151)) (node (lf 25416263323) (lf 8951007962242078) (lf 25416263323) (lf 25416263323)) (node (lf 115421) (lf 16518473619520) (lf 115421) (lf 115421)) (node (lf 197891) (lf 21513662484) (lf 197891) (lf 197891))) (node (node (lf 49100435) (lf 21246262296) (lf 49100435) (lf 49100435)) (node (lf 50690721) (lf 27693980716) (lf 50690721) (lf 50690721)) (node (lf 64869095) (lf 28361955340) (lf 64869095) (lf 64869095)) (node (lf 204101) (lf 15968193531964) (lf 204101) (lf 204101))) (node (node (lf 86569) (lf 8953343619162136) (lf 86569) (lf 86569)) (node (lf 5984586550283113484) (lf 25789759534) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 15195741743) (lf 16385215355964) (lf 15195741743) (lf 15195741743)) (node (lf 199555) (lf 8316453383075878) (lf 199555) (lf 199555)))) (node (node (node (lf 9293627408781830) (lf 51206188) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 91699) (lf 6415396690745374) (lf 91699) (lf 91699)) (node (lf 31765077) (lf 12806270252086) (lf 31765077) (lf 31765077)) (node (lf 17144231350488) (lf 6626363069977612) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 47003283) (lf 16518895689786) (lf 47003283) (lf 47003283)) (node (lf 50690747) (lf 16515252378664) (lf 50690747) (lf 50690747)) (node (lf 15491736379552) (lf 8953898743689280) (lf 15491736379552) (lf 15491736379552)) (node (lf 214297) (lf 15962810118164) (lf 214297) (lf 214297))) (node (node (lf 25677872783) (lf 7893139524179992) (lf 25677872783) (lf 25677872783)) (node (lf 15694935983236) (lf 8738529217639468) (lf 15694935983236) (lf 15694935983236)) (node (lf 6489412817325690920) (lf 29972569102) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 215375) (lf 16386952846444) (lf 215375) (lf 215375))) (node (node (lf 31317118601) (lf 15415736553500) (lf 31317118601) (lf 31317118601)) (node (lf 8389164117101710) (lf 16520352668718) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17487022118094) (lf 12940772145160) (lf 17487022118094) (lf 17487022118094)) (node (lf 51195928) (lf 8175716430542890) (lf 51195928) (lf 51195928))))) (node (node (node (node (lf 71303) (lf 26221245468) (lf 8175854943239218) (lf 71303)) (node (lf 14645746219) (lf 47737884) (lf 14645746219) (lf 14645746219)) (node (lf 32405562057) (lf 34139077686) (lf 32405562057) (lf 32405562057)) (node (lf 63299281) (lf 6909074462504968) (lf 63299281) (lf 63299281))) (node (node (lf 53287563) (lf 32263430190) (lf 53287563) (lf 53287563)) (node (lf 25683650215) (lf 33327476766) (lf 25683650215) (lf 25683650215)) (node (lf 47643) (lf 8953897401511990) (lf 47643) (lf 47643)) (node (lf 64346813) (lf 8177086793555980) (lf 64346813) (lf 64346813))) (node (node (lf 48049811) (lf 27700010060) (lf 48049811) (lf 48049811)) (node (lf 17062196767) (lf 8457466018824232) (lf 17062196767) (lf 17062196767)) (node (lf 8530729332999330) (lf 17074673999948) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 200999) (lf 22322114598) (lf 200999) (lf 200999))) (node (node (lf 26147) (lf 34131213336) (lf 26147) (lf 26147)) (node (lf 5912387943877872648) (lf 8458840945240108) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29152843) (lf 31985818707) (lf 29152843) (lf 29152843)) (node (lf 207763) (lf 12941289091108) (lf 207763) (lf 207763)))) (node (node (node (lf 9710085) (lf 13770109259806) (lf 8177093236006972) (lf 9710085)) (node (lf 62216869) (lf 14182002491420) (lf 62216869) (lf 62216869)) (node (lf 8600134121530564) (lf 33336389696) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399509) (lf 6695219986180108) (lf 65399509) (lf 65399509))) (node (node (lf 41754251) (lf 58803808) (lf 41754251) (lf 41754251)) (node (lf 10985778093510680) (lf 7472302250819614) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 128715) (lf 8740317803096122) (lf 128715) (lf 128715)) (node (lf 17556546632894) (lf 12938336301070) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 14863981684872) (lf 17488075881592) (lf 14863981684872) (lf 14863981684872)) (node (lf 17480567059638) (lf 8742239532539944) (lf 17480567059638) (lf 17480567059638)) (node (lf 64346853) (lf 8953901428043860) (lf 64346853) (lf 64346853)) (node (lf 217403) (lf 23932727346) (lf 217403) (lf 217403))) (node (node (lf 85543) (lf 17475181254680) (lf 85543) (lf 85543)) (node (lf 54367883) (lf 65073198) (lf 54367883) (lf 54367883)) (node (lf 12814822679300140) (lf 14525087119402) (lf 12814822679300140) (lf 12814822679300140)) (node (lf 209261) (lf 8315216432485414) (lf 209261) (lf 209261)))) (node (node (node (lf 37556871) (lf 13216730873896) (lf 37556871) (lf 37556871)) (node (lf 10629947297647630) (lf 16520352668700) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 126675) (lf 34145369166) (lf 126675) (lf 126675)) (node (lf 66973367) (lf 6625950753114124) (lf 66973367) (lf 66973367))) (node (node (lf 107149) (lf 16518894641206) (lf 107149) (lf 107149)) (node (lf 6697975103968410) (lf 8951420279105566) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 65119) (lf 8458431312731200) (lf 65119) (lf 65119)) (node (lf 222127) (lf 15964432289812) (lf 222127) (lf 222127))) (node (node (lf 9996488740972556) (lf 7892177451498520) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 101059) (lf 33331146796) (lf 101059) (lf 101059)) (node (lf 62770887) (lf 28356669452) (lf 62770887) (lf 62770887)) (node (lf 211273) (lf 16380778830910) (lf 211273) (lf 211273))) (node (node (lf 7661178377) (lf 41434140) (lf 7661178377) (lf 7661178377)) (node (lf 14919441935) (lf 16518473613358) (lf 14919441935) (lf 14919441935)) (node (lf 6597710796861000750) (lf 16246167885892) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 211867) (lf 6626916852327466) (lf 211867) (lf 211867)))) (node (node (node (lf 27017941639) (lf 15419380383788) (lf 27017941639) (lf 27017941639)) (node (lf 10774259677545490) (lf 8737565265909790) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 25473561) (lf 8738530559816758) (lf 25473561) (lf 25473561)) (node (lf 33484820696) (lf 8315212942824460) (lf 33484820696) (lf 33484820696))) (node (node (lf 28628560517) (lf 25812572224) (lf 28628560517) (lf 28628560517)) (node (lf 97855) (lf 25813876776) (lf 97855) (lf 97855)) (node (lf 6381115388755739682) (lf 17069305272392) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 215325) (lf 8317825356701716) (lf 215325) (lf 215325))) (node (node (lf 7824008820894862) (lf 39869464) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 20746823) (lf 7472853885685804) (lf 20746823) (lf 20746823)) (node (lf 32407670473) (lf 29972572180) (lf 32407670473) (lf 32407670473)) (node (lf 203089) (lf 6626091413294116) (lf 203089) (lf 203089))) (node (node (lf 61166217) (lf 45111324) (lf 61166217) (lf 61166217)) (node (lf 15187877453) (lf 17070915889198) (lf 15187877453) (lf 15187877453)) (node (lf 15195757161) (lf 16239307053064) (lf 15195757161) (lf 15195757161)) (node (lf 13770107686936) (lf 8316591358901290) (lf 13770107686936) (lf 13770107686936))))) (node (node (node (node (lf 75403) (lf 28496930844) (lf 8601228507404338) (lf 75403)) (node (lf 14641547789) (lf 38940) (lf 14641547789) (lf 14641547789)) (node (lf 16522794081480) (lf 27697650746) (lf 16522794081480) (lf 16522794081480)) (node (lf 16593399697616) (lf 8386818101245960) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 44906123) (lf 34142485550) (lf 44906123) (lf 44906123)) (node (lf 16929599868054) (lf 7471615056047134) (lf 16929599868054) (lf 16929599868054)) (node (lf 63003) (lf 8738943413551162) (lf 63003) (lf 63003)) (node (lf 33618516156) (lf 11428945218574) (lf 33618516156) (lf 33618516156))) (node (node (lf 6414433838244998) (lf 34142485580) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17062190623) (lf 7895065817026600) (lf 17062190623) (lf 17062190623)) (node (lf 27576901) (lf 8740320487450702) (lf 27576901) (lf 27576901)) (node (lf 199979) (lf 15965240741926) (lf 199979) (lf 199979))) (node (node (lf 91811) (lf 8457051554477080) (lf 91811) (lf 91811)) (node (lf 28104297097) (lf 8952246791880748) (lf 28104297097) (lf 28104297097)) (node (lf 65919723) (lf 14525085546532) (lf 65919723) (lf 65919723)) (node (lf 217441) (lf 7331290688813092) (lf 217441) (lf 217441)))) (node (node (node (lf 43324037) (lf 15419376713758) (lf 8389848737566780) (lf 43324037)) (node (lf 31855037069) (lf 17068231524380) (lf 31855037069) (lf 31855037069)) (node (lf 45639) (lf 32264740936) (lf 45639) (lf 45639)) (node (lf 126583) (lf 11703822603276) (lf 126583) (lf 126583))) (node (node (lf 54345359) (lf 63014512) (lf 54345359) (lf 54345359)) (node (lf 8202774059) (lf 8458014432464926) (lf 8202774059) (lf 8202774059)) (node (lf 113245) (lf 8742241948459066) (lf 113245) (lf 113245)) (node (lf 33354305) (lf 7331287736023054) (lf 33354305) (lf 33354305))) (node (node (lf 8141339) (lf 13214557419544) (lf 8141339) (lf 8141339)) (node (lf 98881) (lf 14591636560940) (lf 98881) (lf 98881)) (node (lf 64342693) (lf 8953905186140272) (lf 64342693) (lf 64342693)) (node (lf 213313) (lf 25274906680) (lf 213313) (lf 213313))) (node (node (lf 5299825684777029154) (lf 7895888303269912) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 14649955909) (lf 15417615608878) (lf 14649955909) (lf 14649955909)) (node (lf 62248621) (lf 14527771484202) (lf 62248621) (lf 62248621)) (node (lf 216433) (lf 13078997004326) (lf 216433) (lf 216433)))) (node (node (node (lf 52252295) (lf 15419379335208) (lf 52252295) (lf 52252295)) (node (lf 98989) (lf 17484844941340) (lf 98989) (lf 98989)) (node (lf 114327) (lf 34146942036) (lf 114327) (lf 114327)) (node (lf 31780469) (lf 8174063136557068) (lf 31780469) (lf 31780469))) (node (node (lf 14315163293832) (lf 17480967322678) (lf 14315163293832) (lf 14315163293832)) (node (lf 8809037429298330) (lf 8742238190362654) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 130783) (lf 8458843629594688) (lf 130783) (lf 130783)) (node (lf 206089) (lf 6625951826855956) (lf 206089) (lf 206089))) (node (node (lf 9998691925764108) (lf 6766964731039768) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 11428729413) (lf 7893829403307052) (lf 11428729413) (lf 11428729413)) (node (lf 8671741968485542) (lf 15349981412364) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 221513) (lf 16381584137284) (lf 221513) (lf 221513))) (node (node (lf 14107824677) (lf 22560657436) (lf 14107824677) (lf 14107824677)) (node (lf 6020685853485730830) (lf 16519547359278) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 6905775927597064) (lf 34288819943) (lf 34288819943)) (node (lf 219519) (lf 8597241703982122) (lf 219519) (lf 219519)))) (node (node (node (lf 22722974341) (lf 83502) (lf 22722974341) (lf 22722974341)) (node (lf 16655125669538) (lf 12803044301854) (lf 16655125669538) (lf 16655125669538)) (node (lf 59093717) (lf 8950049110786102) (lf 59093717) (lf 59093717)) (node (lf 33355323) (lf 12938067865612) (lf 33355323) (lf 33355323))) (node (node (lf 28493292676) (lf 16518897262656) (lf 28493292676) (lf 28493292676)) (node (lf 17062723131) (lf 32256352296) (lf 17062723131) (lf 17062723131)) (node (lf 117443) (lf 8458432386473032) (lf 117443) (lf 117443)) (node (lf 213279) (lf 12254120535076) (lf 213279) (lf 213279))) (node (node (lf 30241275545) (lf 17062862806040) (lf 30241275545) (lf 30241275545)) (node (lf 52792967) (lf 8950597524426796) (lf 52792967) (lf 52792967)) (node (lf 33483510473) (lf 28363014180) (lf 33483510473) (lf 33483510473)) (node (lf 217429) (lf 11704337454116) (lf 217429) (lf 217429))) (node (node (lf 5372024291182003210) (lf 14591636559900) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 13040392777) (lf 17484844941358) (lf 13040392777) (lf 13040392777)) (node (lf 15195755089) (lf 6625950216243208) (lf 15195755089) (lf 15195755089)) (node (lf 16518886776856) (lf 8317003675764778) (lf 16518886776856) (lf 16518886776856)))))) (node (node (node (node (node (lf 9739) (lf 23128201244) (lf 13080607617074) (lf 9739)) (node (lf 8245948021818506) (lf 23580) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11829658509416520) (lf 25817546806) (lf 11829658509416520) (lf 11829658509416520)) (node (lf 29676113) (lf 6626362533106696) (lf 29676113) (lf 29676113))) (node (node (lf 7048439726935172) (lf 25812566062) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8470687283) (lf 25811255326) (lf 8470687283) (lf 8470687283)) (node (lf 65389273) (lf 7473267544726582) (lf 65389273) (lf 65389273)) (node (lf 66975475) (lf 6909074999375884) (lf 66975475) (lf 66975475))) (node (node (lf 14430743) (lf 26894702664) (lf 14430743) (lf 14430743)) (node (lf 17062723119) (lf 7894103744345128) (lf 17062723119) (lf 17062723119)) (node (lf 118435) (lf 8459669337063496) (lf 118435) (lf 118435)) (node (lf 198949) (lf 14315704852516) (lf 198949) (lf 198949))) (node (node (lf 59064985) (lf 26883428376) (lf 59064985) (lf 59064985)) (node (lf 9816541705) (lf 17065547175980) (lf 9816541705) (lf 9816541705)) (node (lf 8742248285587624) (lf 55394360) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 217431) (lf 8174478674646052) (lf 217431) (lf 217431)))) (node (node (node (lf 6836920372497540) (lf 34142485532) (lf 16380497262648) (lf 6836920372497540)) (node (lf 45438605) (lf 65073180) (lf 45438605) (lf 45438605)) (node (lf 108179) (lf 34140126266) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 11014211902476) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9434640309031940) (lf 50415168) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 7664849433) (lf 12803049026590) (lf 7664849433) (lf 7664849433)) (node (lf 128733) (lf 15418152491066) (lf 128733) (lf 128733)) (node (lf 130687) (lf 6625951021549582) (lf 130687) (lf 130687))) (node (node (lf 9857679021583380) (lf 17070935568468) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 34276212407) (lf 17477328738344) (lf 34276212407) (lf 34276212407)) (node (lf 30722629) (lf 8953350866919502) (lf 30722629) (lf 30722629)) (node (lf 216367) (lf 12942120613930) (lf 216367) (lf 216367))) (node (node (lf 10280713976038404) (lf 8738938850148376) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8177095005538440) (lf 48788526) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 16246159497252) (lf 62772907) (lf 62772907)) (node (lf 207203) (lf 8317002870458404) (lf 207203) (lf 207203)))) (node (node (node (lf 43330181) (lf 17068644167710) (lf 8601232533936208) (lf 43330181)) (node (lf 8468059663) (lf 17481623703580) (lf 8468059663) (lf 8468059663)) (node (lf 6165082517612825622) (lf 62971980) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400563) (lf 14315162738700) (lf 65400563) (lf 65400563))) (node (node (lf 73353) (lf 13425310200886) (lf 73353) (lf 73353)) (node (lf 25685227187) (lf 17063668127774) (lf 25685227187) (lf 25685227187)) (node (lf 24422941) (lf 8950600208781376) (lf 24422941) (lf 24422941)) (node (lf 31777345) (lf 11291507836948) (lf 31777345) (lf 31777345))) (node (node (lf 41760403) (lf 17062862796824) (lf 41760403) (lf 41760403)) (node (lf 50691773) (lf 25814925356) (lf 50691773) (lf 50691773)) (node (lf 29150759) (lf 15971274248200) (lf 29150759) (lf 29150759)) (node (lf 198981) (lf 32791128120) (lf 198981) (lf 198981))) (node (node (lf 15828072088710) (lf 8741137873420312) (lf 15828072088710) (lf 15828072088710)) (node (lf 14649952781) (lf 16517668303918) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 14526165583932) (lf 122479) (lf 122479)) (node (lf 203659) (lf 6909078489036838) (lf 203659) (lf 203659)))) (node (node (node (lf 9293625257364484) (lf 17477338463272) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 123561) (lf 6766965536346142) (lf 123561) (lf 123561)) (node (lf 111193) (lf 34154282096) (lf 111193) (lf 111193)) (node (lf 31773241) (lf 7329775639088140) (lf 31773241) (lf 31773241))) (node (node (lf 40708755) (lf 14593536337978) (lf 40708755) (lf 40708755)) (node (lf 8202770973) (lf 44063784) (lf 8202770973) (lf 8202770973)) (node (lf 15491736383696) (lf 8952249476235328) (lf 15491736383696) (lf 15491736383696)) (node (lf 206095) (lf 12251945788436) (lf 206095) (lf 206095))) (node (node (lf 10069198377856014) (lf 6556133374842904) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 28641168005) (lf 7260785578898476) (lf 28641168005) (lf 28641168005)) (node (lf 16267907625) (lf 16247763818508) (lf 16267907625) (lf 16267907625)) (node (lf 218445) (lf 16248977021032) (lf 218445) (lf 218445))) (node (node (lf 31317118629) (lf 22568521756) (lf 31317118629) (lf 31317118629)) (node (lf 7825252091006094) (lf 34124372014) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953355324476622) (lf 11428943645704) (lf 8953355324476622) (lf 8953355324476622)) (node (lf 13423423281176) (lf 6697972791801898) (lf 13423423281176) (lf 13423423281176))))) (node (node (node (node (lf 75397) (lf 99868) (lf 16791473516594) (lf 75397)) (node (lf 6051088909) (lf 32241638428) (lf 6051088909) (lf 6051088909)) (node (lf 32405562063) (lf 30112530486) (lf 32405562063) (lf 32405562063)) (node (lf 63299309) (lf 8315212405953544) (lf 63299309) (lf 63299309))) (node (node (lf 37558923) (lf 30107549742) (lf 37558923) (lf 37558923)) (node (lf 5588619561984091158) (lf 28495620126) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385113) (lf 8951423500331062) (lf 65385113) (lf 65385113)) (node (lf 65923821) (lf 8386818638116876) (lf 65923821) (lf 65923821))) (node (node (lf 40185479) (lf 16519569137736) (lf 40185479) (lf 40185479)) (node (lf 17062196791) (lf 7261197358891048) (lf 17062196791) (lf 17062196791)) (node (lf 124611) (lf 15420836846668) (lf 124611) (lf 124611)) (node (lf 207141) (lf 16789606033444) (lf 207141) (lf 207141))) (node (node (lf 18979) (lf 30104666136) (lf 18979) (lf 18979)) (node (lf 14114132489) (lf 8739903607184428) (lf 14114132489) (lf 14114132489)) (node (lf 8742248285049000) (lf 31193907304) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 212315) (lf 6626916047021092) (lf 212315) (lf 212315)))) (node (node (node (lf 9703941) (lf 13424767036446) (lf 8176268602279996) (lf 9703941)) (node (lf 31855040141) (lf 17067426214940) (lf 31855040141) (lf 31855040141)) (node (lf 6128138514200037396) (lf 28504533056) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65399539) (lf 8313288797461516) (lf 65399539) (lf 65399539))) (node (node (lf 73231) (lf 55658068) (lf 73231) (lf 73231)) (node (lf 16257413673) (lf 8738527338591262) (lf 16257413673) (lf 16257413673)) (node (lf 108235) (lf 8458430507424826) (lf 108235) (lf 108235)) (node (lf 17557085609182) (lf 6626363338413070) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 11015690987656) (lf 17484863044704) (lf 11015690987656) (lf 11015690987656)) (node (lf 34275686047) (lf 8459665042096168) (lf 34275686047) (lf 34275686047)) (node (lf 64344805) (lf 8952252160589908) (lf 64344805) (lf 64344805)) (node (lf 205113) (lf 15965777612842) (lf 205113) (lf 205113))) (node (node (lf 8033879178167428) (lf 8458013627158552) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 104011) (lf 55617582) (lf 104011) (lf 104011)) (node (lf 121453) (lf 14522670142502) (lf 121453) (lf 121453)) (node (lf 209257) (lf 6626366559638566) (lf 209257) (lf 209257)))) (node (node (node (lf 10228231) (lf 26216520744) (lf 10228231) (lf 10228231)) (node (lf 14914706983) (lf 32241653788) (lf 14914706983) (lf 14914706983)) (node (lf 126681) (lf 30118821966) (lf 126681) (lf 126681)) (node (lf 66973427) (lf 5992632050796556) (lf 66973427) (lf 66973427))) (node (node (lf 72329) (lf 14594749278262) (lf 72329) (lf 72329)) (node (lf 25684698795) (lf 7895889108576286) (lf 25684698795) (lf 25684698795)) (node (lf 113365) (lf 17068231530560) (lf 113365) (lf 113365)) (node (lf 206083) (lf 12940775290900) (lf 206083) (lf 206083))) (node (node (lf 49100427) (lf 6766277536267288) (lf 49100427) (lf 49100427)) (node (lf 25953925280) (lf 28499290156) (lf 25953925280) (lf 25953925280)) (node (lf 61198023) (lf 14521858017292) (lf 61198023) (lf 61198023)) (node (lf 206149) (lf 16243071440956) (lf 206149) (lf 206149))) (node (node (lf 7661178405) (lf 8953893374980120) (lf 7661178405) (lf 7661178405)) (node (lf 106063) (lf 14182002491438) (lf 106063) (lf 106063)) (node (lf 17074804303) (lf 16795921606716) (lf 17074804303) (lf 17074804303)) (node (lf 201607) (lf 8386822127777830) (lf 201607) (lf 201607)))) (node (node (node (lf 9293627408781828) (lf 13770112929836) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 10770410849977362) (lf 7048715393062942) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 23374361) (lf 7260786921075766) (lf 23374361) (lf 23374361)) (node (lf 33484826856) (lf 6696731814679564) (lf 33484826856) (lf 33484826856))) (node (node (lf 76309) (lf 17067437518906) (lf 76309) (lf 76309)) (node (lf 49641133) (lf 17065010289704) (lf 49641133) (lf 49641133)) (node (lf 15491735330976) (lf 14183076239432) (lf 15491735330976) (lf 15491735330976)) (node (lf 220441) (lf 6909076073117716) (lf 220441) (lf 220441))) (node (node (lf 7821947101064334) (lf 8456089481795608) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8036632260609156) (lf 8949635451745324) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489413298765205544) (lf 14522663851022) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 216399) (lf 16799269709932) (lf 216399) (lf 216399))) (node (node (lf 44386953) (lf 16515252375580) (lf 44386953) (lf 44386953)) (node (lf 107089) (lf 17070110579758) (lf 107089) (lf 107089)) (node (lf 17487022116046) (lf 13490527963144) (lf 17487022116046) (lf 17487022116046)) (node (lf 13424765463576) (lf 8316453919946794) (lf 13424765463576) (lf 13424765463576))))) (node (node (node (node (lf 75399) (lf 26222821404) (lf 8177091893829682) (lf 75399)) (node (lf 14641550861) (lf 48788508) (lf 14641550861) (lf 14641550861)) (node (lf 59089609) (lf 25818595386) (lf 59089609) (lf 59089609)) (node (lf 63298281) (lf 7331286930716680) (lf 63298281) (lf 63298281))) (node (node (lf 40705675) (lf 33328787502) (lf 40705675) (lf 40705675)) (node (lf 13081309170838) (lf 34132786206) (lf 13081309170838) (lf 13081309170838)) (node (lf 42571) (lf 13219123986490) (lf 42571) (lf 42571)) (node (lf 64338621) (lf 8317824282959884) (lf 64338621) (lf 64338621))) (node (node (lf 41758343) (lf 30115938380) (lf 41758343) (lf 41758343)) (node (lf 8470158879) (lf 8738940997632040) (lf 8470158879) (lf 8470158879)) (node (lf 117349) (lf 17486992433228) (lf 117349) (lf 117349)) (node (lf 207143) (lf 12941583743014) (lf 207143) (lf 207143))) (node (node (lf 84643) (lf 7471614250740760) (lf 84643) (lf 84643)) (node (lf 5912387943877871624) (lf 8740315924047916) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 31999213678) (lf 29152811) (lf 29152811)) (node (lf 211297) (lf 16239836557348) (lf 211297) (lf 211297)))) (node (node (node (lf 18106885) (lf 26213914654) (lf 8317830725410876) (lf 18106885)) (node (lf 62225069) (lf 14594320924700) (lf 62225069) (lf 62225069)) (node (lf 7755433910044820) (lf 34141699136) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484557013) (lf 8313701114325004) (lf 33484557013) (lf 33484557013))) (node (node (lf 54337163) (lf 58769475) (lf 54337163) (lf 54337163)) (node (lf 95803) (lf 8738939655454750) (lf 95803) (lf 95803)) (node (lf 104091) (lf 8951424037201978) (lf 104091) (lf 104091)) (node (lf 8989227831901374) (lf 13075775778830) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 14864921996424) (lf 17488084270200) (lf 14864921996424) (lf 14864921996424)) (node (lf 17480567059614) (lf 8953345766645800) (lf 17480567059614) (lf 17480567059614)) (node (lf 62245573) (lf 8742247048732768) (lf 62245573) (lf 62245573)) (node (lf 203069) (lf 13080633310258) (lf 203069) (lf 203069))) (node (node (lf 7394316839) (lf 7473263518194712) (lf 7394316839) (lf 7394316839)) (node (lf 16108059722890) (lf 66649134) (lf 16108059722890) (lf 16108059722890)) (node (lf 6561189211801688108) (lf 15349720840234) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 205711) (lf 12254361707558) (lf 205711) (lf 205711)))) (node (node (node (lf 43848327) (lf 13426111840296) (lf 43848327) (lf 43848327)) (node (lf 50682537) (lf 17482429013020) (lf 50682537) (lf 50682537)) (node (lf 108183) (lf 30120394836) (lf 108183) (lf 108183)) (node (lf 64868023) (lf 6696319497816076) (lf 64868023) (lf 64868023))) (node (node (lf 82569) (lf 17066900647990) (lf 82569) (lf 82569)) (node (lf 8809175004832938) (lf 8459663699918878) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 48671) (lf 8739906291539008) (lf 48671) (lf 48671)) (node (lf 198921) (lf 16239310198804) (lf 198921) (lf 198921))) (node (node (lf 9998687764228108) (lf 8736602387921944) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 102083) (lf 34136456236) (lf 102083) (lf 102083)) (node (lf 62770855) (lf 14525079255052) (lf 62770855) (lf 62770855)) (node (lf 213321) (lf 14319999819844) (lf 213321) (lf 213321))) (node (node (lf 14107824679) (lf 13215362726940) (lf 14107824679) (lf 14107824679)) (node (lf 6020685853485732934) (lf 17068231524398) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6597218146260130862) (lf 16246171031632) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 213375) (lf 6697285597029418) (lf 213375) (lf 213375)))) (node (node (node (lf 40178309) (lf 16515802652716) (lf 40178309) (lf 40178309)) (node (lf 32664022707) (lf 8948671500015646) (lf 32664022707) (lf 32664022707)) (node (lf 31765065) (lf 8949636793922614) (lf 31765065) (lf 31765065)) (node (lf 33484296408) (lf 8385581687526412) (lf 33484296408) (lf 33484296408))) (node (node (lf 20440228996) (lf 26222827584) (lf 20440228996) (lf 20440228996)) (node (lf 8740697655) (lf 26887622696) (lf 8740697655) (lf 8740697655)) (node (lf 118501) (lf 17481623705672) (lf 118501) (lf 118501)) (node (lf 217373) (lf 8390118246766612) (lf 217373) (lf 217373))) (node (node (lf 7824008685366414) (lf 14588952206360) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5876288089845695494) (lf 7895066353897516) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 33481412297) (lf 14521860114452) (lf 33481412297) (lf 33481412297)) (node (lf 211285) (lf 7329778860313636) (lf 211285) (lf 211285))) (node (node (lf 15965644998792) (lf 13766999693340) (lf 15965644998792) (lf 15965644998792)) (node (lf 13040393801) (lf 17483234322478) (lf 13040393801) (lf 13040393801)) (node (lf 29679213) (lf 16376746007560) (lf 29679213) (lf 29679213)) (node (lf 26212341784) (lf 8386960103603242) (lf 26212341784) (lf 26212341784))))) (node (node (node (node (lf 83595) (lf 28505319452) (lf 13494268229688) (lf 83595)) (node (lf 14645746189) (lf 54041628) (lf 14645746189) (lf 14645746189)) (node (lf 43603) (lf 28502960186) (lf 43603) (lf 43603)) (node (lf 30729779) (lf 7331836686534664) (lf 30729779) (lf 30729779))) (node (node (lf 53302923) (lf 47793718) (lf 53302923) (lf 53302923)) (node (lf 16930540702870) (lf 7893827524258846) (lf 16930540702870) (lf 16930540702870)) (node (lf 6237280849675981850) (lf 8950049647657018) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33618507964) (lf 11703823127566) (lf 33618507964) (lf 33618507964))) (node (node (lf 78361) (lf 17070121873486) (lf 78361) (lf 78361)) (node (lf 25954186935) (lf 8739490753450024) (lf 25954186935) (lf 25954186935)) (node (lf 27576869) (lf 8951426721556558) (lf 27576869) (lf 27576869)) (node (lf 207147) (lf 16240118650918) (lf 207147) (lf 207147))) (node (node (lf 84517) (lf 8738526533284888) (lf 84517) (lf 84517)) (node (lf 31325522569) (lf 8742240069410860) (lf 31325522569) (lf 31325522569)) (node (lf 62248651) (lf 15349719267364) (lf 62248651) (lf 62248651)) (node (lf 218465) (lf 8175715625236516) (lf 218465) (lf 218465)))) (node (node (node (lf 51712645) (lf 16518888349726) (lf 8600954971672636) (lf 51712645)) (node (lf 8316454338906252) (lf 17480549957660) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 61017) (lf 33338486856) (lf 61017) (lf 61017)) (node (lf 33354359) (lf 21511565324) (lf 33354359) (lf 33354359))) (node (node (lf 14177456166022) (lf 65095288) (lf 14177456166022) (lf 14177456166022)) (node (lf 8471209515) (lf 8739489411272734) (lf 8471209515) (lf 8471209515)) (node (lf 25475669) (lf 8953348182564922) (lf 25475669) (lf 25475669)) (node (lf 33350241) (lf 8175712672446478) (lf 33350241) (lf 33350241))) (node (node (lf 7616019) (lf 20421031960) (lf 7616019) (lf 7616019)) (node (lf 17071677) (lf 15416273427500) (lf 17071677) (lf 17071677)) (node (lf 60132005) (lf 28361953288) (lf 60132005) (lf 60132005)) (node (lf 215361) (lf 25543343160) (lf 215361) (lf 215361))) (node (node (lf 5299825134215644166) (lf 8458838260885528) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 10354461197) (lf 17066889341998) (lf 10354461197) (lf 10354461197)) (node (lf 63298277) (lf 15971283161130) (lf 63298277) (lf 63298277)) (node (lf 218023) (lf 14315952304166) (lf 218023) (lf 218023)))) (node (node (node (lf 6977933276680327) (lf 16515265781800) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 63275693) (lf 17074673999900) (lf 63275693) (lf 63275693)) (node (lf 126663) (lf 32271032416) (lf 126663) (lf 126663)) (node (lf 31780409) (lf 8314800625960972) (lf 31780409) (lf 31780409))) (node (node (lf 75283) (lf 13219146793018) (lf 75283) (lf 75283)) (node (lf 8809174868251802) (lf 8953344424468510) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114335) (lf 8740318608402496) (lf 114335) (lf 114335)) (node (lf 208137) (lf 6696320571557908) (lf 208137) (lf 208137))) (node (node (lf 81439) (lf 7470652178059288) (lf 81439) (lf 81439)) (node (lf 11428727301) (lf 8738254339730476) (lf 11428727301) (lf 11428727301)) (node (lf 119401) (lf 14526153000972) (lf 119401) (lf 119401)) (node (lf 211277) (lf 16793901000772) (lf 211277) (lf 211277))) (node (node (lf 14103628297) (lf 44060700) (lf 14103628297) (lf 14103628297)) (node (lf 6020685853350202382) (lf 17069305270318) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409243343) (lf 7327988395808776) (lf 32409243343) (lf 32409243343)) (node (lf 26212317208) (lf 12942094397482) (lf 26212317208) (lf 26212317208)))) (node (node (node (lf 44380809) (lf 99886) (lf 44380809) (lf 44380809)) (node (lf 16654588003474) (lf 14589757512734) (lf 16654588003474) (lf 16654588003474)) (node (lf 56994505) (lf 7895067696074806) (lf 56994505) (lf 56994505)) (node (lf 130811) (lf 13487825776652) (lf 130811) (lf 130811))) (node (node (lf 28494080644) (lf 17068242825280) (lf 28494080644) (lf 28494080644)) (node (lf 8740695599) (lf 33330098216) (lf 8740695599) (lf 8740695599)) (node (lf 117411) (lf 7895894745720904) (lf 117411) (lf 117411)) (node (lf 215327) (lf 22053679140) (lf 215327) (lf 215327))) (node (node (lf 50676383) (lf 17475181239320) (lf 50676383) (lf 50676383)) (node (lf 60661447) (lf 14179318143020) (lf 60661447) (lf 60661447)) (node (lf 33483510441) (lf 29973626916) (lf 33483510441) (lf 33483510441)) (node (lf 221525) (lf 6626366291203108) (lf 221525) (lf 221525))) (node (node (lf 31590275755) (lf 15416273426460) (lf 31590275755) (lf 31590275755)) (node (lf 15187876425) (lf 17074673999918) (lf 15187876425) (lf 15187876425)) (node (lf 29679185) (lf 6907425195051016) (lf 29679185) (lf 29679185)) (node (lf 17068642594840) (lf 8177090820087850) (lf 17068642594840) (lf 17068642594840)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e29cc98cec36e1496337205a0c9393cf7e393633320382c58cbc1e20ac632b26f82320a582ed8c9cc5234e6323079804d14ccc6228a452f14b88c614c631f32aa2658c6c94e25485b1874c9be874631726ca2fd892c952250a2498c4c102837630f26ca2e93e4cae23e4630b03b80e2013630726e8cfe32a864e3584e673e88e658c0c83e1ae8859395cfaa39562ff24489d53c0cfaa3c0888d8becc9e3298a298bdc9b220a890a2734e873a28e853edcfb63b7cf7e3b762f3078824d8bbc9b287d62eb20d89d982cc9be197a0b18b9caa22c462e320987d58b7cc9a33862db2bca2d628a62bb176a2b98b5cb763418d358b3c9be8b362d326f864a893a1da0a3804d8b3c64282c4e0b3a28e098b2c1022c462c73e58e598b0cf36376cf9637662bf3258c8e28a62bb3428d3d8adc88e3748faa3c062b32f087c98abc9ba19482e225c8d61894c9a20a289c63cb8faa082862289462578958df58aacd123438a298a9c08207b803a05662a32128d0e313487721088758a7c17a1f3629b2108871381ce8238182c98a5c84221a62933d08f3d8a3cb36305a1bd8a2c28617282b18a1c2b28a0e1fa37561eb09e820a87a82c589fc80e093627b082a23189dccfe89cc99a34f62072bca205839ca96296a0e5898cc9226e8c5e3198cfe898626f078a21720fa21589acc92899c9ba33f8d61898cd5e897cbb22ee8a29896c91e09962573ea8f2d894cdf60b1624f26f864a892c2320b86203247a201891c29205a82dd88ac8de20fa229890cf3e3d08e8188fcc9a88ec9162be8ce93e9cfaa3e961d3195823282c465b196a1d188dc9b2886623326b85f60a282c588bc72e3bccef23e88ead883c91e8834ef73e58ef588ac862093a2273bc8fa237562233458c9226e8646358621f3bc8fa237e621b243a1f5885c862884cef63e58dea0ac620f0bd821a099620b2a58d5d881cc9226e8ae628a8d122ec8d5d880c22209961ff3178c6628a4e073d08e0587ecfa237961f726689d587ccdf63ea8e7587bc27a82ea1eb0aca1e737d8faa378610326ca101878c90233861df23a89c5876c2920b8434b01b8349841c1268414e270348e263e68dad2adcab62ac88c9875cb4e2f461d3345a1cf32a8d61872c08205661c72968b0d870ca5e2c361bf2968b8986eccce2b461b73338bf62b44e6f04e8975385ce6e38561b324588c9847caae2d3a11e0e561af185967586acb4210161a730b8a5a2a883d62c34f6b0ce8f69868cc262c3619f2cb849604683f5866caa20f5a159272c89a22789c913dc33a13d61972a58bd114ac33a14a8389140c33a14042db0b68665864c9162c18ce5863c132102618b2a78749048c1220564e9f3ca8e9d861c08207b4b732c98b711bec6fa0134f8b3db8f8a315618323f88c985fca5e2c460e73058b1133bc0928394cdf337889e33b429b0a7829a013617b2848bd185dcb362e24d9b366801185cc32214484e139bcf8e39b616f34c8d220484f873e18f9e3d560930cba091394c1260564dab3e68e51352cdaa3774d3b34e894e352616b02e88c9859ca962c461632a58b0d857cf6e3e246e31aa86e1316c55631644770cb808611d8355856c0b20e3615729e835b0cb83593dac1d28454da73698f69854cf9a389614f0cb809629f83612cecb3a2cf89750d9c32e29e8c420d9801e13f4e3b38a8f9e38e61230f1832e852835e27b89f2848614b005801a0e38a0210261472d08409850c1c2137613f0cb801a0d961370cba13584ec32e0d96137021836584cc6aa0258a7e1b6612f1aa809629f86dd84ac6aa0258a7e1b848772408875849c32e299835938dcf9a38d61230e3a11f00a8409846c99e21c4e973e38e95845cc4214061130cb809629f835d843cf66842cf8e385440f2d5813e10361072d38409840c99623e89d183fc32602884860df60fb3ea8df583dca6e34d60f30278a860df55cb5728aca5bd49cb26c89ca357896a1f24eb73df8eb52c7c9b2242882e2744b1b2c789ee2c660ef26c890e27560cb26da0c96aecb4e2f55ab76ad9aba23260eb2d484091d6c292013474f1d6889a1d360e71aa886629d86e12d1cb4a2d18975838c91a09a60df246826d836cf322b8cfa23bc4adf2b889e22b760d7263885e0aba0d33bd8f9637a60cf26182ae2718de63e88f311e5c7621e55aab6aa86866ab60c724289b2204a0c625289cd832c6f21f560c71bc89b220487cd830cd163594bdf2d384112f6cbde2808bd93b9c9ae23d820a15882ce094880f37d8faa3744273247826d097c272228825d16bc7161b0880e3a48f9e3b945ab16b897216a60bf131835e00684092ebca822cb8bad516ca5e2c253ff82f945a17193fd82fc5ca17496d582ec9ae09ea0a182dcb7a2e18a2982cc2960b860af22f889e82ac10a1d460a7460917e28a60a3180a095827cbfa2fca075826d32661a8546609609708482c5048c12204a8975824c08e0d95cb307484fd6ffc31e0d25bbb6ff80660179bb96ffdcb20159bfd) (ReplayFast.packedGroup 6 0x8ba4ddf377855a36192e5377cdde361a3b937dc80e37d8cfe32489ba3578ce23178c6643590da8974e8b3f390e68bc90dd3a0ca2a87f8c8e3364e072df968137dd68e8dca3aa5a84de78908689377cd865b7480f5a3865a571880e225889e3798cfe35885ea377890a24688fe8ed8df68ed898636492e25b6972e17281e28a2a39a1a24ddf571865a5a3880e3798cfe22788963578bc235885ea2338e825a4a3b64ff88fa1c982861728f3e3778e8a031a2ea381972d3a2d6ea5b994de26381e2269a1e9381e2ea538967a5c581623b94ddf4b092d24a589a638147272f092ce5b196d25b380c607886ea5b282461f886ba37787263a28eb94ffe3b65bd93fe5cd82868dba3ca87394e55a4ccfe22788963578bc22e388ce24489065bb97365c9971a2b389a61ba97061f887621ae87ae5a48721379cde6242a35537cce8a37c56f75b68d925b54de7379a35a825971e23ea3b68ee8d7a4b896f68bc972d8eed2e65be97328bcc0c68bac98e07882468a0a289379c9128d5480f5a3865a5718de68ed880e8d7a3c233fa36637dd6d64ff97360a1a2f2873a36d203d5c65a38de68ed865a37da2ea3a0a3aa5bb96d653992da23c80c60828252203a2318bae35a8ee4df7571968e379a3b6196a2ea33fa1ce37da3d21728f3e5cda36f4b6967e5ae85f2320a36d8f4cf3e5b562eb5a3a35a5c78f3f266a2e9379d68e19695c63cfa3c2379a3668d796d64ff82868bc855e5cd62f38d796d653985f633f89ba8f2a2f18d9cd925aa56832dd8a29379e2fe5a8865a5a38f3e8f08cfe87395c62618d925b696be5a085ca150a36639e8fa2379a28a077a3cf08682f204082618f0e3568d7c99a8bd63578d7a3565cd635f364a35d3cfe3c226e8f3e0c3a1f53cfd5c6196968e3cf96a18f2c9ae2f0967e5c68e070588e058f1c7e25c163c3571865a5a38f3e5a3a3bb5c7a3ab26c899a8ee60975b68d7a5b7571f8d797353cfe35a3a0ccfe37dcdf636496f537dcd928ea8286172971e32a89a25af85ee3a094ea8258df63ea8f2e8d1a3c53a0e3c23a08f423cfa1468f1571f26e89a23588d5e17a8bc28f18f2e3cf8faa3d08df63a0a3c28738d9253a96825c781620b263c723889862688d9227187ee5c763c336496825afa3af150a3658eacd925b663933268ce98bac9b20c0a2e98d1c9ba2f0a2f33578d6632a86658a7c9be1bc881a8a761cf26f86628735f7f0db9f7d851c9be2f0817a35788be8b856933b48ea921ac83e217465b5718d0a851865a26c899a5a3a3928eb890e273a3be20ba37e8ea886a5a485ea8d196ad5a4c20a09e89ae0b18df63ea8e76374868a1708d3e5a4a39e23ca2f121ae3924b146cb21a86ca2e263af13595c65a3a392851865a26689b28bda3be227a3ae8f0860a59d63c334296aa4b196ae5a4967635780c62f08ee605896998efc9b28eec83627363b7157855a4b863af8eb968d8ecc98e88ac1e288a63af35e96a98eacd825a9621b26c830e886639b87e8e798e4c65a8e3c91226689b20c389d58cccb368be611b2b18ace5bc4e0738186894b2c5c20ac48731ba8729196e14609e8d0a571865a5a3a38e4b292da156820a8cc8df63ea8dd2378a11a23388de5c9884231a970626488718ccc27a26ba0ba0b196ba184a3825ce611b8bc824e5c996c307796b3240a1194b2e38e4b288ea4b152cb5a3a39a196968e8e48d864b296ae8e589025a752cb851968e8e38d8609e865a571a39226b8d0a5b0a34617aa39624592ca150a0a20848df63ea8dd28bc92c54b2c9ae5ac92ca031855a082a33209456c309e89ae4b996c2156820a078a27e828638f8e396a1885c98e88563a736596a58e8c91e338639f31a969d8e3c65a8e3968d8e6e3828dc4a9f33a8a9e232638f247a3923658d8634290d643696a65ab89ba324a346357a2a28e38cd98e5cc92338639343590da3658d865a9a2625ab638f305858e34e487f43990e2898465b571a14609e968e21f973615789ae35e973a26e865a59f96ba182836e8288c820848e5b37fa2c6149487f5a3a38e21f8d965cf4d9f0048f2a367487f8e38986851968e09e89ae34295c68e4974626e865a5af854282886020848df637f8faa3e58f2e39696820db852631e887e35789c65c38bc21f9971d8e4cd865a3638f364968d8e2c20a09363873058d3921cc99e34f887217081de0ac463726b8636825638326e86598ddc9ae18ba0958acc6f28ac61478dda146535637f15692c58dec9b20c0a2193b4cfaa3b461470c0899a26ca2ea13542570cda145091c25622082458cec6328ce62ff26689b20bea2fd8dde37653562a3324a262336a2a28816377342968e8d896a28dda3468dc6377197a37336196ad8dbc20e0dba3661498e5639d636b24e89260ac611b210a1198d9c5fe1a263635a396aa36496a18d7cd7a5ce635b364a35736197453decf7e3de635322888c6338634f3258ae6336634b2328cda2be87058d1c9ba3248d61846cc6a8466343237a2f18cfdf9a)) (q (ReplayFast.packedGroup 6 0x936cb0633a64370a2a435536c20e08282fe53664d793592d623a9725935c8de23492d9934cbca2f18a29933ca6e1b664c73578d622e385ea93187b918dc27a18d64cb09e82c51c1c7062324ecb26287963b28859931cee238282c9930e4560b064bf83e82c992eca761b464b72df86d992cc8be1d564af1bc87c992ad2964b0479b24c8799929c27a0ac52cf2df92cd928c76239c649f2318265926ca761b764971baa2b1924c91e923cafe33a648b02c8395921ccca7a2648389589c591fd6822c4647b03f825d91dccfe91ccc92357646f03f826d91acb5e34d44ef13b8c4d919c8c609b4f3b3b78f39918c21a09b645b9168861917c86a916cae23cc89c5915c8861ec64531f9a2b1913c61a0a2a1f5912c90a20a89dd911c99a2c764433428d418b0e2c2894643f08385568d0643b19882e188bc6ba262a22e21a643718a8df590cc08a1b6642f23182e190acafe337633b8ce8861909cc5221662f38bc8245908c65e906641f00b81ed906cd1635864173588d5e17a8b8e0b387b6904cede380640f89187513ade226091472b2238eb61ca46e720f87561d386e61ad8da22b88859902c2960bb4ef31cb8b473bc88591f0cb461f0876d901c6f21f364038d3a3ff1c98d3d8fec6ea1ec63f701f86d58fcca6a33960cf08da0cd8fbc90e27363eb082827a0b063e734889758f8c1062458b065b363df1ae886a8f6c7923b2ceca3be4f9326286ba3e488698f5c8fa8bb63d307382dd8f3c2de0a586698f2c99a27663c32e687b98eec90e27763b71d887b18e4cb5e34e638733f8d6586ac992078a3421aea1a93c6cd9e3c6637f32a8d618dbc99a8d6c90a273635729886d98d1cbea1eb633b88982498cac99623e89cd8bcccc621862eb0258a7e84e62e317aa31d8b6cbc28b4ccfe35754df5378d5d8acc7621eb626f33fa0bd894c986877624722f8ce9890c0921b661eb31a8cdd86ae22621a614b2e487ad850c726357611f1bc874583cc07601f886d835ca6a29b8cda22f8745833c22a0134ebf1e487ae3b48ebd4b0c9064b046cb21086c916bc6a216b60bf851a3453eac2328b44fa326ba1e93e7c98e89b4f9b20fa0d53e5c9a28334f8f12ea0bd3dfcc8a8ce4f7323aa2513dbc8168ac4f6326da2e10d2ca560d24f5f0cca1a93d3c33686a4f4b0cda11d3d0c32a8504f2b0eca0f13c9c33685242cb26b82c90ddc3220dd44e70ca84e5138c32a13844eb0ca84e9137c32a137437f0c8837d0dec3220de43f70c983f50fec3260fe46c31a886c11b1c6a21b143470c783451ecc9a61ec486320f8861216c83e21642d326b82d10b0c9ae0b042cf26b82cd356c9aa35647bf26987bd1eec9a61ee47af26987ad1edc9a61ed434f0c7834d0d0c31e0d04ea73d08ea536dcf8e36d4e933e78e91384cf9e3844f133e78f613b2cf7e3b24f073e58f053c3cfa23c34ec33e88ec139ccfaa3c44e633ea8e611bbce721bb4f2339c8f713c7ce723d74ea339c8ea1373cf2a3734dbb3ca8db9397cf6e39749eb3e689e9366cf9a36649eb3d289e93c6cf4e27a493f3c9893d3c5cf2224f4f133c6893d3c3cf1e24f488f3c3888d3c2cf162234f073c2888d3a9cf122234da33c1888d1bbcea61bb40133688011882ca860e0c3220e061f708482c726b82c5877c8ea271c9a227161db08682e1828c9ae828568326e9681867c91e8e4619b246a3cd863c9be876615b0c5a30d848c9ba87d61170c9a19d841c33686360eb0cca159830c33684160970cea11572cc33683a571f26ea0c12f7c3362f743630cb83611b4c6aa1b446df1aa86dd313c84a313435f0cb835d0d5c32e0d543930cc83910e5c3320e544030cd8401276c9b227649d726c89d5274c9b227449cf26c89cd0e3c3320e3438b0cc83890e1c3320e1486f210886d1dbc6b21db46d71aa86d51b6c6aa1b647cf26d87cd277c9b227747071ab8705104c33610444070cd8405102c33610247d326d87d11f2c9b61f247d726d87d51f6c9b61f64d6f26e8d6d357c9ba3574d6726e8d65141c33a14144ff0ce84fd13ec33a13e571b0ce9cb15c1c22209c42eb26f82e90b7c9be0b742e326f82e10b9c9be0b94d6326e8d6135ac9ba35a4657195a3295bdc332866440f0cd840d5b7c44684856d73388cde8d38c8e8b642ef26f82ed5b3c6f220687555b2c8ea26882528b0a1dd5b1c9165a4cafa3365683329a209537cc72318a25d4ffccfe87352cf2dda2f94b0c26609b81e68c2529726fa245437cc9233a4ecf3d08ecd3e4cef21c84cd33e48cd105ac16a05c804d3f3c21a82c4fcb0bea1d1196c65a1354e8b3368d362af8b5e3044df726b820a0b14ddf26381e28a2480f4b781e25ca47273418d0228a465b5a395c62038df6247a37e2038df6233891e240968e24395c619689163f389863778cfe22788963578bb22ee87260a185ca3a28fca4374eb33e58eb1217c83e078a28a834885d437c5e64364fcb314a1fe438a26e3f250db8e18cdd3f3d6ee5b597264b68ee7031855a) (ReplayFast.packedGroup 6 0xf483d609ba6067f960170aea266329a30680d850e80560378c1a266329838a0ae9e321449e7d80cd7620fc9841807c99e33fa2fa31ca5fe34d601779f851a0e29e29804c42276b600f17685e25a29f6e178a30689982ba5a188c6227a00e1438512154855678c95c64b183d209b600f86b9e7d7e9c6160db9e317dbe26a176a30689988c61789f6e609a18e9745f6f8c1a26a17682ba1788cfe7db982679f851278c8d6e00aa5d17dbd52a609861a18b97917c9c3de0d542bb17685e233f8d660ae9f232d384057c6d842773cd8a6115cf77739f1a108841e73d5f1b7c9842e72842bb0aea3061768c4a178a26a9595dcf7ed9ef610e9cd15afc03a07e42bb8998ca68c184c60e282ba13196be899889e8c185da31285e232988c633f8d6689a826e0999fa601d835679a9dce3099f1a7c88cce80c5dcf7738cce331a032870a039773c0760d59dce7c69f2310895c60ee839e7dc5f1b3339f21773c1022c642bb13196be8c185da31285e28998ca63278cfe359a26a80381f67e982ba868a01a7db9dce7eea48a805a0368078a662989f1a8048422215969d805ca5e29ea0167c68c020e9842220393dd922cc2659da0361088a7a7c65fbb31d9fba309a035868e30633f8d6617885da31282ba97b5fbb31d8b0e80d5fa77e98cce3319fb27ee8a5e868600f131a26a8c196be1768c4a178a2663298cfe359899e34d8c7292282ba7e98cce8689fb10aee6020aea00d922e3061768c4a79aa30697b5d63227a48a97ca2fa00da5e10aec4821239f6e0ae9d61982cd8a610660797ba60398085565a183f260266034b183f24c165ef5d285564ba56bf8c185da5af8c4a79165675aa9826612a5665da56bf34a8cfe3598b36899a3061768c4a1788ca6231a26a30784c6871a03697b96be61283f2540a54e5df6037980a036331a015980ccce330a01d97fc89e8a6a29629ba5f197ed6aa5a896db36296a55afd6da5afa54e53a65f7362917597be5ee0ba65f3011804a8be65ef05e8bd597aca720d665e702081f9922c022009a2f90aecaae92242ab0aa892a0ae65e307b804e1aa886d977c09201365db2678b7e31c8d35974d6aa5da984a100861697465d71ed892324889c5974c3f2794492f24b8f05973c08e025886d537c9f22f54d6f0e58ca62ab8d6d148cd425378d3d0cac3220ca8521972c5aa16c829e102424f23d824d8a6e296972a299312c4fa3128c4635865cb02481ed971c94e25485b508bc8c208b87ce970c76a01365bf1f587d2230896e0bb65bb2808b0905ae5ae05a54df33f92ce537488f3b7888d05ac16a1d6e5ae0ba82e608b875903ce2fa35a40e703c80e60136537021a5358b0e2c28d047971ae86ea25f879595be56e35065b722888c21d441771c081761f365b32848c75958c10695865af0a382260b865ab13f803a10265a7234898637ea0fa87e8ae23cb82ae21a878627165a32b5a59f034a59b36e8f59965c7621ed65932e08d4193ac99a8f7639f083a39d8f7e26633f8c9e34fa4ea350614b1ff87621baa1498d1c7fe1d8a3468f7627f07888de09ea27d963c822276658b23688ee4d5658768f8b9a5fb642f90b89d622788a28ab6583242882e1d5642f254894e194a42e3b1c65235847971e58eca3b1a57f3aca57b33087211cac9a61ba8729334c8da334886188ac98e083a22995dc27a37d65732e08d3995bca6a31d8a122e2656b058a51794582d189fc21289fa1f5959c6160fc9fad958cb0220c874d957c8a2275655b2818c75955c08e954ca7a84e654f1869e6d952d76661183f25a96547082a27e37d47434df8d724e147331d08732232654325f886188bc7fe88b535b23488de235935994fe52e1c94e17385a53b94998d235f98c994bca5e94b4e1763198be35c98c1175d84a6138d7261143470d18e16175653729c847a84e652b05e82dd949e5263628d76633652762f8d7263164f3083824d93bc6ba21a64d700684098e7c20a550633320789d9117c45e0955adb0589ad932fccbe3c1573b082a43637f8cc6376a3414b6e25693f41ff5cd92d907dc1fe00781f55cdc4d25a352db4b696a55c3c9162be87455aeccfe17686468cca2b94b6d68e0c592d959fc90e8b754e739c8de1536cc528e552db5a392da5c9a4ee5c98be635f97328e7a5254b6d68e94a92da8c1a4f25ce97354b6e52a93593ea53692da36292e1536d68e0bf968e53694e659f96ba155973559fcd8a5aa54e7078898e0938dd2376a0fa3cd970e53996ba09ea37659f570f2718d8a200970d94cc132013652b94a968d94bca5a34e652b5a88d7e5ab869689a652789a86923378d3a2968d3a33f8c9285d8d5d948c65289a651f2d38409946cc32273651790487b9944c126102650f3958dd1942c07e1b865071ac8975940c1620b056e75bc8bc25b964ff25f89c593ecbc21f264f722687c993ccd8a35f974593bcd8a5cb573b35c97398cccd4229aa2668cc8d6593aca6a31d64e783ea435938cd765ab64df2cd8a29))) (q (q (ReplayFast.packedGroup 6 0xd780160e35ad36b484326d65b536769acf2e999ad6a8db526ac9aa210d9acd3e3c33629c8b423e3445f049845d3cac33a0cd85b90c8c3223ca66572808409803c086803665327c835d993c08a1b8664b04984016e8ca666d0c0860d748b322c9b416adc0ae06e48b322c88b622e88966e89ab5991caa20e26643361966198fca5e2c5663b0a28df51e5c8ee1e543e729983e601e835d988c3da9885b536d4843a10c9b9598dce1e36e80c998cc0d298bcdba387662b2808b896d4db3e10f9b516e8c43a6e8547f51c947a35d947d989c54e89f66232a880ae0e4661f5e997b235d97ad986caae0e26617601980236297f9984c0b20e14b6f2c88b6d2ebc7aa2eb660f2a8a5d1981c0ae0e3660302b838597fc0ae97ecaa20e365f702680d197cc09a03265ef854a4fd978ca5230f8c55974c38e00d8a29972d3da36193e593ac09e93a65ab2ab838d959c09e0e0654b26d89ba2f664ff02884a293aca8e0df648b04c8bdd8fccf2e8f7c8d293f62571e09635870d62658787e6586611b2b5a0533c78e3180dcaae83a4343019834180ac91e33a60230179bfd805cb42114a1057eec0d27eccea236f5f731ba87ee1ec5e2778999e61fb9a21677c8026775f131fa87f267859df1fd88066775e271f987fa67e5cd3240899e31aa295728cbbe1bf87c91cfc73e298807e1b755c7296a3f104bc1ce04b804d35bc0b235b509f21e8886271a2560b14c7308c864a0bf82e916ac90603b81ea098457701f8a621cf86d9143cb4229c845a2e244af116a5e90aee26a33fa26632782ba15d8c7227e84ae7c444db154836e7e044af89a8cfe359a266329850e15d8c7227e8a165718b8a26784da0ae8c9e8c1804a27e84ae114a5c61419fba460450f14389ba15d8c721aca26622a8cfe25d8a16012804227e803613682ba3298c9e359a26a8c184fe3078b8a12b845211a839281485aa0a882f679b9e267349e46120909d143c2ba89aa3de15d8c728998a1614355c733f8c1e35950f74688ff6410a22a491457712e857543bc99e1b845771349ca213190ee89a90f613682ba8998ca65ae95c62b18575728c3360ae833a0cb84da7289107008803e05645770cd833a16a83327dca02280a9fb215d84824415fab29b8a7634e5ef75218ac64f247971fe879577ed3de2b093c973dd5fa2b095ed31cc4ba31c55cb571a11a572973d734ddfa78983a679c4c738059cd20ae84d233fa2662278c7289aa4ea97e5cd380589f20aea26632988be33f8d6673d92ce29a8d3e252a1c233f82ba73d8a6a34f89f229ca03697184da8c18c4a728dca27bd9faa10c9cd17bdc41a1079cf1728def67c78426728645b9169f3a1079d11916c4261069cb58c6dfd673884327c2603733f82ba105a2663278d668c1a03573dc41627c84da0aea2663278cfe359a3063508d3a2528a7a8c69cf680de5aa80d5cf79718c4a73d631b8998ca622f8cfe35984d2870e18e2f560170aea2663278cfe359a26a8be8b367c4cd4234e899e31d5ceb73a9f12736842272a5f1310ba01573add1a7d0841e7f75cbf72f842610c9f1172fdcea1069cbd86bc67a12e830a07f61a310ba06d863c18206a87cd814cc16871603b010802605660379729f21803ca720d75fe73038ad52d9cc0228c8b6516cc8d291644db0aea266327a26a16ca00e267899a13689fe31d8d3a4358b8245fa5f645a44db134a00e26685b289a84da12ba5f97c6ccce73e44db80d82ba8998ca689a96ba1369f1a7f9857e15c9fd97f9e05215e9fe57c6e26a8998ca60ae96ba803899e16c8c9e22f889e7c698ca57f96aa4608aca82d987e80e8d397c6e26a8998ca60ae96ba803899e16c8c9e22f889e7c696a645e95fa82d8ace34e987a80ecc7629d875206c87457c6e00e266a039136e26a0ae84da803a31a2669f1983dc2f60b852db23492d980ecac636295f580dc2ba136a00e8c68cfe35984ba7c85f1b7c69849803c4ba8998cfe35982ba3508b36227a26a8f78c7280345b30aea2662278cfe359a26a10585b28f78d4231ca01f2cda00f3078b89605c3128bb56bb94b8b0d16cd81626696ba136841616c84d27c65fcf71e841a71c581733f8d6610584da16c9f2226696ba0aea266329a30613184d20e2981680386160fc9fce7d885ce0db93bd803d76636297617f3c6160fc9fcd605d42a5d29816173814a803601710e9efd803c3f27f39cda7d781821269d5d5aee26a8c196ba6095f87021835516cc2ba33f8d6616c85aa0a7a51d5aec4da0aea26a460917e7e1a31a5ae5f8789a84168998ca633f8d668c1984a7c884c657f976a0e29f6f0db86160fc9f610b0e4820b05ee7186861653c5cc77b99f8694d9cc5143c89e33f899e1438c732678c7283da295758e1fa0aa450f807804275842bb1a682ba8c19f6e899889e8bb981e36284d260842bb8039f6e0aea266227a2ee17685e22318cfe359a30680584ca7c8a03a80d850e79260377c8a0367f0603b80c8d8a95260377c885123339e32) (ReplayFast.packedGroup 6 0x35a685b3b48f2e87765d7380a0fa3b78f2e97568571bf8f61a14c62e09ea1f5a13c5de5a351ab20091a9919c89e919684b173968da11c1e22186843008804607b683f33fa5da327683b173a651327cc9e3586837201880266168332e3a79da0bd30a15995e9a0ad62635d9631a09c42279368230178a4a0d3681f02381f9a06c6ba48b679b5a0a79a5168d35a05c54a158933199ac09299a67df180a7dda04c89a1f3680f3c88e31a02c08e0d5680715785624ad646b314a469a00cb82179630f266a30d9ffe122227a26588ce0fa88c67fb7ea86e19fdc08e9cf67f3174a651396c21218ba3760db8e599fbc08207c65171fc86ea058a515965c7e6058a595945c6222e6a5158f0c6ea8f067eb09e8f999f9c05e0d367e327a8f81994c99205282b5115c086049845699484099f7c60a5dc48db1ae88da92567db2728bc2207894a25387ca22f8d5d925c7e29254ac72b199e62b396492b1cac62b096359f5c56295164bf92f8e754c0c54a15893018edc7e68ed48db3be88d99f4c6ba236c8da2628859581c55e15296059f3ca6e1b467cb33f866635867c71bc881a9c267c3207a3299efc162931481324288119eecb561db67b7816878e74467b322a8d5d9ebc9ee2f546fb1ab86f99eac81e5c867a7155980d9e3c7269e367a32b09851272cbc2207a33227289cd9e7ccaa357481320489cd9e6ca5a2c267971d890399e4c3220278e255dec60a1809779832c81a832608733fa5910b4c7ea05882d2904a0859e3cd4234f8c6282d4efb3b78ef924fcede24f678b2f0a7395e2c60a17d978932cca0a2878cb27bd678727e8a0a2c266bf28286ae28586b29af678357d8552607677f0f7a7519dec22214f677714f852e32885019dccc1a357676f7ea86d15aed6825ae676b29aa4a59d9c1d214067630e1838a02d8ab59d7c38e02d85359d6c13e10463572f98ac673d47371cda3559d5c55660a637f193a37d9d3e74e7a2675329e84666d0674f76b82426fa422b14b853e08a8501993ca76993674b32a8d699d1c89625d674329ca1399cfca7a0d8673b20987d19cdccfe3506733191971d9cbc62298e56cb03096c99cacbc233f8d5e4b38d419c9c5ea0ae51ab1f999a9469d1a646a804d9c8c6f21da65b327ca5b183cc3f216246cb23f86c9823e0f209860872e6a59577ae4121ec49278239dea215a0851e6c9261e6601b8129fca15ea0197bdc6ae21188c977edef62b39df99c7e1c6296a6299c6c89222b82619c5c9f22808b15927c89e927671397a835a9c3ca7a34d66d70ce833214e66d3088a6d609b65b7040a6d296d670b1d5874a40fca621b8503b20f898a3c3502340e903e0134b47409902201340df2d18721036c0da00080dd417c22291b505b416905e013655f0b982ea254a55d9c1c81a901670322689d19bfc822274889a22887ce9a3c96e0b764ef262a4ed974c332974660f0cca60d88bc8d688b4f932358f91835ca5a83564a72d0a68d789d9de7895f131fd9f1116cc97e16c46ef261a4a51a9c6a61bb66e726ea6e599aca7699a60f7086a0f57c9c07a7c9658b23da5899bec13210066f7243a39590ec23290e4f6f26e8f6d0d2c31e0d24f5f1148f5d9bcc4523d3645f234897e9176183086a18199bc8fa99b5817244981590bc30690b65c3266a3ed1f5c7d61f4870297061830bda2cd327cca6327a2aa8978d651f0c84286047af1fb86ea1eb413725d81361f04ebf1d88ebd9bbc2960b766eb0bc821a09b92968c25f731d89f719b9c8461ab891e32488c99b8c5f217b910180fe04a73e878e80f66df1f688399b6cd7649966d722785399b4ca0a27e8b169ad8b0d9b3c0fe2c466cb1aa86ae28289fa242882e1d1874a0418b0d9b1cc9280a66c323588ee49348bb22e826d9afcbd21f666bb0f7835d9adc8329aa65b71aa86ae2468751916e5b6837631b916a3198b2c3ea28289fa134a2c9939e4e63bb60ab0cf9cea10d9cbd168c5a225d4b0324686aa1ab8b0282a66b326e88461ab914332a91419abcd0a25d522b1f7970e484d22a1f987fa484522b48a87ee48366ab1aa86ae040891a1d266a7209a4f99a8e6a23648d8649b66a34808d7648164fb1ac86ae93e570f1aa86ae5c3669f0f89ba199fe67e25ecd9628a897a454515724788461ab8c9a450c222232497b1ac884601280429a789ba0ae8cfe19186520a88976407899e25ea3060ae865219185ea45290564509162455828687d88d2200a4819a7cd7e462669b086a2599a5c6520ae52db4b682c59a4c6aa734668f1148b899a2c9169366687247a3959a0c58e140667f45c8a2999ecd8a45c667747b86ba47c667348e92261ae9251093c562093476b05b876a1f363471ba899223c86ba078886a3e48eee3b4a345847c816847666f265886d99ac8661b74f9f2378f9d999c912848666304ca51d997c08a996ca6e1b859b767099b635d99bd64fc41e6ac593364f993235d9939985e61699697f635c97f1996cd7635f97fd6d6caa20f18a66)) (q (ReplayFast.packedGroup 6 0x88821a199696726689cda58c83e3778df23c2695f266a315a56e3822d49f22357692392588e2260a92186ccb122c38c9a86c609fa56a09e81a8bea81b695b81ca07a301a081a46c902267a91931cc17a31c63d3086826e9ba818e8f4607f333a07da55c3b60ea9ee9a54ca962cda67da53df920e79f395aeccfe5ae61270f8a12581fccc681f694b074971a18f8501a51cbb692b694380a8a5e9a16233220a2323784fcf0bc8fcda4fc05a28d871a21586c624ac92a2b6693b1189f259dcc99a9dc69373268535191c6460ae6933880970601d81f9a4bcc82396656b1baa569a4ac4ca83a60f30a185ce83c69274b38c1e8b469233ce89c59dce7729704137197a41a35988c622a8136902677333f8c929dca26234d691f17f868a87ca8e9881e206343a471a46cd3e3378ce22a6872503ac21e03aa0dda45e2fa8b4691334285de350690f22b889209a690b2968cdda41de7aa419dfe10d841a10c9e8a792845e71f6907a429d9a0a99c7e021a906131835da42c08e84ea90727c8a727a2842a10f9e4a9449c7da12c5caa124d6b3248d691b7ca621b763cf1e087161b04bf324489dd2e2c4162e2480b2fc880969cdd36781848e77d480b1ea880969bd9aa6908d8669359cf69b9a729e08d8a35c99cd871d8d261b8d926315f5b30ba1c57b6c36e74e5ecb8f3867173adcea2ff8c0a7b65ceb7b28bee7b15cbf7d695fd727dcea72f843e10a9c9d2dbcbf22db690330f84e50d2c0620d280d1a3fc11a8458e3f0598dce38f68fb28f834d8abc5128ab68f70e7834da3cc6123e864f3151a4f1a3bc30291168eb05882120b361432f0a2fa850635b20ba359a39c30e8c546fb24686fa01380ea1d24efb93b8efa1ec687b0a382dd98bc3128c54eb73ada4ed3edc8223ed5deb058860a0b2909e77a417308782f205c82dd2dcc4222dc46f71bd875169dc7661f65a6f98b9a6e3608d9669d5a6f69b8d8669e678369c99d635d99c569ccd7a3638d9269c662fa1e99c9525e67a4954a2325f89822619495283ca222868a0e27fa0a50d2e62e0d266b32f58d5d0b0c27a23989860b0566b9ac966a5988d7e59c66b39ac966635c965d9accd76362966d938c3022c763571978296906971e231a6620bb62af8548daa95989e61395fb328e871a0369fa77ec86c17d6d60235d95f579ade7e792857e79a412f0bd821a324a2ad02ac26e09980aa01d812d3eaca660d840fb3ea80fa7d6a35635d9fa58d5c0fa3ea9f5a8d596a212fa8e58d5e1827e98d4e35da526610981e1878416132a6fa80ca4e27d85fa786082f69e0a8e68d59fa6132a6b1a39c2ba94967830ae98299acc2ba58063570ae976d7e9c2ba7e9984d7d6cfaa03ea182194a5261a384ca12fa6fa8d59f5a731a4e235d982a5db836e58064e360797628f9c36e57d5f5b7d68d769e05f5b60a85525805cc77dd9f5a10a841a1099cc58d5e4e25a84fab03e8faa132a611823c84e21081f934ccd328f95cf78d59cf62b398793eac0b203e82f608683962aca2ae94940fb0bda182086a24e19289720a4828e0baa7760cc80b23eaa08e01380fa01d826e919891214d8502281a1ce0e384ca94940fb0bda24e0a4828e086864a0baa1829dd80b20cc8faa823804e927825e14d80fa1408a0683a608f287802614081fa92785353eac21a0bd864a0baa24e0a3a1829dd80b20cc8952241a08e3eaa6b2462a2ee35d9171823c90607aa08da38cc4213e4533267a5da14c8d35a37c09aa36c05603464e728e83221b08e9238a573b237898e5cea4e6a1168673258c8e28aa1fea1968d72f0a475a34c02a0e34ab72ad8705a33c67a4c0a0999bfcc8a1494b532d48405928c9a6260a4a1073c1ce07b4fb705ea6fe0c0894a25487ce24ec8c20b7488b0b382ca221888a24d893a1ef8fb635668cb3458d5da31c05628c878ea30c71a1b068bf2678c6a8ae68bb2e388d9a2dc8368ee68b3324a4912d5cb5610268af078a5459d7c30a4174ca314b8a06328a75da2ac1e23e859bb6708d7e66e68a70888c9a9b568a32bea19da17cd9669965d70b382ca220a85d1eece029758ede21e87b99bfc3029bf60d7245a0d5950c8d2950485b234885913bcca213b64ef235a4ed9d6cb569d6634b8d3a34908bc22608b4ef32358ef186ac8de86a633b237a33916bc06216b63471faa345a27caee336689b2e38d59a25c90231aa2dd891c89a8916893180860a5df688f345a4712bccaf2339688b05887b5a21cafa3375b9b2ab8bd56b4dad26e66883213884a13f687f18286125db67e39f88c55a18c162a18687b6768d7e67468773ce87b1a1cc54e3df686f6948d7e692686b1fd81622e6a5d60b368672bc8cdd9e9c20a0b367239e993092bdc81a9c84aeb2bd8ae9a18c60a0b34aeb2ba8a29941c84694164c32128c75093c20a093485b25f885924cced283e893a24ca4c124ace923d54923380a0fa3b78f2e24887b11edcd5e3588b8e17aa5d60b2892a24d89c63ce87b5a17c92a271464f32a864e) (ReplayFast.packedGroup 6 0x10b8e323e28a866f0809a046839a291832671c9eb606f8e8f8f38d9b06a9e0d06fc6a23a38ea23668dbe06f80d608f82428619d8d3e2dbea2a19d3938cce323e286c610b9c7a74ec3c671d818274e5c7b0cf8e321b1842e6fadc720609d3538cc39a38c86c60cfa0fe6fa8f5a36ea5f66f05beb0e68a463008ad56f0dbc26f383c66f25bc30f483de77c4e332918e2aa7c8e313e2c39a6f0892a1b1842e0cf8f896f0c39a1b1842e0cf84860038f8b3a683de3e1c19e71c4e9b6ec81826f0400f027a59e0278a462b58b627ee800d219c6c610a833e2d7a9eea7388660e683de0f883c66f69e9a78b892a1218182750492b2a1871a0188a4693983222d8a119219cb5e0cf892aa7b46c33328a4601883c221986c22d88c563e18add219cf8a3a646c7792a012219833e77d84161b183560d6808e01e8a667649bd29169e5e0f082424ad492b1059f86a7346c70cf9df62d79bea8e4839a8049e5629188661c2833e77d8b5e1059bea849a93a0f19e667979bd27888cca2a1892a2b6a93e71e8f5676480861b160130cf9df67b7c4168ba5e47070a2ad219c33e77d9e462d7833e77d8866872839a0f89e5e28c83c67888a866f4871a1ad9e4a1059bea799a012332808e7b78ada71e8f561b1ce921b161cb0cf9df6105a1ca8499e5d872c33e77d8416a0288666f4833e77d84168449e561c6a0137649bd2792825e090930d1b1c0621c686c621481fa00ea1c9791e1327954c5b01e8355219c33e77d84167c9433f108843a71e833e0679bd10cfc42210e9c7a2928b5e0cf805e219a4867ad83b606a9e5a1c58c5974fc3d68b94c5b06081aa74f9e5a0269fba8f348672d78422a7aa566219a0120909e49219c42210e9c7aa7aa566022805e0308a4a0cf834e3838e1a8579eb631688667994c5b36a823e07d81ee21481be0749e4630f8c5aa406567108843a71e805e292834e3878dba95980c9a7dcd0a34d4867022886699a81fa07d821683769eb0ed9e49959c09a0609d3d921e9ea7825eb777f84227925beb105a1569558a7a954a1360e68052025807aa7d9bea84983c6a7f9e6276b9eb69219ece9d39e3e0c981161a88a8602780d636ba152366a566070850a0d99e75a7fc42e7649e567979e4a788871aa318242027a9fb3a88dbe03569f70e684167189c967229bb284983c62919c9271d9c7e1c68a8602782420358db236fa9f33a48f1e1b08b622b569cfa739c8271e842a72569ef77d9e1610a9e01a7adeb61089e55804e0127645773294871a0ef97723868e228578f1e31589e62b66827a7a8436a0969eb798841a7a761bf30ba1bda79ca867fc5beb6fa842e6f466bb01ea6b9a78c0561e1800da77e9de77d843279369df109841e78069db2b6a59a0355edf105a5568248a2e29c9edda75e0522b65edf105a126015808e7b783560e683c624a842e7b3a48678f8a86027a59e2b6492b7989e5e7959e22a31871a2a18929a74ccca4c964877b3871a7ad5edf105a4867b7664379784267a65edf8248a6629c9edd921c41610b9e668248a669905edf7b7a4867b369cfa739e621099e9da73c43e10b9e4d7a3e9ce7a38cce7b569cf3318cc27a166437928cca797427303f8271936e64259c640f245a40d90ec916326a4d921ae43a618864a96b82320ba886a62f89ea631a1d235c98c2a4d8c9a825853ea6bd6f6337643b21a98be27aa30b36098c521ae1d208c84d2618944661085ca21a82de13096a29be85e680c9e4d21ad86227a98c6a71828e08c929645a917221a931e8c2970521ad44608f886a62b96b273480920734ba3a6ba4ed27ae43a25ca1cd21ac23e21481f607898628749842a73828607888de172a216263a28a37a8ef621a8a4e3788fa6398916645b85ea19897626318cfa5398d7a16285862cc8c3e3158f8227a8ba23218d59a73dda217c976189fc602151a27da72c98e07885f61728fa18a8c91e8a869c73618d7a63069c335d98693bec7623be69bf1748689a6ec1e221a69b726796b231a9cd234d809293369b331a89028e569af3bb8ed292569ab17aa41b324a41983bc31683b69a7263a8458b3c3068b388a2a6842af26381e20ab4b072c1a975864cc9286469a30c1a2ed539c9aa263883e0a18dde33e94e5a67c99e25d699b244899a2738c6a73496b207a8736337699708682f29bb69930c38bf1999c30e999698f0fc9e4da62e1fe8e5698703f8269a60cb4a1db697f22f8749a5ec6262e98cfa35669772458755a30c33a0cc852d28ec49e35595e1003ca3aa304007003800614484e6a5cc9e60e0696f7f69f961219d7d7fcc37e8148ad1705dff21c69c156eec0626ee69132e0a91126bc65e89a492f1fea3dd1efce023b78dfe26b86ea058892e1ef4eb715681e20318eb553dc5ea90694f59f7c60217d98e916fc33a0cd85bd54cd5121ae951d53ec84a14054f79f794fa54c85f253d54fb17b85fe53e67e73a88dbe033514326e91419f7c5f69f75773294a7e5146c57e120851a5dc696b)))) (q (q (q (ReplayFast.packedGroup 6 0x198a7494e9c822a6447bf5a78866266865a5a382ba0c5a15a8f5868e1ef52e32cda7ae85d5273973a55132ec8668ca81fe27649cb7e09d721219fc51efccfe266a56e89d465b5a792e219688665b494028d793ee23b899a27293f63cfa8e62c9a3be4e992724fe889e082a2d28998b8e17a967605882ce1ef93f232e88d9196d69e5b496a619e84ce19652e35b48866266973e50196ea53a92e28ef56eb3cf88654b8c86622788fa244a2665cb92e217a96db6bf86863a356d336396a95adcb362f54a771d1a97629da5092ade16a2ad40df23586ba1f886ea037569f219969788d81b69705687151a2291bbc27a3e742c709e86ee87982c5535c53a0f6c3da97f52d7088853a18f8f694b1de3a0ee9df133bc222981826d2b9cc962b98ce9042c8c682b810a33ba0e122dc20ea1c48675a892c65a388668dc449326788427348c6a5ac8cde87886aa2988092a1088b63258c8e0738a2a1c984914b1c86613496a25ab8d7e5a950e72818cae435c50214d500f176863e1a7487f267890231a96d5219c87e5a384d221f968e8c196865a8886621f968e5a9900e4fa82120ae85ea09e92da200969503ac1028c480ea0978216977500f9a594d521fc87e8e996a121fd6a28d9867a21fa8b2247865a403487f4398c5221f8bc221996a24b192d616c922a435a2614b5c1e24fa50e721f90e33098cdd21fd6a291da365219c8665a796a221fa362191a6962678cfe26e974643585223dcc68e0ae492b261827a920a37521fd6da5aa48675a88c9291d8b8e21fa1e28e8a3964b589165ba8f725caa2da5c0892a21997153dccc9221fa1e28e589165baa3a24b58d96201968e9488646538967a5b493fa2618f7121fe47689a85ea21f8c663178c6a5ca90e64388d96934968e59e97168c1a52219196b653896d2084828a0b497016f8c5466f74edb95f8ed96f7c20e6f5cdde8a0a3416f0c7f295a56ff0c2a46d08ec036012823a7bd56e7a559c05404c68a87ca0b9403cc9291d900e404a2623098cd9219c982219492b24a96e61fe96fd6ecc30ea2d5aff09e88dea2b5ab77348c6a2679faa9005a730e2a61a329a2d1604c2ea0b988c625c8ec51d6c38a984838628280161d65747010804a0a8a5055c2cc5289d56fb5c48d725c256f35be8d725bc56ef5cc8d725ca4f8b97aa15634e4f8792f86893a6c3169634e8f263a8a938fcd8e360974538cd73e35e9741366c27a9514b2720da329148c99e33f8521290c9ca2f0894e91c49f71f9a25121fcc6a21f492b24a87ee8f1492b5bb87e65b8487726089c5219e85a92546c709ea5691b0c90e8ea44932ce8d35123c7ee8f7433f227a3bd046c09a1c680d29668add033d7aa5fc8d9236197fe91d9801003c33e1b1842e0339c722d7a9ee003868e0609a7206a9e0e30284d25d9400f0cf86c610b80ce71c800e7829eb62d7a9ee105811906fcd864ca411b0229afe6be8b2606085e674d819e06a856e3429bca783809a0469e1a124899e43b8d2e0568a2e2989e1e7a3803a7848c0a06f81fa77c9d8e016848d124c08a04843fb298a431046c11a12587aa38f83f9123c48e12486c20349e1236f8c063328f1e2b746c330983d613544931c2871e7848a623099d3d123c39a0f084d63099e11120cdae03241bf2a183ae02884867fc40cf00386c610b81be7b79c8a03381aa7ab40cf105842e722a69e7ac80869549ebe2908c060608476a4e9d4a0f19bde78d871e03341bf00386c610a8b5e105a9ce7a48a7e84d40cf2a183b22b5a05283f400f06f800e1b1842e0cf848271c9eb678480ce76382421239df25bd9d36366809a0188a461c5a7e68f3448f763824210b9c720188a4602783aa06a9e0e1c5a9fa8f340cf0cf84821b1842e71c81be105818274d809a018a2a608f848e3a88dbe06a80ce1c59e0d123c0622918e8d120c1be030800e21986c610b84160c99c92021848282489f611d83c6123a2a678e9e8679c851203086b6916a6d2604871606a9ec1123c1d25c6a76607b858e919a779120c416021a5527b59e8603086b676a825e09088567a384810c9c41684941bf00386c610b841606f83266eca69e6f9432710583e60679c9106fc33e6f2833e0c986c5003c33e1b1842e123800e1c6871206f9c71123c00e1c4871a21986c610ba93a06f9bb1120d32621d931906fc19e06a9be1003c1be21986c638c842e105800e11d8356a4e835a0059bb227b838e71d83b224a400f10b841611d8482721868e135848e71d8a861219c4e0639bb2018800d123c48e71384967268aae30a9ab60e3448f2af86b6063819a6ec874e72386c271f448312084921239c76726a0367134e3306f8abe1ad86c610b833e71c819e06a9eb66f29e0e1d386c30f0a255003c3b2003432710b8f8506fc6c610b833e06f8052018832671c819e6f243276f08a860e68a4610b84160f7a5526f58e9a6fca0fe332a9d506fce322a189e61b1842e0cf84166f081be0f19e2a71d808695486c279041bf0cf86c6) (ReplayFast.packedGroup 6 0xb5c8821238fc63fd8d820b590013f1ca162878a2628289fa3f0a67d09cc2f209c4fc30bea23527dc882123856e41e8fc226c9bb241f899a5d18cfe3609095220c88227d856e3f1891e19e88461ab8d864258c92450a7c93f1c88227d85f60a28d863658f463f18e865c84fc74b682029b991893d1d15a1f787ee48aa6aa4874e871ab88462479142324867a15ba7c927dc48e2208fc245686aa27d9cd23618ff240088d23248cfea228fd127dd15a1fd922a3fe4883361918a365848e45686aa2208ffa3ef9cd248a93fe91d85ca3fc8fde2e38fd28f78f2e3d18ed23a18fee8eba4963f1a5623fa4883086a6e5123c9f640189be1238202220820e429916246893fa5a68916491921a263a81a217516327d9006123820e42982022878a2627e8a16282a67e3619162377a1fa3cca3de48a92664ff9821458c9be5c88c927bd89024ff919d123c48e9a4916141cc6aa7349249123ca1e28989fa2858a0a45689f6401a67e237907214293fa24590a617282863e78dde078898e6f58c5237aa1fa217855a3768f32337824a5be8afe495848e48756fb42e90b21c5a3dd429d04236196fa41350732878a2627e8a1628289f6401a67e5c5901e17282863e79bd63148546156a42a429500708f890e4fe96d2501900641c970e5c5d0465bb98215c3c9c236082d641396ee5c550734928d8249482d732482d6502500724393fa2708202083940a6088c92360971520ac82a5c349f75d0856e27d900626c899a5d18cfe5c8a9ca41350072858a1e2898a0a27ea67e4019702a729041401c6aa734a27a83e8f2e4019022492922a89450070a285f6082a9ca4b6922a41148771f9887527dd15a5d086aa4258cfe73489ba41c856e4019746377899a87e907a41b8f3227d57433618d825cf907a1b0907d5cfcd8208f973e24396d25d093f68ea92495d0e3aa411573f36190424fd97015cdc8325c357231aa9cd249457031aa97015c5d25e46e82325a757037349245408c6aa009804a010803673490215bec026012804200d8b46198a2695bcc0c670956ef1519bd55bacc529bd42d789a82d688d56d31aa802601296a707ba66d5a7cc9a502567734296755a6c9023269ef508ee382908823959dc9be0a5a505572c5da34286aa0098a1e01289fa34f81ee99b8c7553be42e53accfe5d1540b26c890e7bd5403a09a9ed275c2fe27553fb32692ff26f82327bd52fb2878a2627e8a16282a67d4b9c99e21b495b258895a23252df1fe98952dacb222928b6a843a0214b4dca673584227414f2366c8b9a5ec4eab94f8d41390cf223904da39909c91330e6924b748cf2e0a325223ccc24b4865222397fa3eda9a23cf97e224288fa60097c25fb97ce8d19425223d2d25d882fe911a3d63ed89aa330864a88da9a23cf899a23389da1f7888e60897fe5f697e65ee97c60838c8a20f86ea1ae8da23c08ae23aaa57a9f4488f26a8d725df97be5f297de5fa820e32286ea852883e2234cc34b48cc20bf86524bf92f288d8f3e4be8d724bd52d3194976e13492d14b7c9026ad52d335f97653aed76e38ccd765da4cc338c885208682fe3308eba247a25a09b80ee8f4912701281f93aed76a3ae98165d84ebb1948d765db4cc3194913633080460088e32214821a0bf8e3f07ea25938cd75e0bf821a4a5864a19489be2418e3243e92c138cc6aa7348cb1330d12e35d8d724478f3e4494cbb79e9d9e0909bd909cc21a09c49d719085da1a748673b7a495203c65e9ff47bf31a8d3d1c8ccfe9e64313a69a9ba293a7e1093cc9a243a48d07fc8664fe89d635e968e330886626681fe4fe87be8d696f107fd3fa1ef831235e940a21993fa32d87be0c48e3e38c81fe35e97229f0973209385623ed94ee4fc96750c4c866266824e08f93fa1ef8cba0c48d725ab431307f969a219881e5a9424f07f93fa1ef886626683124b9824e35e8cb90c4d3fa32d87be219891298b89ce5a38e3e35ea7aa38c424f4fe87be21992e64b48d7220792dd07fc31207f86ea4fe88ee1ef8866203940a09397423638ac21fc968e1c883163aba3d62b897325c481e293b424f1ef880e502831207f93fa23b886620da32a5cc898e078a9ba3bf8d4a5cd824e3cf94ed203d3fa35e968e35c831208f86ea1c28cb61ef88662668cba1f78eba50094ea0c5a3d620396ee3e484c65724ebb4fe8d7a5cd43134fe87be21983124b98d7a35c968e33092dd0c4e38e21941ff4fe886607fa3d60c489d71ef96ad0c4cd7a0c5968d07fc1fe4fe87be21989120c486ba5cc8d7a26689d50c4c8664fe87be3ae831221c968d3aee95e21941ff4fe87be21981fe5cc96ee35e968e330c99a85641ff1ae8cc207f94ea8c38865330d3fa1ef887335e9895091c1e226388ee3ae88723338cc2091a226a114ebb3ab8eba2b88d4a8bc54eb4fe87be5be54070c0a8b54fed69e5aa49d75a38866275a62e07f4a77243a2f620a8afa88e899633788be29d53f726381e2184a8f21a19afd4fcc60a6bf53ef)) (q (ReplayFast.packedGroup 6 0x3fce35e3fbcd7a4974fdb8d790413f4c8461ab891a4508d7a364a35e4974de70bc821a8c4486f32f84da0e482d621b88ee37988461ab890a3638fd23f68ffa45087b13f6e9ca35e907e4998caa4bf4fd36088d7a4998fda3fe820e5c54de7363904521bccbe0e4886e363924921bc4da0e48cbe0b5802623f86aa267886e01281ee35e8de63639265379c56e3f488ed32fc2d62858a1e28289fa829465b1aa8026012899e07b886d136c65a0b584da0e488ef4be92623649255196c2d613683921968fda23b8d8e26c856e1aa8026012904a3ff899a33f974687391b2151820e6f596a649348ef15b921e4988fd241188ee3fe96d24928cbe48c465b0b584da0e4865a3794feb0868cb1379d2621eccd7a499465b0e482d61968d8249b465b3638391136c3920b584da19687b215b8d9a26c8de5366d04a35e904d1eccfea20da9928caa6c21ec8d9a3fb8d7a4004fef35e8cbe4944feb26c856e379cf3e3fc4cbf2648cbd366c9929b08ffe4938cbf1ae885d21ccb8207f47b321c9235196c4da0e4903220da9928ca8fea485a9ca3cf9069136c4ce13683920b5915a196925a42392220a287ee48d87622609dea44c465b13682d627e8a0a2c58392364921a42e8ace157856e2858042282803610491220e3817e27244db0b589fa2828b160e4856e4568a1601080361368d9235e921a42e925e4ff8ace10491220e391a20db9f660fc84c219644db49690ca4888d9a23887ee46c9236412a6e215089821728de627143931ec90ae0b592020098a0a27e80360e491f68e38fe615984da4798b160438ace5bc44db8d7a6c90e4c2d69a882d648089c21ec915a32f92020e4906613691e61ba88e633f91ee21d8f2e83e8ed2913a452a0c9191136c39242b920296d88323f9900615991ee1f99e810e4d0ae4808a0a00d84da479a5b620c8fe615993fe47b91920e491121f99f7d136c9fa282870a2c590ae4808ace00d93fe464839213691111ecc4ce0b592021ec8fe68e38cbf99e91f91ecc6aa3fb91fa95891e60b5915a32f9022444919247e861648085560838c821ba902e47b87621f88f3e47da2523cb8e563b4852691484a21ec50233cf91f6366d3fe9a84cbf3fb91fa0b5915a41986aa95891e61ba920223d89a6408919232f91f69a887ee32a8cfea22911132fc20a23d88368ca902e47c883e07891129cb862237f8cbe3665023419820a0a286ea23d823e26986aa3208556186a44e951902237f81de4018f0647d883e99b91f1408c556320820a1ba88f6269a44e37f9b0a3c14ff326694e93fbcff22f982d615b915a28580422828fee1c2a78644484122f58b9a80283f212c968d407c28a945500727083193fbcbe60b58fee4804ff32f982d64808ac23fbd1e69b2a6793f6c56e3f4c9ba2668cfe8bf97453a9cd724814e3f1aaa32a99d9d251cae88a446448f492973648542d71ca848e0b586aa2858a1e2898a0a27e8e3e47d8fe640ba67e47e922a5cd9cd23a991e53f1cf2e21d4ea747c81e299da45d38fc48e2858a1e2898a0a27ea67e134917933cdcd207e4cef99f904531eca162878a2628289fa99f907d2d1c1fe1e9e0aa727472b247848e0b5856e456804200d8cf20c28fda3f18ea61ca87a631e8b4660891564fe907e44a817e6b64b4717a830a009804a0108a0a00da6b633b91962d188e21fb8e3e080821a4168f47920a4c938fc30a1aa80268969cd24494c7b1348a1e01298220888c9a43547a7247a75e3fb98211cacfda45682d61238cf21ca84c61428a0a00d839215b8a1601084d212e90c2104912a7db90f11cad15a0b5848e33c8fda1ca84d241c472b1ca8286407472b3a985ea123915a0b58cf23f18fda1ca8cfa31e80c2214802601281fa234883e0c2915a896a49e080a02a38f8abe1e98fd131ec8520c280260128c7938fcf464b6472b214848e45682d633c830a009804a1ca8c7b07e825d1cad15a0b5848e33c850a3a9830a0108a0a00d80fe04083921ca90b2489812e41a817e44581627b6472b2148c7a0c28abe009804a1ca820238f4c7b0c28026012a02a07ea49d1cac7ee03088d220f872a31ea2ca80a4ea712391711e9cc8a1ba89a61ca8ea63c18fba3c587a63564cef2478c9a8808cee4b5a2dd3fbc91e92488c65bf4fc73f1904226397013f6c48e4be4fd30c2825e9a6810241a4fc7261897e4084e8733f8c922858a0a9ac4cf32858a1e2898a0a27e8e8647d86aa73491f220f902e0a18fc23b491ee9288cf29254fc347d87ee8fc91f13a1d1e69ad89f799f91f9123e21a0b5915a1aa848e734899a97089f63f991f28d6883640b91e68d191f933cccf233e8b8e91c920527dc31688d48834139252499a346489448f0b5a2360c591ed0b5c48e3f6a21a0b589f6220848e4568ff63f08fc63a1925d3f1d70233e87620a289a62858a1e2898a0a27e898a40e8dfa99fa0a249591a2326a19e9ada3a22af921a31480dd3f0c88248b42d7220848e0b58fc63f091713f1cff65018ff9) (ReplayFast.packedGroup 6 0x918be249547b3190810e091a6da495424709186431908ffe0438a162828d6a2f387b22208e8635c904d3a1c99a3ff810e456a3162668cb6009804a5b481f257292063f991f22e481e276c48832668cb647e981657247b304388821ec4d6b1908a16282a1222f58c7b227a2d1190c6420438d8e45e4883363810d190c8821908ffe062810e45691fa47d8ea640b8cb6269a3824648c82084a38e9b296d23f991e647ca58a1ba883e8ada43d220c10e19088822f8cd9247e4883362810d190c10e1908d7604386423ff86463629265190cffe1918882190831649748830c59255190cd7204342fb35d9139091e67a043418b0438246415818a0be86424758be2478888247083068c38d7247648830be8246190818a475810e41588822f8d02a3f8a42e470856226f86b2211899a5b48cfe87391d225d918e26381e209da43e88a8dd6314a1fa4b2a275220cd7a47846430629172190905520ac5568ec465b231a4210bed05626f810e32d821a0be865a20a89123f28cb120ac65a41582fa860818a0438fee47d465b4158fce0bed056062824647589120bea12209191e2043865a35e91c1196c9be24482fa32d865a254a62d062c18a415448f320820e3c042d72679675062c10e32d824645686aa1ab8d920b591c29a882963429676197a42235991ee267889e2318b8e1f9a0b20bb818a3ce81961d242d70438d7609189d69a591e1043c2d6415848e266810d08ec316911410f08e810e460848e243915a273882a47ca8e620d882e3f991fa40b91e68d191ed20ae692460423b460a0ee123410f1239182091915a08e8c7a04391e226c91563f8969e08096d240a91d2093a862442424f237898e37e8ae25baa845043cc7a460848e26c823a455915a0438be62f8923a400a5c220b96d22f98881043c9b245586aa00980368e09002499882a093923a48990d204387e203188368caa67270f4c7b460848e36086c245e46c726c86b2211899a9ab423b460848e0b582464568026012804200d823a46386c64698be236091b92f8ce8646046c720a919a46587e22f891ba32494f6a32940a2e3910208086c64094be36ec973e3f7497b09e82c9248c1fe1cac99aa44423b43f8036282839601082d605f860219e915a287804a058823a14186667599d5a1449d6d08ed15a058867a00d8a0a01082d605f915a285823a2f8867225e918908ec48e26c91822438c923a19bb208e464326696750b5c2d6460a37a45c448f45c82d746082d612386421ca89ae462472b091915a47889c22858a1e2898a0a27e872a47197363fd472b1f9a9222e3a475190d15a46082d6123824619089c22858a1e2898a0a27ea67e47697364718fc62e99109190d1820b5848e456872a3618ba6190472b361915a2758a1e28989fa2708a16282a67e1aa91fa7349736479a4963b48fc1190c9d6444448f09191ca12389ae48e448f09191ca4568a162828d4e36191ee2f8911a2e982fe190a1d27aa911a18c91990b5c9c22858a1e2898a0a27e848e0b5a67e48c42d7460848e3a1915a31e82d649987e62229129123d182091915a5cd9212123872a2489062a2390962e99051248d15a09191825cd9212123892235aa88e40192062229111401e88e361918935ad73647291c623888763cb8ed27dc816244249235cd90068888d6a19391c644285ea46386ea2388162248a8e9401d73640888e240188763cb8ed27dc816243f500741692391cad736401901640e88e2a48872a416c88a446503b5cda88e408d2262229115405d736405448f5cd9212091915a2e39006123901741ba92241a448f5cd848e48388e2484915a2858a0a1ca8d4e2f8472b48e8c923458729123d736484915a1aa9cd22f990163b48f2e21da3de238848d405cb8e5cda49696591153ced1e647ca4963cea3dd401d1ca4718fc7238a4963b48fc53ffc246452488b0588ba618e87ba2224c7b2708c793fec8c69244ff799f91d93fccba67aa4fdb078a4f12fcc8362fc4fd3082827a940497b2e9863276242d72858a1e2898a0a27e8979091c2d609191810e4c3168f542470e4915a3f48fda0914feb261a32d32fc9ba32f4fdb23989c22858a1e2898a0a27ea67e35d9046499a6968c1907e44a982224a87e648c42473f483920b5915a3f698163fc8ffa411856e1aa802601296d22668fea07c924a499973a41f83062768b1e1f7a78648781e27699daa1c682453fcc56e35c8ff23fa904d3fcd6d235c856e009804a07c899a3fa900249481e20c58b1e9e192262b09da93fac99a26c94ed3f6d4963f4c4d20e44cbf9a594e923fc7e640d486f0589015196c65a194a0f5196e24e3fa44db50081fd0e4ccbe136839221b8d923f68fd2196a35e9ad8ff5196c8fe08f8ff2196a35e4914ff31589bd6083a35e46848ff246890a23f8d923f691a2a058ff66f792453f4cfd23648fda8d78ff232a89ba3fd8ffe23f9246a7293fe41e4fff23d85620a186aa7bd92fe080907a6f585f69f5924607792e5))) (q (q (ReplayFast.packedGroup 6 0xed95d22e9961d032c8aa2249b7e33a8cce6b397ad001cb8e25788a600187d902ccd566dc86966c1406f1c6963d01ac0b26a0806e6bc806a0009b5e02b83d26e183da6df8a3e0eea8fa2a08e223c780ca34a9b822faa1b9032db7e22a88926e28ce633295fd02cc06e6bc80026d788ae22480c20ed824209a92b602c83d66e288aa2249b7e339a9d102cc06e6bc82420ed806a0009b5e34a9b82a088e1e3a78dba0329aa602ca5f26b740b36e08332211884e02c811e013808a6dd90060619b79032c3b634a9b82a088e1e36e889201b88ae030826a6bc82424ad80026d7843a40a81fe6b784b65bd93223009b7d01bc842213800a6a9806607e81f601d809208f9a826dd83b6295834e3878dba40a9ade0328d2a01b9b89032db762959aa601983b60d38e1e3a780026d79b82a3196f66df406f21081f608f884e07e80766a083b60249b76295800a6a980660d38e1a397a15e331856a978850a0dd400b020a08d000c39e210800a3878dba0008a562928a5228f9b766e09b8a6dfa65e1cf9aa66a0806602780d2032870a090a66a6bc40070649b05000c0026a9800a0359b7601b8e1e36e839e0679a8202781aa03487166de40030e780020028e0e8548daa38780d66dd806e137831e00184320709af20a986860d141c301da08d001db6a6c186a21a4825a6bc84e20da88aa22b853a6d8851200181c23d08d9e15b80a20b69add138c84a213a681096c842213807609644df00280d66dd806e3878dba0e788426a0809e37380ca6bc823e07d437b21086d5035ce1e36e80d66a984de210837a1389a821cea3f5138c0660e78842213809e37380ca6bc823e07c437b0359aa6019839e0de84df01f80926a09af20278dcd0dedb7a3888f1e3878dba210837a6df8a867f9870a1b5437b210873e1b79a821c2834302780d1035ce223c78e1e36e839e210808a0de9b7a0d09b7e1cf86de6a0870a017809e035859a08f90626bc437b02288421cd9b7e99386d62a19b8a1c28cca2b64343210a65e6e0808a2a18c062b58ad21c28cca9269b89002c00a0e788420d040030e788420008e2a384837a0d0ca562928a526dd9b826e2a65e6a9834210c8d2a6da437b0008e2a384800ba3d8052017806a6a09af241b9b05000db72145839e210800a36a8e0e000a20a0e09b7e278a8f601b805e6dd873e6a040030e78842000809ea3da8fa6a08a566df873e6dd4377a209b61002c00a0de9b05002c4e26da9b7214588aa22b836a14f839e2598962257894627984de6d884e685c800a0dd862617c8622603869a3588b0255144df22a88ae0da853ea20437b1389b6a1a69b7214588aa22b836a14f839e212884e0de838200284de13f9b61137db7214588aa22b836a14f8962137862617c8d6263e44e36dc851622a88ae0da853e0e78966258884a21385c216d85066d8857213784e2002a97141bc842213825b09681f141ae8fa3888f1e86e5063210884e9fb4e2f224a745373c3a2017824298da8f5202c78220241671eaa4fe38b8dce059505b1e39ba5415c9ee27c8bd13bac78a6ea4e97235a30138edd02741878273f466f199a79e19b45a72cb848a93a8e3a0fd45a316985a102bc3d202b480b40187163a58eea20250537479f4610ea08140ee4d291d5037125a8fd40cc0627ec502b015a5f132fc64632f40df26280dd409c6526045023237a9b9405ccaaa565007291a3cd400cc92a504b732928b713ffc0c26ee4ff7237a9a53fbc766a514fe3266a3313f7e6be0434fcb119a69d11ec47a8034fc304fa7b92d5c13e2d54f4793e810d3cee6a60434ea783a8a028414e87043a349396e806a0b4e3f02381ed35acc962a8a029346c9863d14bf39498bf208680fa1a382e92fcc5da6138cb64ca8bf260a85563ae86161a39e7d2fcc5da08c864a0baa5ae439a92a9dd4be34ca81e25144bcf35c8d8e61b44ef34684ed166c24203540af02ba5a9076c59a076a095220c68e2204b0326f897622b82e1220e6fa22048ff6328d7662f48830b98292100486f08ca7751b1d3be0db9429146dea679d9e621469e3d190c30e2fc42fb24782f691842c307e804e08792c1091e5ae13d9e6d062c16218282c9043cffe062810e45686421b1824640b904219182fa41388fe22242471b18642091818a043915a13482c10bec6460be42c347d91ee23987621f988763cb8ed20b0816244442c391582c11ecc4d247d46c719082463ff915a266a35e1ca81fe80ea15a20d902e47b91e605287e238f4643456810e0628ffe09186421ec899a8d78836a39a32a1b18d7a62592264009252082856286a46c7190824620da966227899a3ff8d0a1b189fa8b4a266165a5928078d411eccd0a1b182768d7903640c86ea1f88836a59889e35e904e21ba4c5190c10e1908d923fb46430918ffe062810e8e08d9241091a2448977a09e8c82828854a3968dfa83e90ba2b88e76a6f90ea1778b828218d3a267922e314924643da7d22c09219091cffe04386421ec8646) (ReplayFast.packedGroup 6 0x187974918cc62618c9809371cd7e52f4dc335f984536dcd766124da787fa3a1367cd764c9438300696bd076c3820764d0f00e8ccb007815931ec5e207f4c471ae87fa91741db07689752faddb634a9dad2dcde8a77f81fe003843a8309c7d2c0caa29818b012dbcb6e4b19e292dbcb6e7a1839e7844b6f0e983ae77f4b2f31ea2ed2c3c20a23a8d192c0c2225c1a0de2c64aeb08482d12b6cd7e608473b281a179091de7e1ce8245292e5ae08c82ea21b90e683a495b0c280ee09747bb1fd81621ee48cb36593dd1d5c81a2f544fb13ea8e2311a3a1045e26204545a71569299112cab614e43f751385ca612437b9f7954217b955d0a7c40a2d584060a78975054c646101414f05381527c0842e72b415310e8422737414f7489f4a1079fe904cd2d210b843a7be41172458c925a4407f834a4ed014c8ca256813206488ca066818e210a12a0de8022014814e69f9b1a6be878a6c9a01601f80025bd806a0459b026cb83a2169414f210a12a053405306488ca04c884284a8052053dafa107843a000a0166c94053064819a063837a0248052210a12a053a0160fd8f6637181526be9b1a6c99ae229282a62db9b126cb844a99843f70538192066818e0de8052210a12a8428db669f87561b489ee27ca10612ca0ea0fd4757210a12a1d596f60fddb022b69af90dec8429c28379053c18e064884284a800206683f60534adb02783a20349bfe1c28a2e1b4414f0459a7e6be9b26015814e3728da62dc43f7045884284aa65a9f3807e00880521c296f601a814e3718dc236d8e366c083f66a49b5602783a203443f72cb848a0fd4ad710784266ce4133064819a23281326c6416f27ba62904cc8ca04c895a0668946063874a06489d205b9a7e6c587161e199e66618d96678416f2328132256819a2578946063874a06489d213184ba69f9b161c58786679920a58d96e267899de05b87ca947a0360039b026c983b201a9b1d256c1820649a9904cc19223281826a6895a2328132063819a1d28ad625184c21348192274831e07f8ada69f9b266c5800e1c5a6623578a5d2b6c1920669b192b5c18206689461348192274818e3078c2e3579a9a6c69b161e18a5e1c587126a34a5f66199e236199ed04cc8ca7bd895a13084ce8448182066856a2b5807e04c8002297842e1079b4d2b5c95e21288423098c2e29881321b486e22d680222ba4133210819a25789461308192259a66204ca6fa84187ca27c86e2005817e0b885923504a5f6b29a9e10881fd294cc5e3134a37015a791211c8465e997f236397f5279c00e7259e621079e15278ca660f88b11273ca660f88b0d211c8465ea8d925ff48473628d965eb473f24587490c8c09e0c8871e0168e251cec51278c47374ba95ce153974903ccd0e344a25e03c46df005a41d0f2c3ca70146930ef9e0116dcae628a459b240859a31b8cd9141c8a2141a351166ca62297a29515cc30a088a31115ac4c207f45072978ce90f2c3ca7e544e733aa02a2438319138c4861259f9d137cd9660843cb0ef9ee90e0c84e53e4377247a2dd0c7c31e4169bad0dac962350436714498210d1c33621288462d08a7228a407f21088a6224a65a9f3807e1d5431f1e18ee90b6c84284a425b0f2a605070c9629ec41871e3903101bc842213a81d000c06e12c80026cd806e11a846225889463519b660619a820009b3601b84666a984626da88ae224a7f66bc826a0a9824249d406f0009b3601ba1560619a820009b3601ba5566bc805a0e683c60f89b5e6d99b7e0278a860709b761c6859a36ba1520e0850a14483666d841c3000a2ea6cd406f06180026cd884222a88926e281c201b83e26d99b7e3398cca84a9b7e6a088a62249b761d4871a61f406f0009b360239b8a6a088a622a8892844835e6dd9b662999b7e339875233283c201b41c36d981866a09af201680026cd884222b8892090826a070839a0f183e26d79b7e0278a8628d8ccaa4f9b7684b870aa7641c30619a8209080026cd88428449b7621592be0ea83c26d79b5a6df41870009b360f78186a0280026cd83de061a7f62588946118846a35141870009b3601e83de061846211aa73e258894635141876bc9b660009b360f7884222a88929ae83e684489ee29e9b7e6dd9b8a3398856332965a0eba6066d7406b2a58069047c1b627340d7251889294640cb51281e262c40030009b6501ac84a2118a5a937400701fa659000c0026d7833221288460019b862ab80ae6a0806a2cd8a2a2968a6a29b9b7e6e29b76332977101ac06a02cc9622518d41001cb8e01a9b6a0009b5e258895e22988aa224800602c87da5bd9b7e0ee8d5e33a86863338bf659c9a7a13299d902cc00602c8b8e0009b5e25888aa2248d5e032a6062a89b7e33a83ba3339671032c06a6da86862e3896222a8d5e6a083b658c96565788b9a134966d02cc0026d7839a0f483d66a09b7e0178a3e2a0a8fa3888f1e86d400702c806a6da80026d7868600180ca2a883d69819a82)) (q (ReplayFast.packedGroup 5 0x25642478af8ce1076c1da08f869a17685e209182921a38f727c884925d781f60789da276c8d565db42930a4869a09181da08f85d60a185e2170849207d975e0788f9e7649c62314841e337a12676342931a6800e09181da08f849207d829209d9dad0a4c23e091849207d869a88d80fa1758d2a337868e3dc8c2e0a482af62b82a362e8d7e62c429305182861a685da178883e26381e20ab9ae26b99da27649aea378a16e1608e721d78cca0a88d31091c1da5da81da03e94f21a685d60918f725db42475ce8d765d8a3d65d741db3dc85d60fc80fa1a685da17881da1a39e523d38e1e9929ea6781843a72141db188862654b40fb1a380f9073d2764ca92ea4c98cfa189a0f231f8e663eb8d7635ca97a4c793223f8931503ec1da03ea6961a682e2073931e3679329073c5e2176869a17581da0b8a5ae9a581ce0b982ea0a4823210082461cd41cf17685d603e81da178a6fa1a682e296ba6960038736091857e89382329dd81ce38f80825bd84f6279473779483f23aea03115fc5da178a6fa1a6a5ae9a5824608c8a4a9dd96f60f4a74e13dcd2a7a38dc90b8c99a957819a276424713d9e6a18ca75663441db17885da1a680fa12488821a3a5ae88da69617581da21b84f60b886320919e5279a83f21cd424796b886e132824637341db1a389be1a685da15fa24e8928232292896e25ca9360f581da337457f0cc85e2176869a03e8492220868e96ba69617584f61d682e20f58632337800e34a9ea512ac17a9ce42e307d94524ca98ba0789d96764857e76842775d7940e07892e903ec69a03e868e0be821a06382e903ec21a605a696175869a17685e22fc827622382ea03e976909dc276388864a21a8a4a35f8d7613298c909dc6260868e0e0fc8cfa170850a1a3a5ae0b882ea7f084f609d815e7eb858a1448e6a39384a92fce6961a698c62fc98d1388d81e60a8d766094e0f100a6fa04e82dd175c5da1a68e0e54285d6610a6966138d7e1349845175e69688da30e1754e0f176942e09e85c23838e2237ea1fa9949835383c5da170869a50b8e0e0529835383d80a8c1984e383983e3899842266a15a83b984635c9849389c27a26382b687e8f326028d7635f984a611a23e60c892e60d4e0f8c1984e8f5a8963834db736d984d388c27a18da1f69c9984d0f9c07a0f9a5523374e1b267a2ea3864e1f101840227ca13d386d2728a54e0f36d9841373cada6074dcb5da86266344c172cd8c16865463318c974e) (ReplayFast.packedGroup 4 0x20c5da0b1822a18c84c61a38d4e175869a17898160a48502097a46603ea64a02087368e8891e31a826e08581f903ed81617682c618c80fa178814e34a8f4e8e884f208d414f05388b21038b52100801a04e8382823a99d140c5e2131829260585da0b1822a1a3869a06781b204085027c88f4e2d4840210189f22808b1214b9cea23f452f80aa9b60e0a49d140d81617682c618c80fa0538d2a08d84f2337a3a22968a9a2c442375488d7e549422b131868e15f81da0b18d4e03e85d61a685da178a8c2160823627b8a022818a0a32b822a2aba60e140a02a6058222439803a4b08c7613c9e8e54a44f30b18d4e175869a176862a1cd4237a308d4e08d8a1e328873a13c8502088a776981838e097801600a82c1140d29a4ba932218a83f22e59fed08dc22a981838e00b8236140a93614da466073422b14b822a9d98c9a92781cd160c402101802a00e8a02284838e140852d15fc2c61a684d25128d7e35c944688d944d0b1cf720b142e300b801607e42c703e85d61a685da170868e51481da4ca9816631952e0b884f660a84fa084861a95382c679f81de144825e9279e32988a02913dc91e8b782228808f6aa4d42e363484d294942930d5a80a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,31865277065),(2,55388813),(3,22859012653),(4,7316170302288301060),(20,8670640300698767),(26,16455825729186),(27,55397013),(31,19596479599124),(32,16518628061741),(42,1995748864155709680783),(43,62738057),(44,61974204),(50,16521157947925),(51,8460634651942958),(53,32408715987),(54,18151616032777),(55,4088545417140809),(57,6837403558417545),(58,3627838775071158922),(60,4602519489358691490),(66,8707407369032345),(67,105667),(69,8989158431622306),(70,1108825956161720947204),(71,30256771233),(72,4511425704489982596),(75,17556937457305),(76,4257390680306118701),(77,4602482998240951962),(84,17554924198059),(89,1025255083605281739782),(90,6838846671109764),(91,32274501292),(92,21381067399),(93,27971654791),(97,1967268543621765641),(98,10068167992557082),(111,17475173646872),(112,66968787),(115,4584393961219316248),(118,13288237971993),(125,55652501),(127,88108),(139,1922197201079376878724),(142,59085505),(145,4494186326666609826),(147,5179121528474974745),(149,31854777994),(150,30913940105),(151,21515020424),(156,33464598169),(157,28494027797),(166,6838640511356036),(167,4511848055746156715),(168,17487014969940),(170,19524392069132),(171,17487018174548),(174,66945726),(176,1792258147742013527172),(177,25953631277),(178,19662099985422),(179,19662099983374),(180,1043666891110413513750),(181,28639590047),(182,55413413),(183,11016497343630),(184,55650951),(185,13078217176206),(186,13078217174158),(187,13078081645710),(190,17137095488136),(196,215649430980113407581558491593241),(199,8318039591262733),(200,1894364944109677065),(201,61164077),(202,10915271776421398),(207,33215070940),(208,9293627412713988),(209,16317441463973),(210,1299467443392221702),(211,20079519484420),(213,23129574020),(214,30646816933),(215,15691170269828),(216,30645766788),(217,8456771293439527),(218,31733163708),(221,33484271257),(222,4474127651742712383),(223,10351220965264902),(224,55650955),(225,24471752326),(226,30917873831),(227,30914203270),(228,59091649),(229,30917873286),(242,2143214871364120891942),(246,61165193),(249,33465387657),(253,17067426218557),(254,31325260429),(256,25009673866),(257,31455795371),(258,31452124810),(260,31455794826),(274,1163753641891093773378710),(277,22995356301),(279,62215821),(285,25411275405),(286,31853726349),(288,13654288373124100),(291,3811435706829984263705),(292,65383064),(298,16593392080031),(299,31854514341),(310,8316454204688544),(311,16517127504438),(312,4294052922707957263),(313,8777844830323358),(314,21043475932690),(315,32812922551),(317,8773990363250841),(318,17136162006681),(319,32528492178),(321,33484819095),(323,32274470565),(326,1116234287738172089122924),(328,8988604915873954),(330,15831162245287),(332,2310192798877575644322),(346,123436),(348,27028450969),(349,61180553),(351,25953589788),(358,17144227412181),(360,4006951489216804523),(361,5569584889614878),(362,14658763566213),(363,2021137678232226313),(364,7984500744212),(365,2300987617160823145634),(367,17205419656858),(373,25953596461),(396,25012272703),(397,19670830431773),(400,63292057),(401,66945723),(403,34288009911),(405,25146769038),(406,34274623127),(411,8812474077639838),(420,3392488166030070281),(425,14327059314675206),(432,65397473),(433,12529505685020),(434,2254834587440967422636),(436,30657319109),(437,28506688132),(438,30654171780),(439,39922311),(440,30657317508),(441,147315368538553383839426681022998),(443,4087236379032089),(445,8178677567555720),(446,984109663875323186975876),(449,1163827537165161588665478),(456,8989089586329800),(457,17279518606498),(458,32405550765),(460,4439755275993715350),(463,8775229331048584),(464,4584116059671668760),(467,15970888681608),(469,8460704723608265),(474,27971652747),(475,31461054090),(485,2183160955518882316),(486,11689678545656332),(489,8316453934667821),(491,11759152459977801),(492,16591509831744),(493,1206513731101948720725518),(494,5174115778449661471),(495,17213347179196),(496,8670639898856598),(498,16383207118022),(499,14321487285390),(500,16383207117966),(501,2198916836179791387780),(502,16383071587470),(514,2003438906652758532),(515,17553714659487),(516,30256766665),(522,2183829455354737174),(529,17074701303854),(534,23380216818244),(535,850138489812765391385),(536,11970670340647444),(537,29220562311753),(540,63298092),(541,24202298039885),(543,17143552115874),(546,4475091802676767),(557,10915890115400217),(558,15353476362888),(562,8455807209590812),(563,32395844213),(566,2183831177381321289),(571,17074701305409),(584,32405550636),(585,2254761506879107541584),(586,1750498385116020253),(587,24202297252425),(588,14539608926469646),(590,13696692466830),(591,6039122466071680026),(598,25944205445),(606,19662099986958),(619,34290890399),(625,24202299093072),(626,4185333223974268975),(627,17074703682725),(628,15491466895520),(629,50689695),(630,30256767136),(631,30255718560),(632,16524007542949),(634,34273575071),(637,586255627069774972829385792),(643,65095288),(648,55624285),(653,1894048284760873481),(654,8948390297358375),(656,17556950074063),(660,17213354010290),(663,8952250567268424),(669,33483506377),(679,4494256488447059094),(685,2272956331818542517910),(689,8458015777018444),(693,7436843795895821),(694,16517135385142),(695,12674635349135400),(696,213845),(697,33483509464),(698,1043666891111491452442),(700,8777846453816024),(701,54366859),(704,4331666199229055129),(705,8775229331034760),(707,3418389980396057),(710,17074703667368),(711,30256763552),(713,63292117),(715,34288026272),(718,8354875116201114),(721,8316454204688524),(724,33737496747),(725,53303467),(729,25028547105356),(730,2021525594702891529),(731,15965241819177),(732,8425305854263352),(738,16524545476653),(744,3876132708717076),(747,3377775690813640562191),(755,34141696625),(758,34154340046),(759,32126883466),(760,17475181259285),(762,6660861335754772),(773,34154076905),(785,6677217972756),(786,17549016788147),(787,17212950832818),(790,23129574025),(796,27833757343),(798,50690604),(807,4602484304986602658),(812,4584398230452530326),(814,6625676968884249),(815,34283292353),(816,17143552112802),(820,1118157804029904973844),(823,65399016),(827,1145030521620654243791900),(828,17137495516292),(835,45164173),(838,1750498386051349014),(846,64084156),(850,221977),(854,13449173917031486),(855,34291182830),(856,34291182782),(857,34291178686),(858,33480855193),(859,8989220301000335),(870,17488084238876),(872,4185966819975155757),(873,4494256695673439385),(874,199475),(877,17488081895994),(878,207625),(880,16517672256058),(881,8742234029605404),(886,215833),(887,9998211568384537),(889,52772505),(892,221981),(893,19662099985433),(897,8531211309384866),(898,221983),(899,6556135951777430),(900,201509),(901,34156437728),(902,29046954149),(907,17209454072986),(908,33319338542),(910,4258729885460361228),(912,188203),(916,23130348164),(917,211767),(918,13216728019513),(920,211771),(923,4511425704497862283),(924,7444245549811274778),(928,2300843185038520583330),(929,603209015174944097327197318),(930,890952295916863828154178640),(931,2994940296313369),(932,201541),(933,11970670339856969),(934,30256766657),(936,208709),(937,11842745355919),(938,4259611841992947874),(940,215881),(941,1533938095213525529),(943,1016519721563463126084),(944,213837),(945,17557085586079),(946,1071499419523797518348),(947,219981),(948,211791),(950,3092013497195602152516),(951,217935),(953,1533796807164049945),(956,1071787896534284404744),(957,215893),(958,785430559880025483278),(960,7444104811786046486),(961,7588219999861902358),(962,7786378383466204182),(963,7516303143849202714),(964,201581),(965,7570346339377648666),(966,276136600307031751799606276),(968,4582918413139369536),(969,11842745355909),(970,17205151221402),(974,66970307),(975,63292063),(977,34288804035),(978,16448427742887),(979,31858448555),(983,31858448039),(984,16593392077966),(986,32932193941),(987,17555867407561),(988,66945725),(990,217969),(991,5588935808879710742),(993,1173121464878773262),(994,25278107813),(995,31860283045),(996,1876493624525753364),(997,1750498381620848652),(998,1588262417285523468),(999,4087236378506265),(1000,1659510221278818836),(1001,211839),(1002,31316855428),(1005,59088543),(1008,54105771),(1009,7572182309449),(1010,61164173),(1011,34274623129),(1012,10068165572442649),(1014,5047133657292880409),(1015,34154317454),(1018,5119507910001701913),(1019,16592989691593),(1020,4294122888136260655),(1021,23380213643801),(1022,17143540560535),(1023,13491065852421),(1024,34290911897),(1025,11407237869474308),(1027,25953136288),(1028,1173121464885067293),(1029,34273581227),(1031,2038411621419466262),(1032,11969020128410137),(1033,17549412613774),(1034,9291426235685385),(1037,3910831337905670),(1038,4602449189337400482),(1039,31328406148),(1044,2199420568770440624173),(1045,34154340069),(1047,14868013203609),(1050,1034912775656792148484),(1063,1750639124755791386),(1078,17143962132156),(1079,34290913496),(1080,33484301039),(1083,30659676804),(1089,45172365),(1109,17140997254809),(1130,4330716830105901632),(1189,21516594315),(1200,3843903804775148682),(1203,8989021002106018),(1204,4257390680292219404),(1206,1750392832935080982),(1207,17471683994185),(1208,16524814687404),(1216,12527377613369),(1238,15420046226005),(1257,59088537),(1275,34288004767),(1276,1533514712098814489),(1277,4474265143097881),(1279,66940575),(1280,8316453934678061),(1281,33483506335),(1302,8742592823282888),(1311,8953903055929372),(1333,8671391780514953),(1334,34290905205),(1335,16524812864206),(1337,2290824376312674841),(1356,7472852004801054),(1393,17144229513944),(1409,4041640382981767737),(1434,8953905211854888),(1439,33484292791),(1440,34291176167),(1441,4087237056412185),(1445,127713),(1452,65383060),(1453,16524814699726),(1454,8989089586313384),(1456,65382933),(1457,17144231355081),(1458,2471391812835619350),(1459,15971963998856),(1461,4494186806629205154),(1462,2995146723179033),(1463,44912293),(1465,1736990112672211292710),(1467,1533514919330460182),(1469,61165199),(1473,17135753573000),(1474,34284599413),(1478,32528492181),(1479,34288008379),(1480,17488218487892),(1485,33483494083),(1486,2292091768809470489),(1506,7894094072544799),(1541,59081369),(1612,4584398364667838522),(1615,4023835158358808101),(1645,4584398367353776192),(1646,4584116065034086464),(1651,17488096116928),(1655,14183085425233),(1691,4584116891571773518),(1692,34273317031),(1693,16386830994574),(1704,8318861532272685),(1706,14525079257612),(1710,16524812852395),(1716,4295285901542612013),(1727,2994939759442457),(1744,15691170269837),(1748,2347211329382389678127),(1750,31317905061),(1766,16524813900967),(1768,16034767653517),(1772,33483506329),(1776,534643409198532269978646),(1781,1533514919464677910),(1784,2995146326817305),(1797,1921998196476869644842),(1832,16592452820682),(1836,33733826186),(1839,17488091893800),(1841,6626366558591526),(1844,65383108),(1850,16386965454961),(1853,16519562064489),(1871,16524007018663),(1880,28664082475020),(1907,16517670683194),(1914,458919543002286356446746),(1918,8458015777018396),(1929,16520375747153),(1937,7009610039469812233),(1970,4582425770739182734),(1975,51726893),(1977,21222946359),(1988,15420035998287),(1990,6624298947344396),(1992,32126884011),(1993,45173385),(2006,17074301029544),(2025,9330740770671108),(2026,60132028),(2035,3068228997557279244),(2053,62215823),(2054,4258024965102663224),(2055,32140282028),(2058,33484820633),(2061,32122162831),(2063,4258307123239483448),(2079,8600954972960825),(2081,17555870808237),(2083,55388804),(2084,30646815381),(2085,32932193938),(2086,8738942885097529),(2087,4295746327954907708),(2088,19662508932634),(2092,17548607307414),(2093,8530935482505890),(2094,19662508932637),(2095,8989227152670906),(2096,32123213453),(2097,30253355662),(2098,31998186126),(2099,6838365632402564),(2101,17143019446473),(2102,181077),(2105,16455825723560),(2106,30914203279),(2107,33479309505),(2108,5660817893910927901),(2110,211743),(2112,30254932128),(2116,26486067365),(2117,20493313791503),(2119,8495405637407428),(2120,34284613792),(2121,61167781),(2122,55675557),(2123,28506688165),(2124,52529829),(2126,30646815364),(2127,30646815371),(2128,2356309588417957430434),(2129,17557084282527),(2130,11760322838567497),(2131,51728549),(2132,199463),(2134,32405567681),(2136,8742249091680424),(2137,8460704588861608),(2140,10774259679127079),(2141,16524814698668),(2143,8636695169306792),(2144,25953123993),(2146,4205497314038876296),(2147,27836124301),(2148,17556950848169),(2150,27019522708),(2151,33481125529),(2152,2180469415755275064845),(2153,33348244135),(2154,1533938094002418198),(2155,28504834604),(2156,581386830296207356271087766),(2159,31871062700),(2160,4042486463483641896),(2161,17488091906174),(2163,34291150495),(2164,25146769567),(2165,17487022116011),(2166,13078217176217),(2167,24202299088921),(2170,65392853),(2171,1659615777616837140),(2174,213789),(2175,8777776389260450),(2176,17135753573012),(2177,4602449121966916770),(2178,10351428197436934),(2179,17137095488148),(2180,12004201134830612),(2181,2092772301059929108),(2182,65389209),(2183,174879),(2184,34290893499),(2185,174873),(2186,4087235848452633),(2187,2039292057778137096),(2188,19597013317151),(2189,65389216),(2190,33484825289),(2191,33483494071),(2192,30654171797),(2193,65392839),(2195,13287462878874),(2196,24202295917081),(2198,17132664728724),(2200,8989158978978978),(2201,66972862),(2202,66974398),(2203,17555867402426),(2204,33618510524),(2205,34289599164),(2207,2995145783654937),(2209,9893138809500692),(2210,9998692604721684),(2211,32140284588),(2212,220001),(2214,8600134121500818),(2215,27836125855),(2216,4602449116046902425),(2218,8989294401258658),(2220,11759150178277958),(2222,32806896315),(2223,8777913827689634),(2224,1750392832129249814),(2225,215863),(2227,30249678495),(2228,66972910),(2229,32812422876),(2230,34290131663),(2231,33484288183),(2232,66940479),(2234,51730597),(2235,59093152),(2238,8989020060222626),(2239,59063961),(2241,66945719),(2242,17484841533505),(2243,63292064),(2246,3753621256284446765),(2247,66944183),(2248,1968078747563299769476),(2250,59091664),(2253,16593392079502),(2254,2092913033848825864),(2255,2180108357854895044646),(2256,9857472864203286),(2257,2038623142391593497),(2259,17143962128088),(2261,17548610459295),(2262,59095241),(2263,63292105),(2266,19532855917076),(2267,59089097),(2270,65389215),(2271,34291155639),(2272,66942647),(2273,66968766),(2274,9857679023157780),(2275,115353),(2277,34290919640),(2278,164637),(2279,8738252460667415),(2280,33484826777),(2283,11263473901919785),(2284,4087235841634838),(2285,11758256690334734),(2286,33479303328),(2287,32405567704),(2288,6020790444393520654),(2290,59089056),(2292,3897947000305169045),(2293,59091616),(2294,6146716136868451396),(2295,47270111824),(2296,33474581161),(2297,7892857119333927),(2298,19657938711054),(2299,33479309520),(2302,11757088458445326),(2303,4403621339513583778),(2305,14321487286926),(2306,13081841052814),(2307,17142341011592),(2308,171807),(2309,1206513730503195102030862),(2310,34290891963),(2312,34290103967),(2313,11979535153146436),(2314,33484300969),(2315,34284602015),(2316,30654171789),(2317,19670831480345),(2318,33472999081),(2320,31733151931),(2321,59085472),(2322,32405557920),(2323,38401764895),(2327,6677218756628),(2328,14864923570824),(2329,33193800328),(2330,33612163693),(2331,14866131792534),(2332,34291184366),(2333,66974446),(2334,22724817556),(2335,4602484236947132584),(2338,32126883471),(2340,17144230531737),(2341,22967089928777),(2343,33193800340),(2345,32274499755),(2346,3843903804776723094),(2347,16383207118025),(2348,8706511870202504),(2349,16593256024708),(2350,32939020485),(2352,17075373451475),(2353,1206513730503194565161998),(2354,19662099986966),(2355,31862131332),(2356,4602202692574348450),(2357,31452124805),(2358,4584398361429312040),(2360,30256763551),(2363,23376050819604),(2364,9857680237408788),(2365,16384415342282),(2370,30657317513),(2371,159513),(2372,31452124813),(2375,32123213450),(2378,14246448280726),(2379,61196988),(2380,3500820990655270020),(2381,62212749),(2382,17488096116833),(2384,23380216818196),(2386,63037151),(2388,32928516740),(2389,32928516757),(2390,17075374246100),(2394,520199608588817691063318),(2396,32812398765),(2397,19662099986969),(2400,15973170384008),(2401,4583130481444576852),(2406,185097),(2408,529875341137308364835844),(2409,5173551107811849236),(2410,32122162822),(2412,33350342356),(2414,8742248554809544),(2415,8388202041261710),(2416,65389264),(2417,15212555105962),(2418,8952246238990364),(2420,8530729332986023),(2421,6351137682297994766),(2422,33617726165),(2425,28493292685),(2426,31854776485),(2427,26746785123855),(2430,31316856454),(2432,24471752329),(2433,30914203273),(2434,15418159063610),(2437,17488096116782),(2438,32125833383),(2439,8953903055929390),(2441,1533409089457764889),(2444,10313974195424260),(2446,19662107328025),(2447,8742591882956968),(2448,4185966819965688333),(2449,31320527015),(2451,32939018893),(2452,9997661137811994),(2453,31049471626),(2455,31865277069),(2456,32123213455),(2457,66962073),(2463,4367733418503521393),(2465,34290919577),(2466,33484804777),(2467,13971570371726),(2469,66945695),(2472,17488084303969),(2478,30646815369),(2481,34290913433),(2483,4331669437106172553),(2485,33065617046),(2487,2217904611379285953678),(2490,7613177734705810),(2491,12872058743950),(2492,62223531),(2494,25009673871),(2495,5588936221332884502),(2496,15491464793760),(2497,27836125838),(2498,3898583485611839620),(2499,17211604711589),(2500,17209442259109),(2501,17074032578728),(2502,14521324611720),(2503,8742248823216296),(2504,6767926818668601),(2506,4602166199710218402),(2508,34288009915),(2509,34287499452),(2511,32927468164),(2512,31854774916),(2515,8314526829172761),(2516,32927468173),(2518,53310635),(2519,14869359055513),(2520,7825802244214951),(2522,32946379435),(2523,28506688188),(2524,8989158437913762),(2527,32926669449),(2528,8953353300144752),(2530,17555867407502),(2531,2125490606561956027042),(2533,7516303142908893722),(2535,34291178679),(2536,7050084827320896),(2537,19662099984910),(2541,1921998830070982023740),(2543,1206513730503194569358874),(2545,7614420736086148),(2546,8988945692585118),(2547,31865278661),(2550,34288812751),(2554,1588262417554745356),(2556,9997661808900634),(2557,32927468181),(2558,28505897092),(2560,16593253923514),(2563,188199),(2564,14940098106510),(2570,4583551737476186152),(2573,7050083749372480),(2574,9997661003594266),(2575,8988604915874978),(2576,42807445),(2578,13217241003549),(2579,13219555737644),(2580,19661164658205),(2581,16593398374030),(2583,4584116056175716417),(2585,8777914768786594),(2586,1043991538481925733910),(2587,4584399466041229902),(2589,12425591528131598),(2590,11016496293518),(2591,34108374559),(2592,55405747),(2593,33484301001),(2594,1206513731101948720733727),(2595,34290916539),(2596,8738247345995295),(2597,65383095),(2598,13456871170567230),(2599,8777846451187913),(2600,17143548964505),(2601,33468270233),(2606,4309706535677499977),(2607,33476149947),(2610,34290130107),(2611,17066897736249),(2612,30914203275),(2613,34290918095),(2614,9293627405898246),(2615,9293627406424585),(2616,32932195507),(2617,59095193),(2619,59085471),(2624,21043877537298),(2625,3483405415522261533),(2626,33484298981),(2627,28360124552),(2628,32404240045),(2629,8988401584932002),(2630,4494185912330713250),(2631,1425428597134089759),(2633,17555875267746),(2635,2181716330374512154),(2636,8775501783052946),(2637,17136699139222),(2638,49629833),(2642,16656067552917),(2643,1921853942472090087977),(2644,2236369828901105517681),(2645,3392558803611570697),(2648,285751209068872729145651734),(2649,59093200),(2650,13219823956631),(2651,2143215012239865051183),(2652,10352115392204294),(2653,8776879538801800),(2654,13449173369910831),(2655,8705411282995336),(2656,32132142730),(2657,14866129955988),(2658,4602448639852381346),(2659,3392699266222546477),(2661,25140474510),(2662,33479305881),(2663,8811377389573274),(2666,34290890303),(2667,33484263055),(2668,66974421),(2669,33619815112),(2671,11263474170616349),(2672,17068233376320),(2673,33344781889),(2674,2995146320525849),(2675,8316453933619245),(2679,6626366317419021),(2680,11406962991569417),(2681,1108825958292836601350),(2685,32811104443)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28686,get4 s28686 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28686 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1108e463928e623b3879a18540eb0ab830a62187de187891a04086f203a47438c197769138dfa87e8e6a12e967903acaf603a461f20087fe67f42af51084d21d082ae8b3874215b82ae266861e4df8bbe83b8d724e0461f0ab8742621899a19183169118e9a83ba3ca1f7893e2ba8c9e187a4963898ee23828fd23ba493f24f8f1e68d8b965f4461f56a9a665fb861e9048e2124fe58669947430ab87423cf82ae1d0830688da42e24f9966399996d24fc2ae1d0a42e0c1a2362668b1e24f8ae9389d7e635c97e92bace26680493f621a42e0c1a2363ed8c9e1d889a62f682868f289922ba8eba33e8f1e9259b2a24f4ebb69997ee2e681aa7264aeb05282911d0c4d21d082ae2668aea3a6936d2bac7422ba82ad327cc9e68e4e276828d726814aeb266831683ba4463a69a3667c9a3a2b08c9e8c1872264385567a147430ab899a62187621d09336554996608287ea0c5a0ee8bb996a2278d7265b8cfe90581625e1474318682ae266988638992a64df8aea83b8741389d88618682ae266831683ba4463898eba3baa43637ea1fa39a82913aed5aa6829a66082901e5fb4e270c5a2ee227a4461e798868c182ba2cb85ea3ae8b8e9258ee2382a63a38995a13c7cba62e497e52bae3060ae932e17a8aea4bb4eeb5688d725694ebb68095765ed820a0b44d1b1f8a569186c27a0a195510abc4d218686460ab461f5fb8fd268f461b510983e4c698ae186a6963ae461b62b88ea6218eea5478d1a17a861e18682ba6474eeb8c18ebb13482a13a7c94a25a8d3d346d51e0828d1a20084d262c4e6b0a1a8391d0c7424e04e6735c9969327da3635c9a3d03cc0f23274e273998e2518acb5291c461f187862a54e4e676069872626975e084901d397c2222479706326a20280a8ce23da94d5396c36e7d74a1b286804d13dc91e8b78c5e13d4b03040a6cd13dcc9a8678222247830a9d7a25a13d8b02a528539393d82291395a138fccfe873951d38ece3a3628d7e69a4e3b6998d766984e2733f8e2538dc546a6f4617185a0f1389cec65474e23058a3c11eee85235f996e1ee8d8a65a47bb9a1900247491ce91d8c5e2e3a4d21ee995934bd85e36198b9328cd2e3284e1f1f6810d373e3826734caf3738d8632b4dcf66f8d766704d2f36199b9332c20a182a4c932bd9c23649a69328e85e6704c6362c8d966174bbf4e186464cd474b08c864a326853ea4da24e0a382ea825a9ad03ac0ea1d2465b134a47612ea175168c65a82c4137345829626f81350b9c2e61689f3e10f9cb9168c43610e9d150b9dd327d5843281d41bf3f085a1055c1be4c7407301c82e60554b732efa8550b9c2fe05e88263ed8c1e30b87d23d8896a22688be8518cea34c4073055807205e88260b981a21308c2684987d22d58b4525bd4324c29856618985261787a70788c4511ddc66778842e77242e7055807220981a230e84c2133a51e08bc1fe3e287a5055c07205e882624e81561308c1e947822e13642df87f8d3908bdf2602181b908adfbe1219d69055c93a2f0807205e8582209822e05588c208c822a25a896e0b98f2a1348669055c82605e858208b893a2f082de25b822a22f82ea134a6d67b2407305e82c634b84c232b821a05e82c634b84c232b88c6228893a3098cea05e8d2e0b184c232b88c208a896a252893a30784ce34d882605e85820b18cca3288d2e08b801624e8bbe0e38072874823282582de14e896e22f822901ccc62055807201e84c2307a51e388415706e815611d8c1e2dc4d2f0b18cca328817a16082f2373865606884c21338d0a3878bbe2ed8c1e309a51e34ba71234da1fe3188e2304c81fd34bc17a19588263328fb634b8cde3188cde07f81328baa1c6a71985650c814a38e4e1f05e8826133858296f87d28cd8f62163894a1d9889a22f86fe0738e1ea7da63e30e4e1f87f96d5373c2c6372c4c21794a9b2a6a4d9367cd9e3648d866014d9f5fe8d7a5fd4d33871a9c6a709861348d60257a8d8657d4ccb05e88262f0a5be197a26d328c2c63ed8ca104cc1327f292d21079f2d32be6ee1794ca3453916a361918524ec17a20987d23d8896e24e422f05e804e08ba68e05d4c63396a0992fce82a58b4a9b3648d7a5994953343a5e516ec95216e47fb57d95ee1fe95f1292cb7e734a2be02496c693349e79d0a55234e48ff005802a05648b30278a8696845b716d8c75223c29a16e411b0188119160c6b216048831ab86b21f2810d21ac6ae1ac810e209886921bcd0a2d4486b1f2a6622d587cd1d6e2be33a473b935835d15fc57e4fa4737176a4411a3c98a3a545d72678d023188d3d160c6ae08a810d14dd96a5178ff64cf452f269a795140c7fa34644f362998926308fc661f440f25a9ca21c942c7178808207f414f07da842053429312e81fd08dc842a6741cf34a8d22073422b20987cd076c02201181f9073cc4e381414f1c9853103ec91e2b9a1fea19a3a1020c4d2175857e07682c61a680824c88d4e073a23635f931d) (ReplayFast.packedGroup 6 0x266a31e8d685ea14d8e8e557957e21786ba5634537137823221485c2172a2765578c52281a21e14d4a138e08379281e9ca332979124fd3fe0de491b0c089e90dec2324c98232a3381e2137898e246a39e0dea3428ec8dd6314a1fa89d85c217782aa0ac81fe09e814a563491b08c885207da8ce0789d9a0c084dd0dec2328e7837a24f8e8e24649732b8a4ed24fc23217085ca63a85465c2a229137c2324c984de19e8cfe24f8caa08c89720c6a38235883f617a96da169497333fa1ce24fc2324c9867a08ca8ce21481f613781e2766831a1eb84c20fd85e6774491b55096ee557479b3cc8875137c91a08c879a13785ea5b6893d137e31e2468232137879a89f893f56c8d9656e491b4ff82321eb891924dc98e8d0a226408491b24684de6f88799137c4de64847af16881921eb491b65e8d9665c48638b48b7a8be47ef197971d1edc94a2d647af908865e231a4091e6d38e3659395198ca42043a77108cc2321988cfe91c8c92309a029198c2321988cfe91c890e4378c22970466308c866289a85ea5b68cfe91c8bc2324a23a4d6931e4ba93164c381621fb87b5198c23289a879a8e086621eb47bb17295091ebc67a0c687ba4a685a721481f619e81e27669d9e16985e612d94c91e6c2320b489ae1ee87ae1e68cfe91c8bc20438fd689847bb33fa4722f0810e17085ca451a26243647af07889ae324a23a4d68cfe91c8bc22e3898e1e68c52218a2163bb8efe24d82863b48d4a93c98de63987ae635479b33f90e291c42d321481f619e831a4a681e27668546541423308ca21a0b442ef28182ed11bc46e07f47438aaa471186c54257d42d308c891e26e898e0b4874233f865a186a4761e68222a29915686783765a08c523178c662c0a4d209a81de9508eee3bfa0fa37ca28a556995e5e3827a062479b89a861a19e8665186c8d2324a4768e09822549976645d917a24a988e1f9861a628474362f82d33658232247867a33fa26a0b4a96a110865a199a19e0dd96823148c662c0826a07785f1196ccfe9a18c6609c891e3248cea379a47d187e28a8e6a3ad17cd52217c98410b4e26a17a8cfe91c8c923f3a3825d8917245a9522607827a084988a0b4989e186cbc62f28da517cc27a26382b288ca21514fe3e66074443172984108cc4428de844208c853e3659321156c916336453f08c931d0bbca122f54233324a4220bb8d9614f8232608453f36581e2237898e083854693ca22a6f5a2c23758dda314a1fa2b88f3633f90226548876311878665799460aaa29e170894a34f42ef324855a08cc23219893ee873897234482ee14f817a6e6455b2378c92908898e33fa26a91d85ea15698e60a185ca2178f9e314a39624598fe1ae9905156c1e2237820e151a4f288a9bd63758dda3148ae239f868a1708d3e34e894a2cd994e93b9942245a29e3368aee2f54443110855a17c861a4a89536083854688a9bd633fa476970899a314954e208a27634d85de4b8461b4c4a9ca89f96daa6a98d917cc90e324a38217c92a2562954e23781e23778286172a21637b8cfe91da5c22668c523de8b8e1f78e8917cd312a7296da1829781156c44215695863659589156e26a17a96da4d88d964d94443110929a1108cfe324827a156a5c21f788224ba93161d881629318886905455b4c88d964c744435a5a26a17a96da078867a11095ae311957a17c8666556a43a37785ca534a1fa1568e7a1a245f30788c4655e89168e0982215194da88a444389a85ea5b68d96548433f62d87420a882ae0cf92a64bb827a35e9386364937a9f68cfe266a35e4dba3be4d58162227861d0cfc2a219682a215887420ab879a9f684420cfa382246899a8d7872a8ef81fe227a9be8b48e762e387ba621433f110a7da03a861a17c8cfe8d7833e9e78b8e6218e3e62698720828d19246c5fe18295391eee0fa3b48cca565a49655d45f317c860a55444439f694fe5f4899a8d7a3be5ed889e899a2d217a8b8e95d8e023b784411e6cd7a62e474362d82ae3cf82a2196cd9262b461f1baa4c61f898850cfc99a0cfa7c9185d9b61858d7a32b9a5d185da5a3619a690abc2ae62c44f717481fd110e49662142af62d8d8e0a8d85e03ad44213482ae03a86460a840eb13480e90abc2ae60598ad03ad8b20ab80ea6058d7e62b40eb03a82ae605a6960a89a5d03ac0ea35382ae621981618599666958e3a13d8441185c2ae605830a03a8d4e35f861613d84ba19d9726020869d185d81635f8d7269640eb0ab80ea6059966554996e5e199628c187ba63840eb62180ea699a306110ce4e37ea1fa39a84ba5ca40eb0ab981662180ea56795aa53f88028c1953a11084ba53840eb0ab981662180ea5fb9a5e2008e3a13d84ba64784425cc40eb0ab861a621874203a900291d84ba1969f2207f85ce2d883f23dc9fdd03ad8861d0a30603a8802362991a11084ba5cb40eb62182ae1d082ba17aa3066059242491991608482d268c80ea11084ba5c9444305285ce2d883f2)) (q (ReplayFast.packedGroup 6 0x7ec1c60048232570867e4e741c70298fb6a3b81c63cf80a600482328bf81fa360997a6929a2a4e5876253941fb69e939e6259a528d19a19071c0a6069c302266a2ee27688a2066a6ed055c156004908a42092ae5579be253985fa33e82861728dde3788e621628b323e7858630f8dea3bd8fa626388de2178a4e26a8c560c48f823218daa356a9022a28206a5841570048232660939ea7295c1042d57e042958d029c0a6361801208c98d1029d8c2004c3720299bb2004410b052807d004c10a02980120dc827e361844207e827a26a891e263984233e81563268222867837688e8abe314987617c81de09a80c20699889055c442607a0ba87ba0fa0778e7605581c657d427f04282320dc80120298d8607e8612263916a45c827e326a19e0dd80fa88e8abe31498766228e960378eee627a0fa2098bb61d986a625e427f45c916a07e827a247885219e981e82e821237e8dfe87ea2c609f85c217496a2a4484f23198c5e19ca5c60ff85b509fd81e26382b2077815657d85423df9761071e3ae5d8410b02980120dc823204241a7263883e1ae8e963bc8eee3bf8e7237c87760ad410b886898e0428c9a0dda23a31498c662098963a5a0da24b410b631952e2478ae619e8672042838a60a9602a1f82aa5db410b234a49290a810a60a976e62092de24a41573fe891ea6140a70dc801208c80a606981561b081c5069d32a055c1561b0a9ca0698d8661041a7055a9ca07886c22ca81a6326a23a09f41571b081560b4867a1b0831a1ee85a5055c6c24ac81560ca8b29055d5624ac9be255140a70dc801208c80a61b084e618496da05544e71b081f90b4cd864aa41fb3619521029c4e607e8c9a88e932a029989507ec77207e89c20b444e7214867a2bfa42a07d8be231486be32684e676686821a19da276785de1648bea00381fd1afc6be1dcd32a89f98291afd2b25a195451a9c15e1f4467f078867d07ed5b65518a76308401308c81fa004410b2bf81091a8d84e17b9829150c61a607451f1ba87e23be41fb214867a15082f2086891e099a46207680ee07e804a1474543150a995183c43a72045430bc891e063a461147c28e2ef42ab150836e7de40db2b7a59a03640130dc9406004407f01f82a9029d8823ad9601004c37208c80a61478d86004931d147d32a004c0123618012069832b332832a3148f9e0a1984d0cacc9a078a42a5b1827e2d6964e3b999ed09fd9563119949069c8de2638cca06982866f8885e3e7990a1ae8c52a219901069c1e263b8c9e655401309f84420048c523e782866104013004885207d832a2e08c9a23781e226396c690a851e18394e6217877a1dc877e1ad9dae24981a671b460f6508eb6583432b1108c9a078898e07f832a37a8ef63fd8c525b1a42a147a4ee61d451f65399e23b996450cae28a0aa814a6534013110801260742832be891684740136f88012653427f65d82861729be23e799263148c9a18340a70dc823223380a6071cd864c740a708c83722338d8634482320dc88ce45b916660781c65d8401323781e226a898e20f96860838a421518c8a181837a24d8dd23758d4a3c286a229386be3958fa687e851e9bf832a0aca36a30f80a62a4828209f8d5a0048f1a2e786a5233d32a2338d1319581928744b5b3119881233cb5a17085d260a96ae23396852d6d8c62f88b5a60a8c9f0838a4215189368b08dd61e19d612d6d90a2f8885207d8a423768e7e5f3854617f8e365c485de774460f5b1a42a2d643730dca21a1838c9e08c8d126334c9f0dc82328868c9d183e37a0dcc23236998ce3618371112c17aa65437336998bd071c60e3228a4215196860839be23748dd637689363958fa62b88a4e9bf851e0dc81c50a3c21a26f891e0bca6ea112828e94a4def3608ded388c02a0e54def36597f9369c232346cd8236598c5344d3224fd952533dc1e24c84ce317496a1332c5ca6134b2b2ca9391327e5c23608be28de882e2088c9e4ca867f5b6867e09e898e0ac8dea37688de3e886828e24c9f4ac9592560a3465664c234ac95920de9581087c21e038826d2cad5b6a72997513ad53254541c730f88de26a898e20f83123158cf63e08d5a36a8b2a13a81c63c54bbf086891e918a25a03b81da19a8169112c21a2478c9a880a932379884e07484492d6d9764e49a123b996652c7cce285f8ce92bbe21293b4a432378fd90dec20e151a1a908cc37a999823113cc5de95c42332bb823213c8cfe263867a54a827a5da8a4236598ca82f98a62849891290c2322bb8d966328a4217484c25aa4a4313c823254a827a8e09826828a0fa39d8aee5da8d96632a3ae1338a412bbc23263044f308c98c236598ca33f837a0bc8fce851984a6298aee077a19a927a2d22e384f12bbc8d208c898e8a2a1fa3cc88766244aeb36598c9290c23257f4a131d887e677a4a0778b8486793493f5dfa0ba54045371ba87e23e4437b08c837a4c944df05886ea1fca4c50dec8de0de84de08c898e24f8a12) (ReplayFast.packedGroup 6 0x16f804601c899aa39833e09e867e266a35a4ca93224c3a7da4c592ea0629311081c98e09a4173004854a0ca407305c8071069e4ba0694073266a8e601c41a79f38d3501cc01201c81a63639525069c01201c899a9388fb6069820633fa1ce0c08b2e2e389da1f78d8e16f80460ab898e26680126089be24d793764d986ea1ae88da91a8ebd081c99a93885be01182ae0049896363939a68586ba08141a70c080720698cfe873880e004899a93885be01182ae363933a60899460de9951069c07200481a617d40733cfa30e8d7830e0a5807113ac1e2042429716f80460cf929a13a820501ce30e0c38f3e01ca7da16f80460cf883e8d78012542929a544951a8e089a61ba95060a58dd2290407316f80468c3830e0cf8f3e2f9899a4ac956201c81e21ca84f662585f201f45f7363997d17cd89656f814a248418b0628162079c1e638045bf0048d8e2c988fa2658172633811e84845b722087d516ae1d21d24063018880908ccbfa08c42072638205169c4d289b457f178857d166cc8e29445072318505164c98e408458b0189005161c0ea51b45332058fed142cd92004404732d804512acbc21fb84aa25a893a0bfa0bd124e4762ec8bbaa35810e87f448f31aa9190fdc416a4142d3296a9510a5c8f612342730ea9e4508cc4962eb4207237885d079cede0b4417335e801101ce35a5604013004804601c81720cf89128bb8172004804601c830e0cf417301c80f38f581b68ca407301198c214280f20a5821a0bc9296241804605c823209c81e601c810e08191de4b042070a580f20bc821a08c929624182720798072043820601180f244b92c1081c04603c8296081890609c81720bc821a08c9296079807204383f691b804609c81de261a6ea46b861e431429719e820605c866601182321248f3a45fa83d081c04600482060a595a64ff8012011867a32b42970118172004820665a82865fa9886261823219e8d862849a6a89b9a39081c0f2088823219e82063ce8caa9b5817d081c04636198d105cc04619e81728e08d3105cc172353849105cc0f21428232011820605c8296570992a09ea0ba37e899ea44a1fa07fa7f214c4297261850a08c80463458f3a0a5827aa248532267a5daa4481fe9fc8de283ea0ba24f897a46b8a1205799129e28b721d9a14114cc0466244297011952905cc90626f821a0a582f23f3929609c8cb205c85aa49aa3210b4c7620b4450b011801262d449301183fd03cc04603c83ff19e8d3103cc23200480460cf80f23ce867a45f817f32aa2d22ee8bb233fa382148a80214c40f308c83fe1428f3a19e831a01180120cf849233fa5da161866689b80f248f803200f9086058817e751458700480460cf849219ea09a79f84c207f85d279e85920039e8a2838543a498c323d1450b0118232004833e1378012011833e3ce804619e917e139cdca14844df3ce8d16197829616fa83d124c5ea17f91b246ba83d103c5de07f43ff01197690dcc4b207f42d71ab86b2387427308682f2099423308180462ba420701198c1055e04e7ef849675a414f31a96b2267a2d63428a4a34d404705386c20538046a668492011c14e01180129708156326899a8d6882254798b209c827a33f8205055c14e886814e970899a01180128d68822621951e62c8d8262ea4760558b8e08c932e4d5936e82ea412925423309e8df638098722199899081d87262684de5d7415717a85f6180a41a638414f011815608189022678c6a5ac9cd28b5a34e1aa809208c8c9a0dd82d65b1a4b6053423308c89860dc8d86a6c96b2077982a461a1ee1708cc10dcc232a6c837236190910dcdcd21aa887d08cc2325ac81de45a981e33085c287b8992622423373486aa41d887d081c15600498ae19e8d2e621a8d60438231055c012081a9b20dc8d860554373a6ca30a62f432b18090110c4c10e20988810b5c90231b8af10b4c7e28fe427336098b909ac99262141cb75a84a2813415736598cd011e37a055801209a82d2361804626f81ca08682f24a582aa60741cb01196b273486aa31a899e240884226fa29aa10933200b81ca3268d824e296c63a1859aa6d8826103404736180461428606353867a12482720bc861a19a9e7d011c2d601142d3004815609a823e124426b36198ad055e37a004826a5c898ba210890231a96b27348092011815612440475ac9cd2024899e210831201182d2a1043135ac8c6a267884226f8296342816a34f8d361778b3a29286c90b4c21a0bc929626f8296342844a05c8976286876d0adc21a0bca4a90aae8a645592c109fc0961d3426b004a9b262182063ce98ae08ce8d691d8b8e457989a0458fc661c420719e8c6262b41fb60897f20db965d071c7ce043415709c82f20dd815505acd0aa6d415726f867a19a86a29d8816a78c91b644d836e43340a7602974e0db95e5004c0a68e38011042c98e2bb40130049326029899a8d681c619f8156071801219f81fa36095ba07880a61ca84f604281fd))) (q (q (ReplayFast.packedGroup 6 0xcd815a02288ce2bea2062e48aa61fe8779233e71630688ce24f4c1b2ea8a89136c4da9d48d392fec01257a44db06884c21364bf302da1b12f7caae986838e00aa3822f74beb7039c3610b9bb52ebe02673c843a7c747d70eb8b9206c85761f58bad2efcbbe81d8bee81e4bbf2fd8c028204bb72eb8c0a7d09f9a0e7a0492ebe94e8104b4b2a58bda2f490562d2a4068594b532d49c2d2eade2e6f683a27804b9f2aa87cd2e6c4867f74b932e496e67dd4b932e483a2a559f292e4dbfa0e79c212dacb6a81b8c0281a4b6b3028c0e81d4b5b2d6a0722fba06d2d6cbfe302a0812c1e2462c148c781fa0990ebc8c60eba0460e79f3d2d4df3a0e89f912d1e0667e384a275d477b1de9f912cee0767f6842e7454a4f2cea05e1c79c291f5c7d681887d62934b3b1c4871670c422b08a9f752ccc4de07f43a772a83a67454b2b28c8a3e7d0493724da075281ca067504aff7809e2e0e99e992bcc4c22bbc1a21a94aeb6f1848670344236fe9c361089c0d0ebc3ae2314ae706884f51dfc77e81b4a9b2a69f3e6fe83c27ca4a9b2a683b60ee9c312a9d5d25788d865754a9b81183be7084a9381e9fda1259d7d0ebc3ae0e99f292a2ca9a2fc480f2039cc929ddd1e73684967164a53138830f064830d228c7d681b88a27464a4f1e19d19292e062743842e7f448cf227a97d0f2c8ce0f24a4381e84a275f4a1b2698a0f1a584dd27add82716843a75349ab743843a7cd49a77cca05610e9d09264c1b6137496b0e1838a00aa655217c80e217843a82084a2760493f357a8ca2d4462ba23862924ec8167e649377cf84227f648cf23383a60ec9bf9249c49676048fb1259ea123ddc0e70e84966f148cf7cf9c320e89f950c3c30e78b48c77e59eea0ee9f75228c786818486706484dd217df461289d4d205dcca10e9ee9203dd1e1289c5911fc47e2d1480b81b87ef7ce843a74447d79ed878a1e09d0d1eed6f62a8a6067609c3602687aa40d44e31389f9e7d7849675544e31ee84e21229d851eedfe21289d5d1dfdfd61089f391dee0721289d791ddcd86526477397293c51dbd47e1db8d9236194c51dbd4b635e94b91d9d3e24f18d924f6474b518947a51985862369469104ca9687541bf3f081be104473b35c94251cacd9e98746cb2a58aa633a46bf666934a199c66680f46a713d81fd1a8c02a102468b4058f4914ee0ce14e46835289466364949919fe6a249791f635e925907eca8e07e466719f8242199467f7789c661e39ddd186d47618694bd19cd6ba67346676ed9c361e39c29197e1fe8af8cea2268ab9187cd76530461b3648d7a52c85ca53046136e79b8e2159af5183dd862da9d81181cb3611486033d38d0a0a745ff1118b4e1ce45fb2d385f513be1a62a883d60cc8a5a2d08f5e974a64687f84ed17dc44e94445f3306a17517bca7211aa6b9174ca6e90c45cb266a73516fc55e2e48b9650645637c499f61ff9a1d0dec5622e58379158da462e697f9157d4c25098b9a52b454b52986ba52345272d0a75a104ce6e104451b003851913dc00e7a744f373e9f2a1079fbd137de9e1839e0112ddcfa7ca843a812444376e9de210e9c650decb925f542eb3168356023825d0a5d856062c6ba614417f7d19d1e1079fe102ac0aa0ba41735ac985d01cc0722e58b925e7407366a8ba65ea40472e58ba6628401305f84f6142818a011820a05f801215880720a58cfe32a81fe35885ea932a0fa39da9bd01cc172011c50a01c976219e817e11085e607f8012363837a062823e01c80460a58cfe12d981e45c916a61098be1489be20cf44b7405a1ce0c6a98e555444301c976205f81fe0048d8e062856208f8072011829611085fea6f8e7e3768a420cf952213798bd110e3821eb953d0dec17e01c8ce10c3dea21229e4d05fc30e0a5837a004818a158823e01c804619e8d8e364976245c916a54898be4fc817e0cf437b19e804601c830e4ff8d310c3c012364807260780123648d8e062830e172807262f85ee08385625d8868a3208e76395852612d853d0c3c37a0048d9201c981e0048d923638072610807262f85de0628012158823e011a0860c384f10dec01235e8d92062856208f8072011867a673997664984f2a44830f314899e88a833d062c50a0048d7a062830e174807212c96a1062c37a0c3818a01ca382110418b062827a01c8012581981e57da92e5d8430f152818a0de830e13385bd0c3c072004855e0c345bf01c830e004455f32aa3828b680725e2801216f855e57d45bf09e80723e19762058989d152c18a05cc07205c981d062c072548801235e81890ffc10e05e85823f7430f36398bd062c50a06241fb0dfa80e2ea418b07e818a0de82f227a8fce0bc85d201c8012105867a179830e79e41fb14281fa4ff837b01c98c507ec18a07f807263182f20048d8e12c81f90cac8da3b6a49507ec01201c830e69c9e2a13081f90c3c54a607429701c80460ff426b78a83a277f418b0048d924c780730048d8e0048d7a) (ReplayFast.packedGroup 6 0xd5435b11f89ee0d642df0cc8aa229996f60b589ce3aa87261ed82dd12dc042061847e0f1a5fa0058fa90d9ccaa69c41870d9818601084b602b8af206a81a22da850a12c86a5142cc221358466140c5026f644b706184b62a1819e2ef8c2206081a213580ce11988f6140c6927a64233390823112dc18606a8c39061c1860d9cae60a4418701083d62a8a60606181aa0688869061c18601083d607e84b60d98c26308436707f8fca01096f60d9860e75344b73f281a278083b679e436706881ca23e9e4d07ec1a26f641cb1308c61061c0420f5841623fa5f9056d0ee35040db2388501015c01261940430d980427e59f9a056839a0159cca12c81fe20583de7018d3a7dda5567718242061a2ea7e3405714580430d980422da81b61af4043036815a12c81fe0d9839a1998042063819a064a6629be84de7a68c9e7a7809e28c81fa01588b21c7871a8baa059010c15a036866613384c6318833612c83660e684b60f781ca81d9d8270da04a1288cce820861a0468b4e9478cde818804229e850a1d641cb056836613384c612c80da19984b60f781ca947801a27941cb318815a0e68a4220381ca2328a320158cce22c861a1c2871a3378b4631aa12d12dc1fe0e682e621784b5199c4ce06081a217e8c5a75040db05684b207f83660368b6a06a8665036c15a12c81fe13184ce0d9839a3188a8611f83de2ea80d911ddfd68689d11036c1fe2ce847e2ba822a333861a337a55611d8242036871a8ba8a492a1c4b22bb461b186801267441fb28c8a867479cfa7c681fa2b48bae3d48512854a20932cc1927a64baf73c859e74248cb70c9bc67089c3a28c80a233384a2a79485f07f89ea0288b2a2a18ccea798ad2232885e3d489a67c8a152167a20a1448bad24edbb610b9c0d0d9c15a0f8836612c81fe24e85170689e2d0d9c15a0dc815a0f88cb20fa85160e684ce131836622fc1927a743671059d1a11f9c368128366332a51e2a5a1d66ae9f2232e8d1615b84168d589ea02781ba1da831a22f823e358902a1678dae2eba15236a8512a5ca171332cb5a32ec1b67a743671058c62232885e8158a968759f2216790160d98bad32cc51632bc1a27a7451705685160dc4c9f0649bd9321dd7a1219fd5318d41e00497a9145c15a13383e21058c6211f83361458bee414a51e2a58b4e9989aba010813e9c18d3a0b7945931bc41605445170f88c8211f84161338c6e2a5a1d67c8901660885121458bae16789a5320df2a10e9cf931bc3e221983e22178c55318cc6231b85fa06a8b5931bc15a0f88c6230281aa1df4c63060815a0f88c6217e81a25004c6305684ce31681a27504c5b31584a20689ea1315c4c60334c3f6fe843a6ed4bb71348a89127e2d22a241fb2c88d5612781f92e7c09ea364b3399f90c1264c07a08be73e34e415b08b815a228c4ba3e2466706da9cd056c15a199822e0ae869612e8b311f5c3aa812466708b84ba3e2822e12e81fe056899208b84ba19943a70e99cc9199cf8a19947673559801199c1fe0568666269893a11f876628e87d6414466708b84ba199439f7809e2e0e79e79199c22e1a58d3a1d9815a199a11229ea7f6228a6ba0978cba4d9936a35f9361199c15a199822d28ecb562f6a1d69988b9d283c35a0d589f293548cb127849a414a66227a47d728e8d5612787d65f34767134822d199ca0e07f450b240891684b422f1d9822e0568d3a29ea7f6853836201e8bb606d866614246bf7a68c027a7466709786be004985619993091afd4322328d961999285142c6be1424c231dd801258a46bf09786661af80124a24c1b5ec8d7e5e94bb7228850a2328b530049855232d4663659499142d49e666850a689486b7a58c0a7a7478b68b999a3619a2515dcb6a22885751d9c15a08b87662fe87774f188ca4f647672e487d606c8bb615dc576527468319c83ae1604577004999908bc22e15d84463e2457734e822e0cd815a15d86821248766004962658684c257481fe24e814a2d4961a33f8d42267894a2289d129db87e63db961d1a0cd2215dcd3a08b833605684c221a81fe24e8c2215d849240585221dd8682004979a0db98f11ddc8a21e29faa942457730884c207f87760048c1a15d4c2330d81b20f24c1b30983ca06b84dd15dc93a15d979a217818e2e44b5330a819a217457715d8c391ddc7d65298776519457722885761e2cb528cf8c1a0e89f421e29ca9306dc361e29bb52eac192a73422f130815a08b493f668999635d999d1dec07a9cf434b0049751056c34a11385fa056818206a81a20678b5a17d8b5627c87d26d08baa576965e594877a1f996490d2c1a20d284ba1a9434b06781a206a815a2bb84161198baa1368cfe34e8d42267834a2da88cf58a80124f7434b99384da06781a219ca52e91da1661c29bda78b9e027a4809e0d247fb671801252c45831d9801258a9626362962d136c772004962a5898d7e58c415b136844e17e818206a81a206785821348c3a17d8fca0498c3a)) (q (ReplayFast.packedGroup 6 0x5486961a881820678b921ab8a0615646af01084ba1a9c22e85d46a313282ba1a58042051869212e81fe2cd81520b9469312e8a7285d46732cd8a968398bd61f1873d156d5de5768d8a57545433248559091e1fe09144cb15084ca01081462cd8bd212c816d199cd1e38b465f81a9c2e1c6a059193cb36245a0d6a5d8aaa17d461b1c98c4e82d460f043883a8af8559158d9de15845f71838cda3178b3287f454313280420518b3615085f5180dc0e1079bf917dc5f61328146010860229c846a80746030eb84d917dc0423058145150c4ba05b8bd1138e1fe5b144cb0108c1e051440700492ba586961658987a658843a75908d8658e4227089a879071c6ae1ac81c5051c3a601081462d084521388a72132a73210144e380582d62d083368bea8ca9bc44cb01081460cd8b420e9845280582d613281c226e84e29bc8d168e084d618a829e34983ee06b80fe2319e79138c14601083a60cd8541132ca5aa45445b2d086010e9c146010a0160b583a61388b420cd84ca1318f8e11683ae59a44cb051804280582d60e984e22d08336673845b08b84c90e9c04205183a61168a7284f82550e9c0422df84e20518b420cd8c3222083a6132c65e33743a78058b8207f8b420e984ca17d815a145880d0e9c4d22e081fe2a283ca06785160e944e301081462d0845286f414713884c6051850a010460f3238b328af457711aa125138c04205184e211a84ce97a457399f88ee47e43130c4844d145c76e004814a24f450b11aa5e9051c14613384c6138ca5203344b73038bfe81e44a70008ad66ab415b1ca815a150444f4b3a2d108bca6aa42414708b81461348a52110d5d65768d8a35f95de91d95e10d6df3e745841e7f6430f06782e7a779c8108bcb9206b839d056d11e4438d9244b414705681460c380cd07ecb86218414701081fa05180121dca47615090b636490c507ec15a0108c2e06383ca0c395d1061e1fe8ff415b138815a033c0ce211a47637b8c19056c0420518aa64268541051c04230b83ad046ca66018c1ca991405f0469d41010c0420618062056805e2aba1d612c8689017c04201883d20f5839a06196de2ef84b207f814641482e62a08b2a017804206196de01884b207f83d62ef815a13187fa05188660b98b2a4148a8234e8c522d58c560f4839a3208c3e2c88cce1868ad218aa2463d58f1231a8b6632887fa234905227a87da0469a6e1ea8ba63b2814a530414701884b2010818617d8a02051901623f8395051c04201883d62ef815a13187fa06881aa7a6818206184b22d587d20518d3a31483d20e699ce9e09a6e31aa246a5d8952328878a789a47a4d68eca70b81770469d79017df428129c360179069056c4ce018c042061815a110815a01081865b780627d09b926e5817612e896a0b781ca81d8bbe81283ba57e41cb2a8a5fa02e8bf105dc15a0189b926e58042135844e2a8a5fa99180ba02d822d056c042061815a1308359056cbe601081865b780627d084d21308ea63c9896a0b79d82405815a81d8c3a06c883270d86da0ef81fa818415b0108186130896a2d58ea60c484d20189b926e583da30da5fa05d802a02d88fe10081ba195831a0568afa326891e2ad415b010818697e802a72c802e2a882de3c983322c5815a1be4063010818601881ca110caae2f7a1d5072c0620728442113cbbe12e8c22010818611396de2a6a60606c89ee2aca2d26738d3a31aa50a15d4443072806201083322a896f60f6a5fa99182d600580ba02d84ba19c8c9a34ea52e3aa8c6a3359d3e25089461cca70908be52e86c41cb018804206196de3a981fe135896a19381ca2ef822e27a905228684a61d9422f01081863c98e51072c2de25a84d607f8ea65b783da97e9d3e00a8572100863e1a781a206d86de27a905230f8c822698b5a110824212992f5018c4c22f9804206196de3a981fe3c9896a40582de0d6806230e81aa134883207289ea0b986da08b89a90d6caaea34a51d0b7c9ee27c86a20e3422f1c68a5e1e39caa0ef81fb2a28cb604641cb5b781aa06c8c3d018c1860108ea63c981fe5b78c3697e802a1029cb227c81ca23f89ea41487ee018815a26a41cb01081860f681fe5b781fa30f4187010818611f83c608b835a07284b681d82de0619fde010847e0f18bbe1429c3612e8356308450b82084ba063892603342df13082dd0d5c3c281242df010818611f83c60b78aae0d542df07f8186010847e0f1a11229281ca7f782de81da08230e84d206c88320669c36760871a125979600494150b7c3c63098c36820a06e6d684161ee41cb01081ca061847e0f1822f2ab838e005822d072c042061847e0f1850a14582de2ef835a12e8c2212e8bbe072847e0f1860e0f08156066a14e15d460f32c8a91145c042061847e0f185162ef860e12e81ca2648c9e23d460f11f81fe24e825b9ae89ee0964517142818611f82de010450b010818611f84c207f9b5a30e81b613d435b061804211f83c60d683570e38016) (ReplayFast.packedGroup 6 0x15f82d650c43af35c986d0e9c01251343670a294550c3c0129c8814654342d735e945108ac22a1bb425b33186ed08accc605141cb55a80124ed41779c8a099056c27a552415727ca5b901cc0723c841534d49572051c20a09e898e078a2868d040cf2e99375017c33e16140436d497ad008d48a031928d001c022063805e008804280580062e08145001c0ce017800600896f6055a036054819214084d9055c05e008804280584b2051c1fe06081920b940cf134800600884c683a804212e816d017c00601083c61424037293865d008c0060cc8042051802211e81aa06781c611780ce0558c1e1348036056830e2a488f60ef849e4b38bb500dc1560108c1e001802206a81c60cc844e32d81560108c1e001814600881aa06781c6033845e068847a0cc8cc299785022f980362a488f60178229055c04200181460088472135817606a819e07180ce117847a2a684422a483ee0f440cf0cc8aa2296a5fa30b8b1286980ba1cf848e99740371348aa5008c0060cc804200d82d6033844e01080ce051803605584c207281fe30b8006008815a2a28a9a096a6069808f5e2dc86561db85160049c5a7459f1a55b816266b402301080ce2dd814600d815613081ca07f8c3230b82d60018332330a8660088cde33aa23a2dc8d26347a4ba22488960a7a31a0d981ae0b943672a68a4e0e9a1c1072e5ea010415713480cf00d8146001815200d82d6051800601081ca67384da08b84d6033845211a8b7a05583662a483ba0c3c30e7d143670cc8aa22c4891609141cb00d8146001804212e81fe072a1a659aa6160968f8e3d7896a2a681ae403425b2a481560f083ba23d825a05f830f75384967bf41cb12e80360b5800601081ca0cc8b4213b82562d5813a0eb41cb001814612e8f8a00d804208b81fe0d984a605f83ca072835a2fd83d206b830d0f4ca9a57e43cb6cf993e6db436712e8146001804205b8389054c3668b440370108c1e001804205181760108006135846a2ab838e00d8b362f4a61a32aa54a02b833233f8b8682d8d62212852a07281522a6858105dcaae2cd8bd28c1a619051c0060f5814606a83ca010845e13384c60338a920fb815633384b20f4833205b86fa2a488f6071839a010822e8918b06008a43269d822a1a881750fbc4b62fda07108ac22a81943cb05181aa07184c613380060f580062ab80422cd81a206a833200886910ebc22e337a2be349866633a422b75d84967f4414713384c608a80ce0b584b207f80060f483d60f1839a01083ae23d84f205f835a29d8cce2fd81461c28ade3d68dbaa378397757841e753414701080060f584ce13184b208a82d60eb816e0cc814629b86da890a7ce1c980165ac83969e799cd0ebc16e0cc8b423d7840a0088dce388414712c8042133816e131822a07f80060f483d60f1833213c817e0d68cce2fd86fa0b580228918b3e69d81461a8a3190e7c6026ed422b00183c612c81fe0f584ce2ab80422cd8bd21a2835a13c8cce2f584c68078cfe29b8a6a08b8d3e3a7899e9c186fa1a9999e66f998a51e86ba0529d0d081d98e35d9989061c22e1d041538afa1fe1864147903a2469b7402387f8cdd001c1460018c1e0104007010815208a80220018681008c46a135400708a81520108146135846a0018192066818e00883ca101864e0618c221589e95061c15208a84060108b8613281462cd8bca0fb4023063819a010822a05484ca1358b8633f81462cd8a9683986722f5891606180229f190ee1ef41871aa8146010822a83989162a584ca2cda989001c04208a8152135846a06180060eb8405001c186081804208a815213284d62e1846a11481462cd839e2aa8bca17d81ae0018afe156400724585421d18c6a00145f705184ca0108b3608a81521358b860e78bca11a84520f2864e156cc221dd8562004855a574439f0718bd63a0a1fe1af418708181c6010822a05484d62e1846a0518b362a5a0e62f589169c186f22528e9e0618c6a008a70a06b839e1014207010822a05484d611a814606c85f60f28206101d0aa42f8d9642d4207010822a05484ca135846a06c814617d83ca1f78b862cd8b5e1018bca20e860e24586f63148c6a1ad87760048206588961a589961e21687628f64407010822a05484d611a81b205185f60f28b862cd84062f545f72cd8a961d5a0e5101c81a0fbc5f62478902101877508ac3ee06083ee06782290fbc6060fb819a06486ae05486937a59e9a79e8c0e33386f9181c4b21a480410fbc6ae05484ca26e804205184b207f86b208a85ee06b82e67a59e9a6c49e7a3038cce18186fa3498cdd08ac22a1ab804214383ed08ac1521b788461ac86aea5b855a30386fa33382291bed9d200494bd1b7c6b212c84ca0518042324a01e4b88a6a57186bf3a7a8111acc1b212c86ae05180428078a720fb46af010814612ca28d1a9c0123638d9652d46a37899a0e68987e269046931a98145156cc867e441530108146132869212e84c62cd82ba)))) (q (q (q (ReplayFast.packedGroup 6 0x57844a01d8012088985a2e998522e89855088d79e5e5851e5e640ab00480aa64c421b247821a0bca996063826107bc1ee01d801245340fb2678c6a734a2d61aa80f907bc222270807613081ed099c91e124a395088c07600482223629865088c22201d8046004865a61a42232708076673856e02a804507bc56e179a84a00141db5a08b1d02ac1da24782f2086a46209980ee07b866a02a41ef01286aa33c41db08682f24a589be08891560a340779a581ee01d80468608db632d81d907bc07627084be0ca41db86082f608684be383914a61291465a280fa0be83e60208b765004017005802e07b40770158046247821a26fa20e0be807682383b20ff81da883891e0ee41db27f81da2c0a1e90f3e9b2617432b04c81fd0c3cdc261342ff2b6982904cc0820c34057270a539011c1320118cfe004930a015986a362a1ce619817660384aa61687ae0838012453915261587e68b084e6617405704c80124c2804633f8c92873980ea6c985e015844e616a2da619817b2009855015c05608380128b0a45e16c854e31495ea864829504cc04633f82fe19484d204c8ec640985a23598c4a329817a35ba48a2f58b36146829104cd3fe011c3ce101832a01189c20048d3261b80126038c8a453915221f8012603820e01588ea26189c2268985e25b88322bea8862458c5204c86e5101cd120ca89c234c8c9a0ca83ce01180124538056102985e101985a11096c631485b2113c7e661544430ca8012270896d101c32a004914e4548c9a01189c205e8b72101896d102cdca330440714c84e10f3c32a00493090cac4d2011c04600498660118173004810b35f986d015c01207781e205c40470f3832a2758056633832a0f389d60159822322820e23a82fe26198465d986320a18cfa011817a13195fa04288b661ea2c68328fb2a26404733e976623a89a22f698a20119b2aa5e8fae3ec8fba3c38f068a487a2877405735f8d8a6348d7e261984e60a820e101817a015988220689168f8a0ca2d2960262596ce15388025b24057201a2523cca1fa12e80565ab440735f98aa1fda2523cca1fa01582910f3d32235f93290cac2fe270864a8748c7216a8bda0f3a6160ca98ce35d86263fca86d0f3cd7e36298d1015c5ce01542d71f882d501ccbe601c411b0f3811901fc01201f425b1f882590fbd3029c84177a3381750f4c5621a841cb03a81c90f0cd0216642c300fa27507bc2c207b43bb0bca3d10aac982284422308882a90a3e8a60a343b33258a9d0ebc3b228d43230ec83210cad97e35d99790c3c5ce00142b366c8d7666b40570a1898639a82b25b08055092c83e07885923c0870e092422b19ba38502ac21a02aa1d9073d04200491f5069c27a4b641477bb9fa210e9ccd04ddf2218a4057015988504cc0c28ce412b09e8fe9015c2863fa403f0b1803e01585c204aa37a886a9b289a85ea0048136617412b8e3803e015813217080f2266a35a33f80120ab81f60f2814608a83c204a86ba07381760699dd5073e31e17a813504ac01204a956504dc01204d950d051c99a8d68722246817677698669e8986904dce8e4c2412b00493420518e8e155812904cc13231e813608f81ce00f413700f81361b0822b004986904dc03e0048cb604d8b26017418b004982d04dc13600f85c206281ce004822a8d79851062c05600f801204c968e04d8cb6543885207d83ca33f80128738176266a35e2e08d3692e818a77541372d4803d04cc0822668132243a3bd04cc03e004986a00f85c20158416179899a04d8132073c012190930904ce38208f8b260c3833d04ae2e263c403f0158cfe00f83160e4899a17884d22cba2363a692e234da5b22f589ee956403f266a8e68d6803e0158cfe91c8b8e9708822a6c87de50e927650d943e510898a23c86ba925825a3b58b5e2b8a42634d403f50c803e0ca944d00fc99a8d6805633fa7da20da3be2c9a5c2227a2d22e3803e1798b8234d8c52513943a50d943e236944100fc0569f6899aa39a3be227a26633f889226ca2d22ec81be2ee8b8e20da5c22c98f3a8d6a38210385de165858e38ba982006803e04a81ce34d8c52954874a01f81310cacd8e51242d71ae88d61ba8329096c6ba26283b9094e21e1a3422b09e84e9015d6960154153266a35901fc07e49d410b15380c622da50e094407f1519429015c2c601582d600485c266799da266a8e68d6934e662807e66fa32a8f5883620883021be99ae55ba14a09e8ed63b8a1fa382a65290d968e177993901fc0128d6998aa39934e66781e2004807e3ed99ae0108ba101fc10a09e956d015c2c626682d6004a8e601f833e8ca88360eb805501fc99a8d6a8e60b58012170822a01f998e4d481e20f499d68d199b23ed957209681510f4c0123cf957209e810901fc01235c9866266a35aa3980121708f3e0f083ca042807e09e8286052a84e55243cb00481e24c243c3004985108ac012625934235c999a3cf822a55942d70b5944d0eec6ea3af42d7) (ReplayFast.packedGroup 6 0x12e81fe77c9e221069e2d040c33240690a244f90fa45185ce0fc8e5903bc05600a84d20c284c601193be12e81fe50b940e0fc83e61b1942a01293aa18b901a512808227080c20e1a60209840c312e81fe7d89f5e19d82ea7319ee20ec843613e83c291da6c60b49f69015c02a0f984d212e81fe020830a2d584c6283896a21b80c204080e203b819e06c818e01584027c88f4e04e87d26a89e2608d814601180db1b1940d015c02612e886e2d5833627086460a68206011a8be08d8b1a01540c312e886e00a84d207f80820c289c203080da1008646081840a01140db0c284ba07f8082030886e1318a0e2d5812604e9aa208d838209740c312e8b560958f4e04e8d0a097838224188ba08d402b009a38e04b802a247916a05784ba07f808207183ba13182b65d8853e0b88f8a57d869e13498be51180c209ba466036821680a98c60aca5e62e581ce30586ca875847d073dc0a7e283b67bc40c3009a38e04b802a247916a05784ba07f808207183ba1a784d213195f662f80c204098762b281ce33f8c92076a6c5073c1de0ac98ae88b9889071c0268e3815e04b802a12e81fe02097621a785ea131891e08784d262f916a883a25a097895a927952208088c2085850604081b2013a02a85998761daa476511989e0de827a6f0415f8e3810d04bc30a043402b8e3802a62f84d2043d862004944500ae38e51198c2363986200a80db12e81fe020864600185ce61040ab10c9f0d00acbe63854017009802a005404b27080aa07b812e51440270369182012802604388228ca404b00980da2858a1e2898a0a27ea67e01284b64958d762678cbe499404b1348f3a01240270098f3a009815e1348049057c026043a7da207899a8d7a96624481ce0ff810e20781c6057a15a0c3902e47b91f247990668fa81e207441cf0368012366404b036867d009c02648c8a162878a2628289fa99f81ce35c804a2668cbe48e41cf0369235012c0da48d8d8e47b402727e8a0a0368a262878a16073a67e043899a2048b0a12f84c200492024798ac24e980da1aa802601281f20c3833e07886ba77944c3036904a363902d12fc10e0bfc99a3a641cf073810e495899a41180123a691f9073c0da2858a1e2898a0a27e89c299f84b60119045036c4be03681ce1aa8a1e73482fd12fc1ce03684bd073c10e208a5c1036c10e209a5c243f8f3a0ff81ce13084ca13684d247d906640b863a08280d9136c1ce3ce84d9132c1ce3ce84ca136c4d248144cb07387b207384ca1348fe5132c4c2073810e43f8f3a0ff89b645584d2419902e464863a08480db03691ed130c1ce5cd84d247941cf19e84c236181cd130c0123ce904d0c3cfe60048fbd0bfc2fe2858a1e2898a0a27e830d12fca162878a2628289fa12f801227d44bf28782fd12dca162878a2628289fa15c44b300493aa182940d12accfe1ef44a7a6c8045127d9960049499125c01252444734538012406445342a8012402444b53380124e8444357480124ee440b2678d41101c406714843e754440710d843271743f70fd843610c9c950fddc7210f9e150f9c4d28c189c2385a8960118205015c0566c842e7a779fce0b943b350a855251341d325c8df9007c01e01281d214e438b4dc81624bc432b461916a35f91750c3e67e01192550bfc9fa2828a262858ced081c20651440cf03392f50bec73a50742f7267a78d0bcd45201098c50b8cd6a0e242b74038e5d0ace8bea2586750a3cc5201d42630b8825d088cb7a82da2bea27421ba2e93d102ae69602a420751181ef35f944905ac7ce1f486fe87540fb59880424f840ab02a94c637194b502ac0aa52e8d7252c40ab362861d015dcf657f98ca2b2987d011c4d201180ea01089c207b80fa09e864617680560bf800608480aa0c2891e12e869e131821e07f85ea3e283860fd92da05a8d7e081416b5d995fa0db9df210c83b671d819e6f340ab01181ee19182fe015804203e80ea02a98ce4ca976e234892a18b87f6201a62662a98828f8960102ac04203e827a35f863633d80a903ed52605a8d7e88880f907bc04603a88d201089c218fa382176900e001830a06884ba131a1ae06d81f63e2816a09e81ee6338be20818f9610c9dc1081c80262541ef35f976633d863a71a843276f416b5498d7e54b40fb3628646570407724ba0da1a34047134804601d9dce6124077011807603a80fa611a26a17a8c9233fa37e234816a9a19002451914a602974e0848c5ea1a903a60e416b234980a5d3930624aa62620195e69a2983103ec046010950902ae5a662340770c3804727081320a4404302a80463f3804201d801261b40430118042004807607b8d4e35d8d7e0818de605a91be03e9935081e6a247f82b502ac1ee01d8189010c04637989c2011807607b8d4e02a8d760048222086820611280423f182b1086c07635380124538219088c0760048d766678d4e01d801247a821902ac01246f80a9086c012011807607b89c202a821a077985e011a996)) (q (ReplayFast.packedGroup 6 0x9e85c2007821f603863604acdfa87ea652615401f0b1807e61b84b66178d7e01288d2010848e09e89a21708c9a007930a082812a3a38f9e3788dea3548c523768ef60928415007cc9a015891e880a932417a19e087838297e801d08ac2c601f822a1238263010943108ac07e5d4826261a8d7661b8cfe0af822a01f982e1889432098986a35d986e23982ca25ea0fa3cb8d8a0128bc2616887661542cb01f826261a8d7661b816261685a60adcd8a012426301f82c6098986e0ad8d7e15a80490a2c8d214b8799099cd7e012426301f82c6130930a0bc84ba0a28056099804aa6c985e12f897e234a26a17a80564b689c60848f2e603a0fa0dd82ca5d48c6631781620989859130c2c601f975212e82c60bc807e188811601284be2c3943112fc2c601f8179045cc92015a4768b681162e3985a6158fc661444bb123804212dc07e0b19431105d6c661442f301f82c660b42ab00f8d3101fc07e00f821636182f1085cd92004944e015a4762e38d96012a8d6045943e50d8fc650e407f105867a00a848e004807e50b828a364944e0858012a35943e0aa943901fc01201f8217361945101fc4b63648012513805689aa382163807e085841512dc67a1238d92004944e170a38250a802aa478d9650fa8d6012448f00f952201582c65438d963618d92012952e54aa476045a8d62e395125458fc6546418b062942d105cd9601241c710581c507fc41621b402700981fd088c22207f4137105813511cc4168a3446b1058a390b7c4160b7445b1058459119c41617c41fb07e81fd095c41609541231058121118c416441444710588fd05bc41605b429f105829d102c416343440310592e10ffc41685d43f7105a01d0f9c4162d543d7105a7410f0c4163d343bb105a71d0ecc4166d643871059ba10dbc4167c8435f105a6610d2c416824433f105a0c10ccc416844432b1058f250c3c41672c430b2de81fd0c1c46a07f42ff105a1390bec46207f42f711981fd0bac44607f42e3105835d0b5c41613542d32e181fd0adc41617942232e182210acc4d20088e150a6c2c6228426f98c834d009c0260bd42230098221061c02606142470098245053c02605341fb00981f9045c02604542630099039097c02638140e700980e508ec0261484217009a2a1080c02612341f3009a72907bc02693441eb0098725073c02687f40cf009a2f9031c02628a404f009804d008c31600f801613184d200882fe08e81ce07a80ce07c81ee67e965203182022c69a4a2b39c3206ca3c9080c4d20c5803e12e81fe8ee81aa06c9a220529bb507bc31688d81ed07cc31688d84ba07f8022173839203a801613482fe07381ea03381e208e898e13181ee67e9a4e69296526578ace266856631fa2ba3148cd107bc0220e480ea00584d20bf81ce07a80ce078823a13181ee2e99a1659b9a7a2b3853668b41ef5ee97fe5768ace14d97c5033c0ce4e641eb073823a13482fe2f680220c5a23613184d22c684ba07f83920c5803e8f2a76e06a81b27b49eba6fb9c9a1c6814a67941cf08e84d20bf8bda00884c60e4831600fa2368f2a76e06a81b2073a2362c684ba07f9ed27ae9bee726871a0528ac667a41cf2c68bf67a68bf62c684ba07f9c922fb84329909ece12b9e11008c31607c820208e81ee13484c60e480ea0c580162f6a2368f28b1a07381b208581ea2e58d720089c4907ad4be521949e07a94a9085c2fa508420307b84c613493de4ee8b9608e93ca0e480ea0c584ba07f93ce2d8825a4f481f3208a3c907bc23a0e480ea005929223784d253084c64f9831612e81fe52380c62b294a6152898a1ff8b621cb8eae3ac8ec23dd8792304875e2e3855e208a4f627741eb2e982d5076c89222b826d074c1d27d5841a80141d310d842a7c34103202810210d843e72d41cf0e69dfa52f8aca52241c7947847d057d56600493b1051c4660f19b4104bdf1610c9ced040df5210c9d2d03bc3f613740e31c683ad018c3d601840db6d19b4a25d40cb00fa271030c00e7b140a721c8d39015c4720b18056461a30644f90fa0058fd612e81fe0cd833213190a20db854e73140571348d4e012832a35c831688d917d012c0560309322029952601298be00f84ba07f83068f5a2ce611944a07d80ca1739d9d030c0a6549804a8bf98bd029c056512827a029932251284ba07f804a62f839208e98b2032987a237988e1ae814a3e640a7012981662f408327b94dd012c056012984612e81fe2708132512404b012986619198ce35d98caa2f80465124057619804b004944900cc0260cda53100ac34a503401712e81fe020802a015804a1318646134830a27082ea00580a60ca8031029c19e0b9403300984ba1918d0a0f981fe02089c2097820601185d607a971a223401700c80e2005825d012c05600a83e6134830a12e80ee2418e1a131804a0878385012c4ba07f80820f9810227080a6512804a50a940e50b93be0369ee60fc80c1029c4ba07f89c204b8132029412f) (ReplayFast.packedGroup 6 0x1bc32e21288a622a80b20c1850a0c983c601b8143307812b2ae825d01bc06e02c850a29c83060bf80961a688aa224832634a8ce600f80bf04a99cd01bc0b217b806ea4380be05082626a69ae269f9b126c382a6090868649e426302980b1050e53602c40bf02c830629c83f602c830602f801a021825601b80b20c18a72210822e84b884a22a8892000814231d825b0c98ce9050c6121099abe0969a9502fc0b217b830629c832e22988aa0b883e20f18aba0d181920688966257814202f425b2159ad502cc01e02c422f0b688a6224822e1d483260be830602c422f258894617b83dea4e877a35141879df8d4505fc0ea4d180124a040972108352025808e05f80ea09a884221288aa2248c760f88ce905fc08e0219a9a6b8801e6c482a609340a705f86961a68186029829213484c606d82ba0a6804a0a3812e2ffa319061c1862d0822e0a484d22e241872d0833a0ac417f13182920618b4201d8b8a1438a6a05f8d0a0328b420ce8a5a0a482de08b8b6e72f417f0f0829104bc12e05f418706182031318299061c2c60a480a60b9412f04b84261069cc1029c19e94d845e0618292134816e0b1844606a84c60689f5a0e3a3ca080864602982620e48c0e58481324f742030b1829213481aa068a3ca11184c605b838e06180a659a41870a484d205b84620b1822e080825a0ff818600881aa06881821f482920e4804a08180460e5d89e1fa98890e2c38a4aa42630989e990d6dc4670c842a706400f003a74d09adb166b888566cc40a72e480a609a83b60d643937969e961069e0d0ddde1272484327a640bf22b88a621380bd0d6ddf20ea9bc90b3c77e0b3842a10d9f090b3e0021069f510b2dbf610a9c010addd2e109a00109dc39609d429729c808e0b842639909e5e724841a11e9e1102ac35a02a8426098428f41583fd0a2ca6a0ff42836e49aca10c9b4d09ddc56714841a71642631069cb9096cb3e3a78a6a2e240f700f899a03d41d30748935093c21650c417788da4462c640ab02a9ce5052c40627a4117007800503dc1fe35040a76f4841a6f2407708584d201d950e3cf82626184077134821650c801e05d8216134986201580a6045986e01d985208880f6616844e22240f72be891633096ce0a080f69fe407708584d201580a600781766188116330985e61b985601d8c4624b8c520f28f2e0dda0fa18d980d045c0a605d84d2085811661840a705d84d209e801e0018216618805661a8d32239823a615985e02982a6052985201d8796314985a34e81f32f08311052c216134801e015817634c986261a823a617827a239985607c985a21d828a1f98f2e24c816208840a708584d2007805608e985e6158c4661481f261687e63e585b20528c5202941f307c894a3db4177134821620d86428ca985650c930a617827a0f288de05d986e1b0986a5ce818a248a35e05282963e64177015866208584d205d982e9f6985a190930a20da32a617943261a82223f4862237e828e6bf417713482169f6985a190930a50c88368ca985e8e082226038fd218b9afe0938175088c2224ba801600a422308f82225d882165d482920e480220c5975e90b88de53ca4465d5975a1ae940e09d814a9fa422300a801e015825a0888cc2011940d096c25a5d382922708132503425b0ad976a012a22235f976d088c01e0158e325db940e08e8045073c7621f9860a05881ce0b3a5d6221a875085c0120888216511422300482224ea83ce096804a190927650ea7da50fa35e50d84b20b2940d096c0120f38cfe0078d96363944651383a6266a4760e0882220b8d422e3944250f943a50d8b5e096421708583cf004945236183cd088c40e01280120888f3e5114223103804a015801e004867a2708d863648006514944e26b849208880a5103c012105840d0e9c01236383a5105c012363a37a513440f36594450f3c22651143a7970944d089cd820af8049039d29608980e50e0c99e12a433b31b8291031c33a31080c5072c99607242f316f80490afc6c20af42cb05881e50afcd7a0e941e7079a7a507ac1ea35042ab25385b90a3cae23318ff5099d98a004948902fc0be013424b51e8042672422b00493da36493e1088c18a17385c650c421f7a59c8e10c9e0d073e0fa3cb8e023b7887621ea3b505ec916088414f2f988021fd849646a87f6664412b11b83f68b4407f91d8bc62f281ce8e5401f00f801e0b1810d007c07e0b1801e12d8042123827a08a803e170840e34ca38204a980d007c22a015824a012814e092804a01f82c605e986e00f84b6010801e0c6848e09e822a170840e087985ea288376614828e615424b01f82c6042817b0b1807e0f384b6010848e0b1807e099980e084827a092817a01242678e0822905ee26a17a817a4b6424b0b1807e045401f08a801e12d8042123827a0b1807e170a382603840e04ad75204aa851007c2c608a807e015986e092801e0538265092c2c60aa401f01f82c608a840e61b84b6010848e))) (q (q (ReplayFast.packedGroup 6 0xaa41c700781c5040c01e040402700780250e0c01e2e4436b00784f50d9c01e1754363007a7350d5c01ea77423b00782390d4c01e827434f0079ad10d2c01e6a84347007a3190cfc01e732433b0079ee90cbc01e6ac43230079aad0c7c01e745431b0078d3d0c5c01e74343070079d750bfc01e7f442fb0079e910bdc01e35042f30079d1d0bac01e76142e70079f450b8c01e72a42db0079f350b2c01e11f42c70079bf90afc01e6a142bb0079a890adc01e81a42b30079c310a9c01e74442970079bb50a3c01e720428b0079d550a1c01e78b426f0079bd9090c01e75f41eb0079d4d079c01e71641df0079fe106ec01e75741370079cd902ec7ce0f4400700180a602e800e982984902ec00650b80ba1299841001c00602980bb007829202e8d39001c01e001829217384c68c19a7204d800e5118d8a5134137007a3060a481360298d3a50a800e50ea8e20888b6207941670c680b504cc1327fe841a7d3413310d842a7c1411b007839102ec02201d8e160818c6a04c804661040af33f80ad02dc01e0b940af0a18b2d028d60a00493c1023c12a0124067384834d016c3e692b400b007828e70d8296023805a81d800a7d082a6760809a06da06e0ad9d1a0198a3e1c7826d023c01e016a0760029f420ef82c5016c01e0029f420239c3601683b6812405b007805a0a982b6002808e70d8a628188a2e7469f420199d820ae80971c587867e9a8dd023c01e025808e820409700782a606c805a0fa81ae01d8082001a0c68ee8b19023c01e0168a6281882b674681b281b87860f69f9a0a99d8201d84a22ff97c5016c01e0ad800a11f80766e49b960189f9a023839a0dc809682084122a581c66ae8af60168b09025c01e0a99d820ad9d1a0448095023c01e0b1801e0a99d826e59b9201d80627e6800a7d082b674681120e8808e820809700f82b9023c01e00280760ad847e104a162016c06e001400b00780766e49b960028a66046805a7e6400b007800a778808e81d80960169f9a0f18361025c01e0a99d820a39c360af82b67468a7e818871aa378db23a4a9e20ae405b06e801e00282b100fc0a21288165002c01e0af807601683c600f800a06c80ae827828a233400b007805a0f196de00fa0767f782b674682be0a99d8201d9b9670d829600281b60b5a06e07a871e820a8de96a8db202d80ba3a4a9e2025a061016c01e0ae801e7e6805a06ec3720b2405b0079f9a0a39c360a982b61f781ba00281de0af9d8201d82d60f8a04a81d82420c8805a12184a21269fde820a056167836d0a3c01e0a342cb007828a0af82a676080760b584420ba8b990afc01e0af82c70a39c350afc01e0afa07600f87d67e6403f299832e00f42bf00783550aeccba81b42b70078cad00fcaa2007803e00142b30d29de10a9c01e22f429b0049481025e13284a80961f042970079e9d0a3c1ae7a7428b00780220014287007899a032a30e0a2a735056c01e7a6402b007810a33f8c9289a85ea015a4723178c6607b8382288824e004804200a815a09f950e0a0d09e9ef427f004985903bc01e03b4273007828210d843e6a740330cd87ca16d870200c426b0079401098c01e0c9847d08cc01ea7341eb08ca115025c89e92c403f00f899a07a40230258021097cc328ca425b00f804a2f6812e01c80120bc41c30709471091c4760ad843e10a9ce108bc33e1f441e70fca01a7ed85127da405b8129de28099f9a70d8272016809e12041d7210a4c1056c1d60a18159075c3664eb402fa2089ba01581ee13f802e0758705070d47a3629475042c04a346810a07041db58980124f641c305c9471061c01e34e417306181720049861061d69604a414770d8bee70e414306a81a2276412b2f398d23609869033cb36033407b01e827d047c4220b284361069c1d035c0120af93e502fc01e7ef40b306a81a28f2409700f899a029a73501bc06a33f80562438c9233a95c691c96822cd824501ac03e172405318e81e5003c076012400b0c58005000c84201b80ea25889460008052002a93a061400b01481a2014800a01a81da01482f6000806e21084ce115800e05f406b014822e25788a6251889201a89d286383d26c6406b06a8053251805200f80020da4053210822e84b806e0008096257988601a895622988aa22b889220e80521f680b22a589e102cc8ae22488a622a895608b884284b800201b895e621806a025805220e87da08b884284b806a251883a0cb896221288aa2248cea673a70e07b4097210988601a896222a889230a8c363578cea1858962251803e350406b0c79abe6b287826b0400301b884222a88920c185ee02c806a30b80d60018cea02584ce0a584aea43800201784266aa409701a8c2e22a88a63078a720cb884a051812901ac06a0c18a7214282fe0258946224811d01ac06a673830622a8892096406b01b88420cb88aa22481c201a8cea0ab40b30c18a7222a889200f8d2a0c98ce602f850a0f183060c9832e21288a622a8141) (ReplayFast.packedGroup 6 0x66801d019c08a01f82e20cf83a2027800a01881e68058136010831629580923ff809a0bc8a8e122837e0198e29026ca5a0ff406303d808a01f80420c5800a0248ffe00782a61c58a5a02683220cb81c2018839a0cf80d211c8dae97b82f1002c092022804201f8ffe00280ca03b801e040858a1c58ea236f8146055814a02680e203441575bd81c20cf839a0d04147002858a3a88dbe1c5843a051814a5bd81c20ce839a2e7414729180e202540ef01f80ed03dc1b60a340e30e681c1032c31610e82d9024c07e02482ca03d8115024c042024407f01080ca01f809330c8c2e007407f032804201f8176007407f032807e02280420c5821e0c7871a08e80a101fc0ca024808a01f80e208780420228092032807e0388156051816f245a96604541470518115055c3e229c816d038c0420078a720668306090828a929846603881ba12282e901fc08a0328a720248042055821a00781b601f84660a18226128848607742270eb838d01fc04201f801d086c0ca086821f29c83e208e816d086c0ca05dc3e2056c11697083b9055c50e032c0ca045407f06d807d032c0f603241470f88b1a273882e242a189032c116022804200280ca05183e2055815a06d8175056c042022800a03282461c5824a02841570028a462f98c36091878204589c216b4147010814600740cb0c5842e0bf40935b78092032814706d8369032c0420ec801d024c3c601081c20ec8c32007408b02283920e780420248576007408b02282ba0af822611640ab045a76a07f80c9024c1b609b408b0a5800a10e82c602283e229985fe051800d022c2b20028c02003404304580aa20da32a02a84ce024808a01083320b283820ca82de1b8408b20d808a068a44a84086d502ac09201280aa02281aa0688116840821a40f800a0d485fa0b38c0607440ab7b7804a024800a0b28156342836e2fb80a903bc1b603b4157024811626682f502ac2f210e82e5024dede29b815a2e2825a08a825e012821e02486ce5ac80a205580a62b080a9087c226087a4cd00ac02a0d1425b29b815a929422b29b822a1b4415b096815a9f3425f08a85d1096c25e045414f0538395093c30e0bd424b8db8115016c35e016423b20b811505bc16e2c4422b08782272668115087e35a045415b8d7811501fc26e056871a0be401f1d3801e028400701280a2067818e06c81ae0dc83ea0dd80060878ac20f983d202987ce05a889a01f421b840a129084c71a02840cf01a82c229aa266033a38505ed49e0048179042d27e0048109059c19e0b240070018165081c00609f4203001825905cc00605c412b001812907dc006093415f001815d053c006053418b001818907cc00612741db00183ed01cc00601c41cf001866d070c0060b541a70019991061c006615417b0019999043c006670410b001934103ec00664b40eb001980d035c0064c240b7001929d023c006023401701d801602d82c201a8a6a01d806e0c08fb62cb82ee31d40b70c0a3d5028c00e00180d609980b60288012523806e00b40d736380a102dc0a2089802d028c006614404302d800603580121dc80b600580061108006010844a03580124f380b607681ce08aa8d64f4404300180d602d81da114811636480fa01089ae17180a1035c00657a40b70018bfa00193c602d93e201b82264f940b700193c602d80d600193ce8d793ca11482c201a823a0c481f2314821a4f540b700193c636388cd010c872124818500bc076005402b06d80b5008c006a0d88022018299005c21600198620158006042802e01081c22458022001810a01081c251d94662009412005802e0bb946a03a89ae00a8186100817903ac006a6c85862348c922008cfea2293ad010c04a001810a01080ea069a26a17a8c922618cfe053810e664815e5e6827a0a041a700b8916008410f200810e0018042543410f001810a03aa26a17a802e245a9b232489860058b8e33f827a04397a20a08022669410f261a26a17a827a427a3de3cb8ed28ac800600b8916008827d03ac0ea043401700180ea0428cfe8e1a4729e785ea07099d2667824a63d8802005956e08481a60ab40eb07d80e9029c216043402f029802e085810e07dcd8a003410f001986903ac00661840a7001810d00bc006085986208580a6a6c802e001896d00bc006085800ea0d80a691d891e00880ea1b2a4760bb80828e08c925ad9aba00b82aa0d840eb0018c9200aa3a1029c0060424023015807d005c006a6c9869001c202008800619180a600540476a584326bb4017134804a0a4801606881aa09a85fa73a401700884d208180220a482ca001873626780ea25289d6134804a005804603b819206d814a11a816a040838a0de8c0a07d81e277b403722b829d007c01e00d439f0078be909dc01e09d4147007814504bc01e04b4247007824502ac01e02a43770078375087c01e087435b0078359047c01e047414b00781490e4c01e0e7438f0078da1074c01e07442cf00782cd0aac01e)) (q (ReplayFast.packedGroup 5 0x18a727b785ee0c9a5360ff80020078022028803a20e81b65a58b2e0234007000801e008809600b81420d1820206d80ad000c00202581fe11782f5000c02a143809607f802a001800a0f9825604e801a2d0804a000801e008803206d80360a78236002a08e085a71a01f804500dc9ba0d3821601c4033095813a07f83e602580da00f84326b18459001c3e6095813a38b8b4280581c20cd81b206b83de04180fe274800626f8036039402b02581fe0bd4003008809617e836e2d3a54a342829e000802a040827206c800900ac01e020a4a5007c09626d802a07f803201081b2002804e2d3829e000801e09c404f010819a00a81fe0f989b602587da22980a9010c02a00c81fe07080220258042064818e805805a002810284c83e2022843e7b140430f989b605a87ce1f48bc6229829d00cc3e606081aa08b402b00a81aa111818226d8096102846200c8002021804e16d81221da8d0633f86fe2f4403300a81aa0688022046402b070802200c83e200a403300c882200b403301281c200883460f780321bca58200b403300c80a22b080a6970802d00ec00a00c808a1099c1500cc2b674a84267ff402300c807602780a21f78096012803a0088a6a97082c2023403b01d8b8a2cf83f61f7804a02687fe1fc80be1f487ca064a70100cc09e0288032018a13201080b200e819e01940b30e18261018c0a20b28166002811e1c5871e07483fa04c40430f883de00ec00a010835a018871610a9ff500cc076025803a00080320db8b4e342a54a0a7403b00e812602c403b01d809e1f780960d280320d781c60db8b4e04e813e342829e38ba96622980b900cc07602780b201280a21fc87fe1f7801a00e813e00c80bf12581a502cc09609340ab11682f5027c02e1f7a36d026c7de01d83f6012814e92b802302880221ff81f1025c99a00b409306880c1022dd266ef9d2a1d3821101fc0d607d81e20a8406706b8231018dc461c5a089010c71e1c49c4210a9c1100fdac210c80d9007e76a0c6400b00280b2045400b010807e024800a018806602581ea044809e026801e0d18a5a022833a0ff812e00f839a056408b01f804202582da022809e02683461c580a2002801e05ba1a5026c07e027809a0184097025809f002809202a4097018841e02280960ed80bd025c062022806601f827610780420bf8a563ff80960d1809b06d8355019c00a805806201f81920d54063010806207980665bd8099019c0620798042019809b) (ReplayFast.packedGroup 3 0x3781ca043817e0588051005c172012400b01d8006004817a266800a8e093fe03e815e8e3810a8d6820a40780a1002c07605c8179001c076012800600b89b2002817201b80a6000899a0b0806a33f8a6a0c28016210a3d68ca836601580ce00981fa07b96822ab81be8d680a22b0a8e606581da272401705c806e2f982ae05480a20b08c522668012005a8e602d810a094a851006c0120614017083823e00482c201b8c52029882a017400b00480e9001c01605c400301d800600080220028092091400b001800206a81b608c400700183d60c9800a01e81b6002a44600b400b))))) (q (q (ReplayFast.packedGroup 2 0x2801a01b80a62b087fe2f28822031a02e0ad857a7ff401700180128e08189004c076005400b081802e003800a1e780062f980128e08cfe0b0806a8c793fe29a81ce0bb80f231d401304a800b01b81720018c9a01b890e0028012012883619094068fba32a88f80a259f8cea3148abe) (ReplayFast.packedGroup 1 0x1f6088802e004800e01b899a8d680a22f987220018caa8b4800201a830a0b482c233f801615b89b20758526)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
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
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3458:=zb 13 5 (by decide)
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
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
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
  have Z3737:=zb 44 2 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3828:=zb 55 2 (by decide)
  have Z3829:=zb 55 3 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3842:=zb 57 0 (by decide)
  have Z3843:=zb 57 1 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3859:=zb 59 1 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=zb 62 1 (by decide)
  have Z3883:=zb 62 2 (by decide)
  have Z3884:=zb 62 3 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z4052:=zp true [11,13] [32] 0 1 (by decide)
  have Z4056:=zp true [11,14] [32] 0 1 (by decide)
  have Z4060:=zp true [11,19] [32] 0 1 (by decide)
  have Z4062:=zp true [11,21] [16] 1 0 (by decide)
  have Z4064:=zp true [11,21] [32] 0 1 (by decide)
  have Z4068:=zp true [11,22] [32] 0 1 (by decide)
  have Z4070:=zp true [11,25] [16] 1 0 (by decide)
  have Z4072:=zp true [11,25] [32] 0 1 (by decide)
  have Z4076:=zp true [11,26] [32] 0 1 (by decide)
  have Z4080:=zp true [11,28] [32] 0 1 (by decide)
  have Z4084:=zp true [11,31] [32] 0 1 (by decide)
  have Z4088:=zp true [11,35] [32] 0 1 (by decide)
  have Z4092:=zp true [11,37] [32] 0 1 (by decide)
  have Z4100:=zp true [11,41] [32] 0 1 (by decide)
  have Z4104:=zp true [11,47] [32] 0 1 (by decide)
  have Z4108:=zp true [11,55] [32] 0 1 (by decide)
  have Z4112:=zp true [11,59] [32] 0 1 (by decide)
  intro h16 h26 h64 h72 h78 h87 h88 h90 h92 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28686 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,62] [32] 0 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1089 u87 87),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2063,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z2063,Z2063⟩,⟨(R u64 Z2851 64),(zp false [3,17,53] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u72 Z185 72),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1305 u90 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk107.2.1.2.2.1.1,(zp true [26,35,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z512,(zp true [31,59] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1578,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3464,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z812 72),(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2673,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z2673,Z2673⟩,⟨Z3716,(zp false [17,20,30] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨(R Z1119 u24 24),(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90),Z244,Z244⟩,⟨Z1418,(zp true [14,26,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.2.2.2.2,(zp true [28,35,47] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z579,(zp true [41,47] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1601,(zp true [19,35,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3525,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z3525,Z3525⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1880,(zp true [21,55,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3763,(zp false [17,29,53] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [14,59] [16] 0 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1159,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1159,Z1159⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1481,(zp true [14,35,62] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk45.2.2.1.1.1,(zp true [28,59,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 Z3273 64),(zp false [6,29,53] [] 0 0 (by decide)),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u64 Z1632 64),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3618,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z3618,Z3618⟩⟩,⟨⟨Z960,(zp true [11,41,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1955,(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),Z1955,Z1955⟩,⟨(R u126 Z2775 126),(zp false [20,53] [40] 1 0 (by decide)),(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3842,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z141,(zp true [19,55] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [5,17,54] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1519,(zp true [14,59,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨Z2435,(zp true [31,41,62] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3372,(zp false [9,17,39] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(zp true [21,26,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2645,(zp false [5,39] [40] 1 0 (by decide)),Z2645,Z2645⟩,⟨Z3672,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z3672,Z3672⟩⟩,⟨⟨Z1009,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z2038,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z2038,Z2038⟩,⟨Z2821,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩,⟨Z4056,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2080,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),Z2080,Z2080⟩,⟨(R Z2863 u24 24),(zp false [3,20,33] [] 0 0 (by decide)),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1362,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1362,Z1362⟩,⟨bk107.2.1.2.2.1.2,(zp true [26,38,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1582,(zp true [19,28,55] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.1.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3489,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3489,Z3489⟩⟩,⟨⟨Z822,(R (R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z822,Z822⟩,⟨Z1849,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1849,Z1849⟩,⟨Z2677,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z2677,Z2677⟩,⟨Z3722,(zp false [17,20,53] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [29,30,51] [] 0 0 (by decide)),Z35⟩,⟨(R u88 Z1125 88),(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2155,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),Z2155,Z2155⟩,⟨Z2946,(zp false [5,6,17] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z273 u8 8),(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1422,(zp true [14,28,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.1.2.2.1.2,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3218 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [41,62] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1608,(zp true [19,38,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.2.2.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3553,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3553,Z3553⟩⟩,⟨⟨Z925,(zp true [11,31,62] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1887,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3793,(zp false [17,39,53] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1163,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1163,Z1163⟩,⟨bk107.1.2.2.2.2.1,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(zp true [26,31] [32] 0 1 (by decide)),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1494,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1494,Z1494⟩,⟨bk45.2.1.2.1.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1654,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1654,Z1654⟩,⟨bk49.2.1.1.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3633,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3633,Z3633⟩⟩,⟨⟨Z986,(zp true [11,47,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1964,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1964,Z1964⟩,⟨Z2795,(zp false [29,53] [40] 1 0 (by decide)),Z2795,Z2795⟩,⟨Z3859,(zp false [18,29,39] [] 0 0 (by decide)),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [19,62] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),(zp true [14,19,55] [] 0 0 (by decide)),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3076,(zp false [5,20,24] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1533,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨Z2483,(zp true [31,55,59] [] 0 0 (by decide)),Z2483,Z2483⟩,⟨Z3432,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z750,(zp true [11,21,38] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1778 u102 102),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2650,(zp false [5,54] [46] 0 1 (by decide)),Z2650,Z2650⟩,⟨Z3680,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z3680,Z3680⟩⟩,⟨⟨(R u88 Z1021 88),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2046,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z2046,Z2046⟩,⟨(R Z2835 u87 87),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4068 u87 87),(zp false [20,29,33] [] 0 0 (by decide)),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [24,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1102,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1102,Z1102⟩,⟨(R u72 Z2084 72),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2872,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2872,Z2872⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1384,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1384,Z1384⟩,⟨bk45.1.2.2.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u126 Z3193 126),(zp false [5,30,53] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1586,(zp true [19,31,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3496,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1858,(zp true [21,38,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3737,(zp false [17,24,51] [] 0 0 (by decide)),Z3737,Z3737⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,28] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u88 Z1132 88),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2178,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),Z2178,Z2178⟩,⟨(R u126 Z2978 126),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z320,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),Z320,Z320⟩,⟨Z1432,(zp true [14,28,62] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3260 u128 128),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z613,(zp true [55,59] [32] 0 1 (by decide)),Z613,Z613⟩,⟨Z1617,(zp true [19,47,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3589,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3589,Z3589⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u87 87) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2750,(zp false [20,24] [40] 1 0 (by decide)),Z2750,Z2750⟩,⟨Z3811,(zp false [18,20,30] [] 0 0 (by decide)),Z3811,Z3811⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1167,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1167,Z1167⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(zp true [26,47] [32] 0 1 (by decide)),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1506,(zp true [14,41,55] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3327,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.1,(zp false [5,17] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3641,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3641,Z3641⟩⟩,⟨⟨Z992,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1997,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1997,Z1997⟩,⟨Z2805,(zp false [30,53] [46] 0 1 (by decide)),Z2805,Z2805⟩,⟨Z3875,(zp false [18,39,53] [] 0 0 (by decide)),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [21,41] [16] 1 0 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1276 u26 26),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [5,20,39] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z472,(zp true [28,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u126 Z1560 126),(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3451,(zp false [9,29,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨Z773,(zp true [11,21,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R Z1782 u102 102),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2654,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2654,Z2654⟩,⟨Z3688,(zp false [17,18,20] [] 0 0 (by decide)),Z3688,Z3688⟩⟩,⟨⟨(R u88 Z1028 88),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2050,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z2050,Z2050⟩,⟨(R Z2839 u87 87),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z4080,(zp false [20,29,54] [] 0 0 (by decide)),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [24,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1112,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1112,Z1112⟩,⟨(R u72 Z2094 72),(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u88 Z2882 88),(zp false [3,29,51] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1408 u92 92),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(zp true [28,31,47] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u126 Z3204 126),(zp false [5,51,53] [] 0 0 (by decide)),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1590,(zp true [19,31,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.1.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3506,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3506,Z3506⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1869,(zp true [21,41,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3759,(zp false [17,29,30] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u88 Z1137 88),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2204,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),Z2204,Z2204⟩,⟨(R u126 Z2989 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1467,(zp true [14,31,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.2.1.1,(zp true [28,47,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3269 64),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1623 u87 87),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.2.1.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3613,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3613,Z3613⟩⟩,⟨⟨Z954,(zp true [11,38,47] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1944,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1944,Z1944⟩,⟨(R Z2759 u62 62),(zp false [20,30] [40] 1 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3825,(zp false [18,24,51] [] 0 0 (by decide)),Z3825,Z3825⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3047,(zp false [5,17,33] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(zp true [26,59] [32] 0 1 (by decide)),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1515,(zp true [14,47,59] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [31,38,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3352,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z694 u16 16),(zp true [11,14,62] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,26,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3654,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3654,Z3654⟩⟩,⟨⟨Z999,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z999,Z999⟩,⟨Z2018,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z2018,Z2018⟩,⟨Z2815,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩,⟨Z3883,(zp false [20,24,51] [] 0 0 (by decide)),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(zp true [21,55] [32] 0 1 (by decide)),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1296,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1296,Z1296⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3105,(zp false [5,24,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z507 u78 78),(zp true [31,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1574,(R (R (R (zp true [19,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1574,Z1574⟩,⟨bk113.1.1.1.2.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3458,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u72 Z808 72),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,35,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2665,(zp false [9,20] [40] 1 0 (by decide)),Z2665,Z2665⟩,⟨Z3708,(zp false [17,18,54] [] 0 0 (by decide)),Z3708,Z3708⟩⟩,⟨⟨Z1044,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1044,Z1044⟩,⟨Z2055,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2055,Z2055⟩,⟨Z2843,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩,⟨Z4100,(zp false [20,33,39] [] 0 0 (by decide)),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z1090 u87 87),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2066,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2066,Z2066⟩,⟨Z2852,(zp false [3,18,29] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z186 72),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1306,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1306,Z1306⟩,⟨bk107.2.1.2.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [31,62] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1579,(zp true [19,26,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3465,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3465,Z3465⟩⟩,⟨⟨Z813,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z813,Z813⟩,⟨Z1833,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1833,Z1833⟩,⟨Z2674,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2674,Z2674⟩,⟨Z3718,(zp false [17,20,33] [] 0 0 (by decide)),Z3718,Z3718⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨(R u88 Z1122 88),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z247,(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),Z247,Z247⟩,⟨Z1419,(zp true [14,26,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u126 Z3209 126),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [41,47] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1602,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1602,Z1602⟩,⟨bk49.1.2.2.1.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3527,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3527,Z3527⟩⟩,⟨⟨(R Z905 u26 26),(zp true [11,31,41] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1884,(zp true [21,59,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3764,(zp false [17,29,54] [] 0 0 (by decide)),Z3764,Z3764⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,59] [16] 1 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z1160,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R u72 Z383 72),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1489,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1489,Z1489⟩,⟨bk45.2.1.2.2.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨(R u64 Z3274 64),(zp false [6,29,54] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u64 Z1638 64),(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3619,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,41,62] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1956,(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),Z1956,Z1956⟩,⟨(R u126 Z2778 126),(zp false [20,54] [40] 1 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z3843,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z161,(zp true [19,59] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3065 64),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [28,35] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1521,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1521,Z1521⟩,⟨(R Z2457 u16 16),(zp true [31,47,55] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(zp false [9,18,29] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(zp true [21,28,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2646,(zp false [5,39] [46] 0 1 (by decide)),Z2646,Z2646⟩,⟨Z3674,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3674,Z3674⟩⟩,⟨⟨(R u88 Z1016 88),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2041,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z2041,Z2041⟩,⟨Z2827,(zp false [3,6,29] [] 0 0 (by decide)),Z2827,Z2827⟩,⟨Z4060,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z1095,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2081,(R (R (R (zp true [25,26,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2081,Z2081⟩,⟨Z2867,(zp false [3,20,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1365,(R (R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z1365,Z1365⟩,⟨bk107.2.1.1.2.2.2,(zp true [26,41,47] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1583,(zp true [19,31,35] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.2.2.2,(zp true [35,55,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3491,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u72 Z823 72),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1850,(zp true [21,38,41] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2678,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z2678,Z2678⟩,⟨Z3724,(zp false [17,20,54] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1127,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z2175,(R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),Z2175,Z2175⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [5,6,20] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1423,(zp true [14,28,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.1.2.2.1,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨(R u64 Z3220 64),(zp false [6,18,29] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [47,55] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1610,(zp true [19,38,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.1.2.2,(zp true [41,47,55] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3572,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3572,Z3572⟩⟩,⟨⟨(R Z930 u90 90),(zp true [11,35,41] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1888,(R (R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3794,(zp false [17,51,53] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1164,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1164,Z1164⟩,⟨bk107.1.2.2.2.2.2,(R (R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z388 72),(zp true [26,35] [32] 0 1 (by decide)),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1495,(zp true [14,38,41] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk109.2.2.1.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 Z3284 64),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,14,21] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u88 Z1659 88),(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,9] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3635,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3635,Z3635⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,55,59] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1965,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1965,Z1965⟩,⟨Z2796,(zp false [29,53] [46] 0 1 (by decide)),Z2796,Z2796⟩,⟨Z3861,(zp false [18,29,51] [] 0 0 (by decide)),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z165,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),Z165,Z165⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨bk43.2.1.2.1.2.1,(zp true [26,28,35] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3092,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3092,Z3092⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R Z2484 u128 128),(zp true [31,55,62] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3433,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z756,(zp true [11,21,41] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R Z1779 u102 102),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2651,(zp false [5,57] [40] 1 0 (by decide)),Z2651,Z2651⟩,⟨Z3682,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3682,Z3682⟩⟩,⟨⟨(R u88 Z1022 88),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2047,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z2047,Z2047⟩,⟨(R Z2836 u87 87),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R (R Z4070 u26 26) u90 90),(zp false [20,29,39] [] 0 0 (by decide)),(R (R Z4070 u26 26) u90 90),(R (R Z4070 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(zp false [24,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1103,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1103,Z1103⟩,⟨(R u72 Z2085 72),(R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u88 Z2873 88),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1385,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1385,Z1385⟩,⟨bk45.2.1.1.1.1,(zp true [26,47,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 Z3201 126),(zp false [5,33,39] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1587,(zp true [19,31,47] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.1.1,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3498,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1859,(zp true [21,41,47] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3738,(zp false [17,24,53] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1133 88),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2201,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u26 26) u90 90),Z2201,Z2201⟩,⟨(R u126 Z2983 126),(zp false [5,9,29] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1433,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1433,Z1433⟩,⟨bk109.1.2.1.2.2.1,(zp true [28,41,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [6,24,30] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [55,62] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1619 u87 87),(zp true [19,47,62] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.2.1.2.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3591,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u26 26) u87 87) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2755 u62 62),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3813,(zp false [18,20,51] [] 0 0 (by decide)),Z3813,Z3813⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [19,26] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1168,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1168,Z1168⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u72 Z394 72),(zp true [26,55] [16] 1 0 (by decide)),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1507,(zp true [14,41,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [31,38,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3328,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩,⟨⟨Z688,(zp true [11,14,41] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3651,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3651,Z3651⟩⟩,⟨⟨Z993,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1999,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1999,Z1999⟩,⟨Z2807,(zp false [33,39] [40] 1 0 (by decide)),Z2807,Z2807⟩,⟨Z3880,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [21,41] [32] 0 1 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1278 u26 26),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R Z3102 u92 92),(zp false [5,20,51] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z489,(zp true [31,35] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3452,(zp false [9,33,51] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z774,(zp true [11,21,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1784,(zp true [21,35,38] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2659,(R (zp false [9,15] [46] 0 0 (by decide)) u16 16),Z2659,Z2659⟩,⟨Z3690,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3690,Z3690⟩⟩,⟨⟨Z1031,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z2051,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z2051,Z2051⟩,⟨Z2840,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩,⟨Z4084,(zp false [20,30,51] [] 0 0 (by decide)),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(zp false [24,51,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1113,(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1113,Z1113⟩,⟨(R u72 Z2095 72),(R (R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u88 Z2885 88),(zp false [3,29,53] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp true [28,31,55] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1591,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1591,Z1591⟩,⟨bk49.1.2.2.1.1,(zp true [38,41,55] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3517,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,28,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1875,(zp true [21,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3760,(zp false [17,29,33] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,47] [16] 1 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1138,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z2205,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),Z2205,Z2205⟩,⟨(R Z2996 u90 90),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u72 Z333 72),(R (R (zp true [25,55] [16] 1 0 (by decide)) u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1468,(zp true [14,35,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u109 Z2328 109),(zp true [28,47,62] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3270 64),(zp false [6,29,33] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z618,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z618,Z618⟩,⟨(R Z1624 u87 87),(R (R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk113.2.1.1.1.1,(zp true [47,59,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3614,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3614,Z3614⟩⟩,⟨⟨Z957,(zp true [11,38,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1947,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1947,Z1947⟩,⟨(R u126 Z2762 126),(zp false [20,33] [40] 1 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3828,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1240 88),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3052,(zp false [5,17,39] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(zp true [26,62] [16] 1 0 (by decide)),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1516,(zp true [14,47,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [31,41,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3353,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,(zp true [21,26,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3656,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3656,Z3656⟩⟩,⟨⟨Z1003,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z2020,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z2020,Z2020⟩,⟨Z2816,(zp false [3,5,29] [] 0 0 (by decide)),Z2816,Z2816⟩,⟨Z3884,(zp false [20,24,53] [] 0 0 (by decide)),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(zp true [21,59] [16] 1 0 (by decide)),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1301 u90 90),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk43.2.2.1.1.1,(zp true [26,31,59] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [31,47] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1575,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1575,Z1575⟩,⟨bk113.1.1.1.2.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3460,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3460,Z3460⟩⟩,⟨⟨Z809,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z809,Z809⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,35,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2666,(zp false [9,29] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3710,(zp false [17,20,24] [] 0 0 (by decide)),Z3710,Z3710⟩⟩,⟨⟨Z1065,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z2057,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2057,Z2057⟩,⟨(R u64 Z2845 64),(zp false [3,17,20] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z4104,(zp false [20,33,51] [] 0 0 (by decide)),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(zp false [20,51,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z1091 u87 87),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2072 u8 8),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u64 Z2854 64),(zp false [3,18,54] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z187,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z187,Z187⟩,⟨Z1360,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1360,Z1360⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [5,29,30] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [35,37] [16] 1 0 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1580,(zp true [19,28,31] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3467,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u72 Z820 72),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1837,(R (zp true [21,37,55] [] 0 0 (by decide)) u102 102),Z1837,Z1837⟩,⟨Z2675,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),Z2675,Z2675⟩,⟨Z3719,(zp false [17,20,39] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨(R u88 Z1123 88),(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z267,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),Z267,Z267⟩,⟨Z1420,(zp true [14,28,31] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.2.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [41,55] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1604,Z1604⟩,⟨bk49.1.2.2.1.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3533,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3533,Z3533⟩⟩,⟨⟨Z906,(zp true [11,31,55] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1885,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3765,(zp false [17,30,53] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,59] [32] 0 0 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1161,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨bk43.2.1.1.2.1.2,(R (R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90) u102 102),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u72 Z384 72),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1490,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨bk45.2.1.2.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3281 64),(zp false [6,30,54] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,29] [46] 0 1 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3620,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,47,55] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1959,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨(R Z2783 u102 102),(zp false [20,57] [40] 1 0 (by decide)),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3847,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [19,59] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1245 88),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2241 107),(R (R (zp true [25,55,59] [] 0 0 (by decide)) u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(zp false [5,18,29] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1522,(zp true [19,21,59] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨Z2479,(zp true [31,47,59] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨Z3380,(zp false [9,20,29] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R Z748 u16 16),(zp true [11,21,26] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1771,Z1771⟩,⟨Z2647,(zp false [5,53] [40] 1 0 (by decide)),Z2647,Z2647⟩,⟨Z3675,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z3675,Z3675⟩⟩,⟨⟨Z1018,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z2043,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z2043,Z2043⟩,⟨Z2830,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩,⟨Z4062,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78) u90 90),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z1100,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1100,Z1100⟩,⟨(R u72 Z2082 72),(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2869,(zp false [3,20,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1371,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1584,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨bk113.1.1.2.2.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3493,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨(R Z826 u78 78),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,(zp true [21,38,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2679,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z2679,Z2679⟩,⟨Z3733,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [14,26] [16] 1 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1128,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z2176,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z2970 u26 26),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1430,(zp true [14,28,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.2.1.1.2.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3237,(zp false [6,18,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z602,(zp true [47,59] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1611,(zp true [19,41,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.1.1,(zp true [41,47,59] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3575,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z931 u90 90),(zp true [11,35,47] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1889,(R (R (R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u87 87) u90 90) u102 102),Z1889,Z1889⟩,⟨Z2731,(zp false [17,54] [46] 0 1 (by decide)),Z2731,Z2731⟩,⟨Z3799,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1165,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z1165,Z1165⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1498,(zp true [14,38,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3317,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u88 Z1665 88),(R (R (zp true [21,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3637,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3637,Z3637⟩⟩,⟨⟨Z989,(zp true [11,55,62] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1967,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1967,Z1967⟩,⟨Z2797,(zp false [29,54] [46] 0 1 (by decide)),Z2797,Z2797⟩,⟨Z3866,(zp false [18,29,53] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,(zp true [14,21,26] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(zp false [5,20,29] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [28,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u126 Z1549 126),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R Z2485 u128 128),(zp true [31,59,62] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3434,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z758,(zp true [11,21,47] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R Z1780 u102 102),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2652,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2652,Z2652⟩,⟨Z3683,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3683,Z3683⟩⟩,⟨⟨Z1025,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z2048,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨(R Z2837 u87 87),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R (R Z4072 u26 26) u90 90),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z4072 u26 26) u90 90),(R (R Z4072 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [24,30,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1104,(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1104,Z1104⟩,⟨Z2092,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z2092,Z2092⟩,⟨(R u88 Z2876 88),(zp false [3,29,33] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1397,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1397,Z1397⟩,⟨bk45.1.2.2.1.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u126 Z3202 126),(zp false [5,39,51] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1588,(zp true [19,31,55] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1862,(zp true [21,41,55] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,⟨Z3756,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u88 Z1134 88),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2202,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90),Z2202,Z2202⟩,⟨(R u126 Z2984 126),(zp false [5,9,30] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u72 Z328 72),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1437 u26 26),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.1.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3262 u128 128),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [59,62] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1620 u87 87),(zp true [19,55,59] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk113.1.2.2.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3594,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z936,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u87 87) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2756 u62 62),(zp false [20,29] [40] 1 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩,⟨Z3817,(zp false [18,20,53] [] 0 0 (by decide)),Z3817,Z3817⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [19,31] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1169 u24 24),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(zp true [26,55] [32] 0 1 (by decide)),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1513,(zp true [14,41,62] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [31,38,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3339,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z692 u16 16),(zp true [11,14,47] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3652,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3652,Z3652⟩⟩,⟨⟨Z997,(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z997,Z997⟩,⟨Z2006,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨Z2809,(zp false [33,53] [40] 1 0 (by decide)),Z2809,Z2809⟩,⟨Z3881,(zp false [20,24,29] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z176,(zp true [21,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R Z1279 u26 26),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(zp true [26,28,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z500,Z500⟩,⟨Z1572,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(zp false [9,39,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨Z775,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z775,Z775⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,35,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2660,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2660,Z2660⟩,⟨Z3691,(zp false [17,18,29] [] 0 0 (by decide)),Z3691,Z3691⟩⟩,⟨⟨(R u88 Z1034 88),(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2052,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2052,Z2052⟩,⟨Z2841,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩,⟨Z4088,(zp false [20,30,53] [] 0 0 (by decide)),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1114,(R (R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78) u90 90) u102 102),Z1114,Z1114⟩,⟨(R Z2096 u102 102),(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2887 u128 128),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1410 u92 92),(zp true [14,26,41] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(zp true [28,31,59] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z559,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z559,Z559⟩,⟨Z1592,(zp true [19,35,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.1,(zp true [38,41,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3519,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,28,55] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1876,(zp true [21,47,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3761,(zp false [17,29,39] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,47] [32] 0 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1140,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2999,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z335 72),(R (R (zp true [25,55] [32] 0 1 (by decide)) u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1471,(zp true [14,35,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2329,(zp true [28,55,59] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u64 Z3271 64),(zp false [6,29,39] [] 0 0 (by decide)),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1625,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨bk113.1.2.2.2.2.2,(zp true [55,59,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3615,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z958,(zp true [11,41,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1949,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1949,Z1949⟩,⟨(R u126 Z2769 126),(zp false [20,39] [40] 1 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3829,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3053 64),(zp false [5,17,51] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u72 Z401 72),(zp true [26,62] [32] 0 1 (by decide)),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1517,(zp true [14,55,59] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [31,41,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3357,(zp false [9,17,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z697 u16 16),(zp true [11,19,31] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1742,(zp true [21,26,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2626,(zp false [5,30] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3660,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z3660,Z3660⟩⟩,⟨⟨Z1004,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1004,Z1004⟩,⟨Z2021,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨Z2818,(zp false [3,5,33] [] 0 0 (by decide)),Z2818,Z2818⟩,⟨Z3885,(zp false [20,24,57] [] 0 0 (by decide)),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z181,(R (R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u87 87) u90 90),Z181,Z181⟩,⟨(R Z1302 u90 90),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk107.2.1.2.1.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1576,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u90 90),Z1576,Z1576⟩,⟨bk113.1.1.1.1.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3462,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨Z810,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z810,Z810⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,35,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2671,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2671,Z2671⟩,⟨Z3712,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩,⟨⟨Z1068,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z2060,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z2060,Z2060⟩,⟨Z2846,(zp false [3,17,29] [] 0 0 (by decide)),Z2846,Z2846⟩,⟨Z4108,(zp false [20,33,53] [] 0 0 (by decide)),Z4108,Z4108⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.2.1⟩,⟨Z1093,(R (R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u26 26) u78 78) u87 87) u90 90),Z1093,Z1093⟩,⟨(R Z2075 u8 8),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R u64 Z2857 64),(zp false [3,20,29] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z191,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z191,Z191⟩,⟨Z1361,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1361,Z1361⟩,⟨bk107.2.1.2.2.2.2,(zp true [26,38,41] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1581,(zp true [19,28,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.1.1,(zp true [35,47,55] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3488,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z821 72),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1841,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1841,Z1841⟩,⟨Z2676,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2676,Z2676⟩,⟨Z3721,(zp false [17,20,51] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u26 26) u78 78) u90 90),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z270 u8 8),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1421,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1421,Z1421⟩,⟨bk109.2.1.1.1.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3211,(zp false [6,17,29] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z588 u16 16),(zp true [41,59] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1605,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1605,Z1605⟩,⟨bk49.1.2.2.2.2.2,(zp true [38,55,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3540,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3540,Z3540⟩⟩,⟨⟨(R Z907 u26 26),(zp true [11,31,59] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1886,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3773,(zp false [17,33,53] [] 0 0 (by decide)),Z3773,Z3773⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,59] [32] 0 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1162,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨(R u43 Z2225 43),(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u90 90) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(zp true [26,28] [32] 0 1 (by decide)),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1493,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1493,Z1493⟩,⟨bk45.2.1.2.1.2.2,(zp true [31,35,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨(R u64 Z3282 64),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u88 Z1653 88),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,51] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3632,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,47,59] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1962,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z1962,Z1962⟩,⟨Z2787,(zp false [29,33] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3854,(zp false [18,29,33] [] 0 0 (by decide)),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [19,62] [16] 1 0 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 (R u72 Z1246 72) 88),(zp true [14,19,31] [] 0 0 (by decide)),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2242,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u26 26) u90 90),Z2242,Z2242⟩,⟨(R u64 Z3070 64),(zp false [5,18,39] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [28,41] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1527,(R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1527,Z1527⟩,⟨(R Z2482 u128 128),(zp true [31,47,62] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3388,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z749 u16 16),(zp true [11,21,28] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(zp true [21,28,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2648,(zp false [5,53] [46] 0 1 (by decide)),Z2648,Z2648⟩,⟨Z3677,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3677,Z3677⟩⟩,⟨⟨Z1019,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1019,Z1019⟩,⟨Z2044,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u87 87) u102 102),Z2044,Z2044⟩,⟨Z2834,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2834,Z2834⟩,⟨Z4064,(zp false [20,29,30] [] 0 0 (by decide)),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78) u90 90),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z1101,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1101,Z1101⟩,⟨Z2083,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z2083,Z2083⟩,⟨(R u88 Z2870 88),(zp false [3,20,53] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1383,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1383,Z1383⟩,⟨bk107.2.2.1.1.1,(zp true [26,41,62] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u126 Z3189 126),(zp false [5,29,54] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1585,(zp true [19,31,38] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3495,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1856,(zp true [21,38,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2680,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Z2680,Z2680⟩,⟨Z3735,(zp false [17,24,29] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1131,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨Z2177,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),Z2177,Z2177⟩,⟨(R u126 Z2973 126),(zp false [5,6,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z300,(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),Z300,Z300⟩,⟨Z1431,(zp true [14,28,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.1.2.2.2,(zp true [28,38,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3258 u128 128),(zp false [6,20,29] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [47,62] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1614,(zp true [19,47,55] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.1.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3585,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩,⟨⟨Z932,(zp true [11,35,55] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1890,(R (R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u87 87) u90 90),Z1890,Z1890⟩,⟨Z2734,(zp false [18,20] [40] 1 0 (by decide)),Z2734,Z2734⟩,⟨Z3800,(zp false [18,20,29] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1166,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),Z1166,Z1166⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(zp true [26,41] [32] 0 1 (by decide)),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1503,(zp true [14,41,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3325,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,14,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3639,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩,⟨⟨Z991,(zp true [11,59,62] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1996,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨Z2801,(zp false [29,57] [40] 1 0 (by decide)),Z2801,Z2801⟩,⟨Z3868,(zp false [18,29,54] [] 0 0 (by decide)),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [21,35] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1275 u26 26),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.1.1,(zp true [26,28,38] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [5,20,30] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z459,(zp true [28,59] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u126 Z1554 126),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R Z2486 u128 128),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,(zp false [9,29,33] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z772,(zp true [11,21,55] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1781,(zp true [21,28,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2653,(zp false [6,20] [40] 1 0 (by decide)),Z2653,Z2653⟩,⟨Z3684,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3684,Z3684⟩⟩,⟨⟨(R u88 Z1027 88),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2049,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2049,Z2049⟩,⟨(R Z2838 u87 87),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z4076,(zp false [20,29,53] [] 0 0 (by decide)),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [24,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1105,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1105,Z1105⟩,⟨(R u72 Z2093 72),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u88 Z2879 88),(zp false [3,29,39] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1407 u92 92),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.2.1.1,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u126 Z3203 126),(zp false [5,39,53] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1589,(zp true [19,31,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2522,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),Z2522,Z2522⟩,⟨Z3505,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1863,(zp true [21,41,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3758,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u88 Z1136 88),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2203,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),Z2203,Z2203⟩,⟨Z2986,(zp false [5,9,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z330 72),(R (R (zp true [25,47] [32] 0 0 (by decide)) u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1466,(zp true [14,31,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.1.2,(zp true [28,41,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3263,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z616 u92 92),(zp true [59,62] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1622 u87 87),(zp true [19,55,62] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk113.1.2.2.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3601,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3601,Z3601⟩⟩,⟨⟨Z941,(zp true [11,38,41] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R Z1939 u102 102),(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u87 87) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2757,(zp false [20,29] [46] 0 1 (by decide)),Z2757,Z2757⟩,⟨Z3823,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u88 Z1238 88),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(zp true [26,59] [16] 1 0 (by decide)),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1514,(zp true [14,47,55] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [31,38,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3351,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z693 u16 16),(zp true [11,14,59] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3653,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3653,Z3653⟩⟩,⟨⟨Z998,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z2017,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z2017,Z2017⟩,⟨Z2810,(zp false [39,53] [40] 1 0 (by decide)),Z2810,Z2810⟩,⟨Z3882,(zp false [20,24,30] [] 0 0 (by decide)),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(zp true [21,55] [16] 1 0 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1293,(zp true [14,21,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.1.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [5,20,54] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1573,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1573,Z1573⟩,⟨bk113.1.1.1.2.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3455,(zp false [9,53,54] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z776,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z776,Z776⟩,⟨Z1807,(zp true [21,35,47] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨Z2662,(zp false [9,17] [40] 1 0 (by decide)),Z2662,Z2662⟩,⟨Z3707,(zp false [17,18,39] [] 0 0 (by decide)),Z3707,Z3707⟩⟩,⟨⟨(R Z1039 u92 92),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2054,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨(R u64 Z2842 64),(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨(R Z4092 u102 102),(zp false [20,30,54] [] 0 0 (by decide)),(R Z4092 u102 102),(R Z4092 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.1⟩,⟨Z1115,(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1115,Z1115⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1411 u92 92),(zp true [14,26,47] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(zp true [28,31,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z565,(zp true [38,59] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1599,(zp true [19,35,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3524,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩,⟨⟨Z883,(zp true [11,28,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1879,(zp true [21,55,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3762,(zp false [17,29,51] [] 0 0 (by decide)),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,55] [32] 0 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1146,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1477,(zp true [14,35,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3272 64),(zp false [6,29,51] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u64 Z1629 64),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3616,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z959,(zp true [11,41,55] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1950,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1950,Z1950⟩,⟨(R u126 Z2771 126),(zp false [20,51] [40] 1 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3830,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,(zp true [19,55] [16] 1 0 (by decide)),Z139,Z139⟩,⟨(R u88 Z1242 88),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3059 64),(zp false [5,17,53] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z406,(zp true [28,31] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1518,(zp true [14,55,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [31,41,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3359,(zp false [9,17,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z724,(zp true [11,19,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1749,(zp true [21,26,59] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨Z2628,(zp false [5,33] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3671,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3671,Z3671⟩⟩,⟨⟨Z1005,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78) u90 90),Z1005,Z1005⟩,⟨Z2022,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z2022,Z2022⟩,⟨Z2819,(zp false [3,5,39] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨(R Z4052 u78 78),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z4052 u78 78),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u87 87) u90 90),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1304 u90 90),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk107.2.1.2.1.2.1,(zp true [26,35,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [31,59] [16] 1 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1577,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90),Z1577,Z1577⟩,⟨bk113.1.1.1.1.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3463,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u72 Z811 72),(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2672,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2672,Z2672⟩,⟨Z3715,(zp false [17,20,29] [] 0 0 (by decide)),Z3715,Z3715⟩⟩,⟨⟨Z1077,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z2061,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2061,Z2061⟩,⟨(R u64 Z2848 64),(zp false [3,17,33] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z4112,(zp false [20,39,51] [] 0 0 (by decide)),Z4112,Z4112⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
