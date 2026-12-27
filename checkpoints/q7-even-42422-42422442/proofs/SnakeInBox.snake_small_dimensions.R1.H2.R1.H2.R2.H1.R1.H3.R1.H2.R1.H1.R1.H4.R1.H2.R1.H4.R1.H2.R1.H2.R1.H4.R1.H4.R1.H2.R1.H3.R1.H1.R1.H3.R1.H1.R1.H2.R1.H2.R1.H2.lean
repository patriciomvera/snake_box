import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13825064976) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 927840484519837748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 134704470204565) (lf 6272532573176966791180) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 1098981675117740082) (lf 3326211) (lf 3326211))) (node (node (lf 40134926082057) (lf 112160387203096) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702859460787) (lf 1144016568389730362) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810525) (lf 6051198666989325418510) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 46731190509587) (lf 16912449564) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564735) (lf 950357387305697292) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 846774596413046804) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 2080612379) (lf 9372080983420424912926) (lf 2080612379) (lf 2080612379)) (node (lf 972888033719779464) (lf 720652915320127496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1103514964915290292) (lf 134151156957288) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 13691805772))) (node (node (node (lf 1597575) (lf 139646432968720) (lf 1597575) (lf 1597575)) (node (lf 10994736881380184383522) (lf 9371954894725486215220) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 103367511432038938879508502) (lf 882793497290637324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375385) (lf 1098979471933669432) (lf 3375385) (lf 3375385))) (node (node (lf 11476770955) (lf 1134990677303099416) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 1144024264971190336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353229) (lf 738668411462385678) (lf 16980353229) (lf 16980353229)) (lf 3490125)) (node (node (lf 117110136283269) (lf 954873077803057180) (lf 117110136283269) (lf 117110136283269)) (node (lf 581699) (lf 950360686377500692) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 90170691551268) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3441023)) (node (node (lf 1279072873654468620) (lf 109955995140136) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535388872717) (lf 720657313366704136) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056315) (lf 801730898994544676) (lf 2056315) (lf 2056315)) (lf 16913031292))) (node (node (node (lf 4630683653) (lf 837753097467166744) (lf 4630683653) (lf 4630683653)) (node (lf 1368207) (lf 983104) (lf 1368207) (lf 1368207)) (node (lf 5973385241) (lf 747674511205515276) (lf 5973385241) (lf 5973385241)) (node (lf 3522847) (lf 882809985938522174) (lf 3522847) (lf 3522847))) (node (node (lf 9463480452) (lf 927828389891653660) (lf 9463480452) (lf 9463480452)) (node (lf 1515700) (lf 139646433427520) (lf 1515700) (lf 1515700)) (node (lf 15101272225) (lf 103363623125006) (lf 15101272225) (lf 15101272225)) (lf 3440993)) (node (node (lf 10268893319) (lf 1135030259721961500) (lf 10268893319) (lf 10268893319)) (node (lf 117111747289221) (lf 1004396186398179364) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324303) (lf 93469226631210) (lf 69826438324303) (lf 69826438324303)) (lf 1144021517937393688)) (node (node (lf 8191210140627843072142) (lf 524332) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100948774286038799349235726) (lf 846766899026231304) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250171) (lf 1098968476817162276) (lf 16846250171) (lf 16846250171)) (lf 10200743952))) (node (node (node (lf 1543626759) (lf 83567179005976) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 13825409102) (lf 31339638579237) (lf 31339638579237)) (node (lf 679963) (lf 828739304632549388) (lf 679963) (lf 679963)) (lf 3326251)) (node (node (lf 44531361898509) (lf 139646432772124) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393259) (lf 9298167936022699835476) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 747685509006147604) (lf 1892547) (lf 1892547)) (lf 3244397)) (node (node (lf 88520954912905) (lf 138549069316126) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486430125394151096454) (lf 116011094655026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867093) (lf 101165808058424) (lf 68727597867093) (lf 68727597867093)) (lf 123158389325864)) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502292552) (lf 9002839845076273135624) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 14093884494345342271550) (lf 846777896424374314) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 86865713807376)))) (node (node (node (node (lf 90119) (lf 16912449552) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 7527172400960118521908) (lf 31338833174565) (lf 31338833174565)) (node (lf 9002984002601856041108) (lf 639588119879991308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 882808893406216248) (lf 3244301) (lf 3244301))) (node (node (lf 110511187370119) (lf 10201530392) (lf 110511187370119) (lf 110511187370119)) (node (lf 103916265447589) (lf 9298086856935755857978) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321693) (lf 801728704132038670) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 46732801155093) (lf 1008908577555300380) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 882782498349154316) (lf 69823216705567) (lf 69823216705567)) (node (lf 134155788124324) (lf 103364025778196) (lf 134155788124324) (lf 134155788124324)) (lf 3187075)) (node (node (lf 2080595987) (lf 918833285130780712) (lf 2080595987) (lf 2080595987)) (node (lf 5302231115) (lf 846753704886501384) (lf 5302231115) (lf 5302231115)) (node (lf 8523817079) (lf 6789149506826970382372) (lf 8523817079) (lf 8523817079)) (lf 14227767363))) (node (node (node (lf 1335443) (lf 1135017065582231568) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 112162668904506) (lf 12550758539) (lf 12550758539)) (node (lf 1777815) (lf 1098966279404814348) (lf 1777815) (lf 1777815)) (node (lf 3490073) (lf 1098982775300456510) (lf 3490073) (lf 3490073))) (node (node (lf 13624270987) (lf 9298059816646293913624) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542185) (lf 1135019264605519936) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 747675608838094862) (lf 1040479) (lf 1040479)) (lf 3375445)) (node (node (lf 7822230218758660702340) (lf 1008918473160097820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1613893) (lf 116008409726996) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1098968479770247204) (lf 7315742763) (lf 7315742763)) (lf 13087211555)) (node (node (lf 34636696870935) (lf 123151745286184) (lf 34636696870935) (lf 34636696870935)) (node (lf 100344827939109294114947084) (lf 765699906710355976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389615675) (lf 828752498369429540) (lf 8389615675) (lf 8389615675)) (lf 1008913531397734458))) (node (node (node (lf 11074084997) (lf 954846689523630104) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 113263120072776) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 765688907835981836) (lf 8120901705) (lf 8120901705)) (node (lf 3260709) (lf 7382827088) (lf 3260709) (lf 3260709))) (node (node (lf 112159649513604) (lf 1144001175226662940) (lf 112159649513604) (lf 112159649513604)) (node (lf 1531963) (lf 927851482454802504) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1098981672701820942) (lf 942181) (lf 942181)) (lf 3539297)) (node (node (lf 31337759301641) (lf 1144052852273938460) (lf 31337759301641) (lf 31337759301641)) (node (lf 7822338331541218279556) (lf 116011094556710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990771) (lf 828760198708920370) (lf 1990771) (lf 1990771)) (lf 139651063988252)) (node (node (lf 123156108132504) (lf 14227767340) (lf 123156108132504) (lf 123156108132504)) (node (lf 122059683840142) (lf 846767998537875464) (lf 122059683840142) (lf 122059683840142)) (node (lf 1711436586065756268) (lf 1098968476817391652) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 86863432089616))) (node (node (node (lf 11208302727) (lf 1143997876691894296) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 14228062292) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 103363488907276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227955)) (node (node (lf 1225023080250851340) (lf 837768490630152220) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9224227824150620029098) (lf 950340894362599432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 103364831641620) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 119309428007061) (lf 9371783745845017919518) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259970569) (lf 950367285863284792) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329169461) (lf 12617777232) (lf 68727329169461) (lf 68727329169461)) (lf 13087211564)) (node (node (lf 88255274378863047984037892) (lf 12080578612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 679955) (lf 103363220701192) (lf 679955) (lf 679955)) (node (lf 2089213) (lf 855787294702420010) (lf 2089213) (lf 2089213)) (lf 116553870016528)))) (node (node (node (node (lf 1106053) (lf 1135009369000722448) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 9298077846437966217268) (lf 57728185999399) (lf 57728185999399)) (node (lf 729111) (lf 6051198665889813790732) (lf 729111) (lf 729111)) (node (lf 3440913) (lf 103366441943096) (lf 3440913) (lf 3440913))) (node (node (lf 109961364447366) (lf 9297996766251510611992) (lf 109961364447366) (lf 109961364447366)) (node (lf 134702591025317) (lf 9371954898024021098554) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369933) (lf 1098966279539032078) (lf 8389369933) (lf 8389369933)) (lf 3260741)) (node (node (lf 83418980840616371454885892) (lf 109955995140124) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17114325151) (lf 116007872856076) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 1098959680724369428) (lf 16577781927) (lf 16577781927)) (lf 3416479)) (node (node (lf 10671579275) (lf 1144013269854748712) (lf 10671579275) (lf 10671579275)) (node (lf 15772262603) (lf 630578722004631560) (lf 15772262603) (lf 15772262603)) (node (lf 17114783975) (lf 747687705479266340) (lf 17114783975) (lf 17114783975)) (lf 15033172035))) (node (node (node (lf 872488965) (lf 1144026463994478608) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 12483231802) (lf 59926403964965) (lf 59926403964965)) (node (lf 2023623) (lf 846766899294666764) (lf 2023623) (lf 2023623)) (node (lf 3473693) (lf 1098986073835339844) (lf 3473693) (lf 3473693))) (node (node (lf 1155085) (lf 954846691940007960) (lf 1155085) (lf 1155085)) (node (lf 66524279119913) (lf 113257751363648) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089183) (lf 765690007347609614) (lf 2089183) (lf 2089183)) (lf 3539285)) (node (node (lf 1677910035) (lf 954876376337989660) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115941660810297348) (lf 122606956314666) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772246187) (lf 103365234393126) (lf 15772246187) (lf 15772246187)) (lf 1335312)) (node (node (lf 10551960982613777367054) (lf 954873077803057192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 120960038027460) (lf 882793497022201864) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114833147) (lf 103365099716644) (lf 17114833147) (lf 17114833147)) (lf 112163273244748))) (node (node (node (lf 13221601413) (lf 6641539518842936737816) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319405306755432466) (lf 139651399532616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564368585) (lf 846774595876175884) (lf 14564368585) (lf 14564368585)) (lf 3211559)) (node (node (lf 43432789811215) (lf 4295295004) (lf 43432789811215) (lf 43432789811215)) (node (lf 11585104749883086422042) (lf 1008916275747618888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 106994141370981130044981282) (lf 78072573984782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309923)) (node (node (lf 10330573028832560988180) (lf 6862999530218191224862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 950363986388828202) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 97867273142322) (lf 16846332147) (lf 16846332147)) (lf 89620801388574)) (node (node (lf 303139) (lf 17046683692) (lf 303139) (lf 303139)) (node (lf 44535523155985) (lf 846770197561163784) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980598973) (lf 855787294433984550) (lf 16980598973) (lf 16980598973)) (lf 4295196688))) (node (node (node (lf 13356032135) (lf 7527082313574408159256) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 138553498501216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 1098981672567603212) (lf 1810587) (lf 1810587)) (lf 3178809)) (node (node (lf 3422724115) (lf 12482723868) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 116007604191240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 87970863218708) (lf 7852597349) (lf 7852597349)) (lf 3178869)) (node (node (lf 119309428007049) (lf 954849988058808350) (lf 119309428007049) (lf 119309428007049)) (node (lf 99135754527523827993837576) (lf 14161510504) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 139104664576181) (lf 134153036365940) (lf 139104664576181) (lf 139104664576181)) (lf 837768497676632116)) (node (node (lf 98967120789636) (lf 7600896326860307644468) (lf 98967120789636) (lf 98967120789636)) (node (lf 1728659) (lf 882780299124572168) (lf 1728659) (lf 1728659)) (node (lf 17047716064) (lf 1098981674580869162) (lf 17047716064) (lf 17047716064)) (lf 837768490630152208)))) (node (node (node (node (lf 1597573) (lf 113254932676624) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 8265096207105371308084) (lf 57727112224777) (lf 57727112224777)) (node (lf 778263) (lf 747685508469276684) (lf 778263) (lf 778263)) (node (lf 3227925) (lf 101162452385848) (lf 3227925) (lf 3227925))) (node (node (lf 2885787659) (lf 927825091357048856) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 954873077803057216) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305037) (lf 6789140487533087719438) (lf 15101305037) (lf 15101305037)) (lf 3424585)) (node (node (lf 117110136283283) (lf 123151745286172) (lf 117110136283283) (lf 117110136283283)) (node (lf 175926223028280) (lf 950352989393338382) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282196222757368004680) (lf 828752502127525924) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539325)) (node (node (lf 837756402512576650) (lf 15033172008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8634004080183119200394) (lf 846754804398145544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872496543863466164280) (lf 765702101975515172) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 983107))) (node (node (node (lf 1409392645) (lf 711652306021744664) (lf 1409392645) (lf 1409392645)) (node (lf 1400999) (lf 13690830912) (lf 1400999) (lf 1400999)) (node (lf 1777753) (lf 9002749775282748817420) (lf 1777753) (lf 1777753)) (node (lf 3408159) (lf 12617351272) (lf 3408159) (lf 3408159))) (node (node (lf 42333143965709) (lf 10603446300) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524816023577) (lf 1135023662652096576) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585320401457348696) (lf 7010591488410552565774) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490139)) (node (node (lf 2080563207) (lf 1008922871206674460) (lf 2080563207) (lf 2080563207)) (node (lf 112713432342661) (lf 14966816928) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 828755800662409258) (lf 68726792233005) (lf 68726792233005)) (lf 138551552344080)) (node (node (lf 105014166282383) (lf 116556286296104) (lf 105014166282383) (lf 105014166282383)) (node (lf 990904631520952460) (lf 87970057928712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114816755) (lf 855774094523088932) (lf 17114816755) (lf 17114816755)) (lf 139651063988344))) (node (node (node (lf 7231862348606289805445) (lf 9371657641756916432920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089970077883973778) (lf 138552156323916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564270233) (lf 7010591487311040937996) (lf 14564270233) (lf 14564270233)) (lf 3162411)) (node (node (lf 13892706439) (lf 116553870016540) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 8265096221399022469198) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 78072708399118) (lf 1876163) (lf 1876163)) (lf 3309929)) (node (node (lf 84122774184073) (lf 10603724830) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503794375) (lf 116009886122026) (lf 15503794375) (lf 15503794375)) (node (lf 9224480056519836713138) (lf 103366442352696) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 4295295011)) (node (node (lf 1351843) (lf 112158239719468) (lf 1351843) (lf 1351843)) (node (lf 53331750395977) (lf 7010591485112017682440) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 103365233983526) (lf 2089087) (lf 2089087)) (lf 8053293072))) (node (node (node (lf 13745036271621) (lf 9371756720948718764056) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 76973196574732) (lf 2056395) (lf 2056395)) (lf 3506491)) (node (node (lf 12013723795) (lf 13825064988) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198964) (lf 950349690724188172) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315693637) (lf 738671708118220820) (lf 7315693637) (lf 7315693637)) (lf 3252619)) (node (node (lf 7969822186296669536392) (lf 8265060166213724373022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 119310502109321) (lf 116011630952516) (lf 119310502109321) (lf 119310502109321)) (node (lf 134705544077493) (lf 1098986071956291652) (lf 134705544077493) (lf 134705544077493)) (lf 1335360)) (node (node (lf 1026919682161262724) (lf 9297996781644673400884) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762089264516544363790356) (lf 1098953083654373384) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3252619) (lf 93465871220778) (lf 3252619) (lf 3252619)) (lf 12482723856))))) (node (node (node (node (node (lf 90117) (lf 14227767312) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 954862082686713908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406084) (lf 6789041407241773760524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 97863514849330) (lf 3350935) (lf 3350935))) (node (node (lf 79790579942186610048679940) (lf 113259898847256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517816152213) (lf 9371846811632964010042) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321749) (lf 666610817558544398) (lf 6510321749) (lf 6510321749)) (lf 3473729)) (node (node (lf 15944596496389) (lf 17046683676) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738356244511) (lf 950360685840629772) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 801722104780570644) (lf 16443547845) (lf 16443547845)) (lf 3473785)) (node (node (lf 1946378259) (lf 360488) (lf 1946378259) (lf 1946378259)) (node (lf 118760746303624) (lf 6051162634893771505672) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135041811574325428) (lf 134151156957292) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 13825761358))) (node (node (node (lf 1204363) (lf 918844280247222288) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 9372080995515052818484) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1777875) (lf 87970326118412) (lf 1777875) (lf 1777875)) (node (lf 3408153) (lf 104466221760574) (lf 3408153) (lf 3408153))) (node (node (lf 13624254603) (lf 1143997876692058136) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 927853678659469376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232471756) (lf 738668411596603406) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3359055)) (node (node (lf 810731505810817156) (lf 109959216431132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 116011094409236) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 90170691747876) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3506559)) (node (node (lf 10478164980977407000588) (lf 112155286831144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928820162573) (lf 846758102933078024) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523849851) (lf 801730900873592868) (lf 8523849851) (lf 8523849851)) (lf 17046683683))) (node (node (node (lf 4630814725) (lf 900803493189877784) (lf 4630814725) (lf 4630814725)) (node (lf 1564815) (lf 16912449600) (lf 1564815) (lf 1564815)) (node (lf 6510288969) (lf 6567806579146423091212) (lf 6510288969) (lf 6510288969)) (node (lf 3178789) (lf 107759522152516) (lf 3178789) (lf 3178789))) (node (node (lf 112159649513604) (lf 954849988058529820) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416614552) (lf 1144052852273938496) (lf 12416614552) (lf 12416614552)) (node (lf 1013431976714764448) (lf 103363623321614) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473761)) (node (node (lf 10671546515) (lf 1144037459110920220) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311429) (lf 116011094540324) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438291535) (lf 93469226663978) (lf 69826438291535) (lf 69826438291535)) (lf 1335324)) (node (node (lf 8191210140077751713934) (lf 13422362668) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 122059683872966) (lf 738665111048454152) (lf 122059683872966) (lf 122059683872966)) (node (lf 9372081034555501134010) (lf 90167202086948) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 83567178874896))) (node (node (node (lf 2617368583) (lf 900803493189976088) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007691) (lf 9002839847275296391180) (lf 1007691) (lf 1007691)) (lf 3391789)) (node (node (lf 44531361898505) (lf 360476) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816351084699) (lf 1144030862041350228) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 765699907515662356) (lf 1990891) (lf 1990891)) (lf 3309933)) (node (node (lf 101715631349909) (lf 139648580960286) (lf 101715631349909) (lf 101715631349909)) (node (lf 1646665) (lf 950367285460631602) (lf 1646665) (lf 1646665)) (node (lf 68727597867061) (lf 1098979474886524984) (lf 68727597867061) (lf 68727597867061)) (lf 139651063988264)) (node (node (lf 29140078370853) (lf 113261777895476) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396576851988690042896) (lf 882808890184990728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114816759) (lf 7231952432688632627242) (lf 17114816759) (lf 17114816759)) (lf 86869471903760)))) (node (node (node (node (lf 155655) (lf 17046683664) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 7600959377255090946100) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 639588120148426764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 103366441697336) (lf 3326223) (lf 3326223))) (node (node (lf 83572078723204) (lf 138548666662936) (lf 83572078723204) (lf 83572078723204)) (node (lf 103916265447573) (lf 954865383637680186) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241820749) (lf 828750301896310798) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 46731190509573) (lf 102262634922012) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325087) (lf 950367282910494732) (lf 12819325087) (lf 12819325087)) (node (lf 7449944167) (lf 103364026007572) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 2080595979) (lf 927840484519739432) (lf 2080595979) (lf 2080595979)) (node (lf 7181279307) (lf 630578719991365640) (lf 7181279307) (lf 7181279307)) (node (lf 8121147495) (lf 846768000416923684) (lf 8121147495) (lf 8121147495)) (lf 14228676692))) (node (node (node (lf 1597587) (lf 927853678659469328) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 113262180548666) (lf 15772115115) (lf 15772115115)) (node (lf 1728711) (lf 6125057699778824273932) (lf 1728711) (lf 1728711)) (node (lf 3375389) (lf 107764756643908) (lf 3375389) (lf 3375389))) (node (node (lf 11476885643) (lf 9371846792941266337816) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542169) (lf 1144026463994478656) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 747675610448707598) (lf 778271) (lf 778271)) (lf 3391829)) (node (node (lf 954862087049461892) (lf 112158239719452) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 116009483894820) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960523) (lf 765703206855852070) (lf 7449960523) (lf 7449960523)) (lf 10938974224)) (node (node (lf 10551960965571011592206) (lf 8053588008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939107644646129676) (lf 801728703729385480) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523833459) (lf 828752498637864996) (lf 8523833459) (lf 8523833459)) (lf 112163272884288))) (node (node (node (lf 13221568645) (lf 83570937004056) (lf 13221568645) (lf 13221568645)) (node (lf 11289668610479358230546) (lf 116561655005256) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5973286937) (lf 765688909446594572) (lf 5973286937) (lf 5973286937)) (node (lf 3309861) (lf 7382859856) (lf 3309861) (lf 3309861))) (node (node (lf 13691363460) (lf 98959536488476) (lf 13691363460) (lf 13691363460)) (node (lf 34638576115755) (lf 9371873840927309676616) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 882783597659455502) (lf 876647) (lf 876647)) (lf 3162467)) (node (node (lf 31337759285257) (lf 10603528222) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412634141899923931268) (lf 950357389318963242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852679219) (lf 103366039699506) (lf 7852679219) (lf 7852679219)) (lf 10940039198)) (node (node (lf 15033704606) (lf 15033172012) (lf 15033704606) (lf 15033704606)) (node (lf 999912930287337614) (lf 747672310303211528) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1711436586065756252) (lf 6789167522324991524902) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 2684583952))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 138552693194836) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 103363489103884) (lf 1810643) (lf 1810643)) (lf 3277107)) (node (node (lf 1225023080250851336) (lf 1008905279020367900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9224227824150620029082) (lf 950352988990685192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 882793497827508244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342703)) (node (node (lf 101715631349897) (lf 900806791725056030) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729796874249) (lf 116010825613368) (lf 57729796874249) (lf 57729796874249)) (node (lf 112434676557187077582389300) (lf 12617777256) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 138551552344108)) (node (node (lf 88255274414891845003001860) (lf 138550545711156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1745107) (lf 103363220717576) (lf 1745107) (lf 1745107)) (node (lf 17114833121) (lf 103365502173226) (lf 17114833121) (lf 17114833121)) (lf 123151745089552)))) (node (node (node (node (lf 1138821) (lf 1144016568389681168) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 9371864822732938641460) (lf 57727112241161) (lf 57727112241161)) (node (lf 680007) (lf 6789068428839538032652) (lf 680007) (lf 680007)) (node (lf 3457297) (lf 1098981675520393272) (lf 3457297) (lf 3457297))) (node (node (lf 109961364447364) (lf 9371783742546483036184) (lf 109961364447364) (lf 109961364447364)) (node (lf 134702591025301) (lf 9372080998813587701818) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 83418980840616371656237060) (lf 112155286831132) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 139650796044446) (lf 122604942622732) (lf 139650796044446) (lf 139650796044446)) (node (lf 15503777959) (lf 747687708834709540) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 12550660251) (lf 12482723880) (lf 12550660251) (lf 12550660251)) (node (lf 13758980235) (lf 720654014831771656) (lf 13758980235) (lf 13758980235)) (node (lf 139654554599654) (lf 6567806592340562624548) (lf 139654554599654) (lf 139654554599654)) (lf 15033983072))) (node (node (node (lf 1409359877) (lf 1144030862041055248) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 138550948364346) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630359) (lf 738667310071709708) (lf 1630359) (lf 1630359)) (node (lf 3490077) (lf 12617318480) (lf 3490077) (lf 3490077))) (node (node (lf 15944059559947) (lf 9298113859841822457880) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279119897) (lf 1135020364117164096) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826975) (lf 765690008958222350) (lf 1826975) (lf 1826975)) (lf 3359063)) (node (node (lf 2080579607) (lf 113257751363612) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943859833552900) (lf 116010423418930) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 137454725709994) (lf 882796797167697958) (lf 137454725709994) (lf 137454725709994)) (lf 1597456)) (node (node (lf 88521357615247) (lf 109959216431144) (lf 88521357615247) (lf 88521357615247)) (node (lf 990904631520952460) (lf 87970057682952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980599027) (lf 103365099749412) (lf 16980599027) (lf 16980599027)) (lf 1144026468625399884))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (node (lf 102816485367955) (lf 116561923440716) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564368537) (lf 801717706734059532) (lf 14564368537) (lf 14564368537)) (lf 3227943)) (node (node (lf 9961593089371192508422) (lf 109955994943516) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559987) (lf 9372081006510169096264) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892581) (lf 78072708202510) (lf 1892581) (lf 1892581)) (lf 3342691)) (node (node (lf 10330573028832560988168) (lf 810734798640676894) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 5302198343) (lf 950367284923760682) (lf 5302198343) (lf 5302198343)) (node (lf 16443662515) (lf 97867273175090) (lf 16443662515) (lf 16443662515)) (lf 86865915412510)) (node (node (lf 319523) (lf 102262634922028) (lf 319523) (lf 319523)) (node (lf 53331750412361) (lf 765686708812726280) (lf 53331750412361) (lf 53331750412361)) (node (lf 139105067245757) (lf 103365233737766) (lf 139105067245757) (lf 139105067245757)) (lf 109955994845200))) (node (node (node (lf 7305658333200028598407) (lf 7822230218754297856024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 139653010145376) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 882782499758440460) (lf 1728715) (lf 1728715)) (lf 3211577)) (node (node (lf 10134659219) (lf 524316) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 122604673957896) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258181) (lf 87970863235092) (lf 7047258181) (lf 7047258181)) (lf 3195253)) (node (node (lf 6789122479188201341064) (lf 86869472182302) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99135754527527676485877768) (lf 14161510508) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134706483601589) (lf 107762877595716) (lf 134706483601589) (lf 134706483601589)) (lf 954862082686615587)) (node (node (lf 125356406513826) (lf 7822257255745224917044) (lf 125356406513826) (lf 125356406513826)) (node (lf 1744981) (lf 74773770665992) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 93465468338218) (lf 3162371) (lf 3162371)) (lf 98960341893136)))) (node (node (node (node (lf 1138823) (lf 123151745286160) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 954862085102796852) (lf 57728185999369) (lf 57728185999369)) (node (lf 974919) (lf 765699906978791436) (lf 974919) (lf 974919)) (node (lf 3277077) (lf 1098979471933440056) (lf 3277077) (lf 3277077))) (node (node (lf 2885804043) (lf 954846689523925016) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 1008916274136809536) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980386013) (lf 846766899428884494) (lf 16980386013) (lf 16980386013)) (lf 3457353)) (node (node (lf 99516071190661) (lf 8053587996) (lf 99516071190661) (lf 99516071190661)) (node (lf 21475369016) (lf 116011094360078) (lf 21475369016) (lf 21475369016)) (node (lf 13282196222757368004648) (lf 103365100175396) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359103)) (node (node (lf 1279038238836817932) (lf 983080) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1679437) (lf 639585919246123016) (lf 1679437) (lf 1679437)) (node (lf 13872496543863466033208) (lf 765702103586127908) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1597560))) (node (node (node (lf 2483134469) (lf 83565568294936) (lf 2483134469) (lf 2483134469)) (node (lf 1564843) (lf 13825065024) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 6789149493632830849036) (lf 6510288981) (lf 6510288981)) (node (lf 3440927) (lf 12617367656) (lf 3440927) (lf 3440927))) (node (node (lf 42334217707533) (lf 86865713807388) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279021593) (lf 1144030862041055296) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348688) (lf 828740403741523982) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 116556286296092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377215173) (lf 122608298491966) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788191944845590604) (lf 103365502828586) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 13087473688)) (node (node (lf 8191075032088930599054) (lf 1144052852273938472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 120960037978252) (lf 1098966279136378888) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114816747) (lf 90166933454884) (lf 17114816747) (lf 17114816747)) (lf 1144052856904466556))) (node (node (node (lf 1105927) (lf 83565836828696) (lf 1105927) (lf 1105927)) (node (lf 8929061900174174208146) (lf 139651667968076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 761931) (lf 7231952416195958210572) (lf 761931) (lf 761931)) (lf 3195179)) (node (node (lf 13892837519) (lf 123151745089564) (lf 13892837519) (lf 13892837519)) (node (lf 103916399648923) (lf 954876378753957966) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 78072708431886) (lf 1876131) (lf 1876131)) (lf 3342697)) (node (node (lf 88520954929289) (lf 116558836432926) (lf 88520954929289) (lf 88520954929289)) (node (lf 13490512007) (lf 122606955888682) (lf 13490512007) (lf 13490512007)) (node (lf 2007157) (lf 855785095008075832) (lf 2007157) (lf 2007157)) (lf 10939269160)) (node (node (lf 1368227) (lf 102266661453876) (lf 1368227) (lf 1368227)) (node (lf 44535388905489) (lf 828737103596027912) (lf 44535388905489) (lf 44535388905489)) (node (lf 14093884496544902529118) (lf 91266445082662) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 138546786828304))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702591025331) (lf 954865381221597242) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 76973062553612) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 12013756563) (lf 14227767324) (lf 12013756563) (lf 12013756563)) (node (lf 16912982202) (lf 1004392886252634124) (lf 16912982202) (lf 16912982202)) (node (lf 7315693605) (lf 738671709997269012) (lf 7315693605) (lf 7315693605)) (lf 3375481)) (node (node (lf 7969822190145161576584) (lf 918821193455861790) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 118760746303684) (lf 1098994320709419076) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135041812513980628) (lf 10738319440) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1597504)) (node (node (lf 1368103) (lf 9371783757939645825076) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400632852) (lf 74774173515784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3285391) (lf 846777896961245234) (lf 3285391) (lf 3285391)) (lf 524304))))) (node (node (node (node (node (lf 155653) (lf 15033171984) (lf 155653) (lf 155653)) (node (lf 1324114368157466630) (lf 98964100087860) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8117540287063797563540) (lf 846754804666581004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293449) (lf 1098976173398786098) (lf 3293449) (lf 3293449))) (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134702322573477) (lf 9298077849736501100602) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321741) (lf 738678309348737038) (lf 6510321741) (lf 6510321741)) (lf 3506497)) (node (node (lf 29139004497941) (lf 900822184887795740) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956091) (lf 103363488931852) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547813) (lf 846777894947979284) (lf 16443547813) (lf 16443547813)) (lf 3506553)) (node (node (lf 1946378251) (lf 4295327784) (lf 1946378251) (lf 1946378251)) (node (lf 118760746287240) (lf 6272523563778688778248) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023543) (lf 134151156957294) (lf 2023543) (lf 2023543)) (lf 13826023502))) (node (node (node (lf 1335435) (lf 954873077803057168) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 12482773050) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777863) (lf 87970326315020) (lf 1777863) (lf 1777863)) (node (lf 3424537) (lf 104466221989950) (lf 3424537) (lf 3424537))) (node (node (lf 10403045515) (lf 7527172385566955733016) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424645268) (lf 1008918473160097856) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794719) (lf 9002749776382260445198) (lf 794719) (lf 794719)) (lf 3457359)) (node (node (lf 954846693886673028) (lf 1135017065582231580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 950367283447365652) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 90170691780644) (lf 7449976939) (lf 7449976939)) (lf 3539327)) (node (node (lf 1279072873654419468) (lf 113254932676648) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 59928551661581) (lf 666607517010395144) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389615731) (lf 846777896021721124) (lf 8389615731) (lf 8389615731)) (lf 17047249022))) (node (node (node (lf 9463472261) (lf 918817891967795224) (lf 9463472261) (lf 9463472261)) (node (lf 12819193999) (lf 17046683712) (lf 12819193999) (lf 12819193999)) (node (lf 8120967257) (lf 6789167508031340363788) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 1098986069003206724) (lf 3195173) (lf 3195173))) (node (node (lf 112159649513604) (lf 86869471903772) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515672) (lf 7822338331533634011208) (lf 1515672) (lf 1515672)) (node (lf 843877) (lf 103363623354382) (lf 843877) (lf 843877)) (lf 3490145)) (node (node (lf 10671546503) (lf 138546787581980) (lf 10671546503) (lf 10671546503)) (node (lf 125908377182341) (lf 122606553235492) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648386740300103782) (lf 93469226680362) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 1597468)) (node (node (lf 123705863954585) (lf 13690830892) (lf 123705863954585) (lf 123705863954585)) (node (lf 999912930287337614) (lf 738665112927502344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072701) (lf 90167336304676) (lf 2072701) (lf 2072701)) (lf 954846689523597328))) (node (node (node (lf 9597689991) (lf 954846689523728408) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 139651802185806) (lf 64325255864371) (lf 64325255864371)) (node (lf 614427) (lf 855787292689154060) (lf 614427) (lf 614427)) (lf 3162419)) (node (node (lf 44531361882121) (lf 113254932512796) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 9372081013107238862932) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 801728704534691860) (lf 1925315) (lf 1925315)) (lf 3342701)) (node (node (lf 119307817394325) (lf 837756396404949022) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729796874309) (lf 116010422992946) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528306045013) (lf 104466222415934) (lf 66528306045013) (lf 66528306045013)) (lf 1335340)) (node (node (lf 24741763391493) (lf 116560312827956) (lf 24741763391493) (lf 24741763391493)) (node (lf 696403) (lf 103363220471816) (lf 696403) (lf 696403)) (node (lf 17114816703) (lf 828755796904312874) (lf 17114816703) (lf 17114816703)) (lf 327696)))) (node (node (node (node (lf 548875) (lf 102258876825616) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 7822320306140008218676) (lf 57727112241189) (lf 57727112241189)) (node (lf 729159) (lf 639588120282644492) (lf 729159) (lf 729159)) (node (lf 3375377) (lf 103366441893944) (lf 3375377) (lf 3375377))) (node (node (lf 900803497552822404) (lf 139648178307096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702859493557) (lf 9298113878533520130106) (lf 134702859493557) (lf 134702859493557)) (node (lf 8389369941) (lf 103364831592462) (lf 8389369941) (lf 8389369941)) (lf 3195205)) (node (node (lf 46732801187861) (lf 1135009369000722460) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325179) (lf 116007872626700) (lf 17114325179) (lf 17114325179)) (node (lf 7047274535) (lf 1098981673104474132) (lf 7047274535) (lf 7047274535)) (lf 3375485)) (node (node (lf 3959676955) (lf 954862082686615592) (lf 3959676955) (lf 3959676955)) (node (lf 5167996939) (lf 630578721601978376) (lf 5167996939) (lf 5167996939)) (node (lf 8523800679) (lf 747687703466000420) (lf 8523800679) (lf 8523800679)) (lf 15033172003))) (node (node (node (lf 7158066364012550996100) (lf 1008918473160097808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 116560715481146) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2023635) (lf 6567779557548658819084) (lf 2023635) (lf 2023635)) (node (lf 3391773) (lf 107764756840516) (lf 3391773) (lf 3391773))) (node (node (lf 13624500363) (lf 7822338305145354944536) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023605) (lf 954876376337989696) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 6789167509130851991566) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 954862087250813060) (lf 1135019264605519900) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681115943860034904130) (lf 122606553661476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449960491) (lf 801732003874881574) (lf 7449960491) (lf 7449960491)) (lf 13086457872)) (node (node (lf 10551960982613777399830) (lf 138546787123240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713566560397) (lf 828750301493657608) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523833451) (lf 855787294299766820) (lf 8523833451) (lf 8523833451)) (lf 139648916504640))) (node (node (node (lf 10000375941) (lf 1134990677302804504) (lf 10000375941) (lf 10000375941)) (node (lf 11289920815357093109794) (lf 123158724870216) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8120901657) (lf 765688909849247756) (lf 8120901657) (lf 8120901657)) (node (lf 3326245) (lf 134148204118096) (lf 3326245) (lf 3326245))) (node (node (lf 1171471) (lf 327708) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909018) (lf 8265096218100487585864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942183) (lf 882783599672721422) (lf 942183) (lf 942183)) (lf 3195235)) (node (node (lf 10330428896601853558792) (lf 86865713889310) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 950360687853895722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 111830139851395719213236274) (lf 882803394237464626) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 13087522846)) (node (node (lf 123156108132504) (lf 983084) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535523156041) (lf 747672312316477448) (lf 44535523156041) (lf 44535523156041)) (node (lf 1711436586065690716) (lf 846770199574429734) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 229392))) (node (node (node (lf 13355835527) (lf 6862999526919656341528) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 103363489136652) (lf 1810635) (lf 1810635)) (lf 3309875)) (node (node (lf 1204243) (lf 98964099989532) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 950360685572194312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 87970862989332) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 119307817394313) (lf 918821190502973470) (lf 119307817394313) (lf 119307817394313)) (node (lf 99135754527527676485877828) (lf 116010825646136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 112434528969722038816768052) (lf 12617777260) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 12080930868)) (node (node (lf 88255274414894044026257412) (lf 139650057355316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1098981672299167752) (lf 1728707) (lf 1728707)) (node (lf 2089185) (lf 103365502369834) (lf 2089185) (lf 2089185)) (lf 360464)))) (node (node (node (node (lf 1204357) (lf 109955995140112) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 9298086853637220974644) (lf 31338833158153) (lf 31338833158153)) (node (lf 974931) (lf 846758103201513484) (lf 974931) (lf 974931)) (node (lf 3522833) (lf 882806689014251576) (lf 3522833) (lf 3522833))) (node (node (lf 1138699) (lf 900803493190172696) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 918844280247222336) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369885) (lf 6272631653468280750094) (lf 8389369885) (lf 8389369885)) (lf 3342661)) (node (node (lf 99516071190675) (lf 113254932676636) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028280) (lf 1098994316951322636) (lf 175926223028280) (lf 175926223028280)) (node (lf 135255433986214) (lf 765702107344224292) (lf 135255433986214) (lf 135255433986214)) (lf 3473789)) (node (node (lf 12550627475) (lf 524328) (lf 12550627475) (lf 12550627475)) (node (lf 15772278987) (lf 6051171642093026263048) (lf 15772278987) (lf 15772278987)) (node (lf 66528306077753) (lf 6789167521225479897124) (lf 66528306077753) (lf 66528306077753)) (lf 983075))) (node (node (node (lf 2483101701) (lf 138546787581968) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 139650460008506) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023575) (lf 738667311682322444) (lf 2023575) (lf 2023575)) (node (lf 3522845) (lf 12617351248) (lf 3522845) (lf 3522845))) (node (node (lf 15944059559941) (lf 9372080980121890029592) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953443865) (lf 1144027563506122816) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 765690009360875534) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 1677910023) (lf 1135020364117164060) (lf 1677910023) (lf 1677910023)) (node (lf 117111747322053) (lf 12617777235) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792478765) (lf 1098969579281874982) (lf 68726792478765) (lf 68726792478765)) (lf 10939269136)) (node (node (lf 105014166282395) (lf 1144024264971190312) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713499443340) (lf 87970057879560) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980599019) (lf 103365099765796) (lf 16980599019) (lf 16980599019)) (lf 1144030866671910996))) (node (node (node (lf 13221666949) (lf 6862900447727854010392) (lf 13221666949) (lf 13221666949)) (node (lf 837768498751226002) (lf 123158993305676) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272265) (lf 9002812825677532119052) (lf 15101272265) (lf 15101272265)) (lf 3260711)) (node (node (lf 10671480971) (lf 112155286634524) (lf 10671480971) (lf 10671480971)) (node (lf 105016045559979) (lf 954875279242330188) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925349) (lf 1098956382189256718) (lf 1925349) (lf 1925349)) (lf 3178857)) (node (node (lf 10330573028832560971784) (lf 9371756724247253647390) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 6912860231) (lf 116009885892650) (lf 6912860231) (lf 6912860231)) (node (lf 16577880243) (lf 97867273191474) (lf 16577880243) (lf 16577880243)) (lf 107212987891742)) (node (node (lf 352291) (lf 954873077803057196) (lf 352291) (lf 352291)) (node (lf 44535523123217) (lf 801715505831755784) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549821) (lf 103365233934374) (lf 16980549821) (lf 16980549821)) (lf 113254932381712))) (node (node (node (lf 1122313) (lf 810731503863889944) (lf 1122313) (lf 1122313)) (node (lf 103916265447603) (lf 16912449656) (lf 103916265447603) (lf 103916265447603)) (node (lf 2056403) (lf 76972793921548) (lf 2056403) (lf 2056403)) (lf 3359035)) (node (node (lf 10403094675) (lf 13422362652) (lf 10403094675) (lf 10403094675)) (node (lf 12685099188) (lf 950340894631034892) (lf 12685099188) (lf 12685099188)) (node (lf 7047258149) (lf 1098966279941685268) (lf 7047258149) (lf 7047258149)) (lf 3277173)) (node (node (lf 7969714099905612644488) (lf 1134993975837982750) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99135754527527676485861384) (lf 134154580099188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104664461493) (lf 107762877792324) (lf 139104664461493) (lf 139104664461493)) (lf 12483584058)) (node (node (lf 125355399856260) (lf 8264979113515059462196) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327135043605) (lf 74774039101448) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 93465870991402) (lf 3187075) (lf 3187075)) (lf 1135006070465789968)))) (node (node (node (node (lf 1204359) (lf 8053587984) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9371900851529957670964) (lf 1400875) (lf 1400875)) (node (lf 581655) (lf 828750301762093068) (lf 581655) (lf 581655)) (node (lf 3293461) (lf 101162318364728) (lf 3293461) (lf 3293461))) (node (node (lf 9597722763) (lf 1008889885857677336) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 109959216431168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804045) (lf 738668409583337486) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 117108257235077) (lf 138546787123228) (lf 117108257235077) (lf 117108257235077)) (node (lf 1597507) (lf 116009215361044) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 855774099891798052) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3383707)) (node (node (lf 10478164980977407000588) (lf 16912449576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551710733) (lf 639585920856735752) (lf 59928551710733) (lf 59928551710733)) (node (lf 13872496543862660726840) (lf 765702103988781092) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 16912449571))) (node (node (node (lf 4630618117) (lf 810731499300290584) (lf 4630618117) (lf 4630618117)) (node (lf 1400975) (lf 14227767360) (lf 1400975) (lf 1400975)) (node (lf 5973385289) (lf 846767998806310924) (lf 5973385289) (lf 5973385289)) (node (lf 3473695) (lf 12617367660) (lf 3473695) (lf 3473695))) (node (node (lf 42334217805837) (lf 900806791724777500) (lf 42334217805837) (lf 42334217805837)) (node (lf 11511308765289616048152) (lf 123153356161088) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401457315920) (lf 855787292823371790) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 10268893331) (lf 1135023662652096540) (lf 10268893331) (lf 10268893331)) (node (lf 117111478853765) (lf 14161281132) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429720636300764741676) (lf 882798996190953514) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1008913529116033048)) (node (node (lf 8191210140627843104918) (lf 12080021548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 61028331806735) (lf 6272631650169745866760) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114816699) (lf 90167201890340) (lf 17114816699) (lf 17114816699)) (lf 83564762955792))) (node (node (node (lf 1006706695) (lf 810731499300388888) (lf 1006706695) (lf 1006706695)) (node (lf 1089973376418857106) (lf 116562057658446) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007709) (lf 828739304229896204) (lf 1007709) (lf 1007709)) (lf 3244331)) (node (node (lf 927828394254614662) (lf 8053391388) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001394393267) (lf 9371900865823608832078) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1098956382189502478) (lf 1925351) (lf 1925351)) (lf 3178861)) (node (node (lf 101715631349911) (lf 123155906297886) (lf 101715631349911) (lf 101715631349911)) (node (lf 15503843527) (lf 116009886138410) (lf 15503843527) (lf 15503843527)) (node (lf 68727597867123) (lf 882806692772347960) (lf 68727597867123) (lf 68727597867123)) (lf 4496818216)) (node (node (lf 1400995) (lf 12080119860) (lf 1400995) (lf 1400995)) (node (lf 53331750395921) (lf 828737105206640648) (lf 53331750395921) (lf 53331750395921)) (node (lf 14093884496544902398014) (lf 91266847932454) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139646432673808))) (node (node (node (lf 40133852274697) (lf 10201071640) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915996995749) (lf 102262634971194) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056347) (lf 76973196804108) (lf 2056347) (lf 2056347)) (lf 3375425)) (node (node (lf 7748434236364146507923) (lf 15033171996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150198964) (lf 950352989259120652) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852564549) (lf 6789167512429386874900) (lf 7852564549) (lf 7852564549)) (lf 3408249)) (node (node (lf 7969822190145161560200) (lf 927828392710619166) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 972888033719779464) (lf 14160855120) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135041812513980596) (lf 134151156957264) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 13423108168)) (node (node (lf 1324080283297005574) (lf 900818886352961588) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 119311307415701) (lf 6051171644292049518604) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 828760195219259442) (lf 3293443) (lf 3293443)) (lf 13422362640))))) (node (node (node (node (node (lf 548869) (lf 983056) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 1135006070465888308) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834406036) (lf 639588118269378572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 855787295641944120) (lf 3326217) (lf 3326217))) (node (node (lf 79791760605864921497911300) (lf 123155503644696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702322573461) (lf 927843785873408058) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389402717) (lf 765699907113009166) (lf 8389402717) (lf 8389402717)) (lf 3522881)) (node (node (lf 46731190542357) (lf 918836583665713180) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 116011094343692) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 828743702544842772) (lf 15369543845) (lf 15369543845)) (lf 3539321)) (node (node (lf 3959660571) (lf 8053424168) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 6789032397843495747592) (lf 1663051) (lf 1663051)) (node (lf 8121147507) (lf 6272640672762163413028) (lf 8121147507) (lf 8121147507)) (lf 14227767331))) (node (node (node (lf 1597579) (lf 109959216431120) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 109963645616186) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2023641) (lf 87970326347788) (lf 2023641) (lf 2023641)) (node (lf 3473689) (lf 104466222006334) (lf 3473689) (lf 3473689))) (node (node (lf 11476787339) (lf 7822320290746845429784) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 112158239719488) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 846767998940528654) (lf 778319) (lf 778319)) (lf 3244369)) (node (node (lf 954862087250813074) (lf 1144024264971190300) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 116008409694228) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 90170691797028) (lf 7315742795) (lf 7315742795)) (lf 1597475)) (node (node (lf 1302559) (lf 116553870213160) (lf 1302559) (lf 1302559)) (node (lf 100344237589254090412032012) (lf 738678308946083848) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389615723) (lf 828752496758816804) (lf 8389615723) (lf 8389615723)) (lf 102265520652346))) (node (node (node (lf 10000343173) (lf 927825091356753944) (lf 10000343173) (lf 10000343173)) (node (lf 104465014505614) (lf 112163608428616) (lf 104465014505614) (lf 104465014505614)) (node (lf 6510288921) (lf 846770197829599244) (lf 6510288921) (lf 6510288921)) (node (lf 3227941) (lf 7248609360) (lf 3227941) (lf 3227941))) (node (node (lf 13691363466) (lf 1134993975837704220) (lf 13691363466) (lf 13691363466)) (node (lf 12416614552) (lf 918844283200045128) (lf 12416614552) (lf 12416614552)) (node (lf 876645) (lf 103363623370766) (lf 876645) (lf 876645)) (lf 3514795)) (node (node (lf 1253401) (lf 139646433427484) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 950352991003951142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1648378493627318350) (lf 1098971778305130538) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 10939269148)) (node (node (lf 10805821592) (lf 13825065004) (lf 10805821592) (lf 10805821592)) (node (lf 122059683872910) (lf 738665113061720072) (lf 122059683872910) (lf 122059683872910)) (node (lf 68727732084845) (lf 90167336337444) (lf 68727732084845) (lf 68727732084845)) (lf 1143997876691730448))) (node (node (node (lf 10134560903) (lf 10200907800) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007643) (lf 882808890453426188) (lf 1007643) (lf 1007643)) (lf 3195187)) (node (node (lf 1224988445433233416) (lf 12080021532) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010609527555859234970) (lf 630578720192692232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 828750302298963988) (lf 1990851) (lf 1990851)) (lf 3162479)) (node (node (lf 101715094446217) (lf 9297996769550045495326) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535120437257) (lf 116011094704184) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528305913909) (lf 107764757299268) (lf 66528305913909) (lf 66528305913909)) (lf 1597484)) (node (node (lf 88255274414894044227608610) (lf 123157382692916) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 942163) (lf 103363220668424) (lf 942163) (lf 942163)) (node (lf 1148555360443547838) (lf 828755797172748330) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 4295294992)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927843783054671888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 9371846808334429126708) (lf 31338833174537) (lf 31338833174537)) (node (lf 974937) (lf 720657313635139596) (lf 974937) (lf 974937)) (node (lf 3408145) (lf 103366441926712) (lf 3408145) (lf 3408145))) (node (node (lf 109960357789828) (lf 837753097870065688) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 9298167921729048674362) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820701) (lf 87970460532750) (lf 6241820701) (lf 6241820701)) (lf 3227973)) (node (node (lf 83418980840614172431630340) (lf 1144016568389681180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551866527) (lf 76973062381580) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449927719) (lf 81370840432660) (lf 7449927719) (lf 7449927719)) (lf 3391869)) (node (node (lf 10671579283) (lf 98964099989544) (lf 10671579283) (lf 10671579283)) (node (lf 13893214411) (lf 630578721870413832) (lf 13893214411) (lf 13893214411)) (node (lf 17114783987) (lf 747687705345048612) (lf 17114783987) (lf 17114783987)) (lf 15033720928))) (node (node (node (lf 1089541) (lf 112158239719440) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728663) (lf 6789140486433576091660) (lf 1728663) (lf 1728663)) (node (lf 3440925) (lf 107764756873284) (lf 3440925) (lf 3440925))) (node (node (lf 7453250302387237781643) (lf 9371873814539030609944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638497305) (lf 1008919572671742016) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 846770197963816974) (lf 1827023) (lf 1827023)) (lf 3490133)) (node (node (lf 1237015) (lf 1144026463994478620) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 116009886548010) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250155) (lf 828753601639153702) (lf 16846250155) (lf 16846250155)) (lf 13086556176)) (node (node (lf 10551960982613777399822) (lf 139646432968744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 121509793800333) (lf 103364831543304) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523833403) (lf 103365099520036) (lf 8523833403) (lf 8523833403)) (lf 1144024269602144328))) (node (node (node (lf 11074117765) (lf 1143997876691763224) (lf 11074117765) (lf 11074117765)) (node (lf 11289920812058490978322) (lf 138551887888456) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101272277) (lf 6789203536828359393292) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 7382859880) (lf 3162407) (lf 3162407))) (node (node (lf 43431850270731) (lf 102258474024988) (lf 43431850270731) (lf 43431850270731)) (node (lf 11585104751532957843482) (lf 9371900862525073948744) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942187) (lf 78072305549326) (lf 942187) (lf 942187)) (lf 3228003)) (node (node (lf 10330573011789929414664) (lf 98966650126366) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 116011094589482) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577896691) (lf 97867272945714) (lf 16577896691) (lf 16577896691)) (lf 86865713848350)) (node (node (lf 15033704600) (lf 16912449580) (lf 15033704600) (lf 15033704600)) (node (lf 53331750412365) (lf 6789167505832317108232) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436585663037532) (lf 846777896155938854) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 102258473926672))) (node (node (node (lf 11208417415) (lf 810731500105793560) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 15033368672) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 103363489153036) (lf 2056413) (lf 2056413)) (lf 3326259)) (node (node (lf 1543675923) (lf 1144013269854748700) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 116011094310920) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7315726437) (lf 87970863185940) (lf 7315726437) (lf 7315726437)) (lf 3424627)) (node (node (lf 119309428072601) (lf 927828389891932190) (lf 119309428072601) (lf 119309428072601)) (node (lf 99135164195684672269221896) (lf 116011631607876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 112434676543674628493180980) (lf 12617777262) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13087703092)) (node (node (lf 125906229436549) (lf 7527109350565335220276) (lf 125906229436549) (lf 125906229436549)) (node (lf 1990867) (lf 855758701360300040) (lf 1990867) (lf 1990867)) (node (lf 2072801) (lf 103365502402602) (lf 2072801) (lf 2072801)) (lf 12080021520)))) (node (node (node (node (lf 1335429) (lf 112155286831120) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 9371873829932193398836) (lf 57728185999397) (lf 57728185999397)) (node (lf 679959) (lf 738678309214519308) (lf 679959) (lf 679959)) (node (lf 3178773) (lf 101162049732664) (lf 3178773) (lf 3178773))) (node (node (lf 1006739467) (lf 918817891968090136) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460773) (lf 927851479636181056) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101305045) (lf 6567779558648170446862) (lf 15101305045) (lf 15101305045)) (lf 3408201)) (node (node (lf 117108257235091) (lf 116553870213148) (lf 117108257235091) (lf 117108257235091)) (node (lf 21475369022) (lf 950349690858405902) (lf 21475369022) (lf 21475369022)) (node (lf 66527500509225) (lf 801730904363253796) (lf 66527500509225) (lf 66527500509225)) (lf 3506557)) (node (node (lf 12550627467) (lf 13825065000) (lf 12550627467) (lf 12550627467)) (node (lf 13893197963) (lf 6124958618387998687240) (lf 13893197963) (lf 13893197963)) (node (lf 13872496543863466164312) (lf 846770199440212004) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1335416))) (node (node (node (lf 4630585349) (lf 1144052852273938448) (lf 4630585349) (lf 4630585349)) (node (lf 1351104630041640972) (lf 13422362688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9076798002143725928598) (lf 738667312084975628) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3359007) (lf 134153036005456) (lf 3359007) (lf 3359007))) (node (node (lf 24740957921293) (lf 86864103194652) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023593) (lf 116556286296128) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 846777894545326094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067)) (node (node (lf 2080563219) (lf 1144027563506122780) (lf 2080563219) (lf 2080563219)) (node (lf 125907840344261) (lf 14161510560) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429645) (lf 801734202898137130) (lf 68726792429645) (lf 68726792429645)) (lf 13087211536)) (node (node (lf 105014166282391) (lf 112158239719464) (lf 105014166282391) (lf 105014166282391)) (node (lf 120960038027404) (lf 87970057912328) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980598971) (lf 1098981674178215972) (lf 16980598971) (lf 16980598971)) (lf 1144037463741677664))) (node (node (node (lf 13221798021) (lf 711652308303462424) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376486105250) (lf 13691191372) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 15101272217) (lf 846777894411108364) (lf 15101272217) (lf 15101272217)) (lf 3326247)) (node (node (lf 10671480967) (lf 113254932480028) (lf 10671480967) (lf 10671480967)) (node (lf 138001528627387) (lf 9372081008709192351820) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990885) (lf 78072574181390) (lf 1990885) (lf 1990885)) (lf 3211625)) (node (node (lf 88520954929301) (lf 102265185058846) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893181639) (lf 116009886089258) (lf 13893181639) (lf 13893181639)) (node (lf 16846315699) (lf 1098976176351641650) (lf 16846315699) (lf 16846315699)) (lf 98960543219752)) (node (node (lf 417827) (lf 954875276826345516) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 846777894142672904) (lf 53331750412305) (lf 53331750412305)) (node (lf 1139548161054572732) (lf 103365233967142) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 123151744991248))) (node (node (node (lf 13745036271623) (lf 9297969744653746339864) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716973740197) (lf 17046683768) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 76973062357004) (lf 1728667) (lf 1728667)) (lf 3391803)) (node (node (lf 12013707411) (lf 13690830876) (lf 12013707411) (lf 12013707411)) (node (lf 138551150198964) (lf 87970326142988) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 846766899831537684) (lf 7852630117) (lf 7852630117)) (lf 3309941)) (node (node (lf 7969822190145161576596) (lf 1144001175226941470) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 110514274869385) (lf 116011630723140) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104664330421) (lf 107762877825092) (lf 139104664330421) (lf 139104664330421)) (lf 13087752250)) (node (node (lf 1026919682161262724) (lf 837768494790950964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762974726248130400632900) (lf 74774173319176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 93465871188010) (lf 3195139) (lf 3195139)) (lf 1144013269854748688)))) (node (node (node (node (lf 1335431) (lf 138546787123216) (lf 1335431) (lf 1335431)) (node (lf 10994520700901422022666) (lf 9298167918430513791028) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 974871) (lf 103364831576076) (lf 974871) (lf 974871)) (node (lf 3211543) (lf 101162452582456) (lf 3211543) (lf 3211543))) (node (node (lf 10403029131) (lf 83570937298968) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759972) (lf 1135017065582231616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353237) (lf 738668411193950222) (lf 16980353237) (lf 16980353237)) (lf 3457357)) (node (node (lf 117110136316053) (lf 139646432968732) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 950352989795991572) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 882795697656070180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408255)) (node (node (lf 1279072873654468628) (lf 17046683688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 59928820162629) (lf 639585921259388936) (lf 59928820162629) (lf 59928820162629)) (node (lf 13872496542763149099064) (lf 846774597486788644) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 16912769148))) (node (node (node (lf 2483200005) (lf 10200776728) (lf 2483200005) (lf 2483200005)) (node (lf 1564839) (lf 15033172032) (lf 1564839) (lf 1564839)) (node (lf 8120901717) (lf 747674509326467084) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 134153036005484) (lf 3490079) (lf 3490079))) (node (node (lf 81000833945388945089052676) (lf 918821190502694940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416614552) (lf 138546787582016) (lf 12416614552) (lf 12416614552)) (node (lf 15101304993) (lf 882808890587643918) (lf 15101304993) (lf 15101304993)) (lf 3408225)) (node (node (lf 10671562903) (lf 1144030862041055260) (lf 10671562903) (lf 10671562903)) (node (lf 125908377247941) (lf 950352990869733412) (lf 125908377247941) (lf 125908377247941)) (node (lf 110016824868412175078228012) (lf 93469226434602) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 107212585238552)) (node (node (lf 8191210140627843104910) (lf 12482723884) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100949364644900102929465414) (lf 6789140484234552836104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315707) (lf 90167336108068) (lf 16846315707) (lf 16846315707)) (lf 810731499300257808))) (node (node (node (lf 2617319431) (lf 10200875032) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 123159127523406) (lf 1482805) (lf 1482805)) (node (lf 761883) (lf 828739304498331660) (lf 761883) (lf 761883)) (lf 3260715)) (node (node (lf 9346855575561) (lf 138546786926620) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399583387) (lf 1008919574282502222) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 738678309751390228) (lf 1990887) (lf 1990887)) (lf 3195245)) (node (node (lf 101715094462601) (lf 10604183582) (lf 101715094462601) (lf 101715094462601)) (node (lf 13893165191) (lf 1098994318964588586) (lf 13893165191) (lf 13893165191)) (node (lf 68727597867109) (lf 101165808025656) (lf 68727597867109) (lf 68727597867109)) (lf 112163272884264)) (node (node (lf 1466531) (lf 109963242962996) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 828737105475076104) (lf 53331750363153) (lf 53331750363153)) (node (lf 14093884496544365527102) (lf 801734199408476202) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 10603446288))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915996995733) (lf 1135009369000771642) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956932425629850) (lf 720657313769357326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408193)) (node (node (lf 1220629) (lf 983068) (lf 1220629) (lf 1220629)) (node (lf 16912982196) (lf 1004396184787566604) (lf 16912982196) (lf 16912982196)) (node (lf 7852564517) (lf 846770198366470164) (lf 7852564517) (lf 7852564517)) (lf 3424633)) (node (node (lf 1269787) (lf 954849990474891294) (lf 1269787) (lf 1269787)) (node (lf 110514207752328) (lf 134154579509356) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135041812513849524) (lf 10738303080) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 13423370312)) (node (node (lf 1324114368224616482) (lf 918833285130879028) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 134705007206549) (lf 6124958620587021942796) (lf 134705007206549) (lf 134705007206549)) (node (lf 3318163) (lf 103366039044146) (lf 3318163) (lf 3318163)) (lf 13690830864))))))
set_option maxRecDepth 524288 in
private def p23621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bd45e140c7818e004c065421f8cb6087c13f8be4843f0bf45e1867317f213fc32d825f050e0b240b481d1174a0a9401f82d903da2f4c32187090cb2260c0b48bdb05fa2f0c0e88209179609045cd809b043d19ce32d828117c9196e0b48bdb03be0bf45e189bd04da09bc5d28ed917f115562ea82fe850f0a1c5f2867317e90a1e32d82fd17860a1c5e98ef302d22f6c42d89850572261a143c16917b607fc0ef8be51d4617e417e8bc30c9e1944384870b0c861b345788b8b01ee0a1c12d8bf90a92155c2aa84ff0eae0bf45e181d115e608e411e8bcb17ee0f1c287898b0bce13442a0899097170bf45e181d1174a00fc76f81ea95e30bf45e181d1050209fc5fc8ba509fe00fc0f5465b97ca196c5fa467385fa2f0c2fc816917b607441048bcb04822e6c339823917a614a404d82230cba1be43238ea5174a09fc17a467385fa2f0c1188ec68cb7196c5f9467195e22e6a32dc1470bf205a45ed82fd1786085c339823117a607fc32787090ce2196a339c16917b60bf45e1821709f6051c2fc81d103ce191438586730cb70af40b48bdb0b2a2fe414085d505ed17e60b48bdb05fa2f0c136826f174a2fe4143c1df050d1316281857c8403018c0e885f90402131426581e71dfa2bc22fcc1d10c9e1944384870b0c86196c0f384c715e10a1e07b82870bf12bc604d822284f3125c20341ff85fa2f0c11c8bcb041207fa110c31f074a0cca0b4cedd05fa2f0c5fa816904623a820b4c2fd17863bbc77c8bf909fe3b741648169171600ec5f2827505b22f4c11082731d5e2e920b4ceef1dba077c17e8bc315e22bcc0b4802f008600fc5f88ba504f239442ab8be504f20b6c17f812b093e3bee23f8e531e0105a67778ef917f2077c17e8bc315e22bcc77d8eff04be09cc12c8be5174a155c026812b02460bfc0b4849f08fe394c2018f01875a032277fc2fd17863bbc77c8bf909fe3b740e881ed1d42190c384865917ea0bf45e18edd059207443784efb9df63b7277eceb50c853bee16d8be49df3077c13d855304b11a4e35d86929def3b143214ef597ca0b645e98ef384622fd2778c35907053bbe76e82530581088617e8bc303a207b432187090cb23b541104eed82c60b1a775c3ad08fd3b7676e8ee985ea2f92773c35b00593b9618f83f506613b8e0ef8e509dc30bf45e18edf89f62fd276ec27517c93b6e12f82c080e301c41034e8180aa3a0276cc5531ca13b5e0cb819500593b562968bf68be717cc00745f78bee003a0ffc1d303fe143c5fb4ed38de61c2c36b4ed1863e13f41fa833283f30764029829503f1199638486649d9f11e41db4ecd8bfe1bda765c6690df21972757ceaf058d0d3e191834e9d931a4437ac6e90de91b9607885f58a96075c34585f50cca093a0f8c1d9009e07c204cc52903aa02641d2853d0dba17d432c82228c07180c3724ec58e12193a75dc1d900ae141c0fb4eb78cc21b4e26886030da53abe0b18bb29d433a845e946f18a52088229fc5530af90eee0ec86f085fb076429f8bdb07762e9417e825f04c609c45ea8bf90de3154c28281f9002a096217ecebb1d5e3aec76282fd1d6e1bc2762c1d51d8d3ade17e8ec705963ada17ecea917e207640f982fd03e11bc61dd8ba51d522fc47628bf907ea13f429f8bdb17e616545f2827d17aa152c125856d0cca1c243784eb79d6e2f52762c1d91d893b1e11c8bd29d77076475d8bf91d8b14145f2829703e5092e078824a8bf717ec3354ec38cca1c243384ec18646015c283834a9d7f0c8c02b850706993aee5e5853f17b63aa45f884fd17e6165428682111d763af632785f50daa146a75dcbdb0422143475cc1d303fd187608785ff8bfe187275bc27d17c93ad638486589d671944758c70b0ccd0eee1dd8eac9d5f08fc5f7400b83ae08440054ead80a63aae0ec81f0870b127c17f400b870a002c12743bb852a2f921dac3bb08da0ed2304c6090d1f1be434745f98aa6096a29fc1d91d522fc475682fd1d5607ca17ec053174a013c5c5802f002a0c7c0ec84d709da14140f78bf317ea2fe41d283f506661a2c34785f50bf2196436586e11d5e2f4c0ea8529013208cc112853f0592171417e8be49d5f08e45fb8bcb0a4a142c0e984d10a9609645ea4ead83b207c4755c28917c93aa60ec80570a0e07d2753c6f90c8d3a9627d803f03d93a8e29880ad04593a8616c8be49d3f125c22784c29d3b075403182009d371c7431b485f856e0ae442f4e99857621f274bc05f07093a56056847e9d2716242ce8e9186321bfc38086809d1f1c0c376869a9d1b12b41f5844f086d0f1625683c49d1712bc7354e8981420302743c5c10b7e13aa742ce5f03863a0e0c8802c870b1434101437f870a10941bf4e8186461004281834e9cff11640bc4e7d88b205ea73dc6bf0a471c4435545218a46131429040af832202ba73cc48f07f2067473bc6ad0e0218ba73ac62d1ce71c4435f4e7187120e9a20cc41f08321772737c4af06ae0f161c783c49cdb12b4735c357079139a62db85d69ccf0e3c1d84e658c6e1c743104e638bba18fc363872285d3061c166417d8a6211fa0b9c17d085205ca173c2e908fa0b9a730c50b0a5a151a72fc143031e070a72ec2ad0629396e0c981bc9cb3129421d84830971395e4448a41055627a272ac48507ba0e9a729c09f014611fa728c0f704b1) (q (ReplayFast.packedGroup 6 0x12cc06d8e6a87f30f941fc4f89820a3dbe7b7831a8c6f12ac18c867d0d021c7438086370dfe06b47c3c41f0b393e16338867e9f073da407586990e0218427a3c4931e8d216e247885a9f03076414f4f7f821a067a7bbc29f1eee0a827bec10d10b517f600786bb0bf91906244818109561902203c577080d3dee09981509ef301ec0a9462d8d7e1c4431681a09eef014c0fa4f75858205ca5e6c6ff0e023d82357c6c70d5d18563448614978f2fec5e3820d17991a8e38e86a282ab0114060414d82aa10440a64eff895a071477f4f7388ce11740cf4f7184d6067a7b7c1510d871894340460d87ae122425283891ed61834309871d0dda1a8c36183c1081a12da7b6c3e5087e04342b3848f07f53bbe1f58eee9ed702e41e880e885a70fac1694f698a2e112403f835307aa0dca7b3c05101813d96343831a9ec712947878e511cb93d762528f5c9ec31a0418d4f5f894a3d7a789c4411e25101e1f5849f080d3d7e15b8f5d9e1e1b1636286c70d0a0c6a7adc107033d196e255865a9eb30fac2034f578ca63cfe2cd8f3f0e1d19661818133062a19645e54f5597a619fa4c2c495020a26147a9ced902a1398e2548e629ea33c942cd4bdb89522f6a798c3e5020e3cc27a7c121023200b27a6c5631e413d2e0c389849e93127c2eb4f47817206727a2c38f08fd3d0e2228e590ace19aa7a0c10d091e159c42d4f3f8e221bf279ec6330d8e1c5a79dc5a91e73158c2e54e639cc606b279bc45302ed3cd6237847105d53cce1f28f318ac20fea797c495089a15847524f2d8b120c145ed46558caa0c5a795c0ff033d3ca62298ef49e4f02e40d04f258a461bf2791c58913213c862528445090e1d5a33bc7110ced3c7e37e859a9e3b2fd437d4f1b86a61ace38e86b308413c662c7859109d51a1e34486868d4b1bb43524f17820e15844c54e559caa11940d04f1580fa054a789c10702a13c462b1859a9e1f111424484b89cb712cc1878e5a880f047c2034f0d87de11fa4c2c105033d191e0cf864713093c2e22183df096d2f962448be49d5f19f4342871d0d8e18dc3628eaf035909e61f582788c832f9409986c9035a1a243204f098912111c5f281510d82189638086249e0f1c4438785cc9e0b19f4342871d0d8e18dc36281ad08be12e232dc65b0359195632a871a9e0712cc1858e5a9e0312cc77fc30b0bf13bf62dd85b909d53be625885bd061e179a77ac3eb093a101a779c3eb080d3bbe19a84029ddb0fac2014ee98d8e1b12770c0f704a93b7e0c3819e9dbb067c76cc6710c45399673281509dab04cc5e54ec7854e0c6a049c301062d0246048801101253ace31b871d0cfa0c5a757c41109713a96083885b87ca216a750c5a90b953a7e2548e9e930b12a44c24e9f89721af438e89858c6e1c6c4c24987892a261a4c5c44107ca262a739c3151ca31b14363868497f31af45fac71d0e352bc60868af0930f0c1c4c34be5888e12e25edc5dd0e361c745eac67d06290d5e1ab838297a71c443874bcb89560c0c0c681ac974b1c4c35683fa97371afc72c4b8b8d5e1b1c38b85ca8d571aac388869695e7172c3788e588d5b1c043564af1891e0f9421d83fb1cf639624c8c4a90b46194c2ee870f0e221c7a4c5c3fb02a21aac3888622930f12a42d186530e1e1c4431c871f130b06b420f85dc90b70fec35687010c5e067a3abc5cb09721bc6739870e8d9f119c2e546738ab6172a31fc6c70c7d19c6388862c8cd7166c333c6c50d8e1c1232dc3150cb318dc32ac71d0cf9194e2d185ca8c9f18dc323c71d0c5517e609f8e5a8a2712b474f41e9808607a2169c49d066a1012149c2b9089a054a143c5130a2210da038c1db0a2601c210fc70504031b1c31441ff8cca190a0f3c28b1dd9032e28184010b05001e0ee80a10459000e0018bef01962f5417e8bc303a2079c5fc826909fe152c00382c905962f4c5f2823d04722e6c5e58bf700c6143c102864f0ca21c2438586430cce093c00280f103d62e941048bdb05163ba2003c0cb17aa079c5fc854b05fa2f0c13481d104022f4c0038bcb048207fc5cd809b044e197437c86690499001e1008bd301962f540f38bf90a960bf45e1826903a2093433586e90caa197c5fb852d0a1e001a100c0cb17aa079c5fc854b05fa2f0c13481d1047a08e45cd8bcb17ee018c287824d1d6608120f3c2fd17863b7c0f341ff84723b545e941e783ce1c2c33381ff05922f942ea82fa83ff032c5ea82fd178607445f285d502d2092c5d2829905fd079e5f9865117ea079c5ed8be503fb17540fe41e780062fbc0658bd505fa2f0c0e8826103fe085c5e982cb04621bc477e81e683fb0a3417f416984be0bfa004c25f0af9001e1028009044d000e17e8bc304762f4c77980030df2197416940038006032c5ea82fd1786191c3678ee1047e2f2c5fb82090a5a143c5ed800717f205a45fa400783a209a42a5800703d905a617e8bc303a20b0412f82931d4a2e92001c21f05fa2f0c0e8823b17a62fd427d8529046205a437c865d0446000c00481e91dee07f20b4c1d10c8e194c0f4800103f9001e00384d08197032c17e8bc304762f4c77980cb050e08ec5e985f902d20bf45e1823f04862f2c1008b9a85a73b5417e8bc303a2090c338428781960b4c5f24169819605a45ed82fd1786082410fc23f1795032e143821f05fa) (ReplayFast.packedGroup 6 0x40e62b085ca801f02e4059832f0d2a003a81bc04f018140d6053802c9d6f036c1e540778da601dc007458d8b1a3ada7e1cfc30a3d40ce5d290319cea0dc2817c107091e0dc4816c6bf0ce218a27bcc2bb1ef140ae0348faca0530c9c23f50278a0a15ea812c6b9001d408e364861501d5408621a81c2a03f16242cd46b58d6a1a4c197501d8d2a1932747c18103590db61b68e8f0b2d406e3158e9b0d463fae7f581aa89bf137c2be43478a060d1a80cc43f0ac2216a80bce750971405677484b8a02715442be50118282023a807c09d0181403635d859aa01716f42f35009867e1012803c6bf1f0719c45e98f82a00b118c1d4500387121802800c427086a05d27ffc43502ed3eee7dd83fa9ffb070c7fdc0d501ae00b27fcc5951ac13fde1c783c69feb16dc17985d68a4f149c3004ff3896610c421585e7036a11fa7f8c425086605e27f7c507069d3fb609f817a9fd710741e04fdb88a2127c16983351fb53d467a883fa86eb0274062436f865203fc20241538896156c205832906ea054c1b74fe9809602327f3c69f0c613f9604686a5803a048a31ec6a50c7916ce2d9847e9fc70acc0a88fe1883e166a7efc04b008a0ed27eec09d1ecd3f6e1d883b507263f6602680c09faf3db42b38f509fab119c2ee4fd384520bb2387c44d0e1d2e2e2d184950ac22e2c798470f85661c3a2edc5a30b12176a7e8c19303853f3e023808c9f9b008c0914fcb808a0eca0a9c41d0b2a054a7e4c5890bb93e4e2ad8f929f8f0d4c1e04fc58a363f0e30f86d68693012c1a44fc1872211fa7dfc335076939ee24185611cb239ec1fb4fbd97f212e27ddc5230d7e12e27dcc14300593ede2c48f898b4617727c3c47b07953e0e7b985ca9efb1c4c2e5434b8a060d2a792cf2507ed160e1c783c28aff160c26b857e9e3f11042b0848d07f6262c291841f1e3d3c3e1c483c09e1711941e04f09896e39ec1fd4f05828603f2355c6ab06dd3abe18081c28bfb17f435a4ea58c4a1aec2268f871e253a6624a8ea09d2f0b2417d4e858be6185a73cce9b0d7a12f21dfc389077d2bce02a834a8e3b0e1c1db4711872600b2385c04700961012384c06b086d1c061558f888dff0f547c146f9891e3df2379c48715e51bbe2528f088ddb129478246eb891e3a92374c4a51d5d1b9613286e48dcf12cc74246df87ca39e204cc23301311b6e2528f0a83d314040f446d1894a3c3a110c4f90441092e15b8e9883af075c12546c784263a5a0d7c4ab035d12f625284bc849f075c127424d83ae0932128c1d704a108160e9820484470754111422583aa0892113c1d5044d0cbe18f832e86630c7c198432d863e0cb2199c31f066507b60e881ec8783129c1e043fb87ca0fea1fbc3e507ed12ee25284ba8bbb12a42ee41ab895606aa0d8c4ab0361177e25485de8bb712a42ed43bf894e0efa0f5c1d103d511a636384688c671b1c31946198df2186230fc70b0c3d17de38585f68d9b1c2c379468d8e161a32322c70b0c891b2e38586de8d3f1bb434f46138dda184a2a6c7010a99108638084208d771c0437f469d8e221a72331c7110cc5180638e86008ceb1c7433a467b8cf61baa35cc67b0db51a5633d86948c0b1aec302461b8dd2186a268c70909a117ce38485f28d6f1c24373454d8dde1532268c6cb09a11ad636884d08c3f1b3426844698d7211a2300c6b708d1108635a84208277187c09d400f8c02003a7dac50d0407074c10141ad895606b225bc4a5096d3bbe228849d1ddd3b8609f81bc8bc312a42f04ed183be3b822acc0411da10eee14283ba83ef07640fb434786460d1a1a6c3230699081e1f7855881fb0fc407e41f383b207ca0fac1d903e9076e0ed8206898712b4261440b87d6102a202c3eb080910261f5840887330c9c1cc434986460d221a5c32306950d861928360845b077411643c7895e0f1a1e1c4af07850f2625783c8879712bc1e545e78962179a5e1c2fd1785096e0ef825a84bb077c12e425983be096212ac1df04a9095e0ef8256838312cc0e041bb896606ea0dec4b3037906fe25981be9f6711547d24ea383ba3a8a72fc4b31cbd070e25981c29f6300740944faf871e0eda78ecf1d0b353eb6022808a843f145c10f4fab84e209cc6d24fa98cee18e27d3c3290769100e2b484029f4b12b424c84c297cb12543144ba5892a3b7a3abc5691f491a8638b86c70d41100e1f2849508051a6e35787168c5306040cf46278b4612542e5441b894a1d5a201c5cb021a2e921b8c4a517c9087e1f58081089a0aec10f841f0836054c31386290dda1b1c34d870506e2167c194855b08053cc622684951e613e9624a8f7c8973129425c4fa388660e0a7d0c5a91e411c0e76e814c843f0fac22682bb0a2e087c2ce841d0e061c1437686c70d3618a41b8814d065203fc202421f889a0aec040851702a6087c2ce4f9f838a05da7cec499076117e625681c50bf11c3e2c485a3092a158c3874f9b8b12168c24a8f99887e1584387c59b0dfa1c4438785ca9f2f1bf42cb4f95895604cc0d64f9381fe3bca7c8c0ff02ed3e3e2c485b58892145c2ce45b38b6a16cc2754f8d88e211f42eb46998e021a62344c6c91dbe18d634486349f170adc796c4a90b5e3cb274fc59d0df61c6e38e84a90e361772334c6f90cd1398e74f8411081e398a7c1c07f1f05101e22984069cd7))) (q (ReplayFast.packedGroup 6 0x3d423e2c86500fe1f127cac0571fdd37be2cd86fb1d362fd47ea8f94853f37bc14f5125889e09e41a586ea9e6710fc799512389aa138c2be512181a20f0288dd11b1ac1447e26a84e30af544762828b12a23733c40a58bb6959b10fc2248acc9cab0f3c72a511981420312826c5892099445e1af83ca9e4b145c245832b1e494456513807d0ff1444e3788ea0a2231aec80f510f8ac2158c4f2510d8b52415a885c21b01d50ea629c80bb0751442622284b90d821aec3128fe2a20f01a404751058a0a15f2881cbf51f6d3a5625885bd1d2a0bb2880c1d9053942f628285d6a1230c0c51a4969a17a42444b450ff862a196c33f846721fb2f4c79c50f788aa0d5a749c30721ee104474950fb9eaa0c6a87cc133057243da802c45d200943de2c490f5860e0c6432d867d08ce1c6a879cfc908ce3e52878ce9b17ea06bc2338fc8a1df113415c859ca1db16245224a03a1da158c2b08a02a1db281c2b38ab8a1d708b426a81f6a1d30c941f684369e4b10fc79250e7847e179a09ec25301fb04f407e4fff884e3ffa0a0c14100e52546183830512a142461819090a0170c34805459f8e8a1d0c01645998b32103c2cf4f259e4a167a872c2a5053a154c12e474d8e961d340165073861641ca871c589060e2642870c589091615844c850df8ac63d5a86ec3051205436e21284c2a1230c144b1498b8ad2262a053c0a720b13de62268f788de715a43794f09808e4242241c4831e11428e13890a29cf710ec73d454d87ce15324c3c181130d41860248eaa83d3113483041d183a207a2110c03d04411bae22786eaa0a70a6c82950d98b5e0c147e44f17892a3c5a86bc43f080540ee086903a9cc7168c1838e62a1ab3acc0d7507b87920f1c1af907a882f3a6c25585a91796063420b86009eaf16247ab437780d60ddc1b050c7a18e0a92201c75708ce100a869c193096616dc250847e9f3b383c62b83a51c11377619183271f39364622784971dd92f1e6ee8bc7042608646c850718646139c26c8453080a3bb408f857c9bbb2fec6ee820b1b8939f68388e7ca1a31774867c41f035943362db847e825b0c8c193812ca1970c8c19384a107711ebe3d987af06561ed2864c231046a37840038c56a1130ae484446eb892e10122e7c4410dd517262e4845d0b9d431e14e85530af54316008801b018942de28b8a3696b726ac4d3856113591b1e0e986c683ff07fc1284b45a16e0baa5a0c27505e12c4e02781f495ff2d0457f823116252d06117823516b52bee57d8b4104662d12854c54b04a12ce68548b38a177186432e50b9809207d285bc23b05dd2cee2ea85f096732ce485b82f321722cec85d84b109660c264ac8a450612289204cc4f90131430e03481daa1830ef473050bf81be01740414ef79dee42c285dc4b3217642f6183830512ad42ee25884b3146a0c0c4b150b9896212cc18950b7896212b42f850b585960932859c05f040542c603190af8a1e080a856c4bb097a116c20683c0a15718b425d50a9895a12cc0e550a78406429628e86b90cad428e1368db68c130a7c200829c817f00f41978609017d39e606883d71cf206ba850c35307a60f0284fc35d0785427624e838f1e8f0cfc1d845b3894216ca73bc3fb1cee3d1a84dc443097939ce2448e7309710d3e24f84a1069d009600b80250181426668b8d2d041a35426f7c2a501ee09726cbcdef1b2e311c1188c309b2f08cc6cb4def98da36cc1178deea12f08cc71a50958026008c09250938eea1ddc78c4de99c4a37a41198c64a12305840454f0988763c22847c6150d9140c628281f29bbf02f405b87fe9b2f08d46cb47e3816e1f8a6d1c6230ce2066a6c9c23119e1314e8188f4a9887310c6c98231045e314a6c9cda3046630b2621cddf1b2608d46214f53888e3d4a846c0230255422e729907701810696026812a8337066c22f81a49d0b111425c4e55890a12da274c6bf0d3a19c42448e548843014c205432180a6015c202418b89b6005c27481230afa3bca0c4c0331f2a06c423081810316062402e842102220c847425089889a0542841c44f092e42042a98ee32105421e227849720ff3bb483f8ef2a10b127420550838afa140c20250819de63bb407b907f80aa048a83ec46f08e20bb283dc397005941e61e483c7086611ec0e142d388a20b4a83bc04d00a21012741d06f038206fc0a28e82a04b409428e507588f20ec2839c193037d41c6214843307013ea67d482cca0df063c0a181bc9f77120c7dd4f05831e3c1205ac48f15c1003e05a800e9ea704142448f531e9541b602280c29faf10fc7eb506b887e3d024c5c109131541a62db82eaa0cf065412c4fb9828a3ee2832c07d0299418e53a856913d1418621f8449114d417e2c489029e37129c78d505d8172124c0d0505b873211fa4c5c48d1315416611685bb0bcd415e29c85cca0ab162453c4a198ac6158450c4fb180223ec2829c05320a314140fb4e65826639947ca504f88ba12e2822d045096d1a6e34d8652a09b158c78ec5a31e3a1772333c59b0cce12da459c5670ac622ca825c9e90ac227aa824c187092a0682314c4890c5140b6244902d0da1411e08286eea08b1c6c35e46798c6619e2821c2bb00f605325cdc671173504b625083b0824f04b400a8126a083041c377503f80f61c0a81ec5610b3540ee247902d1cb1) (q (ReplayFast.packedGroup 6 0x20ce47581e983163f8424c85130afe1db47d9851303d23d0c2b182ad1afa22ac099898b10662b3c1ea8a8d15b922ae7d987c711560f5454688ae9fc3062c1ce82ad21be296a459c57f055a22cc8064f43855a0c1c8264705891a3a820c5c705031627aa3cfc2b91cc9062e382818b0f3e3d0c4ed85a913ce443c7904f43a282276c0c68fef10d6279c2298445090e250c37486bd0d7e452474d8671054e1dbc4734a8f81fe40b23cfc18b0e0a0e748a089e1151a276c0c689e30f3e1fba546c49921b6160a3cfc0d121a91dbe0c081ad033e04bc7c8476d88ae130a0c5c5bd0e0a0e740c5855b13c2443c3b7876d1e85062e2f6870513ce1114243894320161afc36085850ce21aec2cd82a7057221ac7908fff08ce03fc0cf88e6805300a40c5477d867e3642382c5ed0efa1c147f08a708e0b1df4382879f0ab60c0c2f68a8f073a2a142b38a8d121a40b407f81051dea114c448479f8e0a1df48968a328e0b1df41ce87050ab6159c3cf4fe19ec624023cfc5bd14b21e7c3d08a6b1e87402c24e84270b1e1644776833f1e4f13ac59ac391045614ca382c77d0bda0ab41ce8b35089229c452c900b086216142cd87051dd2426c1e9858314c52cd680585850862109c3be839d1e4e0ab47a18a59149e2cd45354f278efa17b4538477d8bda0ab42b186a1225a0c043be866b1e4e28ba7a3c57f08f211bc7a390128cd7161451784450cd6250a793d1511e413b2e231845b1e71250e24384b88efb1df422482ad0ac6402c2c28941979a166a3bec39d055a17b42b1912d12861df44a0900b08b210c459a857f0582358a59ac33506f525064a08a4c8efb0e7415685ed0ac644b44a182c31ac6139c2bf91230efa114419a900b08620dea3bec49d0ac6293443f877d2016121c88484271e3203fc8044943945229544a0c445090e457a333c4450ccd166634086bb0b312426156831a91d70e7452c46a18ac60ab418a86810d76105c87f845f0cb5105e2088fe088071a8432d439d880624244f58909092217b41ce88eb088a12e435e86bf1d3619d45e9841712123c9c1cec5ed092224244a184ab0302250417c8b350b520e744f34417831a0c0c2d4841717963a8487982cd059e0e2c1c681370aba093c76582229e4f250c474439d888a12e435e86bf0ce22f4c1ce81a09283250c48489da873b1244300839d0b9924264848403880617c2484c9430bda24242f689430302124c4a08a71088a12e47b186bf060619c479388109283124c156856322520c0437d8445097245847a6490992122504222848509721b2434391471219242615684910ac644a489683011212111425c8f2122c31b042d086bb1cf6166a8adc3031465131620284c51de5455e29c80bb200a44e2201c513080527b60c089e71cc627b24a1d1571286239a8abc94322ae124420181810a26279c22284b90d7e19c40d080b90fdd453e79e81a0a25f0ca48974943a2b6250c871c4b50be1250e8ad91570922158c8718403229e144c4a1514fa2ae456c248856321c6060440582ad0922453a8add1570ac60ab4248915b088a457e25c86c10d7644ec2cd515ba2ae0ab424885ed11fa0604825915aa2bb19fc18d515b834202e4402501b81a20e2480d81a0a253158c1569129062a1a8634084110d41455e8ab8485088a12e435f8671120206048acc1a1017220228abc4030a2629c28a7c0b90342412e7c2831a9cf716142f34403a09639ec201857f05f227942b18d70a2870c042f344038806111424284b90d7a1b045fa86bb1cf6412c89a914f13ca158c2cd913b14d9412e5358e7b880615fc82585611cf6121422284b90d7e2f4c8a146f9887e159c37c5155826604140c084931dbb3b74844500d8586358a201c403201a279286fc589060e168c5ed500da1be100c1568563201a299c8a9c5ed14d9437e5358403a096100c4f385610bda239c4c389ec8807412c245843f08060ab486f89030bda23f2825d04b13d610fc48086f983021be28a8c5a10bcd453e15689e4a29b0ab415c886aa097159c825514b8572222a8a4c3030629451e1818e5c901f0f3c4075145856e0c62787c3cf1e1d450e6be839f0b91450618189da95c30cac21f848b07ed14c6298847e943f145c7494a1995c2286450f513f81a2297a4ccc2b7133144f638581789e4b1584792513b8b0a402a806c3070b1243d418a8411201a1a0289cc49120ad2b8612f8a190ace2b822b8c5750ae213aa896c2ad031a0c0c89684110cb544b6181818d055a397432d86a10d013d5689690f09d233a442cd4e9586063a847aa83148a6316f474a82ed073314c41cc4e7187a239c289bce8708fd44d61838fb68d431aec7f043ab8d420eaa895d12b075509e622782789dcf0c947734a1d8ac62872899c2b313b944c619486eaa25f03fc3754def857211342c483071bdd43f687e86fca25b0334736512b865244362ad8d909503168c2d48a80a1e712448864f07860e29ca37dc303145d06262488539062a196c33f84671e0d054615c8133089a12ac2c483070b46177487987210e461bec310863f0b360a4c0a88561031144a624890fea1e73a6c5fa90f2877f0e24351860108260efa893c04f20a1137e26984de9fdf0ae432c457d9b4a37ec1338d0489cf1364273857c850f0a1c0ed44e189c2139c2c990e8943b158450e4f51887e) (ReplayFast.packedGroup 6 0x122425c40d981b23c2a0d8c487097506be1eb81b10d7a06ba4b4cb4112d12b362228acc9cef123c73b4fe387d6422a731c44d1fc51bc62438e628c7b121c889894288b7121c378440d81a233020d7c0d107ae1c6c25e845f08b610340d7863d2241413e1ef909a93630aa418d471b87ae12ec0d886bc88c3118435946ed8e3619f22f0ce9b17ea177c2f08467219d1066183867d0d0a1bb45fa8ee9209e10623f4c7e900fa26c2826c32706460ee281ec5a30b9940a61f883ef04b13c2e1c7911683631a8c74d80d1036206bc20e8f0a90e30ab415c8870a04f0ab415c8878a033013c88c5013819a4282806c3ed20514026813829c9fd720547f3c3d7152d3f861ef83d310313f4e0ef91008de31bc42e64fb1a21e29ac2b389ea8d23186c3484f11855a3c427d4d00b0be13c3603a8178895f0fac257838f213e3c327a2c4af1e893dee1eb80d10d463a6c23384631fd50d061a084049ee714741978f5d8d1a1b5a786d09d226d376e2758e871e192fce5f98dbb0416376a7aaced71fa600b27a4c10707f53b06779840b08a23b02437d13310c20ac44374f43846234ea799c03509f607aa5f2cbdb17ca0c52795c05302553c5e2508ff49dd719ec32b4a2194421b221a5c40506963bca759d0150d093a7e2c48e9e827b045409e4e95860e240a749c2ad11cd016622c811d00b139ce7958ef29afb127c1f585b70baa0b6c7758eec97cb19fc3388f7297970ab44f34b41860e4242572c55b04f12b760ef81dd05cd2b4e2bb8f48951f156c5478ef4959f08a41234a8f81fe18a2546c04d0249293e76c8f7a941f12545074a13893a11fa507c539068a3cf42e6499d8ab61022475c5611f4122ae032802c912310fc81e476f862e3e140d046df81720cac36f46fb88ae3e92336c03503d519ae32a90d88c8324f4492832b12590636796889081df03bc31f80ef133a19040c6830701de0c64749867d0a2e43c45278f5514c6034440446418316063209ec195027918fe15b899c831b063407786398bda29e2264cf85068b124c264418d831a06ae0778a70831b03bc53c81ab031a0c0c1a284890c3b1ba418b41ab835603bc1a28a330c720a9c30e900a8c733d741a2461d951e3ffa0d5c44501de452c30e81ab12011876077914b088a0d140c084890da21afc36086710d76222c51981332082190437785bd14d60c0407f85e7084e16142cd855b1dea456452c44c9817a06821a2c0ef120106ae1818e7281df1324077818b8bb217c20a8c48d0ac23a82077c4c9035629cc0d5818b09920544335818101de03fc08f901914cd03be33581ab031613240a8825f01de18e40a8825f0992062c0d5866b01de0d14533913b0ac210fc4a0434582a2097c264818b035619ac07787930f1e114c1a281510af21872201c40306291876805830d1ffe3c6413d828d04560b9a1a2cef308e216f4805830d1ffe0d145a0907c81df051c37d8a2f133206042d48a8d17ca03bc24a81a1007218fc74a866d0ac21872335c1ab099223f231dc6bb0ab6105a0d5c18b099217c40d5866b205a03fc31d472381e2283a335c151088a250c35f8523090e19ac07f811f1e6623ea335c1ab0c771dbc31cc2a71ffe402a0d5c723088a250c36486870d7e2f4c24384c911e240b407f81ab145a15842e585a10c720a9c7ff9143062d18e622289430d7e2f4c24385cb0b421b2434383150cd6450a0d5c72303560adc4c941ab8e4623c481680ff090e060422289430d7e19c40d086c90d0e2f4c2648315060206ac2ad866b22a2172a0d5c4531dea28a405c87f88317132447581811156221c53982b90266113432c8f2f031628bc53380ff201616142188427092a06044e58639035603341e4913f100918e631c863b0ce21aec0d0859b017a156c77a8a54868b272c21387930f1e08a41158f190af23bd42048a55068a032450948ab91d612540c08445128640b439186bf0d8203fc33886bb034222ac43d888d10be402c21385850b36156c2b088851dea220405e8866943b0ae418d48eb899223f441f88ab85721dbe22286c512851c8e22289430d921a1c50e463f830216a45468be501de12548a48e950cfa157433a824f059903be07780f11155132647584570992162489a871f0e421c8c33886bb0c7e1dbc567843f0ac2166c15b88cc959f115c2c491350e3e19c4391863f159e1dbe2d18307092a1dbc1538bda959f144c47d4a8d8ce219fc50e4a218d0e0c5a50ec303062d132626485ed1205132647584571f4a13242b08181091a17b452d880b0172068431a87190b9214e44e84a138a7202f461344c98a26454a128c251099207b2507c61d0cd923ae47589eda26a1c943438307062d27861d28844931717b444648ef816e0682475c5ed0a26223448182b902663c5c5364059867a1c2c83b832100b122ce75981ac91573ea45e5483387123f9c1d341e98cca075a0c5cf7b1db22f920a8c1e913d607a40c58151226a1c8c77489e7073b11144a14151831607a41ce815108ae3e944f04773891a3cca0a8c1e90a2605442b089871bde20f20a8c77302a221ca0c5c18b03d220cc0c581e90fee0e745098fb30a26283c2bf8a1d1afa0f545468a169067288424389ed11dd07a60c585f1106612643b6818b1066144c2bf8fb303d222cc87c8ae515a620dc2b3810900fa33d45dd8fb11f9d)))) (q (q (ReplayFast.packedGroup 6 0x152c2b785c51d2e093216dc147024603b407b91211a6d020e11882351836014401a84fb05b6338c6c180c903d6192c3028d7f010503260888051166222c412f80f5176e09a469b80f705fe0bd4095849f0b6e0ff47298d7d019103d60288e8108020ebc1d6812b01ea11fc2e982fe85b708c411a8c1b166213ec45881111b26097c13382731a6e351c28182f700a20bfc17a834f05b63bea17bc5d305ba0bda6c9c051006a364c0f54f43843235026c9c64b0c0a35fc0418d8380a2403c64380e31a7d09b60f0826c9aff01748078c8690bb44ec69f426d9aa6052c136821501fe01d40b9885c9aef22b468f4d539a3208c469c4cf1a2f6307a5dbcd470462360a458cb2f04622cf2456cd77046234f237bcd9319c515b66a082311afd04467a18d6c80af015c08882310ad917fe2868ebc8adb031c6134111818e306a02bc057116208bc456405780ae45ec2b6804920c242e48558ea904be0a5413e828909da04441198d471a7a08866718d371a720fd43728220822335dc6c18cf11aa635847fc803d022115b65db8233175104461fa854b01e21b942b683330dee02f42ff8110916334541198d2480af015c45882331d8308bc69248b180ae3454456c2351a8507e61d080e51045015e7608f9500ea45ec8c08057052a0a240b981f90466360c88d8d7719e20fd440180bb115907e603a81731a86338c6a38d391a7a052c1d283f51159015e760918100ea015c2838ead03f23dd416341f980ea05cc4584057a2f601d40fc913303ee05cc02b88b1916208cc6718d471a8234e443ac14b0b2a09c443a48b182e63fe46c1911b1aee33c41fa88b0a30345ec14b917f8baa15fa760cec122f645f614b85549d833b048bbd177016e02ec4954ec19d8245ec8bcc053052a3aaa760cec1093e45ec17f82891ff208cc8bc8d469ff3360c7fc8d7ea2f735b41198d3aa2f334e42ca8d40a2ef20bc05e87d89ebb3d7429050ab852e414280ecffb0dcd3c7e0838f1e9c873aa420441498292105a5fbc11f04f1178618385e08a032fdc1b48e4283a312240c380b7215501e62808331203a074203bc07900ed108602b8420a2eb073c0e5813f1fa10ea61c483a8a2e70e1c85048b387ae22ca8b8ce5109093c7621f85610b123c7282bc49520ad45be24480b7211d45b608383f8a25718c431a869f0e3217342e48463225545ae1a2846722713d262478f48a2d343ec2e551678572105c8444f7d8d5a119c7be5165820a0aac8b2904ba096066a8b2c0e50d870c6c361814c8e0f1c1c34382ab0635458e0c0905ca2c303fc0cd4fcf9f9e000a8afc44f092e39c60e384c2833b123c083819c82a70f547e3414f892602e4738414982a603fc0a6814f0b2a05228acc49f08fd1bc60c086f09e7b3cf431345dd8c5619c45fa86bf0bba103c25c5153827e45461858fd0a297453c3295149847a0bb2847d08f09751c1618d80eb054e3c32049c0cd0126070a234c5a907ca158423487170e09406e0c080b907a2406a785c4f31e1536360c985bd061e0bb25f9d1491b1a084c5f9514983c208645f94ebd9d7a080a5cfccd9199a0da45cf5147893a0cd41d851438622036c2f3847908fa0f2c21981c2857b099415e5141891a158479146558b4619547e44ee3a0523b8c2ab847e8acf159c1598f50a27f158c731512581fe09e2819c30314612ade0ef81dd05e128161b480be9407280c55f8ab70ad22812336c4ff0cd93eae00a825c9eff08541078d8a9d873b0c6824d9f9efe09941378d9e9eff36941348dfa9d873eac7094437891e3dfa15ec2bd1d8644820aec16f02ba10da80ac53918d93f56082903285d316a41744eb39d660c5a7e0c40f20293ef67e084ea8dd311147de90d8883319f420c86e917ea103c7ea50218b120ae45ed4825a042179a3f4c2b91e591ad618581c286971c2c1a544cf892e1c2c89244c7839e06f20ffc31f0d6907b626384cf03fe07b23e2c7c50fd2020403d88248f8b1f14453513b873e0d9c1974ec987ea3b94764856c87c70ef41f142518cba3a9c3348250a26f19948905133851207ca037c07103b601bc21b4ef79dee07aa700ca9b07aa2aba6dbc01b0026023a680cd0119ee36dc1358d9e9a03380468082691a19380613982671c0120ae1de882aa25b006c009808aa25303c408751218a96093a88cc4ff04e600fc0f5511789ea07aa83cc20903d53c5606d90788897112c78a408988b23b9c016808906f920ce24982791b2203fc1948833033540460bb901102e53b3607883f50a96043c766856e8d23043c3488332a227158c4a7510f8ce21afc25d510987ba02ec880c485211f423c07446738ce609e26adcd5b1a720b2c6a450ff87e20fac095408780ba00c406f80868a6313cc363832f0d1a1942258c16b011506c61eb81b0883b3d3c13c4373861e064c2de84b10a610bf603f83db05f90526225841d02920dca7acc4531eb143ce297822ca1d738046db82611c2522ce86f8bf921b11bb62d18307030222cc18b841f0dd9437e22284bca1b7113415c859aa1ab12543388bd3174a2b9475050cf8c561c345d28e9915cb03fc572507d84fa0b6483e825b004643aa84ed14d1cad121624283dd0975426e07a8122a1230c1418b508b827e07140e0507d802a004c16c822d09c6096a804c03109de0e94785c369065d0a8680482a09683) (q (ReplayFast.packedGroup 6 0x41845d9415981920da41b1805b046600140ac8cdf1742339c6078049223a023c67a80690b2a3384108899a82b303241b4836300b608cc002815900af305c5d3804500ad056606483690652016c1198159206209341fa824d20c22e045d6859504e2286c205849d018d09368308bba82b303241b4836303ca016c119829702b22eec0f48c2882b303241b4836300b608cc0ac8bad183a07a6024805682b3079413e80c906ca0da41b1805b0466308c2ca83f5009e03b45d5808f012240440348453057a34b2076c3f5008213e4372824d066503260f2805b0a5207540768159009e07c488e81f504be0a5413e828909a603241bc82f70136430c196850d00c607a46b18211075a08120f4c4f9063e07a4020822105b61a2c2ca85f301e235220f4cce519ce152c2ca850d04223f0a064c0ed03ca05640f8828904fa0a5412f911d03d22eb40648bba83d303b40f2815903e20a2414a825f223a07a40fd832c83d303b40ac911d03ca07c412f829504fa0a240f48cf50192339a0f4c0ed02b244740f281f104be0a54144824105ee017402d809b047e00dc13e84f9063e07540f48d571ac63614078821b0a1640920f4c0ed03ca05640f8828904fa0a5412f84f9019208846ad8d4903d21a2a0acc05b03ca03b427c823302b240c4755906103e630a400880531702134c60782210d163b1436381db1831056612f8295052e0a246078c2902b23072064c59505b62e84672854b01910cb66978ce102b234d217bcc9118fe322c0acc59505b503b602d8233000a305c063800500b608cc60b80ed1a2609046428b2d165613e41cd8d2705ee0cbc017803700822e9c66f80692056023c0ac8459050d0bde34586b71cc20ef469040ed800a03b45d381fb84260bda076c32d0a1a001402d8233182e079427c8529008a108468c8379190a031c060839b225a03b40b38cde81db018c04d81fb063e07540ff832f0a921a2c76285f31d3a03b4078909904ea0962210c233182e01142868211075a3a748078c84865b1434002805b0466305c0f284f9005e00dc0208ba719be031c060900f0736008c8968c8502ce354c1088e9d0ca2195c34686b9065a147c1f9859502560ffe14c8d2887fb090468943ad89f242921bcc045201d0d3e76290b285ef14341b484f904db429436341e5800a346c678804f00b63aac88e825f1ad635c40f28ce904da356413b8d4b01e213e417b85f504410bde1b28d6884db35c412f859504da0b6e02084f904423b2434984cd0db2146215ec2111371079688e8d71009e35ac755828f050635646a581e504db0d8c1b48057175d07962ca84f904da079428c426d8a9613e418f852903aa1b5426881e58a1635ba064c59509f200dc10d8f5d065e14e42b58ed30a41016e69d80c91a72079469e805b000a345414490311a8e0a2475581f103e6004400a80530092306c26984d719c62ea41d28d4107ea0af4136821303b634aa136c9891dde2632064c1e51a7a13e402d8363000a3454153826d1a8e34ec0648eab00a601246718ba91cfa21d46a0426da062141406481f5009e33c2110c0411dc9032606482950082338a0f2c0051d523452064c295052e338c6a380c91dc9016e6a080051a2a016c0298eab052a34ea02dc05b1752001468a8ea91a7a0da401b8ce303ca33c460d83a52012088400a80c9206207cc6a384d707ea09b415ec26b04b234da136ca0d1412127421040c9852e0322110ceab215603260648d4683cb3aa469e84f9009e44747558d471dca34ec064c27d051234dc3728d3880b7001468a804920c242e428285071a8e34f402b8cf1183609f414a82890441015e6db80c0800b13ec11882351836015c5d48045000a0324047809100b601a40b38d2b0dee00fc2b6820d0a1a080c32886451db607aa064c045019203020afc06702be022a064c363166222c400d809d225a321c0af81710ada0b6c005c20d0a1a018c8534005846208d460d80571752011459888b1022207846a9826d04be03240028043007e07944568ce3053209fc06380c1176e34dc00d80230a9615b42ca82bd06c63bbc1bc8521024a1b540ac8ec50cca002c16dc2871a550af600d808d028e0af2064c26d04be07846a9823100ae2ea411a8c1b09f60b6c321864d1d8a1ae42b6821705ee0d8c06442f7808a023c02d80691f6a34aa16dc1eb042e3502136c231046a306c02b8ba9008a2cc44588111018e030413683af1ca6174417f426d846208d460d80571752031c02280c1072604441d884a105fd020e0318ebc80af08c411a8c1b09f6078401a80831aee015c6a9821505b609b4671804d1a7e44ec349864b018e03040f58023072609bc09583b107fe351a16dc1e100ae354c10a80831aee00d411884fb04be3ccc325869310b909361cd80c680af07840418d77046213ec088805704be0a341458275176e1bdc7a18d3722320fd42a586490c961bd4349856f0a72156202bc1e1010635dc2b6824d176e0b6c1cd805685b70da410c803509f60cbc34986e30c961b64336851d0a42132c2b1853a849b155408840c98a3a142c6a2408384623d0c041814701921bdc0a582c51a7103d607890a8819304444588231046a306c7a1808300a200d459884fb019207ac32186490dea09346a3829901e90936332814705b609fc69b824d07e604940769120849b) (ReplayFast.packedGroup 6 0x1e4c3d28307088a39e43994027816e03a200cc0c30eee024c3bd879b0ba2064c28f8027077e0062013c5d109b2008621a8ef880331cec3d087a50572113419180190056009c010859f04fa1694886878a89b3174426c85bd1cb612fc29044d98ba212cc27084c11e0617421dfc5d1096604fc1df864f0127024c3c943bf8ba20efc049830f0bf21e4a1dfc5d1027e024c25980c309ca13643d4845721d2424c1df44e7854e3e4214dceed05361012240c323003200ac09184e708110fa60838fba812717441f484b5012612042f8856b893e15aa240c09321c60c9c1f690d309021e042148785079e064c00c802b004e00842cf830b03861d9c066916f0e651206049879b0e8a1e2c36886c10c4a12cc270812f027e174c39d40938e8a024c2de852109021e6c22284b90d7e19945e9869d0bd21e143d0873b0f1619ac399878107ae455c3b34665896a051c251c30f0326402c21a84c6812716f429084810f36111425c86bf0a4617a40498f310f41024e3bd873b0b7a148425a85e907e6128c1cd84810f360c3c0c98785027e070c06686650ac21c9c04987328ccb1dac39c866187ae45ba2e4c5610b91174e08390890ef516962c48f3f0c4d147e256832707da126c86644838d3e1c5489c43c186160d568ba9072812710ec1eb84bb0d921a1c35f8bd30a461af435183f70906172c2e4804108c6169c2d284f9012642841e0835503fd122e07f8f0c87d3030c3bb43e789123d6a18ec0ff0ab60f4a061c79b01861dec3c2831d07ce15b218ec0190056009c010859f0f260fa42f6831c88d3158431643e98bda0c8c00c832500420fa422a866487d31edc3f4873c863b0fa40c3831d21b21c7c33881871e5a0adc3b0872f20ba37743af431d87d2129c3db85ef1bba147c3dd8a5b063a1ed21f4c3e909121ba47af876287d31cb4459874887cf1ccc1eb81d10ecd0f4e24a8ba50c6a1c6475043bf895a1982061c77b0f0a0f4c3bf80c30ad90c76245838908d1030e2f68ddd01860c7414a87b2863b37743998493030e0c8c82e862b0c622fd434f90d9029e1ebc37580ff019e1d042f7851e819f0ae403e87028187006401380c3030e0d4c2538323063a008439487b10e6e1ee41c483cd092602e482e901b0b5e18ac3aa85d30d4618041df81c507820f9c1f48b0f1612150c2a0808d0e7e033c27c807715cd0f4e3bf87850f260f4c2b684431caa1afc338818720ba1cca1e9c7810f0a1e4c1e984430ada061c24484bd0d7e19c476f81a101fe02c4865866d016e1da486587a111d6413424e878a8cdb0c8c39b87391f4223ac2ad9085100519ae24e90708ccb022c1be4661827e193e22b84e08c871bac8298d908c5b172c5e98f968c1702dc31645f59b3e43aa2f9c1db048d174e253839b0712124c82e80b9018618ac57b86008ba30064015802700421d322b7c2b5063515b600c802b004e00842cf456b8b6e14822b3c2b90ab31624448455588a61012290c4b30326403228fc49720e10b5e22982d68223044468d4519887a1d5a283c67122c513de6178c450462317a02bc44d0566015a266ca4f0335132e05e80b7106112be33d8660857b149415e442189e20da4110440f86e2041480343ff823e0b4a1fec11f1e6d0ebe2d78fc917f23a121d6c943081e3e221c2cf811eed0cce2f789ce865b0e0c1bf83391dcd0c8606d8ff685ef0414247856685bb4594705424f849e121216dc0b9090a39d40cd42d7823e102214bc13f0376090c0de4295860a19aa13ec2b91e3d09b61909050835b0604314864f0359093e73a905c82fb05f4178424d8942399a102c0471fc9079676c8f1283af00dc785415f9efe2f22069c67120b90326023812880b712742574057830204cc4c2400582be001402d823301a6305c02b8d1f1a362cb459580c882bf001402d823301a6305c02b8d1f00a2346c5968b2b0a52031c06083af012a394c14a825f05920b7416b8d171a3a089c32e8669216a075c2a583ff19bd020e28682110105034e069805700b6057c7548d73046630841268233184235d402790ab1af235742ca84f719d609c40f881f504fa134c6a6854b01e207945d890c31a661434108820483cb086c0f242058a36093c75886d683cb16542a5836b0a421b5436b86650d9a03d42b582c902e3171417d415f80ae057a069c05700b608cc00280d31a36057e7548d6681a7034c0af8ea91841057e14481f081a70a5c60b8d1f1a4201445968b2b01a62e9c0af81e51a2601a48158171050d07961bc8c8500c6143410286570cf6430469340d389de0dac0698c8503ca09046898d270a1609b20f2c21307f9034e04d805d01c6349c1de8e6103ca034a15ec50f077a034c2a381e58cf6182a064c051018e0bd417f80c1075e16dc729405780b608cc00281e500ae032414bcd23051207c461240c980ae00140648d22852b174417d415983aa026c02e85f28193032402b81e500b608cc6128159049b0a540f84159809e42ac6c08d5f006e01d41948cef02e6052c13883f501da354413e8873070a102a076c3f509f203c476685390d21032602b81e500b608cc00280c902b22ed40248c251abe42ac8308d81052a09f467780ed1aa1056600280571a45032614b8d2280af079402d8233000a03241b1836906ca09340ac8057052f0a240f88eab00922e02126cd21052a))) (q (ReplayFast.packedGroup 6 0x16c453a81ed0b6216f417c81fd05a20604139888b1ec616c453886f90b6229ac16e8457055a16e42d8846f098a058c12842dd8bca3592168c5b112c109ce08285de84a3179470342258cfe0c5a0fec5bd03fa07b42d882f9044a094416185b11116202415582dc84a316c40e28a71101209441df8a6307ae29d41568e0a84a307142d885b914e2061c237816f02c629d42228f41098a0b42112c5bd0b6228ca0fec5bd0b6228cc23e81ed0b6207f411285e503790896097813f11160aac7a941fd88fa16c42378a710bca06f421484c283db16c448041eb8cea19f20b3c2191b15052e1858ffc824b16bc182831517b63f043424087810e19b45be40c9874a2dba043c3a10c9d00ee32e866901e900ce07881ed04a20892018c3eb07e210bc211812b02f100be0178b3f006245f45a7403180622d7c019802f167e2d7c575842b08463aa42958b53169a2d5c1c0859504361b82019cb57163e00bc59f803b169a3aa45a983f500622bac01983eb0856108c1b4838113aa021c0a380c915fa013c7558b5904be09dc0768b4a81930fac4ea847308d602c406483b31589032605e8920810f10ac211803107022bac1f587c4807700c458f842f08460a9c0bc803115d6052c0178b3f07d63aa45a983f510ca086c5ab4031805e2cfc0ec847307d611ac01d8b4d010e0fb457e8031163e42e4754850516ae2d4c1dc8b5916be16541fa83a515a9021e0178b3f010e45e45a74087963e2c6401d8b4d005e2cfc23b847307d610ac21790b91d5214145ab8b5316be0fd42ca89b904222d1c1e5823f15b6070c40180d112fd00ee0178b3f20c20a245a74031808e1b1a017c02f1306032457e816715d600d404384ff007607ac32686b916ae04940184167805e021c27f898301922bf4022837916322d740b3803b0dba3bdc5a340c9846a2d62017cb4f16b2021c0178b4d08e60fac2358b57041a08645a38aeb01922c7c0b3804500962bf45a983b9046a0fd41d289d682cf00bc5a6806903f903261f583f10516059c06441fd89622cba092c50b16b9044e1b48530810f2d7c0178b4d03fa2d3a01dc25f04e61adc58f402f805e2d3a018c6e30a3900be0178b4708ee11d4216842f0d9a00c401d827f009a403c873823f16a20bc40e1803f92d20c2201dcb2f163e00fc01886d9005e2d1c1538477085e108c063839b04822c6411f8b5d0386071c0e58179096a01a4022808f06c62d541de8b5707c2085c88b8ea70d4d00c636c802f168e2bf401d811315d608545ab91170c9618140438b1f029600c4092408796ae2bac043812584822c62043c3eb07e2021c0188369028e2d4c02a81248227044c10b8b5682272bf459784fb163e1b945ab8b5d00761b641f584f5222e142c324864d0c36180c35c8b59046a14941a3851b0a7a269c15c80b902251b965ae8afd07d6200c5ab8b59068f00ec36c91170c9a1ae4301850b09ea0fac11a85250a3a146c29e83630b2a0e6c1958b5f068e2d4a371c36b16a91b861b489b28d9b1b641f58b57042e45fc5ab8b5f0b2a263a35bc04d21fd13ee1f583f1008e1ada017c02f09f62d62017c6cd0ca2191436c9079005e1b7601a803f15d62c7c363c6c7165d1b6612f826120522d2a366c2091d7214345ab43ed808a0fb41f8809d11551b1e1f583f10d6f0584092469f87d60fc454646939646052c577469184161a3a1f1c0e307c50af607082bc87c70e7c1f1468f8a1e42c477585468cdb0e945bb4665856e252a327c3a316f118763c885fc8c3312141ee902283f30d9c0fc461787b62fc227ecec3214633dc1378d0c897b2a7c1958ab8857b018c15e43e389fa0d9c34786a707c50af604b82bc88b7116c25e45e38ac22b82198c3690661106618384188a6300dc2984031806242fa1f4c43b07d10ea624883a880f316ec2994043808601e2220c44122d9133e22784ce89fb13e489d40f584d603d21ccc4411e91088627e822081df171407740ad815a0e62007c31f001d177e226879e8ba7453443745d187ba44022e3c0b9092219c45e9905d0336119c07f86728b3f0604477456da2fa390a295c053051e3aaa290c1e3177e36a41098d88868312741a0451f851213960f98eab09aa004c11643a987a20ea226cc97512e215844b940218042396a252c8fb110a27941618127020a3412168c8fb016712240c380b312b6043e181861c81670b4440181870912043c53685af060a17740d080b7094a29741eb84bb0d7a1b2433a8bf50d0e0b3c059852d0bbd1296244810f14da16bc18285dd01b60c142d782d11006061c24484a50342417405b8a531cde292c22183df209e411435e86c9082a19d45fa86870c0202cc29585de821f0b444018885021e0efc52e41d18622036c8a185e31049043e1eb81d1139102ce0c385af060a3b7c0d082cd059e0c5401c80f10166098c11190bb021d0b461688370877f04fc18880db2286070c2188f8685a31b2434380c386360ae453440938b8e1afc33886bd0cea061c76f904920ba00e405980b7012614a4168912901e244dc30b40938a7a1b743708eb50c32088c89482d0805729a47a689e480331e6c00c802b01261dec25a81a7039603ba049c7930f0a0064015856d0e661e8424a901b1bba1e02015c77b0bde00643c285e90f261e94183802b08be060438d872c80571e6c3c280190bd2) (q (ReplayFast.packedGroup 6 0x2cc53341ed8cee07b2353c1a7038e03ba299c3950a65141e24285070d7d1a961ed80028ba302e42e846a181fe1bba344c47908f60baa33ccbd30ce245aa336c187068910361ea840c83d707ac1664669816e1dba061c0b30185043e0c38489021d19360c388ee8bfb1af435f86750ce207b65e981ec816702cc51e40c391f628b406185fd0c9919762db864f85e64522326c4b512b63c0418591751006036c06689c922de0f5c52e464b87ae423a2fec181091229a436886bf0ce22724477880285d31afc5a040c391f622141b886c90d0e030c51e4293816e066a03bc5fd00ee04d414941ed830e0ba424a8e99174a41247b881ec89cf176c15c8f650e49120e18a84e717490ea624183a88c93145c316461b88ae071409f81748c0b12647a24603982a342c1198cfe89ef08cc5ef43ed87da379c27b822f1b55174e2e98e5685df11c417743c38b6e0bba0f2c325064e0f0c00c419d830204cc0f2819c8bcb0fac8ac45df800a35822dccffb1d0516c65cd81a08817127c205426d84da3bb22d3c023002a03022bcc013211915a61f5847e899b0acc082844d099914f614890308a63164480545278b72153c2f345198b6e0bcc7aa44c5891223bc18b916f02fe131227fc5a70a4e1732262c0cd1d5d12c624a8edc894b16f4178445b891a168c15c85891f3110de819895e885b29bc47f8a6909121a2472c440f919a0adc47f43e18702217c1f043ed89ee08cc11a8d9487c30ad444443cb861610d47e880cd0b0a109c0c981d1003216f455b89c1138e27341eb81b1088a1b0436486bb0d0e185478889bd027a3fec08d8704865f12547c1403d89f200f41974381932a217c4cd4347800a309c7608d4286131224887819a85bb15e477942d1830e12548a78e988597113c83f425780221a92128c105055e40fa0b3c1671791067e0098fcc8057095c12882cb0056067c4ee84950b7216c42378a411e76435c38b8633174a03fc0218a3c833f095c12882cb030e125401585a106120d1c16e819f0c6a1c6479d82d0868f0c2412b8251059600ac2dc85b108de290424a8f3b21ae1c5c3198f4b174a226c07f8122861300ac4ee42dd820a22747a6889e85a32af47ea889e84e709cc2fa42cb805616f4512427382c6340212bc02b11e5015e73a805684a300ac2d88a428403122462941fd802a023a02bc4890db500ae2d8802b00ae27aa049c2b910ed015e100847d00ae07440fe802b028e168412880930fdd094602b81fd08fa179477081c50056279a100c47d00ae074400c81fd027e179477081c508de00ac2de85b90b6216843b888e913ea1fc44f8849503621afc5e985cb13ee15844f98043023a045c7fe4093890e239c4f489e31e421b4422288eb0abe0f5c049845a80af07f401585ed0402253c2d885a10302279c4f48f210da23ec402b86be840300ac47341fd8bda16f4015847d13b6279c473886b06e2061c35e86bf1d3619c476a83e7129e279418884c7085209ca0f6c0f100721c8c890405788a609ca015c02b03da16c42de82f900ae0fcc2b482dc80af00ac2d885bd05f207f410081fd00ae395a0fec05703fa00ac0f685b10b7a0be42dc85a108de095c47f82510b62168424a82cb0b961c5c31982d105bb15fc2f28e2885a316e42d885bd08de010c07f8ba514610b2e2de827104ca28c45d2867905d1095e1538163062a010c33e867f151624ec33a867117a6061c16684951ee23a6202bc1fd005607b42d885bd05f216e42d0846f055a1a842b183150cfe2f4c79c848d092a094412b816302de131402b42578b6216f417c802b055a0806161825082cf059c6ea41fd805616c42de82f905b906f62b18f390e2e1c4c10086bb1cc5048e22784c480af230c49d81c51e4224e2021c453098900ae18081ed0b6216f417c85b908fa16842378057037a00ac0218ee11172257c2b18f2121ae0f4c4ae895b01fe115c2624043858642746ac402b8b6216f417c81ed0b72095c18081bd00ae16ec23e85a108de0c2401583f303fa0b0c84e81c91bf6131c1658429028637842628123068e011c021402b85a20e04015810d07a500ae0158a668703158c2b48a6883fb16c42de82f903da16e42dd847d08de0fcc229907103fa131408b811d02c6055c0b08381055a158c02143819ffa257a021cbd71c26032c8828e091b4a3834707836904324324021430983da015c2d08309038a22e44af8495055a158c8b443098b6216f417c81ed0b72095c18081bd00ae11f423782c3213a37ec1658de10612113c26280ff068e384c1e988b903a21f3447c8e0b07a23d1c47b434788de156c2b1907f12be08f472f4309a13a0b0c2bf84a50ad2384a168c8fd0de623ea0fec47d0e861d2c3c781d1030e1e0c39882730d7e06c20dec5bd0602015c4ab85bd03da23c40de887b092a07f42ad85ed081e28ba0fec5bd0b620be40f681bd10f60aac51882c30ac6384a0dec5bd08fa168409f81bd038a28bc7a68a3080af16f402b82ad2065015e2de830311e206040f685b90b6211bc02b887b03fa289c28c8a2d08a613140c084950b7a168407f819f0c6a1c6479c903284e712542d0846f0ce22f4c0cf8f930b9507f622c8181092a0c0c2de85a108de0c6c33f867117a610dc0cf85cb1f2628b202bc5bd060623c402b903283db07f42d881ed12c216c42de915a83db) (ReplayFast.packedGroup 6 0xbb202bc1250bde015a0e8cfb907a5049653a8415092a0744129880700ae1e643ca8a5714ee28c405c85a30dee061c867904905a2283c092867517ea44ac1c5838d059a0b3c7c485370a961634111430d87a220ca0e8ca7500ae122c12981d10616201c52b8a770b463c5453083a91399074677f8193092e0fac25685bd03a20c3423f8373015a06f425cc27f050209e2129ca7504a628c402b90d50cfe17b43824253891629d43cd8797100e015c77f825314ee168c4e680b701b219fc38d425386163bfc0c98497089e0fac25685bd061a11fc1b783931f723ff408c82528917015c4af8a750dda17b453b44158bda015a129c2531e090c36841830c875b0b141f082fb1ab10c362de830d0d8d0dbe090834086872fcc00141ed85a20f4436741eb81b219fa0d8c49503020c1c4c385a30ab609e407f8646835f0dbc0cd4175892a02f48958344824b168c254849521aa433c38f84150c01036624a867117a64584339405794de03ac06180d914621c8c02b84070bd212244f48a77024a0eb413181ea80af29d40ba88070e46114c0a380eb030e093c0f6805682eb06bc40381750e460efc38a8187049e1c8c229848914ae3bd4169855b1d421c5c77486db03622b220d7c80702ea1c8c1df848901fe3b7c33886bf09760f5c53041ad85d2451a0bac34301b305d424586e50e461cbc2298a6f12be1e5c403879b030206bc1278a61035a295c02d80d901fe0d0476b448b94de201c39191530c320334377417594ee17a453781750916257c28388068917402c2188a6f02ea1c8c397845312be201c53a8a570dea160c530417582ea29da174c39305a60cd408b808882eb1ae40ba85e92016163c18785bd05fe08f4174444387121bca0bac1750e461cbc203848b0de229ba0baca7714de1cbc245900b086a1224391811f080e114c0e583fd02ea3b1c03a867f0d061a1433886131dd2273425c84bb08861ccc1ee88ef016e039c1eb8181019a25f47fb897a89171c8c3968737027a454c06685d90e46114c09f8b3909c2035c40387970916174239bca6f01d6030a396c72301d61cb457184070be11cb6396872e8e6720d4413867905a620ba396c30f032616f455b8723027e3f4409e872c8e5f03ac534472d8e46114c06683bf01ae006424585d1100d1ca624f85770a321c9e0908ef2891703542458ffa8e4729bc44483710d921a1c38dc3e106351c562f48a748de3257c3788a748e0b28c48488a768e07109c21a8677098d05f6743817d09d51be642c810512a91bd624481b10d7a1afc7bd867117a62a3c2e546f3879a3f1a1d5c539017a283c82b8465075518a608e834085d30b9c83382ec835b18a40d6867108220ba2249c47d1ff9094654988b515ae26ec511818709260942367c55b1065089618290d50449105620a8f888d3744bc0cd463d817220ca274c67117a61b3c82e43d383260c2c34d405794f2296c02b855b07a618f407f844305a6294202bc4891dea3bbc07f8a5100ae3b7a16dc48505b6093c27486bf01fe119c1948bd3133a172a274c0b909d2121234dcab71ff917f67438fbc8bbb045c08e8ffa8b5f0cf420443ad860a12242d785dd1dbd07b62d18489060a17f42ee83ad03da1c7a33bc47102fe39ca18ec2d3063a3bba245cf4f068110ee24580e681d7123c33b843b100e03ac34d80eb0dda19de379895f0cee10ec0e28457100e03ac24786f71462061c3b780b90de91bde1828a308deb3e9452b46f388761bcc33bc889020e201c33b899a8de73bfc4af44a7894e400a372c30712bd10ee075848f14de10ec37a86f30dc91bd653780eb0876123c51883051d651bce537880706160d5406680db0ddf29841eb916f13991b964af83071d6503ae0758a768dc70c1451746df864e3adc00c46dd817a20b236cc235183d1b3605c8f3d03351b1e17f82ea8cc3198444146c38f8e22bc33088688d370604183833283d7061c2d7830503d5173e18287f889071c7c39286710d0e120a199c66906650e66247839885270a4c19943998b9e3df41cc4677856a01ec361461981b6454a1fdc69b07f510de0c9830b098d03ae2f685e901d6418c4f48af114dd07ae0f58316885b10f436f40eb8bda03aa1a1ca31021e257a075c0eb085a123c0e58a6f087612e435f86c90ce21a1c4e6843701fe3b1c7ff900b068510de31487e303350d0e21b8eb281d710b41df813f0cee10b453783bf00320c4409f85bd027a064c7e88ab71ffa033408d8ef9084e10ec24784b90d921854343842d06360a9c0bc8075100e03ac0738619068602dc4ec4677900e123c537843b09721afc36486710d0e19dc32689cc8cef2a1c4e983d70989174653785d114ad0d0e2188427003216f459a8f1906863f7c0bc837d054e0c6c3428ee91cb22b7c1ea8ad0885b17b444486771112128c08383f3085a28c233bca6f205e257a2afce5f04b114d6188853520de00642dc45358622450c06d84350381139e77c830f086a3f420dec30f03260bc203bc6770bda29a433b85ef110a28f4535880314da1e243c380771391060e24a81050379040e24a831b1f0a193203bc2b9089a16942af855d0b12125418d80b70cfe1a04273867117a61aec31281a1033640f48778183030a040c29a850b00ed1ae618783548993132418d4677910a29a451e82b914ce1b141b840b3945a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d45f94125892a167a091d02d00ad03667ac828d07f900a60148512819f0b0c8a68d588053015c01481230c7d00a601480cf01b100a6091838b0051048e06c8029024a015c0d881c50cca125c0918f58824b00a40e285ed0752036402b81b1005207141c680d900ae06c401481c5024a09e407f816102c6444c5f0833f1c35049606c81238ab643ec31340d98bda036453c41218aa6010a06cc057005207142f680d902330adc4cf40d98752258c8ae84950ce2167c4e840d3889a1aec312901f15ca410a02ac2d305323bba014c05701a6162402a80291012015c15c831b0cfe1a0433886bb05262b9486d40d3805218e2067c30700ae162487a8be5062a03fc340863b04f101564458029805217b402b805501b2033c06981b10fd2255a069c057146a3fbc4b140cf80ae113415c80d30b4a156c13c81190242015c2d1902106023c5415c844d0b4a156c6c883230fd212543fc8a2b0eea3fec0678a2901720c32067cf15145609e407f80571dde289c88a80cf07aa000c0bf808d00ce070a069c0570572048c18a83011e2a049452d8a351016034c532412580ae0ae4091831506023c542268497146a435418e86fd0d2e188c4058a6514a201f422583d50291048e02b82b90cfe1a0486a86bb0c4a204c2e38a5b0246156c13c8eef01fe4194541412380ae0ae4197841701fe112c1698a8281b301544c5822510f5034e05c81ec80ab01540e340af9d0e3c9a049c53902e9015602b85ed0052034c22682b9032601542d185a52042156c1808d9104f20c8c07f81190242048c78a812508f202bc39880930ec902be0c980571ff63ff40978fb9211208a4057862301620362091c057089a0ae42d2855b04f2048408c80ff1b220c8c2d190210602162425481931dde0c8409188010e621ff41a98ffd025e422425884610c41048e09081190326015c15c80930eca270c4e38ffd00fa0f540a28fce80ab015c2f680d305721254405805513a1034e44683e10b46219c3e08093863602dc0f54055863602dc33f80d90ce2119c47740298bda015c0db802900aa024c09180d3059e1fa40fb40d380ae17b401481b700aa024c09181830b121fa44088a8513f21c1c8b280d30172436c180855b1e2a20cc54441838bda06dc014805504a220da091c18d1169015602b812306ee01540c181af0b12168c4a88bda835f27ec7f7895480ab015c1bb80550ac6122c0d781b11e5a21520d7c89306062162091c05702460ae42268183035e16242d187e90b4a2f6c4f787f10ab60c0405c8f15061a27c20d7c05713f6296c3fb90d50172074416883011e2a156c1868a168247048c0d7830510f506be02b8589092a07444c890d50ac621b2091c0571126296c43c87c70172158c1684029836e015c2f68029012606bc09181f712c2015c22681811bde0c1c2ad91251cc907de02b8a231302455452d41af805206dc0d7855b02460c2c78a8a59101227ac53191650c7906be02b85ed036e00a4091844d012607dc80f86fd0d3a19c41858f15092e113c10287f51422285405c81af029d081602b85ed036e00a4091844d012607dc383901e83ef015c511883714b604143838e630172368a091c0291115034e02b8589012607dc5ed867f08ce034a02ac34110f100a60e38057229a125c10285ed036e048c07f80570446158c20083011b220be419d8055089e420412b8193005212043638e8706b2022c1c1440180ae0c540e8867d0ce22fd40cd8fb714b602e43fb42f9892e048c1028d91036e2bcc26b84d30596050c12b85ed0b263a341b082cd86163c52111c12301fe088a102c12301fe015c0db85ed0ab60cbc37e862322ce0814156902710e21b343df4205859a048a0e8c71f0cfe1052091c193036e125c02b85ed04f2048c2ad85bf0aa645340e883010d8d074618a8057092a19f433f8bf50ce22f4c7db85cb14b6119c82e87c703061fda049c2ad012506de2f681b700ae074417c820486ef015c15682b9204e0d060d88850840b0b0c8a6831312d2381a0fbc057062a397404941b7836e095c07f81d105f2113c24b80570bda0b0c8a68e0b03ee0d0440441f7889e015c8a682c31c16095c07f849703ee08141a0c33f17ae1c2c045433f81ca412a0fbc057062a19f433f8bf521aa0cbc7db856313f506de13c849700ae048c2a98f050a9e3d1c26f855b05a6113c1a086eb03a20be401484810bda45340db9055179a07da0dbc44f00ae45341618e0b092e12b40db8e071ff632dc10280e11fc6315a102c5cf101506de70583eb060206dc0dc81b5062a3a3465b86050cfe0ddc86a8bd701c61fe20fbd0db0b36112445441d1838e064c0e88eef1e8e420c18586c683a3015c8a690830586071c0e88205061610046c8877d00aa0bfc0fb8e0b1c1a2f5c2fa836b13bd07460e39083089e125c0148481095a1bac13c83411e0a0cfc26f91231e8e065c0e844b9877a1a3a200c497089e10047a386c708f6426c83b83b28917015c18a867d0cfe1a0474d8bf5065e1aec7db84171d1e1be220ac3151f6e409a0cbc1970726376a1d4c7df0362202a1c6c2ad129d0e2e0e2896086e70ab43f742cf80ae27e4542915512cd0b3607f855b0445094e75d864284470cbc8ae418380ae0ae42b18183020a119c19784b10dfa105a02bc0570e5d049624b83eb095a11fc05682f10972) (q (ReplayFast.packedGroup 6 0x4bc21485b7156e008402b844d0572051c00787930e5201dc0838f6e831f00840a3800f086e10d47d4418b85720c5433e8a73220629c20a8c0510761033e0108057057202d4067412383061b243438057143a0082067c02102460bd402b8147001e073c06741398042003c10281b114e5048e00789e70042015c2268147001e1c04097843712b9043e0a1818f098d03a601081b1036d02ce01081470ab615dc1f48076807328bc251803880b7015c01082b9085204bc3508ef28073072405940218072008408781508043008401c81830d7e19c4244805b030226fc47787f880b7016c4ab80218272008401c805b001e0544183818b201603a409182a701fe072c7ff418b80ae3d7c4cf41518072016c02b8f5f129504e601c8a21030504de2c28f1081d300e405ac6c5030500e602b8039001e266201cc0b501d2015c18381810b12003c5ed831521ea2f94201845d0b5a16ac33e867f082204dc09c85e121e219c431b81a109e2142c01c80970f1a187208cc53109423fd41228570816b02d400785e914e503a6007805b12b902d602b800f00b6072c059c1ab12b9016e01080b300b607b402b80b509121ba44c940b58326454c18580b50b6e193c05a80e903061b0435d8057088a0dcc18581930b6e2adc02b8589203e156c3f78fd704ae200a074d1530616064c074865d016903a68a980cd0c32060c36486150d0e1afc3388057027e03a405b84c5063624240cd80e707ae0f7c15380ff00ea39fc50540e980ae02d40c186c10d76111418581930b6e2adc02b8589137a0ab47eb901f049e272205ac00f0315016e059802100ae003c4cc805b02ee04fc00780b506021b8c7e88619027a20143c780cd01aa297c05b831b0d06184c07480e71ed60f5403a8a55149a116419640b582ee015c2c4800f0231016e0bb80570b12003c5e580b5032618648a980cd100a279c52f80b71fae0c6c53386830c26016c0748f6b07aa29547ed8a4c82332f6c233845d0cd2201205ac00f00ae2f2c0f58a2e8167008405980b50232054402b8f5f0fc9054618883bf03061b2430a86870d7e19c4244813f098a23bc1eb83df063605fc15381c3019a054422c8a4882330464405424f8ab6095a08cc1830d92185434386bf0ce2122409f84c511de0c5c1eb83df063605fc18082a70386033406d815108b22b2a05ac00f100a008405981b7023217a400780571332093c13e80b7001e0c6c33f82050ce2193482480b484fb003c02b8999049e0bec05b83bf00320c4409f8453023e09f4149846f08fa10147ac81c31d5209ec06a80d71e0a43cc3c78311203a41dc6cb429385f609f422983110966003c2f381350862307c0b58b8918d60e0c634836b149909f608f8453077e0064188813f0966315c0bc8fd30b4e04d40228492849f402c09f842722a603341888193063619fc34186710c26054411e84a504ea363208cc0b3036e02dc00780570bd20c4425982ff179600ac1608c570bce109c09a811881d7064c0a540b3804205dc4e885e913a20c441df827d03061afc33886bd0d46122409f800f00ae093c3fc88091002061c47580eb0b523e8405987ff0ab6114c25386770826070c0668f0e849f09f41498187049e273c07589c4852707b44c9427d93a217a480589cf07961fb212bc6190032454c229849f0bba3bca102c00f145d06de0078a7282ef003c4e5405b8cfa1a8c33f800f13ce016c5384151816e10ec0cd40ed808203b20a6c0b70db904d6063849d1fc504662bf8a191c2503ae0c186bf0ce2122476f80ff00ae2f4c00781511f4202cc2ad8f2880b71254007878f0f262f4c29180571eda158c7658a67065e13a407f8a5500b60b4c52f81531499008601080eb03061afc338848902321f0443388ef0302214a08cc05701d61224374887b0f82003c0e780eb20e6033406d866110cd0086010888d10a617a408c402181d60084446800f039e17a41d64021801e073c83980cd01b60084361411980ae003c0d381c901de222a075c00f110d00a643f832b1101003e2f780eb001e0c1c0c086ed005229ac24783331011003e08c89610232015c31f80eb0232003c77f81eb146504c60e286fa801f046401480771116003c4044119823203ac098805700521994102895a8263115c0758029027e071477f849500ae04c4153817701fe04d451690d9060a120a09ac43f0ac20fea098c20503d628b208cc05701d600a403b885f040903ae2f6880b0bda29e42f68257026204640758a5a8233015c2b0848f09d219fc08c831a81d71e8c02b818109560e6c09a83630232015c21f856110b6042c24783e50636250433e867f0b16161c2918bd307ee03ac27f84f903fd04d602b856114a2267c15b85170b320c6a007c79d001d04c62f68a79036e095c02b856112c6115c0e28fa514b602e41688eff1469003e02b82b9020e123c21f8f6f0636107c09881350cfe1a047a886710a4618947528565033606bc0a68369001d06de12b8a79036e223212bc5ed14da00a62f7802884a3079483d42458b822cd2112c03707c5088e2798330840b3e6c02b41f7a2f215b20f6cf5f00ad07ae7968056814f091405341d1864a1b7a0dec5bd037900f61d2803c836f09f402b41b18fd2015a0d7c48f08810636229862883071b4402b4175892244aa075c5c901d5002e27a800a8293) (ReplayFast.packedGroup 6 0x14741658bfe80171f9c4d6844101be31dc61f85250a721a4400589a301a20d8c4a6813105a1112e2258c9d01ca2ff2225c44101be30ca117c44b045e08c4605844118ed120610c8213089611842208c950472324a230cd9904720522225c44b08822ff41198ca0889730cc1198dbc8883038c1de836b103243dc40a443d889608c41178c7c887717b42f7844122fa45e4754827906fe033c21d81f1051210f40718cdd19062e7c66683f5153110f67248e4d1c32086c5ad443b887630340728cd2819f1f9c40e881f1042200c40a85890b4610f424680ce888327042308cdb19b2334c6518441046208641b58cb5134202847b3837e88c317bc2f689c10902079423080e31af6392c6df8e490982031c118821905f600942d383fd1bea08a4016832d00a214044d044818fce207440f8821178e176c2c482390e421aec2408e4f1b8a08c46fb44818436086428b88911b8e2054401853906fe0cd440b446188761f9c5e3823908c211a66fc8c4d046a3672230c44b046208641178c7a8897371c1198c36888333646698c0d1946039410c87e68877038c06f8c7887b30f6462480e318010f6606f80e519610f3655283cd07b20f3c54b4223806e088a20fc3d107ba2aba0ccc5a70331105e61e8c6b1712044c633441580d60dea209cc1518ce0fd463843cd95360f345574411885e05e2206c4af0a8d100e4d18ff71349031639a881904a23fdc01180c4880312bc86043fd8022006c06043e3814240da0ebc3691eba075a1e5cdeb212e31a21d6c0e318090ea611d8e22871b019c384438b857a32da1bbc81f00fe2a7a107cc3d18ae083c5c4437388de3b3a1a7c13f03850d060e580f2867f072c088433b8d262d9a199c045220d0cc66f08e0f046236920afc33102be373a198c33104163dfc6d24331978208245eb432f865e38b41b58be2865f0d941b38be6863b2f045f4823117a10c5e18e831685670acc71a4217842e36c45e0821b1b49085e1978215042e2f9a197ce0d04322f5a18ec211041a36920b3c31d02cd0c966628c05046a326a191cdad1c4a08d4632431d863a08341098bc0863b36c45f3820b1ba90c5e6ea8d8b042e373a18ace351b5e08d463442b39bd608c46d74097812e037c159430d8a1a146a102c20512390c0e7dc81c285f30e9444b42f78a4a12e2175cb7516de0fd459142d181022182167c50b0a1e3752165c34f0da9074e0e9850b0a4a42bc2ff86510d96187c2ae853a858705ac0e740bf812e03841b283a109e602fa159c4ef074a281214cc7cb107601f4469429387ea1f1213ec8f321ba23c2139c7c3112a01fc430425791ba3c7446f4253925a3c74495424f8fa2034448a42059236158448b41ed81021f0a0f5c4ef0bfd072629785c2836f16242d1846883633edc52041a3891e1dcc35886ad0c6a1c4c0d184672071063e22b818e834b29ec53e856114fd067e24a914a831f04fc7cf404380860462079c0051ad9010e0748043016a04342f78147020a03ca09ccd6d0db2346a091cc571b4a08d4707410d808603a405a810c81e7003c40d81cf016e33a40798c1e821b04640108105028e003c16181391a0a067c7ec8c57016e207c387881c816b02d408c40f3833e3f6205ac0e90086003c51f8021028e0b0c09c800f1482051c091807705fe113c17a85b7095a04d4129849b028e175477982cb07da03cc11e82d51fa239c202dd0611d56014c0b94043816a008407480430bde0bfc007805b021a280c2bf81b0821b0bfc02d80c71bbe003c129818b1862043450389ff03560492086c00f03c626b40c0800f0b46028c5078563154d016e0c0800f00b6280c2bf810d0fe6063c401410d85fe003c05b8c710b4e069468680a3140e043455c40a39e7a049202dc05708ae3e9424c82ff095a003c129818d0316016c09a900f0182027c0518f4704f23bbc1e381b71dc609ca0dbca01081a27f202dc0b705fe003c5828c3100b6281c0f189ac80b7060425484950b460494315871d0c01010e01080e900ae17bc021800f05fe280c2bf805b1ae106c600780c718e202dc05e881680b7003c0e2895312e625d486b89708087144c00781c50fc202dc2f7800f12e6254c24b82ff12ea12542d1805b0ac60b442e5830112ca1c5c319819b034203fc0bf8121008609e42a882ea835714e40ba41a78b4609e4339855b22221c4a090c45302423bca0c7c00f20d620720c5c00f0ff5060e0078a4082ef003c51b408182861f9c0408814828701f403d89a08273051c1598e568247162417b4119801e2772081c00f147103be0078a2481d3003c4e040cf8ac2192205ac00f147d02ce007895880b7158c01c4057801e21f201cc4951e450086522800f8042015c15c80b50166016c00780210072060402b82b90cb21e3c4e58793100a28bc05b84cd13ce132408c8a548167008401c81330302015c15c800f1e0e196a02dc0570072003c0108147034e07240778181139e016c24481830d7e19c4477880880b7003c02b80390042051c0d381c9035500e6091800f12ba033c091803900b617a409c403980b6008402b82b9016a008402b82b9028e003c0598177007229c4081880481670084007805701d22a44371818a80b7015c01082b9028e003c21b812f031e050c82080b300ee127c02d41438616063c0c98021028e003c21b8143028a))) (q (ReplayFast.packedGroup 6 0x145452185a30152033c3a888bb02fa02dc0bf819e819f028c47940a98e6a02bc144406d938201b40678a4312b223cc052c1d3147901b64e082fb06ae0dfc1c18149065210ac03680dd0152029423f83b70b42290c117c8f3045e28e2144c7d1102e08be24a83aa8407080c5c34033806608520f6c1c503da0bfa10ac00f11fd07b622b861b05163fb2019c5ef0bda0024066821503da035c06a82ff001e079448182b906361a0435d844d028e003c80f855b0432159c01988cd01a623ea019c00f0e5610740194219801e240210ac5ef0bda002410a82fb001e3bfc41f4215819a07b60078903001e07b4106c65504170c1c45c41ed801e237c46382b7060e07b45ea420389ee2f3a0f6c30721e1074e2b080a2832f19e451c419580ee245a0b4c48d2071038e3e187d1038e144c01a807681a3213c8a088488067003c3ee87db01c61ef2004c0d1001e17bc2f68009032a130425f8033119a003c00182fb032e3fdc16681690fb2248c1ed892a82d3003c15b8169063619f43408bf50d76074c52d83db124d065e00781970fb2079e49183d51265065e00782b7063619f43408bf50d761a64312819703ce074c18581c51fa20b140978bdd1ef2145c42141e7926e3da449341d3856e16242da800f124a44d445e41978fa63e3c3ee4033832a12b473680f5070610cc1bf82fb1d52454417f82fb00060e0c1ad8359001e071c09e8149032e23fc007816903a6076c01941d381c2069c5c883bd11c905a60078168832b0034007800305f641cc5dc8b93077a24dc49a893313da2302006c00d0791038e22d8802806700cc5ce40d18012038c3f380d11342000c1ed83d50805038e2f785ed0012000c17d82ff01c62fec5ce83bd032a2ed426084bf03a63fdc54b891515662ad424a8ab10b4611242c481b70c5a2ab42ad821f1eb222620e9c9c1018e2e346ef80e10fa106560018bfb173a0ef42568e6d08aa20640708b8d176a169c25f814881c717bc004800301a206547fb90b701c620720cac9c1018e065428b8911153e205454a80b70a722e3a0cac81d153a0f6c55340e3953a0f5455840c58a2e031415d889481a317bc17f82fb0012000c2568e6d06fe11541c18ea90866034425f80e3027a065435a81c681c70e0c1ad835906fe270400181e50292065c0d381d3122a1f443a383d101c6244a0e9cddf016e0edc19c87350e21069e5c18b8f04622e120cbc38308560774114822b05c20b7c196905a82930e0c1ac837f03ca031c01280e3866e09140cb832c81a327047d980c71702377c01dc9150fa20f4448940358ac20e62019cb97041a2e52006c3c7084a11b426140098bda17bc004800d22fa03d48bc82791d520dfc00782ff051200d42078032806b003c10d831b0d021aec068807f0a2e1f62019ce171c3e32ec70e82251c29003600485ef001a03d417d82ff0592097c01d8ccf1c8e36ec0a48035042a08e470b8df3051609d404d82311a1e00cc701403b801e238c007803b01c61f320b4c7dd0fb627b43e4400d8012003407ac00f11990036004800f043205a41b5800d178e328c07180f50fa505a610c821b0012003c2f685ef0292369c11f8db902d2079c17f828d058a3a5413c8dc10c3623144618561118d05a610c8d2081eb11540388382801b08641098009001e0dac00688f481a3248449389230ab22492006ce6d08aa0e0c00680711925003600780e3077a1f52004c5ed0bde00248be91791d5209e41bf80cf01a200344d689ab135e269c4d08449091a06da006c37700fe2a64550800d153903460688b5b13420dac1b48e4481a301fc10d80c595322a8454e8a9f00bf12342b0843f1ead0036246800b887e06da004c43b138217b42f7800b0012017c4d6800d199e391c0688539134500362f785ed0876002402f87e70eb62704005800d193e335c64782310982031c6598ff70b4e02844d2832d07aa268202fc9c1001600ec0068e471b76052411882391be500ee64f8cd7041608c465582391965003607183bd018a2064028804d21ee1bac06740098bde17b44e0843b0016142c006875d0eb226b401d803509ea03d40b48cd10a4a08c429c8cb1047232a402f820303f6074c3288ccb19aa191430f8503222e1524004416989ea00d41b5851d0dae19140b4911681eb031c068c7e70eb607947fb89a501a2253409882d106fe11541c1805108660d6c17d85a71dae052a01dc5ef0bda10ec4e0800b001a26b43ad87590eba142c0f284ad007632746508b1706d6149427785391342147464289a306fe11541c183370daa12fc028835906b6134417d8ed70a9217f201dc5ef0bda10ec4e0800b001a1f9c2208d210982031c7fb82fb134a03444a6813106163f447d182d0801b142c10c8213043600ec6508c93193214942778239192a32140ea81e705f60bfc64082c904ea0a3464b8ca50a9603d433785fb0da6197c00682268077086c10c84411b7a11846d38525013634840f382fb05fe33e41648275051a089c6d0803b1b81002e005822f03da0b2c07187e7042a078c0d342cb981208d466b41ed9c8e08d463a41a781c60ef440e881f10421fcc40c8ff721ee205c067881503da1244224811f034d08be64f8dbb186a370c1de80e3074620647fb88168017142c24087e7045e0f6411c844b09ea002c1658cd1046a301a165c36b01ca) (q (ReplayFast.packedGroup 6 0x228c00781b080db114c03642a18cca25620ccc09f033106b619382a0825b04b40d6429f837e0a7a076c26b01d90bfe0df90e485eb002471a42f3837e0e12117c2b5045d0bc60df860885d306fc56942a3837e0a8a152c1bf05490a760df829c85c306fc17f42df837e0bd216ec1bf0d6d0b460df9060859706fc0f842a1831a0ba20d6c18d035902ce05982a0852b02cc8634281892a23ba126c00f081d082e06d80191ff506fe00481bf02fd07de2508ff7049a3f747d741bf816617a40df800f01660bcc47881bf042a003c14a8902837f06fc47941df87ae28ea0dfc1df037e02cc20384891382030c0fb8e58837f02cc1798a250912270410584890f8606fc44f420b86e207de35f86710c9a1fea0d8c489113e06c41d741df841602ca0d5c3070355074e05b864a837f111480b864c82ff05fc51f41bd9192003c4bb40b3816600242f841b1860a21f20d5c67d08323a6c5fa845f08ba43420cdcac3001e25220c7c89f0c322ac20bfc00f11f905f60ef81dd037a1e9a0b8c1dd206a1b9a0a5c4870835050e0e781f6820f0fa406140dd8186061c1f340d9862206fc0e0847d086a179a059c0b301b2003c47140b5801e02d206cc9c101670364059821881b3290c059c0d9016623fa06cc0dd01660e74364868701b2103c18d40dd816602d206cc8f30167003c52082fb016604f42de800901ba04fc18781930d722adc06c8143020e030c229836f0cd63ff2083c39d0d7e2f4c2918671092a40e423381a10162041a0a1c39d0d7e19e45e986710d7a1a8c2de8193061e2adc09e8495001e377c0d0846508ce3c840b4855b14a60b5c3d580cd0c323fec551833d21422a52092c539017a125425b86bf0d3a2f4c802905681bb0364059800f073a1afc338867901ba0a044b680b701a6066c23380ff1e42156c79484d8820f10fc2b08fa707ed02ce0c180d905f6002406e84a30165037636886bf0ce2003c09287fa81b3003c0048a3e81a71254305839c819f11442d740b5801223f2052c07b053201fc421409397de0d24720407b828e01ec14c406d82c20d2a00fc01f063501ae4a2800f157d019e49a800f156501564ba800f118d00e67f48fca806b01ac1e2401f81ba19fa004c0090bda03142f78009043200241658035007217bc007883f05fe0024165806d003d00e635385a3001e20e40db9020806b17bc004800f12020b2c00f8009006a3bfc0e985a30b1206dc5ed40358596007c2f68009019e17e406c8301001e240c8a088fa803f0b2c00485ed001e240c14a88f08013067447980a5092a29042f68039138200d40048ddf003e024c555401f814a29042f68039138200d40bf8009814a29042f6803902e212d40218035092e113c004870b0326377402a808d003a007c033814a806b065401a819501a6041c02b4039896a17b4021813101b2050c2fc8301138200e455d80b514a500e62b0803882872a0451e81690e2e1c4c35786bb0ee603fc0c782a721da224205ac1b10cf21c7a052c8f3096a02d42f685c5148202940a381c7035625dc0a1817c8357051c0c08f2f02fb144c03b40a58166290405289c11bbe060424a817d03422aac31a81ab0a721c642e48aba814b29044e0849910fa02947ac855b148a028c3fd40a5948a02943fd403980722912166d12511f5036609f81c5092e0362165c21514810a3600788f0851725c400788c28513203400787ce85031f8400787c884ff25ac00788bc84eb062c3e6424b902a003c3e9422f828e087e1258a40841b10f423440b5816a17ac17f420b85e628920fbd06f0b7107b600788e683a7003c74941b7801e082a0d7c00f1d29024e0d580930336119c07f9131075505fe2d18ddf147205fc117419d8bde290a0bfc1ab0d3505f60c085a30293283c51c41439486034c08388f281cf168c2c490fd1e21038e00788b881bb2f4c89c40d3887e158424683fa819f003c10640c5801e240a054c5ef043101b62c485a308b64084180806d0572116c2c4844d001e25042ad81e511f61d0c06a80d7083901b615c844d001e3f4409788fb12822b947b74033801e20fa004c033148200cc00485ed0bde01b405481ed0a2606544e080d30a2606540628513032a12342b090ed0ca61c4c35d80cf1121034e21f80cd01a502a62f7806d006600242f684c1097e02a2069c8a1103e247408380b7091e066c31786310d5a184c1fc80e7065201f41bf8a9e815307b406680db05fe2704069819501522b0c062c91f006b00d445140a9818a02a2069c9c101b608f406681f701ba038c06980c702860b444d188d10172069a0a1c149016e069c0a1807f1129052648a86ff1221034e11e836f201e034a071c7e70f86087c40a40dd86fe0cd406380d3858a0fb4067c24b070103160628194815326b4450881f123a2acc15d807b016e1bfc0738a9f0c1e18441bf852301a60ca40d7819480db00cc00485ed0bde01b42898243047a0bec17f89c10152115c261846f08e20bc413f827502e502a60ca80a901c6031448f88a3016e041c0d140c5891a158421f85890b4606dc0b487170e261abc35d83f711220ca41bf80c5070102a64d688a1103e24744ba82bb016e0672036c033001217b42f78243098212fc0e38241148a0bec17f813d13820794256806d07d63d6408f86eb05ba156c14682810ae60ca40bc8ff1086a) (ReplayFast.packedGroup 6 0x94c52d422f845e249a1cec9a107b6268a1ccc01911a10e26296809b044d0e165b2826316510dce211841086e3064c16f4365947e0064479435b903600643e8408d80120d6a01cc1d306c900d601a8039011900d6032803486cb30b41328c3886b705840e7435994a6200c1ee83d115b10d5e45b813711a104666b181191a910d2e134900a84cf00244bc813715490896074800501420b2c0e8823d04720b7c060815505b2014411281e30696099c6708cf318fe0bdc67642259a4e347c6428ba7044a34821a5c1e3000a08e411e8c891aaa34b429284b91a9d0cf65958b1d04ce2cca17dc2fb1b3608d462542fb846208cc61a41879bca38741198c5c826f061c09b82c90bd20bea092c00f02490a3672c8e51067104de09b8187801e0744004817f1206061c47f41378bd20a3400781d1001205fc48088ff088a0e74360900b0d7604da19cc9b103a1045e08b802c864f003c491430f9972037c62c41d1861e003c0e8430f837e2772186c22d03260a7a184c193061641a2181c4dd07220a02174c4a11d5207d4165819721790b8e14782771e090b6e27983650a163dca158cfd905ba15e424e8e52851717b448b893b127e24f44f6828a855f126c2eb42ad851e0a442044255a0a6141485c817283cb1fac00c87ca81f703ec17182ff04a905c60f28170853f079418140af83ca02ba14dc1e520390a260f28ffc81130794044428183ca16ca137c1e51dad09b60f28f4e84d3079478c426183ca3bf212bc1e509d500b60f2802c8017123c005422f92463c74492417b884610bc0bd4201856229020fec0550a72077e4b6800f117d074e0e98c6304d2313a0e9c26104de31520e8c1bf11cd06c60d881d11bfa09ac71041d1836209c41318e048363344468182651a0d06b667d8233182106ae6e48233187106961098bbc83431de40078742832f11bc83a418f853e0bcc7d581f48317365c074418783560c1c72e40e981d2238a0c1cfdf065905f60e781c082ef19f434286a31dd242b20a7c2110619052e65b8cc30b2a33220a2caa5001e24a20a1ca7d001e242a097c00f116d02c605883cc825b2bfc57d412585520ab446e411d87220eda08cc2691a31036622980d8821f132c63841079d520a6a077cebb04d903ae219837a81b3047489e40cf8c4a1aec89f40c38bea3b4427e40b985760abc47640a78032010a02cc4b50085015e12b88e08057135c12c401d82f200740fe4027842630fa00cc05701de186400780590bd2290c02b80270966114c244818b014e0f5c25d86bd0d4603bc25a80590d72033400c80d9001e05f406180dd020e28e200cc0b9014e03bc01380590bd20064015819307d612cc0078463070e0e2423f849d13fe3d3455440c3a14228da05cc4890316029c1eb84bb0d7a1a8c07784b500b21ae406680270bd2006401580d9001e05f40c9805708a60fac2598abf020e2a9c24e80dd08fe45cc54e4059831603bc0c98057004e114c02c84b3001e1eb456090e3156a1b4424f85b70bca0f5c35e86bf070e1a8c34e810f1542037455580b9029e0ca420280ff0611006602b8027080e438c1df802700ae101c87184b501de1ae406685bd03260364007817d0966030c07584450da21af435180a707ae00644d680cf01ba04644d140cf87d626840a98443070e284c51c4019804e015c20390e3096a03bc35c80cd01d61b442de830f0186029c1eb8e7b0d92185436086990d7611142448f6902ee00642ad85972216199a00cc057004e101c87180ef027e16f409e8019023e033c1e940eb818603bc0138057080e438c06c800f02fa03aa061c02700ae101c87184b501de1ae406685bd03260364007817d0966207440f8819088a1b4435e86a30186205406e8817079e046609289c081870fac8508443070e284c40b405980ae04fc259848901de064c0968459004e062c08c85b70ad6127c2f28059070e030c24283dd01721afc34e83a70652101408b83d2818703bc09680270316046400780571fb612248a98e6b138203340e98aa2804f03bc02b86190186062c72c80ef0d92185402b800f004e003c0ef412d81de015c30c818b001e02c424484bb0d9218540778057004f454c4e080cd004d04662ec90e2821f404c8a940eb80ae051c007818f0c3200648a980cd027e04f4075818d0c1a2a9a06ec3ff01b9041e24482da81df003c06c8a2481bb1164096849d066a3bbc0d683b31e8e04d206cc00f031612240c186d10d7e19c432689c081633f847f540a7801e28ea02bc0b100ae029c2e984b5001e0804823812f086e2892069c367152902c608c80a7816212d425180b10bd2003c52180b10622003c4e080d301ba0dc435f8bd30ce2111c24484b5039e03bc06c814b0b9a156c0028703014d03be23385a905020a2206ec3710d7e19c400780dd034a041a069c0b1096a128c05885e9001e27044478187113e228406987c2816302c40df84b503a20c2c21b810f15ba10a4097814500ae03bc28c8143034201da0a1c3710d821894789822f070103be02b83710d7e02c400789c102860dc435f8523096a03bc0cb8076834315dc24f8726832f003c5208f31148503be21b8429037e0c2c56e81d101dd050e0078197148503be1b78142816303bc87181b106e21afc338800f138212240c3866d01ba06840588a3906e60ba20d8c00f111e)))) (q (q (ReplayFast.packedGroup 6 0x213c4208305002d01660078d690642038c0f3800f08b6033c4874035801e01ac0cd884d0fd2243200bc00f01a2212a001c00b0262005c03d8035002e002c0988009000602445cc400380b200d47fb8017001617bc09880090122000c05980a5077a2faa02cc00b0262005c01a8ff70982126400480e900b2024403d800300c2017c1b78107016e02e418e80a11711018603080a2802f115401a800b0bde04c424c8009095a016403f801701720e4c84a83b1066e3aa41628294817303041db80770722062c0ee823b0619005e009801680ff0fac7df833500fd005e00b8015030500d601a80e88167019c1ea81488147002c2f785ed0262028c1ea81490086268443180b91369028e2f7813100ce02944d24061801617bc098806107aa019c052805f01460652052c5ed001e0314065884680c3002c2f785ed026205240218061001e031405c884280c3010c02f819500c22252051c06711322ac4030c2bb1e3d00d60048061201e01dc807803480f7020400780a480ef3aa41da4061801608f40d981b9002600240308379206e014403b819705d901de1bf8009063a002c2f681310102003c062807b0532212c7c5884080c3002c098823d00120b140c5804900da315c70580e517ad017e48a83d5122100d611e818a801700d40054043864e2a7201ac38f09323fdc7338fdd076d00861c784990069002e0ba800f148205d400585ed0041002e0ba81270bda002c2b080770ab6003c25a804317ee28f2005c1750016049c05180e8801705d400785ed0bde12b425a8189033a25bc0de8751021a1624005897101ba2fdc08f827f0ab61bac1ea83530652017c28b894c80bf11241b6400b831217b40ce81bd02ea003c4b784b50bde049c086874f0ea6051c1cd80e90ac210fc1f983e50b12168c24a80b7001605a40d1805f033e1c3438b871301fe042c08082a708ca06145fa86af0bb60fdc2a1854109e601840ff85490a9a092405940618d463c6c0a980610bee04ea0cec18902ea003c093807710ae003c78f82bb129901de8af8076831305d4007897282eb22e447981270bda240c4f688fe829324940078a9e824f17bc10c819c81c724c41ea8920819f16a415c90fb02d101ce039802c8197085405cc0f508b6162422682b5001e15bc4a086810ab618943e682cd2085016600480e301d20164065883d119602e41638da5042e38347078317046a40ac62b40cb80b203a407185ef0012174c16380cb1b4a049c0f180ff11ba20ec46f88d1019e3d82093c00909fa1bac2bf40cb8012049c06585030a7e15f2093c00909fa17d409380f7210d01662f6805881c7126400484ad1d760ed41d8912708e63644071845500fd038e09382c70ba6038a099cebb03e20ed2040c08104e5039e17281c881c702447048bd71c260a4c68240d9805e2dcc1188b4280ff0dfc1bd8fad08620e32036c38107c2087a02bca9f155212f440f89ad06ee185a02ac91312221f4417e88d0801b08f41e483c7086611ec187814901c608f47fb85ed1d1600341e4835f078e11b41cb85ef00ae052402a806d001e01d41c38351001201fc52d892b14a60c1c12982b711a901fe007807f124e248c490830721c101fe007807f0fba251c49f83db08920cac35585e280ff003c183807f07b60ea203fc7d902ea200a036c23d1d163fdc02b85ed001a0f241af83c708da0e5c2f7814900aa0d240078009125a249432087db07b638aa02ac00f03ba01b4267826d00fe01540358133109901fe007807f108a077c06c892a80ff003c248807f01c6039c099884280ff003c4a388c5109623b418382ab00fd039e00780e3089204cc42780e7107905260a488f282eb11242c485a3095212441f285e30d522fd430086b303523eda0a4c23d078e11ec1e48433061e08f47fb83c7072e015c83685ef001205244b680e9017a07f463641498bde290c0c085ed047a3fdc2f781891d16052452d8aa101d202f41a285390c5e05d435685e3157505260c085a3029203a20c4c97300d62a9c1178ac08267003c06c90f91291036609982b921f2296c07481af031101fe099818901d1015e11e85ef001a0f1c1cb846d07920d7c7fb8e8b0bda077402b82a700fe093409087e7134226ac4d1839d0892000c03e8861038a3fc406c894d01fe2d6c4d381811ced01fe0e3800f056e248c495807f0fb1071e15381dd024209e40e3828b1fe2036407f8a410542060451c87fb085a28f213cc1c5043d015e11e85ef078e11ec1e484331fee3a2c2f6805704f20c3e11d81c284f304841458279135e26b44d1822f12990a2e13f8a95154208bc54f4279947201fc3f08821103e08be0c085a3141e03a2090c7d11226244403f88d080af08f42f78ff71d1617b4007812107e6015c1808f150126007c074405780ae0e9c117825300ff01fc3524163801e0154035894911be287c492401f801e045c00f8a5b128e23847928926803f003c18385a3003e094a049c00f00aa252449688df0c8224943ed830707b601fc0494121801e08f42f78ff70bda031c09083011e2a03a40b18055060e25220b1c1af022f06f40ef85a3003d03662198ff101b2045a090c23d0bde0f1c236800d1d1617b400483a704763a8c78a8689038e0a2c090830f17b104860b1827904f604821d3c24b0f961f643ee87db0892145c2d18e9e84a7) (q (ReplayFast.packedGroup 6 0xb840998ea922fa45e420580b5006e0a344018a5322e20ce201bc00f0012236c00781d1001200dc066803901b6079446b83d702ee049418d4039826e04ba01bc00f00120b7c1e083568063363c6e18213178900be61a8c2b0426069a015c02b046200540178c2b00d2062c0e881bf00122be40968031048208fc0028f09035a098c62185530abe07340b6815b050d00c60158231002a062c0e881ab04e230440468004805f062c294823109de00c40d58595029e020c36a802f17f900c60c5850d04220024294820d1d72195c33d85450bb22cea017c065037e06840e881ab007209c4608804701ee00b404a8eb5044e0b24768402b85a2012429481d509de005483090b91d5214146338c71063e16540158c3d042214340a780831f8a1b5c602854b0d1a0194628808f05060d8c1108602805742e426990c2802b0fb40c3802b002a080c1688c570466378200ac02b005e0fb401b836900620054119803d1b961a546f0860703a245e467e8241195a037c02e8097020a021200acc3b188a315c0df81d122fa45e40f98eab18c6304c26b801504d610841208c4f0d16300c12d8eb518c20b241c44031805607ec017c3ed005e08cc6f181311bc100be1f68c5b188a04c4061402b87da383c015917d1c4100ae70781d1037e156c8bc802b036100a607f802f03d200bc027804100e600a400481bf0062073a014c02f00820fac07f8ebf00520dcc82980c707362d9c5b78aef16e203c45ba859503ad00a6017869f005201041f580ff1d7e2dbc577833b16e20da44534073805e03a4027804107d60fc40bd808705ba04a4141810116e601cc0024087808200bc074804f005205ec1f580ef1d1202e2017c02907d603fc75f847308d60ee4529808716162c441cf8b0c80530fac1f88029005e00a41f580ff1d7e028c05e828505d502f61f883ef04b200a2051c02907de0fc40df8258805f014c141812a805301040148b6d16ca00bc0e8838504ca414c5bf402f96e600a6239846b07d603fc75f80c9077211d40148239005e02f408190530bae2c1c5b780a320a60e94577812716ea03fc2b08b7106d22b1a081c239005e02f4239846b07d603fc75f83b90082041c0818b06820f08e407f80a282070fac07f8ebf06e6040c5b7833b13c1040e1f580ff1d7e003c1b98b6f06760be205ec1d101d245e48be8233021500a61f583f10052014c05e81bf025502f605e847308d60fac07f8ebf01920ee45838b6f15de0e94523836916e102f6014804108e611ac1f580ff1d7e03241dc82d120a60432014c47308d60fac07f8ebf01920ee401482d116de2c1c1d2810311ed00a6064847308d60fac07f8ebf077203a4020837307d603fc75f80bd03a200a45b48b0315da2c845b583a506d20424452402987d603fc75f8107021e0424131802916c5043e1f580ff1d7e2c945938ae9074a0da4523410787d603fc75f8b0b15ea042401440bd86e60cec1f580ff1d7e20fc4408029017a2c2a080c2dd0201032602083eb01fe3afc06482dd20a62d9c5b78b7116ea165407881070dc22bba083c2dd021d03c610d821115de0ccc5a440c985960322039c04f03b208e40508007047a135485c807281930fac07f8ebf223a0baa020c0c90596013c8078b73019203a402781f509aa0b2c0f882770202001c017852b223a0fac07f8ebf05d62dd45b08b2316e22c6c0788b6f01da01040a3809115dd010618f804104460564345410188ee11d45a240c987d603fc75f847708e60fbc217846b02760ee406481d101d245f47568149020e0534119802f20fa0b5411e810103860e9452981df04ce04dc81d8912829b07441f783f104b2042a083c3ef07e2096408341499d5a07441f783f104b6147c083810b046600ba064c13b07d60fc40a48f2b019105261f783eb0a0a160209dc1bf051e0a44064c46b07d603fc75f84730772032207fcea901fd04c60df8eba824f2aa4007892c821f13ec59b410d96de2dd45b38b71160e2d241d28595042226da064cb7307d603241758a5281930324583410b95ea2c541358b00820f2ca45bf826b16c904065bd8b2504d62d8a07fc42b08460dea077c89b001e2122073c0ef166e074416e82df067a0b6407340ef87c6039e0028b3c81bb08f48a940bb829a24a405d87d6807300e40e98c2e81a30a8c6808066819f0a9427e806681970dac1b38c72818b01d41d180e5065e208a061ce0f0466315a05cc005223502ce5f38bd704222f22054cc7b18be084462040a5845a1354271818e80e710bc21583f100e5028e19991070092062a03fc0c7024501f62b08f1d021d01ae4148539104500ae75581f3002a00aa033c1ed13b9018626a830280bf097c06140598a7a0952021c10701dd00d62ab80e68043002415740178bd209f2005c00b0152168c00b80210a2607140db80350e3e2f4c89c80e8806b003c7db88fe804317bc0108218806711bc1774021842a005c01980210bb2003c18085f904f900ce0db8021801e3edc39286872282451446c40178066032c054400b801e23dc001c0030ff6003c3e68003801604c400b887d002e000c7d985130bde17b40058131032a00840a4804312222e2c55040218a2606547d9800900fa35a45d783d5004224540338ab117162ad200bc00f00063e942148fb30a2617bc2f6800b02620024781803500b2) (ReplayFast.packedGroup 6 0x2e24636832f075a01aa023cea906fe011a01ac003015a422c2f784ad062a0c8c1928139097e028c0918009049a019c0478161053a0a5401a80fb0ad1028e15385ef000605ac047800f001606bc08b8948811f00ec6ef807182ce01fa017c01d047208f411d802500e6001407485f1002e0b04038813f22a60d3c0e08f8d05860a44191827d001e059c01740718be2005c1608b39003a08f411d81dd004a01cc00280e900b23aa401490b903ea0a4413b837f0022004c7c68071012e00fc11684dd09c6164c03ec36102ba359202dc03f1ba232f47128e2718ca0af4711401d800a00940c580e903ea014c85c8073014617b430d801d00ab0c4c02d401d80e60014012818b01d207d402990b90146186c2f785ed1d520dfc0f9801d011e0a4416b8277076a0b9c18080af003e01546ef8a4100fa2e2463480cb1531007e2f785ed001e002c00f893e815f058c02b40a381d20014012818b03e600740478277052207d40298ea900e6051c0518dff0c06029e71a80a59c5603b471b40a381d20014012818b21723aa41bf81f3003a023c13b8291076a076403980a305ce37a4052807101b600fc0538479213e0982053c5e70a6609a2052c00501d200940c581f3003a023c754807305220b5c0fa8053217201e2051c0e9000a062c85c8ea906fe07cc047829105ae09dc0fa8053076a0764121807100f301141ac4071878e0f2423c839508620d741038256808b0214209402581d201cc04380450bd22c4c0028025018e169c1fe807100f2001c134833f062204fc14d85e700a2065a03cc5a7018e138c1c8825d00f202847448fd9031a028a038c245069501160748073000a17c400b82c1004a031c1fe81f709420114734827b012e11ec0a8826e808b031c25083fd0b4e0094160840716722c4c0308071014a0364159803d005a027c1c9811105020ec4161816f1de20d3201ec04500a20dfc01e800f02ce0cbc469403d807a0d6a052c0c71d123a8c0a84061818e009419f81cb0332001c07380608147447c0684071827e090411f807103b614440e181c108ee057204bd06904760f0a013c02718e901ce03682c5002e0014074808f047201cc0918ea9217202566e78e0d1f3a2f5c0898e0880e703a4002808f047a08ec04780a1010e01cc2f8817d09ce10d482c408f86622c4c046c0c31bc1021e00180c6810b02145f180c51c5d02160fc83a117da2e8c1fa8a5280ff30f463782f718d900761538005003a062a02dc03f1bd1007607481f500a642e45898ea900b6007400b800500da093401b8ff108ae190c034cea906fa015c02a8ddf18da319c5c48c690a72034a02ec00f1bbe02045c4405b80b642e40fa805302e601b202dc00501d204e400e80c680b3072c09c404d839e04e200ec05b0006005c00280e900da013400e8059006f093401b401d8006005c00285f1031600740ee823b0a4e179c2bd8269093a0472026c06d16722c4c00e804d052a114c09a404d80da2ce4026824d07fa3a24034401d88de15442bd811f08a60b4c2aa82f100ba097407c801c80b7000c00b82f300b6155c0c7805d8b7a17c202dc00316720014074806d00b6017458980cf049a0ff4034c11102c203640b28157005e0a1c0af405d80ee062a02dc003002e17c411d81a10bce163c2c880af031d011e018832f041e02cc072824a806303d41ce87e68043050c46785171209005e02e80c70062017403f8021000a03a400b85ef002a08ec27280a50036004c011804700d204fc0b840178062016c02e807f0a0a42e4829855b0042001400b85ef00d1005e0078017000a17bc02385e9027e05e421c88ff20be3a42010c005018e00841dd83090bde011a010c5b7000a03a4010804700d2037400a407f800a01fc074405d80b6003c018805d119901ce0e68d5880d3073c6ac405d800a03a402e8065066208e4050815502bd019602782e880bb01dc091405b800a00c42f78365008f072c6ac403181d20024033824d00da101c3fd8a3d11e602dc24785ef147e0d944ac81810b61002609282011329001600481d100620014100403786ca072a018c005132900be02081ca801300140e8800901d200c401782df06160d5411e824101aa010401b83ed02aa1482020c399135100be0748031000a06fc02080cd005e09d40048133014e24648848912808306fc0f984d31d56004400481db008208ec1aa84e48083091c18582de807b38041ef8fe6806300c400480e9006e00f40e585de807b074400482e105be072c16c85d5023100c601b80308073072c8004037837e0b02018c1bf01d207cc26b82cb22fa45e48308ea903a2002400a823920fa06c401881cb00b500c60e68d5f1aba34bc0fd8bac805f17a41704005805e001401c81d1006e03a40f1800903960d1c60b8d251a4e348411e8239190a0af4689402f800a00e407481d1006e078c0df800905c20b7c0e580c70b6e2cb415882251a49001601c80b503a200dc15480e903c6003c0d0800905be0c2c1aa823d0482036c06a802f06f2031c2d3900f007a00c400281cf02de06341468343065a038c401403d8a420742017c0e905be00241858355047a00e40e8803705520fb40748009006e07440f182a900720b7c1858355047a09040178371037e0afc770816b006100be00283ed039e05ac01782fb046606946c34039837e))) (q (q (ReplayFast.packedGroup 6 0xdec295801c80330034007817f060a00644834013839e04fc009800b03b20014074801100020c4401b81c3011a035c16082e303de00b2009c00b03b2006c009802300560a6a014c00b000a03a402780c7206e403c001809f0682073c015834e804b001407980e880330f74407400b804a002c00884d30052014400c900f0062091a00cc001000a03a40128019005d00a600884d3001600a4018c3fd03b500a60148025000a03a40008019048e00be188833e805300a40cb8001004a001407482b30032002c1208243013a179c2188583067e00f40604025805e002c050823d004a00647ec80110002135400384e70072402a017c00b01420552014c0c70015009600c800b000a03a4014802480570c44000402980ea073c08882391d1201441bf808100f6003c0b387ca804b0064005800507fa073c7d68bae8033021c005c00501d2062c11d823d0016013402c813f22a6070c0c8822d09aa0042006c03b06b6006420f8144801703a4002818b047a0c9418a80030bde0034005803b1bbe00941de8c6e804b2a8c80a8ab2801717b4001800f0016007e49b87dd07a224ba00ec147058205ac13b8079008e37fa004c08d0472002200bc5ed000300040128017038a0a5c238876c802f009400f80e91d52004401086430a0a00a400180c7002e135c26980050b260b1401382390039009e162806d0129008602480910116115420a401f804a000c00080c7000a062c11e823b0022136c26a801f012244b422a822d061a3f4402580ea803f009400180e90002031c002818b04760c8c11e801109aa007c009822d1fa210a42198021058a085a010c0c7062a0e0c018401f800208ec11e8e5f0472009400180e9018e004426d84d5000a0c3400f801b04fa05c402e84291f45007e0c9830b04162b3c14f4001802e00042f840159ad6307c6468d671ad2377c05f40018006031c00080050316000400a8003000a03a411e8239001a048c18a8325003e008461e8c31041201fa010c0e1046a0e8c4158db4803f38f46eb8db3077a08244cb4001802a000c00b801109ae134c00280e91d5200a428286430b26021c00e823d04720004004ce0b18ae3844707838b1b9d000607480050022134c00b8003002a3aa401485050c86135c2c98001010e007411c823d095a136c004806d00ce115c0f7824d00b608a409e8089005a0e3409080571bbe008200ec4ad011a01b422b824d00de00745ad82051bbe02a46238c6b0056083a00ece3f1c6231c404c8df0802b004400a8029095a000426b84d3000a03a416082c50b2609dc043845700de007c79a8055047a016a00ac001000a03a4162808703160c54191823d0472003419280a30271000611d823f04860c4c00e8025002200140008505010e062a000c0030592004427684db000a03a400a800900da019c043813d031609340f7825103163aa400082a10296093c6ef8c710b2a31aa00ac0e9010e0052012c0170be1000601280011b9a37b46578063042207aa000c0250a5200047198cc31c760b3c1c483bd081900062948027194e33046638cbf04220e7c2ff800105b5009e041809b1ba637642008226804b375c66280831c710076162801d002e021c2f8401d803a0b02010cc6d0a72105a00ec3130476005c002801d04ee00cc2f8801f81d23aa4008850505ae14ac0a382a7002e0014001876d02d60dfc03580af003e0cbc0228a98803b08ec002818a802f004426b84d3000a03a400b85ef0bd20b041628593167215d47c6801d0a12008402c8011002e001416284d309ae17a42c982c1167215d47c6801d0a1200842f780e9018e3c5c0304021800a00841a7823d01aa3d9c0c54021827e134c00280e90476090c0c580d90376031c1fe815d03ee0cdc1b0401d800a004426984d709b6005c16085751f1a0b142038b390bd2164c2f782a709aa03a40f08ea9005207bc2958277012e03f400e813f0512082c180823f04a206ec161815d06fe0d841fe8077004202c41ad804102422f0c05b80268043003c18c86810d7623fc82f8acd0b3a00847968a5b124e1f7417e88e0803b00a47548313007e007411e822d04a2006c012837f00f900961618d64803b0c4c02a8065218a0dd42f94011804a01cc00280e9003a08ec11e802f0bda00d40088053045a02ac1a7805880a700740178035002217b42f48239047a08ec0ee802500e6001407485bb0bce10d4218805300be046c08a805902e214d40b0814080bf019c89182c100bd014e017801d047616ec2f3823d01d200d400885ed0bd208e4012800500a6448c21a8315064a016472f81c105fe0b0c0b3807101c20792029c02f003a08ec27180e9047a00140128035002217b4068825d1cbe016201ac1dd04560d2a008c073003a00bc07481f500a6004c00890b91d520dfc01281f30bda17a411e823b043a0014751822d21e60f1c26e85e706c2109c21a8179054e0a441568034808f029c68440359d520ed40f08069063619fc34286631dd208dc04280bb21be45da017c0e9000a01cc012801d047608f411c802f001a00d40fa805321723aa41bf864303e6422c2f784570006051c023806b1fe201a4126801f012501ae754829104ee37fc68480a505e9011e074800500e6009400e823b047a08e4017800d006a07d402990b91d520dfc32181f30bde000c0238291010a) (ReplayFast.packedGroup 2 0x140134001801a08f400280e90022000426a8013058a139c03680070011004e0e682c500da3562007cea9004100360748005001a005c1a08d8d00010036012801701d2001401483cb00163aa41da8341039e004c238847b08fa06d40d98de9078e00340078019003e3fcc2f380370022109c04685050086)) (q (ReplayFast.packedGroup 1 0x2ac1a781cb183e35b46468d311ade0af46b440038002003411e80e900163aa40029153002e072c1da80148003002c00680010006406400782391d52) (ReplayFast.packedGroup 0 0xb001a0f8c0018001001a08e411e823b000a004400b84d5045a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23621 : (runProg 6 (evenMask 217) (s23621,get4 s23621 0) p23621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h87 h88 h91 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s23621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4842 u27 27) u72 72) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R Z5610 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2201,Z6888,Z2201,Z2201⟩,⟨Z3327,(R Z7703 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z161,(R (R Z4994 u27 27) u91 91),Z161,Z161⟩,⟨Z1340,(R Z5716 u96 96),Z1340,Z1340⟩,⟨Z2329,Z7038,Z2329,Z2329⟩,Z3616⟩,⟨⟨Z466,(R (R (R Z5136 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨Z1572,Z6058,Z1572,Z1572⟩,⟨(R u49 Z2532 49),(R Z7239 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩,⟨⟨(R u45 Z622 45),Z5312,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1887 u116 116),(R Z6715 u16 16),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R Z2996 u124 124),(R (R Z7390 u16 16) u116 116),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4867 u72 72) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1064 u23 23),Z5646,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z2225 43),(R Z6925 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3432,(R Z7764 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z226 65),(R Z5019 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z5760 u96 96),Z1356,Z1356⟩,⟨(R u109 Z2363 109),(R Z7078 u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3677⟩,⟨⟨Z505,(R Z5159 u78 78),Z505,Z505⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6194,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2653 u56 56),(R (R Z7301 u16 16) u104 104),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3883⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5373 u84 84) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1956,(R Z6748 u16 16),Z1956,Z1956⟩,⟨Z3105,(R Z7438 u104 104),Z3105,Z3105⟩,(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4910 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2246 43),(R Z6955 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3467,(R Z7797 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5066 u78 78),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R Z5787 u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u128 Z2480 128),(R (R Z7139 u30 30) u104 104),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3760⟩,⟨⟨(R u107 Z547 107),(R Z5185 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1775,Z6300,Z1775,Z1775⟩,⟨Z2801,(R (R Z7327 u16 16) u116 116),Z2801,Z2801⟩,Z4120⟩,⟨⟨Z775,(R (R (R (R Z5444 u27 27) u86 86) u91 91) u96 96),Z775,Z775⟩,⟨Z2018,(R Z6784 u30 30),Z2018,Z2018⟩,⟨(R u109 Z3151 109),(R Z7477 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R (R (R Z4739 u27 27) u72 72) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4942 u84 84) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,(R (R (R Z5690 u27 27) u91 91) u124 124),Z1309,Z1309⟩,⟨(R u45 Z2308 45),(R Z6998 u119 119),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3525⟩,⟨⟨Z357,(R (R Z5087 u78 78) u84 84),Z357,Z357⟩,⟨Z1501,Z5855,Z1501,Z1501⟩,⟨(R u113 Z2513 113),(R Z7174 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3813⟩,⟨⟨Z602,(R (R Z5256 u27 27) u91 91),Z602,Z602⟩,⟨Z1833,(R Z6498 u30 30),Z1833,Z1833⟩,⟨Z2958,(R (R Z7358 u16 16) u118 118),Z2958,Z2958⟩,(R Z4296 u84 84)⟩,⟨⟨Z883,(R (R Z5590 u27 27) u91 91),Z883,Z883⟩,⟨(R Z2070 u56 56),Z6846,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R Z3236 u64 64),(R Z7588 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩,(R (R Z4774 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4847 u27 27) u72 72) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,Z5617,Z991,Z991⟩,⟨Z2205,(R Z6896 u116 116),Z2205,Z2205⟩,⟨Z3375,(R Z7734 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z176,(R (R (R Z4999 u27 27) u91 91) u124 124),Z176,Z176⟩,⟨Z1344,Z5736,Z1344,Z1344⟩,⟨(R u45 Z2333 45),(R Z7057 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3620⟩,⟨⟨Z475,(R Z5143 u78 78),Z475,Z475⟩,⟨Z1588,Z6073,Z1588,Z1588⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R Z7259 u30 30) u104 104),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,Z3866⟩,⟨⟨(R u45 Z631 45),(R Z5344 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u45 Z1892 45),(R Z6722 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u43 Z3005 43),Z7401,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4874 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1082 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z2230 107),(R Z6930 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3437,(R Z7774 u30 30),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z233 65),Z5027,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1424,(R Z5766 u96 96),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7089 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3707⟩,⟨⟨Z509,(R Z5167 u78 78),Z509,Z509⟩,⟨Z1731,(R Z6218 u118 118),Z1731,Z1731⟩,⟨(R u49 Z2688 49),(R Z7305 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z3962 u124 124)⟩,⟨⟨Z736,(R (R Z5377 u84 84) u96 96),Z736,Z736⟩,⟨Z1967,(R Z6766 u16 16),Z1967,Z1967⟩,⟨(R u45 Z3115 45),(R Z7448 u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4915 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5673 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u43 Z2250 43),(R Z6965 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3493,(R (R (R Z7834 u104 104) u116 116) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5072 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1466,(R Z5799 u124 124),Z1466,Z1466⟩,⟨(R u49 Z2492 49),(R Z7143 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3764⟩,⟨⟨Z573,(R Z5192 u78 78),Z573,Z573⟩,⟨Z1779,(R Z6366 u30 30),Z1779,Z1779⟩,⟨Z2893,(R Z7343 u16 16),Z2893,Z2893⟩,(R Z4188 u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (R Z5448 u27 27) u86 86) u91 91),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R Z2047 u104 104) u119 119),(R Z6797 u30 30),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7484 u118 118),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R (R Z4751 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4965 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R (R (R Z5695 u27 27) u91 91) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2312 45),(R (R Z7003 u30 30) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3557⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5116 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1514,Z5962,Z1514,Z1514⟩,⟨(R u113 Z2519 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩,⟨⟨Z607,Z5267,Z607,Z607⟩,⟨Z1853,Z6542,Z1853,Z1853⟩,⟨Z2965,(R (R (R Z7364 u16 16) u30 30) u104 104),Z2965,Z2965⟩,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z906,(R (R (R Z5595 u27 27) u91 91) u124 124),Z906,Z906⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6852 u30 30) u118 118),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7597 u30 30),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩,(R (R Z4793 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z5630,Z998,Z998⟩,⟨(R u43 Z2214 43),Z6902,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3394,(R (R Z7738 u30 30) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5010,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1348,Z5746,Z1348,Z1348⟩,⟨(R u45 Z2337 45),(R Z7066 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3637⟩,⟨⟨Z484,(R (R Z5148 u78 78) u96 96),Z484,Z484⟩,⟨(R u87 Z1618 87),(R Z6086 u118 118),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2616 113),(R Z7288 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩,⟨⟨(R u109 Z659 109),(R Z5351 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1924 109),(R Z6728 u119 119),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u107 Z3042 107),(R Z7408 u119 119),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R (R Z4495 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4882 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R (R (R Z5660 u27 27) u91 91) u124 124),Z1102,Z1102⟩,⟨(R u107 Z2238 107),(R Z6937 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3455,(R Z7780 u30 30),Z3455,Z3455⟩⟩,⟨⟨Z247,(R Z5044 u124 124),Z247,Z247⟩,⟨Z1428,(R (R Z5771 u96 96) u124 124),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7101 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3715⟩,⟨⟨(R u43 Z516 43),(R Z5172 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1755,(R Z6244 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2726 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R (R Z4002 u27 27) u72 72) u91 91)⟩,⟨⟨(R Z749 u16 16),(R Z5384 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z6772 u16 16),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u109 Z3134 109),(R (R Z7456 u30 30) u116 116),(R u109 Z3134 109),(R u109 Z3134 109)⟩,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1279,(R (R Z5679 u27 27) u91 91),Z1279,Z1279⟩,⟨(R u107 Z2270 107),(R Z6983 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3500⟩,⟨⟨Z309,(R (R (R Z5078 u78 78) u84 84) u96 96),Z309,Z309⟩,⟨(R Z1491 u30 30),(R Z5808 u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2505 49),(R (R Z7159 u104 104) u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3773⟩,⟨⟨(R Z588 u16 16),Z5236,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1784,Z6418,Z1784,Z1784⟩,⟨(R u113 Z2924 113),(R (R Z7348 u16 16) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4214 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5453 u27 27) u86 86) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2053,(R Z6809 u30 30),Z2053,Z2053⟩,⟨(R u128 Z3188 128),(R Z7531 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩,(R (R (R Z4758 u72 72) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4983,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R (R Z5700 u27 27) u91 91),Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R Z7007 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3581⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R Z6006 u104 104),Z1518,Z1518⟩,⟨(R u49 Z2524 49),(R (R Z7184 u16 16) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3842⟩,⟨⟨Z611,(R Z5271 u96 96),Z611,Z611⟩,⟨Z1861,(R (R Z6582 u30 30) u116 116),Z1861,Z1861⟩,⟨Z2979,(R (R Z7368 u16 16) u30 30),Z2979,Z2979⟩,Z4426⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5601,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6863 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7603 u30 30),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4861 u72 72) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z5638,Z1005,Z1005⟩,⟨(R u43 Z2221 43),(R Z6918 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3415,(R (R Z7756 u104 104) u119 119),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z200 1),(R Z5014 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,(R Z5755 u96 96),Z1352,Z1352⟩,⟨(R u109 Z2357 109),Z7072,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3654⟩,⟨⟨Z495,(R (R Z5152 u78 78) u96 96),Z495,Z495⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6118,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2649 u56 56),(R Z7297 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3879⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5358 u27 27) u84 84) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1939,(R Z6739 u30 30),Z1939,Z1939⟩,⟨(R Z3074 u64 64),(R Z7417 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R (R Z4503 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4904 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5664 u27 27) u91 91) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,⟨Z3462,(R (R (R Z7787 u30 30) u116 116) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z262,(R (R (R Z5061 u27 27) u78 78) u91 91),Z262,Z262⟩,⟨Z1432,(R Z5777 u96 96),Z1432,Z1432⟩,⟨(R (R Z2458 u16 16) u64 64),Z7129,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3739⟩,⟨⟨(R u43 Z530 43),(R Z5178 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1770,(R (R Z6260 u16 16) u30 30),Z1770,Z1770⟩,⟨Z2754,(R Z7322 u16 16),Z2754,Z2754⟩,(R Z4044 u72 72)⟩,⟨⟨Z758,(R (R Z5405 u84 84) u124 124),Z758,Z758⟩,⟨(R Z1994 u118 118),(R (R Z6776 u16 16) u119 119),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u109 Z3143 109),(R Z7462 u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z87,Z4936,Z87,Z87⟩,⟨(R Z1304 u91 91),(R (R Z5685 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2277 107),Z6993,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3517⟩,⟨⟨(R u87 Z345 87),(R (R Z5082 u78 78) u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1497,Z5838,Z1497,Z1497⟩,⟨(R u113 Z2509 113),(R (R Z7164 u116 116) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3799⟩,⟨⟨Z593,(R (R (R Z5248 u27 27) u91 91) u96 96),Z593,Z593⟩,⟨(R u107 Z1818 107),(R Z6434 u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2942,(R (R Z7353 u16 16) u30 30),Z2942,Z2942⟩,(R (R Z4273 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5485 u86 86) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2060,Z6840,Z2060,Z2060⟩,⟨Z3211,(R (R Z7536 u30 30) u119 119),Z3211,Z3211⟩,(R (R (R Z4765 u72 72) u78 78) u124 124)⟩⟩,⟨⟨⟨Z152,Z4990,Z152,Z152⟩,⟨Z1336,(R (R Z5707 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u109 Z2325 109),(R (R Z7024 u104 104) u119 119),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3595⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6042,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2528 49),(R Z7196 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩,⟨⟨Z615,Z5287,Z615,Z615⟩,⟨Z1878,(R Z6638 u118 118),Z1878,Z1878⟩,⟨Z2992,(R Z7381 u16 16),Z2992,Z2992⟩,(R (R (R Z4474 u27 27) u91 91) u96 96)⟩,⟨⟨(R Z934 u86 86),Z5606,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2177,(R Z6872 u104 104),Z2177,Z2177⟩,⟨Z3322,(R (R Z7627 u118 118) u119 119),Z3322,Z3322⟩,(R (R (R Z4838 u27 27) u72 72) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4843 u27 27) u72 72) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u27 27),(R Z5611 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2202,Z6891,Z2202,Z2202⟩,⟨Z3328,(R (R Z7718 u104 104) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z162,(R (R Z4995 u27 27) u91 91),Z162,Z162⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨(R u45 Z2330 45),(R Z7050 u119 119),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3617⟩,⟨⟨Z470,(R (R (R Z5137 u27 27) u78 78) u91 91),Z470,Z470⟩,⟨Z1575,Z6062,Z1575,Z1575⟩,⟨(R u113 Z2556 113),(R Z7244 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3862⟩,⟨⟨(R u45 Z625 45),(R (R (R (R Z5315 u27 27) u84 84) u86 86) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1888 u104 104) u116 116),Z6716,(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨(R Z2998 u124 124),(R (R Z7393 u16 16) u118 118),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4486 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4868 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u23 23),Z5652,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2226 107),(R (R Z6926 u16 16) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3433,(R (R Z7770 u30 30) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z227 65),(R Z5020 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,(R Z5761 u96 96),Z1358,Z1358⟩,⟨(R Z2381 u78 78),(R Z7079 u119 119),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3680⟩,⟨⟨(R Z506 u78 78),(R (R Z5162 u78 78) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6198 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u56 56),(R (R Z7302 u16 16) u116 116),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3885⟩,⟨⟨(R Z696 u30 30),(R (R Z5374 u84 84) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1959,(R Z6755 u30 30),Z1959,Z1959⟩,⟨(R u45 Z3108 45),(R Z7440 u118 118),(R u45 Z3108 45),(R u45 Z3108 45)⟩,(R (R Z4509 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4912 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (R Z5670 u27 27) u91 91) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2247 43),Z6960,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3488,(R (R Z7820 u104 104) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5067 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R Z5788 u96 96),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R Z2483 u104 104),(R (R Z7140 u30 30) u116 116),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3761⟩,⟨⟨(R u107 Z551 107),(R Z5186 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1776,(R Z6314 u30 30),Z1776,Z1776⟩,⟨Z2804,(R (R Z7328 u16 16) u118 118),Z2804,Z2804⟩,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨Z776,(R (R (R Z5445 u27 27) u86 86) u91 91),Z776,Z776⟩,⟨(R (R Z2043 u104 104) u119 119),(R Z6787 u104 104),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨Z3153,(R (R Z7479 u116 116) u118 118),Z3153,Z3153⟩,(R (R Z4741 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4943 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,(R (R Z5691 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u45 Z2309 45),Z6999,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3528⟩,⟨⟨Z360,(R (R (R (R Z5090 u27 27) u78 78) u86 86) u91 91),Z360,Z360⟩,⟨Z1509,(R Z5861 u124 124),Z1509,Z1509⟩,⟨(R u113 Z2515 113),(R Z7175 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3816⟩,⟨⟨Z603,(R (R Z5257 u27 27) u91 91),Z603,Z603⟩,⟨Z1837,Z6506,Z1837,Z1837⟩,⟨Z2959,(R Z7360 u16 16),Z2959,Z2959⟩,(R Z4312 u84 84)⟩,⟨⟨Z894,(R (R Z5591 u27 27) u91 91),Z894,Z894⟩,⟨(R Z2072 u56 56),(R Z6849 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u128 Z3238 128),Z7590,(R u128 Z3238 128),(R u128 Z3238 128)⟩,(R (R Z4781 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4848 u27 27) u72 72) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z5618,Z992,Z992⟩,⟨Z2206,(R Z6897 u118 118),Z2206,Z2206⟩,⟨Z3390,(R (R Z7735 u30 30) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5000 u27 27) u91 91),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1345,(R Z5740 u124 124),Z1345,Z1345⟩,⟨(R u45 Z2334 45),(R Z7058 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3632⟩,⟨⟨Z477,(R (R Z5145 u78 78) u124 124),Z477,Z477⟩,⟨(R u87 Z1612 87),Z6074,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2576 49),(R (R Z7261 u30 30) u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩,⟨⟨(R u45 Z633 45),(R Z5345 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u45 Z1898 45),(R Z6725 u104 104),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u43 Z3007 43),(R Z7402 u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩,(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4876 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1083 87),(R (R Z5656 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z2232 107),Z6932,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3451,(R (R Z7776 u30 30) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z237 65),Z5028,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1425,(R Z5767 u96 96),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7090 u116 116),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3708⟩,⟨⟨(R Z510 u78 78),(R (R Z5169 u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1742,(R Z6234 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2693 49),(R Z7307 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5379 u84 84) u96 96) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1968,(R Z6768 u16 16),Z1968,Z1968⟩,⟨(R u45 Z3117 45),(R Z7449 u118 118),(R u45 Z3117 45),(R u45 Z3117 45)⟩,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4918 u78 78) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1275 u27 27),(R (R Z5674 u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2251 43),(R Z6966 u116 116),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3495,(R (R (R Z7837 u104 104) u118 118) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z5075 u78 78) u84 84),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1477,Z5801,Z1477,Z1477⟩,⟨(R u49 Z2495 49),(R Z7152 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3765⟩,⟨⟨Z579,(R (R (R Z5196 u27 27) u84 84) u91 91),Z579,Z579⟩,⟨Z1780,Z6406,Z1780,Z1780⟩,⟨(R u49 Z2902 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z5449 u27 27) u86 86) u91 91),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R Z2048 u119 119),(R Z6800 u104 104),(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7491,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,(R (R (R Z4752 u72 72) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4979 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z5696 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R (R Z7004 u30 30) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3559⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5122 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1515,Z5978,Z1515,Z1515⟩,⟨(R u113 Z2521 113),(R Z7181 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3825⟩,⟨⟨Z608,(R Z5268 u96 96),Z608,Z608⟩,⟨Z1856,(R Z6550 u116 116),Z1856,Z1856⟩,⟨Z2968,(R (R (R Z7365 u16 16) u30 30) u116 116),Z2968,Z2968⟩,(R Z4364 u86 86)⟩,⟨⟨Z907,(R (R Z5596 u27 27) u91 91),Z907,Z907⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6853 u30 30) u119 119),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z3293 128),(R (R Z7599 u30 30) u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩,(R (R Z4794 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4858 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5631,Z999,Z999⟩,⟨(R u43 Z2216 43),Z6907,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3395,(R Z7739 u30 30),Z3395,Z3395⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5011,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1349,Z5752,Z1349,Z1349⟩,⟨(R u45 Z2338 45),Z7068,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨Z485,(R (R Z5149 u78 78) u96 96),Z485,Z485⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z6088 u118 118),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u113 Z2617 113),(R Z7293 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3876⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5352 u27 27) u84 84) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u109 Z1925 109),(R Z6732 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7412,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩,(R (R Z4496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4893 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5661 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u107 Z2239 107),(R Z6940 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3456,(R (R (R Z7782 u30 30) u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z249,Z5045,Z249,Z249⟩,⟨Z1429,(R Z5772 u96 96),Z1429,Z1429⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7102 u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3716⟩,⟨⟨(R u43 Z519 43),(R (R Z5175 u78 78) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1756,(R Z6250 u16 16),Z1756,Z1756⟩,⟨(R (R Z2731 u118 118) u119 119),(R Z7313 u16 16),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,(R (R (R Z4004 u27 27) u72 72) u91 91)⟩,⟨⟨Z752,(R (R Z5387 u84 84) u124 124),Z752,Z752⟩,⟨(R Z1991 u104 104),(R (R Z6773 u16 16) u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u109 Z3137 109),(R (R Z7457 u30 30) u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4925 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1286,(R (R Z5681 u27 27) u91 91),Z1286,Z1286⟩,⟨(R u107 Z2272 107),(R Z6988 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3501⟩,⟨⟨(R Z323 u23 23),(R (R Z5079 u78 78) u84 84),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1493,Z5816,Z1493,Z1493⟩,⟨(R u113 Z2506 113),(R (R Z7160 u104 104) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩,⟨⟨(R Z590 u16 16),(R Z5237 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1789 43),Z6422,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2928 113),(R (R Z7349 u16 16) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4215 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5461 u86 86) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2054,(R Z6812 u104 104),Z2054,Z2054⟩,⟨Z3191,(R (R Z7533 u30 30) u104 104),Z3191,Z3191⟩,(R (R Z4759 u72 72) u78 78)⟩⟩,⟨⟨⟨Z139,Z4985,Z139,Z139⟩,⟨Z1327,(R (R Z5701 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u109 Z2322 109),(R Z7017 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3582⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1552,(R Z6008 u104 104),Z1552,Z1552⟩,⟨(R u49 Z2525 49),(R (R Z7185 u16 16) u119 119),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3843⟩,⟨⟨Z612,(R (R Z5274 u96 96) u124 124),Z612,Z612⟩,⟨Z1862,(R (R Z6586 u30 30) u118 118),Z1862,Z1862⟩,⟨Z2982,(R (R Z7377 u16 16) u104 104),Z2982,Z2982⟩,Z4445⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5602,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2155,(R (R Z6869 u104 104) u116 116),Z2155,Z2155⟩,⟨Z3317,(R (R Z7618 u104 104) u116 116),Z3317,Z3317⟩,(R (R Z4828 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4863 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R Z5640 u124 124),Z1009,Z1009⟩,⟨(R u43 Z2222 43),(R Z6919 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3417,(R Z7757 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z206 1),(R Z5015 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,(R Z5756 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2358 109),(R Z7073 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3656⟩,⟨⟨Z499,(R (R (R Z5154 u78 78) u96 96) u124 124),Z499,Z499⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6134 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R Z2650 u56 56),(R (R Z7298 u16 16) u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3880⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R (R Z5360 u27 27) u84 84) u91 91) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1943,(R Z6742 u104 104),Z1943,Z1943⟩,⟨(R Z3075 u64 64),(R Z7418 u116 116),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R (R Z4504 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4905 u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (R Z5665 u27 27) u91 91) u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2243 43),Z6949,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3463,(R (R (R Z7788 u30 30) u116 116) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z263,(R (R Z5063 u78 78) u96 96),Z263,Z263⟩,⟨Z1433,(R Z5778 u96 96),Z1433,Z1433⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7132 u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3756⟩,⟨⟨(R Z533 u27 27),(R (R Z5180 u78 78) u124 124),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1771,(R Z6264 u16 16),Z1771,Z1771⟩,⟨(R Z2755 u56 56),(R (R Z7323 u16 16) u30 30),(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z772,(R Z5417 u84 84),Z772,Z772⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z6777 u16 16),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R u109 Z3145 109),(R (R Z7474 u104 104) u116 116),(R u109 Z3145 109),(R u109 Z3145 109)⟩,Z4732⟩⟩,⟨⟨⟨Z88,(R (R Z4937 u84 84) u86 86),Z88,Z88⟩,⟨Z1305,(R (R Z5686 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u45 Z2299 45),Z6994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3519⟩,⟨⟨(R u87 Z346 87),(R (R Z5083 u78 78) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1498,(R Z5840 u124 124),Z1498,Z1498⟩,⟨(R u113 Z2510 113),(R (R Z7167 u118 118) u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3800⟩,⟨⟨Z596,(R (R Z5252 u27 27) u91 91),Z596,Z596⟩,⟨(R u107 Z1819 107),(R Z6436 u118 118),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2946,(R Z7354 u16 16),Z2946,Z2946⟩,(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5587 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2062,(R Z6842 u104 104),Z2062,Z2062⟩,⟨(R Z3232 u64 64),(R (R Z7552 u104 104) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4766 u72 72) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z4991 u27 27) u91 91),Z158,Z158⟩,⟨Z1337,(R Z5711 u96 96),Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R (R Z7027 u116 116) u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3613⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z6044,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2529 49),(R Z7198 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩,⟨⟨Z616,(R Z5289 u124 124),Z616,Z616⟩,⟨(R (R Z1884 u104 104) u116 116),Z6646,(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨(R Z2993 u124 124),(R (R (R Z7385 u16 16) u104 104) u119 119),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R (R Z4476 u27 27) u91 91) u96 96)⟩,⟨⟨Z936,Z5607,Z936,Z936⟩,⟨Z2178,(R (R Z6875 u116 116) u119 119),Z2178,Z2178⟩,⟨Z3324,(R Z7688 u30 30),Z3324,Z3324⟩,(R (R (R (R Z4839 u27 27) u72 72) u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4844 u27 27) u72 72) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z5614 u96 96) u124 124),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2203,(R Z6892 u30 30),Z2203,Z2203⟩,⟨Z3357,(R Z7728 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z163,(R (R Z4996 u27 27) u91 91),Z163,Z163⟩,⟨Z1342,Z5730,Z1342,Z1342⟩,⟨(R u45 Z2331 45),(R Z7053 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3618⟩,⟨⟨Z471,(R Z5139 u78 78),Z471,Z471⟩,⟨Z1576,(R Z6065 u30 30),Z1576,Z1576⟩,⟨(R u113 Z2557 113),(R Z7248 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3863⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1889 u104 104) u116 116),Z6718,(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨Z2999,(R (R Z7395 u16 16) u119 119),Z2999,Z2999⟩,(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4870 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1067,Z1067⟩,⟨(R u107 Z2228 107),(R (R Z6927 u16 16) u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3434,(R (R Z7772 u30 30) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z231 65),Z5021,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1359,(R Z5763 u96 96),Z1359,Z1359⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7080,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3684⟩,⟨⟨(R Z507 u78 78),(R Z5163 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6206,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7303 u16 16) u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5375 u84 84) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1962,(R Z6758 u104 104),Z1962,Z1962⟩,⟨(R u45 Z3111 45),(R Z7444 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩,(R (R Z4512 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4913 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1188 87),(R (R (R Z5671 u27 27) u91 91) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2248 43),Z6961,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3489,(R Z7821 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z5070 u78 78) u124 124),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),Z5790,(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z7141 u30 30) u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩,⟨⟨(R u107 Z556 107),(R (R Z5190 u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1777,(R Z6336 u118 118),Z1777,Z1777⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7329 u16 16) u119 119),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨Z810,(R (R (R Z5446 u27 27) u86 86) u91 91),Z810,Z810⟩,⟨(R Z2044 u104 104),(R Z6789 u118 118),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z3158,(R (R Z7480 u116 116) u119 119),Z3158,Z3158⟩,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4946 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R (R Z5692 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u45 Z2310 45),(R Z7001 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3553⟩,⟨⟨Z366,(R (R Z5095 u78 78) u86 86),Z366,Z366⟩,⟨Z1510,Z5862,Z1510,Z1510⟩,⟨(R u113 Z2516 113),(R Z7177 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3817⟩,⟨⟨Z604,(R Z5258 u96 96),Z604,Z604⟩,⟨Z1849,(R Z6518 u118 118),Z1849,Z1849⟩,⟨Z2960,(R (R Z7362 u16 16) u30 30),Z2960,Z2960⟩,(R (R (R Z4322 u27 27) u86 86) u91 91)⟩,⟨⟨Z895,(R (R Z5592 u27 27) u91 91),Z895,Z895⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6850 u30 30) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3241 128),(R Z7592 u116 116),(R u128 Z3241 128),(R u128 Z3241 128)⟩,(R (R (R (R Z4787 u27 27) u72 72) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4849 u72 72) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z993,Z5619,Z993,Z993⟩,⟨(R u43 Z2212 43),(R Z6898 u119 119),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3392,(R (R Z7736 u30 30) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z5001 u27 27) u91 91),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1346,Z5741,Z1346,Z1346⟩,⟨(R u45 Z2335 45),(R (R Z7059 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3633⟩,⟨⟨Z478,(R Z5146 u78 78),Z478,Z478⟩,⟨(R u87 Z1613 87),(R Z6078 u104 104),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2579 49),(R Z7263 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩,⟨⟨(R u45 Z634 45),(R Z5346 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u45 Z1899 45),(R Z6726 u116 116),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u43 Z3016 43),(R Z7405 u104 104),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R (R Z4493 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4878 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1093 u86 86),(R (R Z5657 u27 27) u91 91),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z2233 107),Z6935,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3452,(R (R Z7777 u30 30) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z239 65),Z5030,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1426,(R Z5768 u96 96),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7097,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3710⟩,⟨⟨(R Z511 u78 78),(R Z5170 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1752,(R Z6236 u16 16),Z1752,Z1752⟩,⟨(R u49 Z2694 49),(R Z7309 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z5380 u84 84) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1976,(R Z6769 u16 16),Z1976,Z1976⟩,⟨(R u45 Z3119 45),(R Z7453 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩,(R Z4586 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4919 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1276 u27 27),(R (R Z5675 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2252 43),(R Z6968 u119 119),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3496,(R (R Z7840 u104 104) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z300,(R (R (R (R Z5076 u27 27) u78 78) u84 84) u91 91),Z300,Z300⟩,⟨(R Z1489 u30 30),Z5802,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2496 49),(R Z7155 u119 119),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3767⟩,⟨⟨(R Z586 u16 16),(R (R Z5198 u84 84) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,Z6410,Z1781,Z1781⟩,⟨Z2916,(R Z7346 u16 16),Z2916,Z2916⟩,(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R (R (R Z5451 u27 27) u86 86) u91 91) u124 124),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z2050,(R Z6803 u119 119),Z2050,Z2050⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7492 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4980,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R (R Z5697 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z7005 u30 30) u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3560⟩,⟨⟨Z406,(R (R Z5124 u78 78) u124 124),Z406,Z406⟩,⟨Z1516,Z5990,Z1516,Z1516⟩,⟨Z2522,(R (R Z7182 u16 16) u104 104),Z2522,Z2522⟩,Z3830⟩,⟨⟨Z609,(R Z5269 u96 96),Z609,Z609⟩,⟨Z1858,(R Z6554 u118 118),Z1858,Z1858⟩,⟨Z2970,(R (R (R Z7366 u16 16) u30 30) u118 118),Z2970,Z2970⟩,(R (R Z4422 u27 27) u91 91)⟩,⟨⟨Z908,(R (R Z5597 u27 27) u91 91),Z908,Z908⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6854 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7600 u30 30) u116 116),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩,(R (R (R (R Z4801 u27 27) u72 72) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4859 u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z5636,Z1003,Z1003⟩,⟨(R u43 Z2217 43),(R Z6908 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3399,(R Z7749 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z194,(R Z5012 u96 96),Z194,Z194⟩,⟨Z1350,(R Z5753 u96 96),Z1350,Z1350⟩,⟨(R u45 Z2339 45),Z7069,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3641⟩,⟨⟨Z488,(R (R Z5150 u78 78) u96 96),Z488,Z488⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6094,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7294 u16 16),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3877⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z5353 u27 27) u84 84) u91 91) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u109 Z1930 109),Z6733,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z3067,Z7413,Z3067,Z3067⟩,(R (R (R Z4501 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4901 u72 72) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5662 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u107 Z2240 107),(R Z6941 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3458,(R (R (R Z7783 u30 30) u104 104) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z258,Z5056,Z258,Z258⟩,⟨Z1430,(R Z5773 u96 96),Z1430,Z1430⟩,⟨Z2435,(R Z7104 u119 119),Z2435,Z2435⟩,Z3719⟩,⟨⟨(R u43 Z521 43),(R Z5176 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1768,(R (R Z6257 u16 16) u30 30),Z1768,Z1768⟩,⟨Z2743,(R Z7318 u16 16),Z2743,Z2743⟩,(R (R Z4010 u72 72) u96 96)⟩,⟨⟨Z753,(R Z5389 u84 84),Z753,Z753⟩,⟨(R (R Z1992 u104 104) u118 118),(R (R Z6774 u16 16) u116 116),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u109 Z3139 109),(R (R Z7458 u30 30) u119 119),(R u109 Z3139 109),(R u109 Z3139 109)⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4926,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1301 u91 91),(R (R Z5682 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2273 107),Z6990,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3503⟩,⟨⟨(R u87 Z340 87),(R (R Z5080 u78 78) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1494,(R Z5825 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2507 113),(R Z7161 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3793⟩,⟨⟨(R Z591 u16 16),Z5246,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6426 u104 104),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2934 113),(R (R Z7350 u16 16) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4244 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5475 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2056,(R Z6833 u104 104),Z2056,Z2056⟩,⟨(R u128 Z3197 128),(R (R Z7534 u30 30) u116 116),(R u128 Z3197 128),(R u128 Z3197 128)⟩,(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4988 u124 124),Z141,Z141⟩,⟨Z1334,(R (R (R Z5705 u27 27) u91 91) u124 124),Z1334,Z1334⟩,⟨(R u109 Z2323 109),(R (R Z7022 u104 104) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),Z6034,(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2526 49),(R Z7186 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3847⟩,⟨⟨Z613,(R Z5275 u96 96),Z613,Z613⟩,⟨Z1863,(R Z6594 u30 30),Z1863,Z1863⟩,⟨Z2990,(R (R Z7378 u16 16) u116 116),Z2990,Z2990⟩,(R (R Z4470 u27 27) u91 91)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5603,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2175,(R (R Z6870 u104 104) u118 118),Z2175,Z2175⟩,⟨Z3318,(R (R Z7620 u104 104) u119 119),Z3318,Z3318⟩,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4865 u72 72) u96 96) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5642,Z1042,Z1042⟩,⟨(R u43 Z2223 43),(R Z6922 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3418,(R (R Z7759 u116 116) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z221 65),(R Z5016 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,(R (R Z5758 u96 96) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2360 109),(R Z7076 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩,⟨⟨Z500,(R (R Z5155 u78 78) u96 96),Z500,Z500⟩,⟨Z1678,(R Z6170 u16 16),Z1678,Z1678⟩,⟨(R Z2651 u56 56),(R Z7299 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3881⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5361 u27 27) u84 84) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1953,(R Z6743 u116 116),Z1953,Z1953⟩,⟨(R Z3077 u64 64),(R Z7420 u119 119),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4505 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4908 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (R Z5666 u27 27) u91 91) u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2244 43),(R Z6950 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3464,(R (R (R Z7791 u30 30) u118 118) u119 119),Z3464,Z3464⟩⟩,⟨⟨Z267,(R Z5064 u78 78),Z267,Z267⟩,⟨(R Z1437 u27 27),(R (R Z5780 u96 96) u124 124),(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7137 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3758⟩,⟨⟨(R u107 Z542 107),(R Z5181 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1772,(R (R Z6278 u16 16) u118 118),Z1772,Z1772⟩,⟨(R Z2757 u56 56),(R Z7325 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4104⟩,⟨⟨Z773,(R (R (R Z5431 u27 27) u86 86) u91 91),Z773,Z773⟩,⟨Z2006,Z6780,Z2006,Z2006⟩,⟨(R u109 Z3147 109),(R (R Z7475 u104 104) u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩,(R (R Z4733 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4939 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1306 u91 91),(R (R Z5687 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2300 45),(R Z6996 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3521⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5085 u78 78) u84 84) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1499,Z5842,Z1499,Z1499⟩,⟨(R u113 Z2511 113),(R Z7170 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3810⟩,⟨⟨Z597,(R (R Z5253 u27 27) u91 91),Z597,Z597⟩,⟨(R u107 Z1827 107),(R Z6438 u119 119),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2947,(R Z7355 u16 16),Z2947,Z2947⟩,(R (R Z4275 u84 84) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5588 u27 27) u91 91) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2064,(R Z6843 u116 116),Z2064,Z2064⟩,⟨(R Z3234 u64 64),(R (R Z7558 u116 116) u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4767 u72 72) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4992 u27 27) u91 91) u96 96),Z159,Z159⟩,⟨Z1338,(R (R Z5714 u96 96) u124 124),Z1338,Z1338⟩,⟨(R u109 Z2327 109),(R (R Z7031 u118 118) u119 119),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3614⟩,⟨⟨Z455,(R (R (R Z5133 u27 27) u78 78) u91 91),Z455,Z455⟩,⟨(R (R Z1570 u78 78) u86 86),Z6050,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u49 Z2530 49),Z7217,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3859⟩,⟨⟨Z617,(R Z5295 u124 124),Z617,Z617⟩,⟨(R Z1885 u104 104),(R (R Z6658 u104 104) u118 118),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2994 u124 124),(R (R Z7386 u16 16) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4478 u27 27) u91 91)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5608 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2196,Z6886,Z2196,Z2196⟩,⟨Z3325,(R Z7693 u118 118),Z3325,Z3325⟩,(R (R (R Z4840 u27 27) u72 72) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4846 u27 27) u72 72) u91 91) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z5615 u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2204,(R Z6895 u104 104),Z2204,Z2204⟩,⟨Z3359,(R Z7733 u30 30),Z3359,Z3359⟩⟩,⟨⟨Z164,(R (R Z4997 u27 27) u91 91),Z164,Z164⟩,⟨Z1343,(R Z5735 u124 124),Z1343,Z1343⟩,⟨(R u45 Z2332 45),(R Z7055 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3619⟩,⟨⟨Z472,(R Z5140 u78 78),Z472,Z472⟩,⟨Z1582,(R Z6066 u30 30),Z1582,Z1582⟩,⟨(R u113 Z2558 113),(R Z7253 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3864⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5324 u84 84) u86 86) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1890,Z6721,Z1890,Z1890⟩,⟨(R u43 Z3002 43),Z7398,(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R (R Z4489 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4873 u72 72) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1068 u23 23),(R (R Z5654 u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z2229 107),(R (R Z6928 u16 16) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3436,(R (R Z7773 u30 30) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z232 65),Z5023,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R (R Z5765 u96 96) u124 124),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7086 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3691⟩,⟨⟨(R Z508 u78 78),(R Z5164 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6214 u116 116),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2687 49),(R (R Z7304 u16 16) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,(R (R Z3926 u27 27) u91 91)⟩,⟨⟨Z724,(R (R Z5376 u84 84) u96 96),Z724,Z724⟩,⟨Z1965,(R Z6764 u16 16),Z1965,Z1965⟩,⟨(R u45 Z3113 45),(R Z7447 u104 104),(R u45 Z3113 45),(R u45 Z3113 45)⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4914 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u87 Z1200 87) u119 119),(R (R Z5672 u27 27) u91 91),(R (R u87 Z1200 87) u119 119),(R (R u87 Z1200 87) u119 119)⟩,⟨(R u43 Z2249 43),(R Z6962 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3491,(R (R (R Z7833 u104 104) u116 116) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z5071 u78 78),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5793 u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2491 49),(R (R Z7142 u30 30) u119 119),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3763⟩,⟨⟨Z565,(R (R Z5191 u78 78) u124 124),Z565,Z565⟩,⟨Z1778,Z6350,Z1778,Z1778⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7330 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z5447 u27 27) u86 86) u91 91),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R (R Z2046 u104 104) u119 119),(R Z6790 u119 119),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨Z3163,(R (R Z7483 u118 118) u119 119),Z3163,Z3163⟩,(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4954 u27 27) u86 86) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,(R (R Z5693 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u45 Z2311 45),(R Z7002 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3555⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5115 u27 27) u78 78) u91 91),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1513,Z5953,Z1513,Z1513⟩,⟨(R u113 Z2518 113),(R Z7178 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3818⟩,⟨⟨Z605,Z5266,Z605,Z605⟩,⟨Z1850,(R Z6534 u30 30),Z1850,Z1850⟩,⟨Z2962,(R (R Z7363 u16 16) u30 30),Z2962,Z2962⟩,(R (R (R Z4324 u27 27) u86 86) u91 91)⟩,⟨⟨Z905,(R (R Z5593 u27 27) u91 91),Z905,Z905⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6851 u30 30) u116 116),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3263 u119 119),(R Z7593 u118 118),(R Z3263 u119 119),(R Z3263 u119 119)⟩,(R (R (R Z4789 u72 72) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4852 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5624,Z997,Z997⟩,⟨(R u43 Z2213 43),(R Z6901 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3393,(R (R Z7737 u30 30) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5002 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨(R u45 Z2336 45),(R (R Z7063 u16 16) u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩,⟨⟨Z483,(R Z5147 u78 78),Z483,Z483⟩,⟨Z1614,(R Z6085 u118 118),Z1614,Z1614⟩,⟨(R u49 Z2588 49),(R (R Z7278 u104 104) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3874⟩,⟨⟨(R u109 Z657 109),(R (R Z5349 u84 84) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1918 109),(R Z6727 u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z3037 107),(R Z7407 u118 118),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4494 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R (R Z4880 u72 72) u124 124),Z35,Z35⟩,⟨Z1101,(R (R Z5658 u27 27) u91 91),Z1101,Z1101⟩,⟨(R u107 Z2234 107),Z6936,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3454,(R (R Z7778 u30 30) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z244,Z5041,Z244,Z244⟩,⟨Z1427,(R Z5769 u96 96),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7098 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3713⟩,⟨⟨Z512,(R Z5171 u78 78),Z512,Z512⟩,⟨Z1754,(R Z6242 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2725 113),(R Z7310 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R Z748 u16 16),(R (R Z5381 u84 84) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1987,(R (R Z6770 u16 16) u30 30),Z1987,Z1987⟩,⟨(R u45 Z3121 45),(R (R Z7455 u30 30) u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4920 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1278 u27 27),(R (R Z5678 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2269 107),Z6982,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3498,(R (R (R Z7843 u116 116) u118 118) u119 119),Z3498,Z3498⟩⟩,⟨⟨Z304,(R (R Z5077 u78 78) u84 84),Z304,Z304⟩,⟨(R Z1490 u30 30),Z5806,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2499 49),(R (R Z7158 u104 104) u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3769⟩,⟨⟨(R Z587 u16 16),(R (R Z5235 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1782,(R Z6414 u30 30),Z1782,Z1782⟩,⟨(R u113 Z2921 113),(R (R Z7347 u16 16) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4213 u96 96)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z5452 u27 27) u86 86) u91 91),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z2051,Z6808,Z2051,Z2051⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7522 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,(R (R Z4757 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4981 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,(R (R (R Z5699 u27 27) u91 91) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R (R Z7006 u30 30) u119 119),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3561⟩,⟨⟨(R u1 Z408 1),(R Z5126 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1517,(R Z5994 u30 30),Z1517,Z1517⟩,⟨(R u49 Z2523 49),(R (R Z7183 u16 16) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3837⟩,⟨⟨Z610,(R Z5270 u96 96),Z610,Z610⟩,⟨Z1859,(R Z6574 u30 30),Z1859,Z1859⟩,⟨Z2971,(R (R (R Z7367 u16 16) u30 30) u119 119),Z2971,Z2971⟩,(R (R Z4424 u27 27) u91 91)⟩,⟨⟨Z929,Z5600,Z929,Z929⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6857 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7601 u30 30) u118 118),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩,(R (R (R Z4826 u27 27) u72 72) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4860 u72 72) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z5637,Z1004,Z1004⟩,⟨(R u43 Z2218 43),(R Z6917 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3412,(R (R Z7754 u104 104) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z195 1),(R Z5013 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1351,(R Z5754 u96 96),Z1351,Z1351⟩,⟨(R u109 Z2356 109),Z7071,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3653⟩,⟨⟨Z489,(R (R Z5151 u78 78) u96 96),Z489,Z489⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z6110,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2648,(R Z7296 u16 16),Z2648,Z2648⟩,Z3878⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5356 u27 27) u84 84) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u109 Z1931 109),Z6734,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z3073 u64 64),(R Z7414 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R (R Z4502 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4903 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R (R Z5663 u27 27) u91 91) u96 96),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨(R u107 Z2241 107),(R Z6943 u119 119),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3460,(R (R Z7785 u30 30) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z261,(R (R Z5057 u78 78) u84 84),Z261,Z261⟩,⟨Z1431,(R (R Z5776 u96 96) u124 124),Z1431,Z1431⟩,⟨(R Z2457 u16 16),(R Z7128 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3733⟩,⟨⟨(R u43 Z525 43),(R Z5177 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1769,(R (R Z6258 u16 16) u30 30),Z1769,Z1769⟩,⟨Z2751,(R Z7321 u16 16),Z2751,Z2751⟩,(R (R Z4040 u72 72) u124 124)⟩,⟨⟨Z756,(R (R Z5394 u84 84) u124 124),Z756,Z756⟩,⟨(R (R Z1993 u104 104) u118 118),(R (R Z6775 u16 16) u118 118),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u109 Z3141 109),(R Z7459 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4927 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1302 u91 91),(R (R (R Z5684 u27 27) u91 91) u124 124),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2275 107),(R Z6992 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3506⟩,⟨⟨(R u87 Z343 87),(R (R Z5081 u78 78) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1496,Z5837,Z1496,Z1496⟩,⟨(R u113 Z2508 113),(R (R Z7163 u116 116) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3794⟩,⟨⟨Z592,(R (R Z5247 u27 27) u91 91),Z592,Z592⟩,⟨(R u107 Z1815 107),(R Z6430 u116 116),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2937 113),(R Z7351 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4263 u84 84)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5482 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2058,(R Z6839 u30 30),Z2058,Z2058⟩,⟨(R Z3209 u118 118),(R (R Z7535 u30 30) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩,(R (R Z4763 u72 72) u78 78)⟩⟩,⟨⟨⟨Z146,Z4989,Z146,Z146⟩,⟨Z1335,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2324 109),(R (R Z7023 u104 104) u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1567 u86 86) u96 96),(R Z6037 u16 16),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u49 Z2527 49),(R Z7193 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3848⟩,⟨⟨Z614,(R Z5276 u96 96),Z614,Z614⟩,⟨Z1867,(R Z6630 u104 104),Z1867,Z1867⟩,⟨Z2991,(R (R Z7379 u16 16) u118 118),Z2991,Z2991⟩,(R (R Z4472 u27 27) u91 91)⟩,⟨⟨(R Z933 u84 84),(R Z5605 u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2176,(R (R Z6871 u104 104) u119 119),Z2176,Z2176⟩,⟨Z3319,(R (R Z7624 u116 116) u119 119),Z3319,Z3319⟩,(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4866 u72 72) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1063 u23 23),Z5645,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z2224 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3424,(R (R Z7760 u116 116) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5018 u96 96) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R Z5759 u96 96),Z1355,Z1355⟩,⟨(R u109 Z2361 109),(R Z7077 u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3675⟩,⟨⟨Z501,(R (R Z5156 u78 78) u96 96),Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6182,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2652,(R Z7300 u16 16),Z2652,Z2652⟩,Z3882⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5362 u27 27) u84 84) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1955,(R Z6745 u119 119),Z1955,Z1955⟩,⟨(R Z3078 u64 64),(R Z7435 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5667 u27 27) u91 91) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2245 43),(R Z6953 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3465,(R (R Z7792 u30 30) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z269,(R Z5065 u78 78),Z269,Z269⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R Z5786 u96 96) u124 124),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u128 Z2477 128),(R Z7138 u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3759⟩,⟨⟨(R u107 Z545 107),(R Z5182 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1774,Z6298,Z1774,Z1774⟩,⟨Z2759,(R (R Z7326 u16 16) u104 104),Z2759,Z2759⟩,(R Z4112 u124 124)⟩,⟨⟨Z774,(R (R (R Z5443 u27 27) u86 86) u91 91),Z774,Z774⟩,⟨Z2017,Z6783,Z2017,Z2017⟩,⟨(R u109 Z3150 109),(R (R Z7476 u104 104) u119 119),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4940 u27 27) u84 84) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R (R Z5688 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u45 Z2301 45),(R Z6997 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3522⟩,⟨⟨Z354,(R (R Z5086 u78 78) u84 84),Z354,Z354⟩,⟨Z1500,(R Z5844 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z7173 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3811⟩,⟨⟨Z599,(R (R (R Z5255 u27 27) u91 91) u124 124),Z599,Z599⟩,⟨(R u107 Z1828 107),Z6442,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2957,(R (R Z7357 u16 16) u116 116),Z2957,Z2957⟩,(R Z4284 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5589 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2067,(R Z6844 u118 118),Z2067,Z2067⟩,⟨(R Z3235 u64 64),(R Z7584 u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R (R Z4772 u27 27) u72 72) u91 91)⟩⟩,⟨⟨⟨Z160,(R (R Z4993 u27 27) u91 91),Z160,Z160⟩,⟨Z1339,(R Z5715 u96 96),Z1339,Z1339⟩,⟨(R u109 Z2328 109),(R Z7037 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3615⟩,⟨⟨Z459,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z459,Z459⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z6052,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2531 49),(R Z7218 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3860⟩,⟨⟨Z618,(R Z5300 u124 124),Z618,Z618⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z6694 u118 118),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨(R Z2995 u124 124),(R (R (R Z7388 u16 16) u116 116) u118 118),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4480 u27 27) u91 91)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5609 u96 96),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2200,Z6887,Z2200,Z2200⟩,⟨Z3326,(R (R Z7699 u30 30) u104 104),Z3326,Z3326⟩,(R (R (R Z4841 u27 27) u72 72) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23621 ok23621)
