import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 8707908134668730171440) (lf 57349)) (node (lf 999886538786652302) (lf 7822176175558769311768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1531963) (lf 950340894631034892) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 7674584201973245181964) (lf 614427) (lf 614427))) (node (node (lf 110511187370119) (lf 3375433) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 95668115193886) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953452704) (lf 129757338665068) (lf 12953452704) (lf 12953452704)) (node (lf 1990851) (lf 882783596854083598) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 10939990040) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 139649252048936) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 1071979318672736304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893005) (lf 936842191719497770) (lf 893005) (lf 893005))) (node (node (lf 954862087250813074) (lf 927820693310242832) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133603213631667) (lf 112162668904506) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322190992) (lf 8781388844198808289288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023667) (lf 1098968476816998436) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597579) (lf 3490079) (lf 127550328635448) (lf 1597579)) (node (lf 1008911880453030032) (lf 112160387203096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1126002723126591642) (lf 950367282910494732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 8781415867995595816972) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3473749) (lf 1006739467) (lf 1006739467)) (node (lf 128104984289447) (lf 102265185058846) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 1044957720103157796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 738671706507608084) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 11275624488) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524510351) (lf 9371810776238875213870) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 129756532932668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407143362735) (lf 129753110380600) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12282159239) (lf 6862972500923845558288) (lf 12282159239) (lf 12282159239)) (node (lf 33538930286629) (lf 9371900858127027437632) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406084) (lf 74770817679368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16376463576) (lf 91263626346534) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 1044949469739221052) (lf 13221568645)) (node (lf 1026913085091496068) (lf 12080021532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 116008006680590) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 1044912086343712780) (lf 1040479) (lf 1040479))) (node (node (lf 81000833945388945089052676) (lf 3260777) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022219) (lf 139648580960286) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135164195684672269221896) (lf 950356289807319082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 9002812830075578630164) (lf 16577847527) (lf 16577847527))) (node (node (lf 114909770817677) (lf 12482797626) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 1071986467847127148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909361) (lf 747687702123823140) (lf 909361) (lf 909361))) (node (node (lf 972865490711134344) (lf 7600923328666862616592) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 134152566751396) (lf 116561923440716) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728711) (lf 8707908112678497615880) (lf 1728711) (lf 1728711)) (node (lf 140204511772894) (lf 8707664936990316838954) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 17046683676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 116009618112550) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 87970460172302) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3383707) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094042149) (lf 102265856147496) (lf 4094042149) (lf 4094042149)) (node (lf 1663051) (lf 1071972721200316458) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 765702107344224292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509587) (lf 13691805772) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995961000) (lf 9371810780636921724982) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510223433) (lf 7674512142180183867400) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 801730897652367396) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606868) (lf 9371873810140984098832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107986125593821334) (lf 950349690455752712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 765699906978791436) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 8781713122063677227050) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 97860561862706) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 95667712540696) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576115755) (lf 1004392886252634124) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 747674507984289804) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3539273) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 7600869293167915466782) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 134155385176180) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1071934784022216718) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 107214866432028) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 7084369475098456277038) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 14160461880) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906717900) (lf 96767761121328) (lf 15906717900) (lf 15906717900))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1237015) (lf 1237015)) (node (lf 8929061901273685835922) (lf 8265096210403906191418) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 7674593206973476683784) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 8781587017975575740452) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1044949469739221048) (lf 1089541)) (node (lf 417827) (lf 9371900836136794882072) (lf 417827) (lf 417827)) (node (lf 4094124085) (lf 1062972117002059788) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 7231916387398939181068) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403029131) (lf 3359067) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 1071979317867429924) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015053) (lf 11678277678) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 113261375242286) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 134154579509308) (lf 61028331806735) (lf 61028331806735)) (node (lf 1076488969238724782) (lf 114359947362364) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10330428896601853558792) (lf 95667175669776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325255864357) (lf 7600977402648716738632) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 74770951929864) (lf 729159) (lf 729159)) (node (lf 17114816747) (lf 1071947978161750054) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 1071984262045827132) (lf 11074183301)) (node (lf 30239724216359) (lf 12214255644) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 1044957718626762766) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 1062926485121646604) (lf 2089183) (lf 2089183))) (node (node (lf 918813498284261508) (lf 3441009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1053944578863022218) (lf 95668786282536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035271) (lf 122606955462698) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 882786895388966932) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 954870336271843392) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288670225) (lf 123157382692916) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412365) (lf 6051162634893771505672) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726385) (lf 6567806592340562624548) (lf 7315726385) (lf 7315726385))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 3959660571) (lf 3959660571)) (node (lf 34638441930803) (lf 9371900865823608832078) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023647) (lf 8707502790911056789516) (lf 2023647) (lf 2023647)) (node (lf 1040481) (lf 882798990016872490) (lf 1040481) (lf 1040481)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 6862945487022662680606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 116010289201200) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 8707601871202370748430) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 107212047613968) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315365937) (lf 8265006128515753967656) (lf 7315365937) (lf 7315365937)) (node (lf 13893197963) (lf 116010288349232) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 882795697656070180) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995911824) (lf 113261912113206) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912858317001) (lf 765699906710355976) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 90163980468260) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 139647641436176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772813337) (lf 1004396184519131144) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272265) (lf 87970325954572) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 96761184485424) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 97860696113202) (lf 1335429)) (node (lf 123705863905425) (lf 100065759117336) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178124558541550600218) (lf 950356287794053132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827027) (lf 6567806579146423091212) (lf 1827027) (lf 1827027))) (node (node (lf 110512261243017) (lf 3359055) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 7084369466302363254814) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 1004399484933111844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 8781695092272004923406) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 1335324) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810447) (lf 7379535394676855488558) (lf 61026049810447) (lf 61026049810447)) (node (lf 121510062301325) (lf 129756532932664) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1062946279820984368) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893331) (lf 7084306408210998558736) (lf 10268893331) (lf 10268893331)) (node (lf 31339638579221) (lf 139650460008506) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 765686707470549000) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8707628905994274553894) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 127550328651836) (lf 4630585349)) (node (lf 1466531) (lf 10603446300) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 122606285078542) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 801717703512834060) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 112160789856286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503843527) (lf 1004399485067329574) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 765693304540315668) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059465) (lf 13087703092) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 123156980039726) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 130856849883198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 129753110380606) (lf 7449976937) (lf 7449976937))) (node (node (lf 10330573028832560971784) (lf 7084369458605781860368) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 64325524299797) (lf 8265069196502723313736) (lf 64325524299797) (lf 64325524299797)) (node (lf 581655) (lf 1071931485487333384) (lf 581655) (lf 581655)) (node (lf 1144052310303654074) (lf 792726996664057898) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 1071986461069115454) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 13422362652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576082975) (lf 122606285127700) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890896033) (lf 8781587004781436207116) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112159850864772) (lf 3228021) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288686605) (lf 7600869298665473605672) (lf 3288686605) (lf 3288686605)) (node (lf 128107668971721) (lf 122606955511850) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282128667113555558440) (lf 1071938082557100052) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 918844286085726280) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 7822257256844736544822) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 8781280757807751200776) (lf 44535523123217) (lf 44535523123217)) (node (lf 860241) (lf 7674611236765148987428) (lf 860241) (lf 860241))) (node (node (lf 12550660251) (lf 109960827043856) (lf 12550660251) (lf 12550660251)) (node (lf 34638307680295) (lf 123159530176596) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 6272559594774731063308) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 1071950177185005610) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 3506497) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575929) (lf 14966587452) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 765690006005432334) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955787) (lf 10939924496) (lf 113810124955787) (lf 113810124955787)) (node (lf 7315169293) (lf 7600959370658021179432) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162629) (lf 122607358165040) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 91270203015206) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 1144037463741677664) (lf 117108257235091) (lf 117108257235091)) (node (lf 92484965266054652776169490) (lf 9371954895824997842998) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858284177) (lf 1071944681372106760) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662549) (lf 1071946878650089508) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 918817891967795224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 122604673794056) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 1071944681640542220) (lf 14564270233) (lf 14564270233)) (node (lf 3211535) (lf 1062946276330930224) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1098976173398392882) (lf 1335431)) (node (lf 1008894837821472912) (lf 9371810764144247308312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 137451504287914) (lf 122604942196748) (lf 137451504287914) (lf 137451504287914)) (node (lf 1728715) (lf 7231889365801174908940) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793297612932) (lf 3539279) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 9371765731446508404766) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 116009483092004) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 87970862792724) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 44531361882121) (lf 44531361882121)) (node (lf 61027123585039) (lf 8264979110216524578862) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629901) (lf 116012436029500) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773485263) (lf 1062947379332612146) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 8264898028930557345808) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299827) (lf 113262583201856) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 7674638242969750470664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16510779624) (lf 91263492096038) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 936856480001851452) (lf 4630814725)) (node (lf 125906229469349) (lf 1144006672784883740) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244527) (lf 950352989393338382) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 1071933684510556172) (lf 14832804045) (lf 14832804045))) (node (node (lf 1946296333) (lf 3539297) (lf 1946296333) (lf 1946296333)) (node (lf 3959808043) (lf 116558836432926) (lf 3959808043) (lf 3959808043)) (node (lf 44535120437257) (lf 122606687076390) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8707655917696434176020) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417976457) (lf 1144021519950659638) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071952929991475342) (lf 7600878312461798129716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532684431) (lf 1062972121565462608) (lf 131405532684431) (lf 131405532684431)) (node (lf 909417) (lf 1062977066146562152) (lf 909417) (lf 909417))) (node (node (lf 119307817394313) (lf 7084387473004291375120) (lf 119307817394313) (lf 119307817394313)) (node (lf 134702322573477) (lf 123158724870216) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827033) (lf 8560226073697495678984) (lf 1827033) (lf 1827033)) (node (lf 8523735103) (lf 8707655929791062081578) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 8781695128555888640080) (lf 11208302727)) (node (lf 127005338443943) (lf 13825064988) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216672815) (lf 1062965520469164052) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764448) (lf 9003074034455920082956) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315218469) (lf 7600878305864728363048) (lf 7315218469) (lf 7315218469)) (node (lf 8560226109437932765320) (lf 1044951123436044330) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 8707800032884510294036) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 7600923349557583544374) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436448841) (lf 8707502788712033533960) (lf 5436448841) (lf 5436448841)) (node (lf 13577299093589848621104) (lf 792723698397610020) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 15944730714125) (lf 112159850332176) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 1004379691844468744) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 8707529812508821061644) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209028) (lf 3227973) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 6862972508620426952734) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581232) (lf 116012436684880) (lf 1581232) (lf 1581232)) (node (lf 1892515) (lf 792711603769704462) (lf 1892515) (lf 1892515))) (node (node (lf 113811198697607) (lf 878307490654584856) (lf 113811198697607) (lf 113811198697607)) (node (lf 26941189349391) (lf 112161460944936) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 1044957720908464176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 93469226237994) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 7526956208386795044880) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617462112403) (lf 105565599039546) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085556881) (lf 738665109706276872) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443416757) (lf 936838887815741476) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191075032088930599054) (lf 7084261376612771282968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511056563710617616424) (lf 1004417075240370184) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761883) (lf 6567779557548658819084) (lf 761883) (lf 761883)) (node (lf 3408145) (lf 8707746005082144538672) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 8781695110963702595632) (lf 155653)) (node (lf 88521357598865) (lf 92369177608216) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638710399027) (lf 116009215295500) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007643) (lf 8560027917512914272268) (lf 1007643) (lf 1007643))) (node (node (lf 110512261111943) (lf 3408201) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339370061861) (lf 9371729702649489375262) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 130852622024787) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 936826793187835918) (lf 1597603) (lf 1597603))) (node (node (lf 7600842271574581174410) (lf 13087473688) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123601455) (lf 6715425586424339398702) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724082885) (lf 1098994319367241776) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233612) (lf 1044928582776586282) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230218758660702340) (lf 9663905808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929061901273753084066) (lf 8265069188806141919290) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322158224) (lf 6272640657369000624136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089207) (lf 1062939679261179940) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335443) (lf 3522847) (lf 129749620326456) (lf 1335443)) (node (lf 303139) (lf 7822347312344609701912) (lf 303139) (lf 303139)) (node (lf 35738222026805) (lf 950373879980359692) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056347) (lf 792710503989641228) (lf 2056347) (lf 2056347))) (node (node (lf 2885787659) (lf 3539285) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 9371783745845017919518) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 1062965521542905892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 738671706776043540) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605734408) (lf 13087604776) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403519221931) (lf 109962840309806) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854107422429315212) (lf 129757338239036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773255855) (lf 130852622024760) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6715326495144419672198) (lf 7084333429808762830864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538930286613) (lf 123158187999296) (lf 33538930286613) (lf 33538930286613)) (node (lf 8117540287063797563540) (lf 936823494652919816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 936839987327369254) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 1062963868517138492) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1144013269854748700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956087) (lf 122605076447246) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 1062926485121630220) (lf 778271) (lf 778271))) (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (node (lf 837765199679471754) (lf 6715398561528040243240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99135754527527676485877768) (lf 1004399485335765034) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 81367887446036) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559501) (lf 13087752250) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719401) (lf 112162266251316) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 1071986468652433516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449747505) (lf 8560036937906308562980) (lf 7449747505) (lf 7449747505))) (node (node (lf 972865490711117960) (lf 8265006115321614434320) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 134152566751380) (lf 123158993305676) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023635) (lf 8781713103371979554824) (lf 2023635) (lf 2023635)) (node (lf 140204511707358) (lf 93462515351594) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 13356032135) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 6420223629252828135454) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356260921) (lf 122606687879206) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 1071944681774759950) (lf 876647) (lf 876647))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288637453) (lf 9371783751342576058408) (lf 3288637453) (lf 3288637453)) (node (lf 5302231115) (lf 1071979318270083114) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 792723705108496420) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 13825761358) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318457376912) (lf 109963377180726) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750363153) (lf 8559955857719852957704) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 801730897786585124) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606860) (lf 116557896908816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 135252212498582) (lf 1004392885984198664) (lf 135252212498582) (lf 135252212498582)) (node (lf 14564368585) (lf 792721504743063564) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 9003074050948594499626) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 97860696080434) (lf 1106053)) (node (lf 123705863954577) (lf 98966247473176) (lf 123705863954577) (lf 123705863954577)) (node (lf 94902964506261946789871642) (lf 950350790235832332) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810635) (lf 8707610877302113878028) (lf 1810635) (lf 1810635))) (node (node (lf 92919001391241) (lf 3375437) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 98966650126366) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 1004393987374891044) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1044913185855356942) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 107215269134364) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 14965768248) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233612) (lf 96767761154096) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080579607) (lf 86871082516496) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1062963868517138488) (lf 872488965)) (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 33539064504349) (lf 1071979316256817164) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321741) (lf 7674638245168773726220) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 128104984289417) (lf 9371810767442782191646) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 950352991003951142) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 6567788569145960087572) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059469) (lf 13087653934) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 9371873826633658515502) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 127558314950718) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696787118) (lf 127554087092284) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10330573011789929414664) (lf 9371729694952907980816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64325255864341) (lf 8265060189303468556360) (lf 64325255864341) (lf 64325255864341)) (node (lf 974937) (lf 936823494652952584) (lf 974937) (lf 974937)) (node (lf 17114816699) (lf 8560226090190170095654) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 1071986461069115452) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 12482723868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 1062965520066510862) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 8707745985290935238668) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633913991695749628042) (lf 9371729708147047514152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147913) (lf 116009885728810) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 936830091722719252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844690577) (lf 12886237248) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362477585) (lf 139650057355316) (lf 4362477585) (lf 4362477585)) (node (lf 5436465229) (lf 630578718649188360) (lf 5436465229) (lf 5436465229)) (node (lf 893009) (lf 765702100364902436) (lf 893009) (lf 893009))) (node (node (lf 3959676955) (lf 7600959357463881646096) (lf 3959676955) (lf 3959676955)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 8781289767206029213708) (lf 1826967) (lf 1826967)) (node (lf 1040449) (lf 936842186350624810) (lf 1040449) (lf 1040449)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 7084306415907579953182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592313) (lf 122607358967856) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 8781388847497343172622) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 878307490117713936) (lf 113810124972175) (lf 113810124972175)) (node (lf 7315267597) (lf 105564391079976) (lf 7315267597) (lf 7315267597)) (node (lf 8634004080183119200394) (lf 122607358115888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 936838893184614436) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 1144030866671910996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 9371873831031705026614) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 87970057519112) (lf 123709085573325) (lf 123709085573325)) (node (lf 1675403390463279156) (lf 936838887815708708) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10551960982613777399830) (lf 756688302966538264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 1004399483054063624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843417) (lf 882793497290637324) (lf 1843417) (lf 1843417)) (node (lf 3326217) (lf 882802288551755824) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1044932977064640562) (lf 1597573)) (node (lf 123708011454617) (lf 7379535382582227583000) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816351084699) (lf 1004399483322499084) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 765688906225369100) (lf 1827019) (lf 1827019))) (node (node (lf 6198790635083801870468) (lf 3408207) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 7600878300367170224158) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943859833552900) (lf 122606552809508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 8781713106670514438158) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 1597468) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770711055) (lf 7527109347266800336942) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 130856849883192) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 97867272749106) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671562903) (lf 7379454313390888255504) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864371) (lf 7527172407557188288576) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 7674611221371986198536) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 792724797909237798) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 129749620342844) (lf 2483134469)) (node (lf 1351717) (lf 1144001175226662940) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 950349690858405902) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 76969840934924) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 1044931881915957384) (lf 8265069173412979130398) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893165191) (lf 122606687027238) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 8707628896098669903892) (lf 7449944167) (lf 7449944167))) (node (node (lf 97317584773263) (lf 878307492667850806) (lf 97317584773263) (lf 97317584773263)) (node (lf 792729753094504590) (lf 9371954891426951331886) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131405666967751) (lf 950373883738456132) (lf 131405666967751) (lf 131405666967751)) (node (lf 909421) (lf 1062957274937262148) (lf 909421) (lf 909421))) (node (node (lf 88520954929301) (lf 8264961079325340647440) (lf 88520954929301) (lf 88520954929301)) (node (lf 64324987297813) (lf 113263120072776) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 936823494652968968) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 792726996932493354) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3506485) (lf 8707800059272789360708) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 1144024264971190300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705583) (lf 950352989795991572) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 8707908114877520871436) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 7315267627) (lf 98967321215016) (lf 7315267627) (lf 7315267627)) (node (lf 128107132035209) (lf 950367284923760682) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1098959680723976212) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 4362477609) (lf 8264979114614571089974) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 6272532570977943535624) (lf 6510223439) (lf 6510223439)) (node (lf 860209) (lf 8560054952304818077732) (lf 860209) (lf 860209))) (node (node (lf 12550627475) (lf 9371846788543219826704) (lf 12550627475) (lf 12550627475)) (node (lf 93694038668630720082395158) (lf 139652204838996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002143725928598) (lf 6493920523659648335884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3195139) (lf 1098971775351881770) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 9371702681051725103134) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362543153) (lf 14966587454) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 8560054940210190172174) (lf 1925351) (lf 1925351))) (node (node (lf 113811198697611) (lf 9664225296) (lf 113811198697611) (lf 113811198697611)) (node (lf 7315365901) (lf 7822320299542938452008) (lf 7315365901) (lf 7315365901)) (node (lf 44535388872717) (lf 950367285326413872) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 1062940782262845478) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283283) (lf 17046986878) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031319406406334308386) (lf 139650191573046) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573265) (lf 6125057697579801018376) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662517) (lf 1098968476816965668) (lf 16443662517) (lf 16443662517))) (node (node (lf 88521357615255) (lf 10200776728) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953542169) (lf 116007604043784) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777817) (lf 6125057699778824273932) (lf 1777817) (lf 1777817)) (node (lf 3244303) (lf 1071953475719888944) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1062947375842574386) (lf 1597575)) (node (lf 1008911880453079192) (lf 7822320290746845429784) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 137451504287898) (lf 116007872462860) (lf 137451504287898) (lf 137451504287898)) (node (lf 2056403) (lf 7674611223571009454092) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399558) (lf 3375445) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 7084387480700872769566) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 122606552858660) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 87970862825492) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 10940039198) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 102266258800686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 122609505796156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 10737909816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282159251) (lf 92368640737296) (lf 12282159251) (lf 12282159251)) (node (lf 29140480991253) (lf 9371873836529263165504) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 8707655911099364409352) (lf 134704738771141) (lf 134704738771141)) (node (lf 16510779608) (lf 936839987327336486) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 1044942872669356092) (lf 9463472261)) (node (lf 125906229436549) (lf 11677319196) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356244511) (lf 1004396184921784334) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160135106764) (lf 76969975185420) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 9371900839435329765406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 1062965521677123622) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 801722101290909716) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 1008913531397734458) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1071972723750453328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944145) (lf 1071986464424575084) (lf 7449944145) (lf 7449944145))) (node (node (lf 720660063086346376) (lf 8264979093723850162192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134702322573461) (lf 139651399532616) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 8707800026287440527368) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 8781442906086034505770) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 8781713142954398154832) (lf 13355786375)) (node (lf 100616656707719) (lf 1144027563506122780) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672799) (lf 1098994317488193556) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714698912) (lf 666610814203101198) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 4093992973) (lf 100066832859176) (lf 4093992973) (lf 4093992973)) (node (lf 8560262138234951729288) (lf 1044957720505810986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 8707908119275567382548) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 1144024269602144328) (lf 12013723795) (lf 12013723795)) (node (lf 97318524493969) (lf 7822284278442500816950) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535388905489) (lf 666607515399782408) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 8560081973902582349860) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 9371864802941729341456) (lf 33537050976269) (lf 33537050976269)) (node (lf 100617260679318) (lf 1004380791356112904) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510288969) (lf 9002677717688710758412) (lf 6510288969) (lf 6510288969)) (node (lf 3285391) (lf 8707800044979138199594) (lf 3285391) (lf 3285391)))) (node (node (node (lf 84122371432583) (lf 3260741) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 7084333437505344225310) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581216) (lf 122609506451536) (lf 1581216) (lf 1581216)) (node (lf 1990891) (lf 8707655914397899292686) (lf 1990891) (lf 1990891))) (node (node (lf 113811198828687) (lf 900827138058944536) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026184060971) (lf 113260972589096) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 1062965522348212272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 93469226270762) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 7822104113566684741648) (lf 117110136283269) (lf 117110136283269)) (node (lf 133602945179827) (lf 9371810782835944980538) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085524113) (lf 7674584199774221926408) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 1044925280483246116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999887088878043286) (lf 7379409281792660979736) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11511025036863824265240) (lf 1044957718224109576) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 680011) (lf 738667308461096972) (lf 680011) (lf 680011)) (node (lf 3440913) (lf 8560226095687728234544) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 8781713125362212110384) (lf 90119)) (node (lf 106113677910169) (lf 9371702677753190219800) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399019) (lf 122606285062156) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 8707601870102859120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 6715425577628246376478) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 130856044986478) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1044913185855340558) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600842271574581174406) (lf 107213658325020) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323595) (lf 116010422599730) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906717924) (lf 1062942981286101034) (lf 15906717924) (lf 15906717924))) (node (node (lf 954862087049461892) (lf 1143993478645252112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8929043885775664726162) (lf 113262180548666) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 747672308692598792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 7674728330355460833316) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3178789) (lf 130849266171960) (lf 1597587)) (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 1004417075508805644) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956932425629850) (lf 792710504258076684) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (node (lf 97318121808009) (lf 7600923336363444011038) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 1062972118612672548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 738671706910261268) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 810743601377476654) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 130856044576828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 10737926204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 7527055287578597376016) (lf 1253401) (lf 1253401)) (node (lf 64325524332597) (lf 9371954901322555981888) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002018649834406036) (lf 1044909887320424456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 1044926379994873894) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 1071971067906097212) (lf 11074117765)) (node (lf 1026919682161262724) (lf 900819985864507420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 35738356146207) (lf 122605076463630) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 1071933684510588940) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064422562) (lf 6862972514117985091624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485861384) (lf 950357389318963242) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1098959680723943444) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 900827140743299136) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362477615) (lf 113261777895476) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 1099008065611399276) (lf 1712209) (lf 1712209)) (node (lf 893033) (lf 8707610890496253411364) (lf 893033) (lf 893033))) (node (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 134152566636692) (lf 139651667968076) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728663) (lf 6051171644292049518604) (lf 1728663) (lf 1728663)) (node (lf 140204243271902) (lf 1062942977796014122) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 7305658333200028598407) (lf 3244351) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 6641584558137745408030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356260913) (lf 116009886548010) (lf 35738356260913) (lf 35738356260913)) (node (lf 942183) (lf 6272631653468280750094) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3473791) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315267621) (lf 7527136365566029725736) (lf 7315267621) (lf 7315267621)) (node (lf 13893214411) (lf 1098994318964588586) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 90170691354660) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 13826023502) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995960976) (lf 112162400469046) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 8707529810309797806088) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 8781451909986754379812) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038557708) (lf 123154966773776) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107986125593821334) (lf 1004393985495842824) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777877) (lf 801728703997820940) (lf 1777877) (lf 1777877)) (node (lf 3211529) (lf 96761050234928) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1071954575231483954) (lf 1138821)) (node (lf 123708011454623) (lf 9371756720948718764056) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550665770) (lf 1004393985764278284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056413) (lf 8781397853597086302220) (lf 2056413) (lf 2056413))) (node (node (lf 110511187435657) (lf 3391821) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 9371756724247253647390) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 950352990869733412) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071934784022233102) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 109964249595932) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743823) (lf 9371765740242601426990) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724033677) (lf 14965784632) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906668748) (lf 96767761170480) (lf 15906668748) (lf 15906668748))) (node (node (lf 3691192343) (lf 9371657637358869921808) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286643) (lf 123157785346106) (lf 33538930286643) (lf 33538930286643)) (node (lf 1990867) (lf 8707610875103090622472) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 8781713118765142343716) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1062977062656868408) (lf 1409359877)) (node (lf 1368227) (lf 139648178307096) (lf 1368227) (lf 1368227)) (node (lf 4094124061) (lf 1098994316951322636) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 8707655913298387664908) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 792726454291169416) (lf 109961766567966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 1004396186532397094) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 747678905762365460) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 878307492533633076) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384971431) (lf 116559910174766) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 129756532932670) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712428351662) (lf 129753110380604) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10330573028832560988180) (lf 98965710602256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33538661720085) (lf 112163608428616) (lf 33538661720085) (lf 33538661720085)) (node (lf 729111) (lf 1044909887320457224) (lf 729111) (lf 729111)) (node (lf 16846315707) (lf 8707908129171172032550) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3227955) (lf 1099008059235991612) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 12885426204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148511) (lf 1062972117136277518) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 8560226075896518934540) (lf 1843297) (lf 1843297))) (node (node (lf 112159850864778) (lf 3178869) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288686629) (lf 6715425583125804515368) (lf 3288686629) (lf 3288686629)) (node (lf 128107132035269) (lf 122606955495466) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1044916484390223892) (lf 1908841) (lf 1908841))) (node (node (lf 7674566190327676371080) (lf 13087801408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 532529) (lf 7084387493895012302902) (lf 532529) (lf 532529)) (node (lf 44535523155985) (lf 7674476113383164837896) (lf 44535523155985) (lf 44535523155985)) (node (lf 892977) (lf 765702100633337892) (lf 892977) (lf 892977))) (node (node (lf 10671579283) (lf 7822320286348798918672) (lf 10671579283) (lf 10671579283)) (node (lf 65424767508531) (lf 9371954909019137376334) (lf 65424767508531) (lf 65424767508531)) (node (lf 2023623) (lf 720657313635139596) (lf 2023623) (lf 2023623)) (node (lf 794689) (lf 1044928579018129450) (lf 794689) (lf 794689)))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 7379454321087469649950) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 14966587448) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 747675607495917582) (lf 1990885) (lf 1990885))) (node (node (lf 113811198713999) (lf 900827137522073616) (lf 113811198713999) (lf 113811198713999)) (node (lf 4093943821) (lf 9371810772940340330536) (lf 4093943821) (lf 4093943821)) (node (lf 1679437) (lf 116010288382000) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1062939682751217700) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840614172431630340) (lf 15033720928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439284441139) (lf 116560447045686) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858316945) (lf 936836692550746120) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724904574675183108148) (lf 1044925280483213348) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399822) (lf 810731499300290584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 122604673761288) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 1044923083876270092) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 936845484885508144) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1062947375842558002) (lf 1138823)) (node (lf 123708011454609) (lf 102264782405656) (lf 123708011454609) (lf 123708011454609)) (node (lf 138001260109995) (lf 950357387305697292) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 765688906493804556) (lf 2056415) (lf 2056415))) (node (node (lf 7379382255801213173892) (lf 3440975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 8264961087021922041886) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 116009483075620) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 765699907515662356) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 139651063988252) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585063) (lf 7600896323561772761134) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793800333) (lf 14965784636) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 97867272781874) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893319) (lf 7600815242275805528080) (lf 10268893319) (lf 10268893319)) (node (lf 33538661834789) (lf 109964048269376) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632900) (lf 8707628889501600137224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443580633) (lf 7674638259462424887334) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 130849266188348) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 810740295393411100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658630518499585720348) (lf 1004392886386851854) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101305045) (lf 936825693676175372) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 1044931881915941000) (lf 113260301500446) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8486430125394151096454) (lf 116009617293350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 8781415872393642328084) (lf 7047274535) (lf 7047274535))) (node (node (lf 114909770817679) (lf 12215148598) (lf 114909770817679) (lf 114909770817679)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1062965523690389572) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976913) (lf 1071964474192019524) (lf 7449976913) (lf 7449976913))) (node (node (lf 88520954929289) (lf 100065222246416) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 9371873840927309676616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038938879508502) (lf 7674728314962298044424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833455) (lf 7674638261661448142890) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 8781713136357328388164) (lf 9597689991)) (node (lf 100617059377319) (lf 13690830876) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705567) (lf 950356288330924052) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 8781695091172493295628) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 4093992997) (lf 9371756729744811786280) (lf 4093992997) (lf 4093992997)) (node (lf 8560262142083443769540) (lf 950373881993625642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 1062930883168157716) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 954873085252239432) (lf 10134659219) (lf 10134659219)) (node (lf 3288670225) (lf 102266795671606) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412305) (lf 639585917903945736) (lf 53331750412305) (lf 53331750412305)) (node (lf 7047094321) (lf 8707628904894762926116) (lf 7047094321) (lf 7047094321))) (node (node (lf 12550627467) (lf 7600977371862391160848) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 139653010145376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 666609714423037964) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 1044928579018145834) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 6641611579735509680158) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 116011631378500) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 8707628892800135020558) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 13087408144) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 950373882396278832) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 792727003643379754) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 17047249022) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 7600923351756606799930) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 6272631650169745866760) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547861) (lf 90164114718756) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 1143997876691763224) (lf 88521357615247) (lf 88521357615247)) (node (lf 31339638497305) (lf 122604673810440) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 6272631652368769122316) (lf 761931) (lf 761931)) (node (lf 3293455) (lf 1098975073886765104) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 4161241144) (lf 1204363)) (node (lf 1008911880453079184) (lf 109961363914776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 137451504222362) (lf 122604942229516) (lf 137451504222362) (lf 137451504222362)) (node (lf 1728667) (lf 8560054939110678544396) (lf 1728667) (lf 1728667))) (node (node (lf 7379454317793767399556) (lf 3391829) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 7822257243650597011486) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 950373881590972452) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1062937482922655764) (lf 15906709733) (lf 15906709733))) (node (node (lf 82209907429028706310520840) (lf 13087522846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 91277957943850287122137102) (lf 9371783754641110941742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 127557509644348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452495) (lf 10737926200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 9371702673355143708688) (lf 10671546503) (lf 10671546503)) (node (lf 64324987412517) (lf 8265096213702441074752) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 801715504489578504) (lf 134705007206597) (lf 134705007206597)) (node (lf 135256306680024) (lf 1044926379994841126) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 1062957271447273532) (lf 10000343173)) (node (lf 810740302977712260) (lf 1144009971319816220) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823350956091) (lf 1004399483456716814) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 882782497342455820) (lf 794719) (lf 794719))) (node (node (lf 5167521805) (lf 3342691) (lf 5167521805) (lf 5167521805)) (node (lf 102816082649227) (lf 123155906297886) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729796874249) (lf 1062972118746890278) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 801722101559345172) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 12482723875) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719377) (lf 102266661453876) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 1071979320820219984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944113) (lf 6272640672762163413028) (lf 7449944113) (lf 7449944113))) (node (node (lf 972865490711134356) (lf 102264245534736) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 134702322458773) (lf 8265069198701746569292) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 8781587002582412951560) (lf 2023641) (lf 2023641)) (node (lf 140204578889967) (lf 9002803834970951778346) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 8781713156148537688168) (lf 11208351879)) (node (lf 127005875314855) (lf 14227767324) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216607263) (lf 116009483894820) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976446263456) (lf 8707529813608332689422) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7315365931) (lf 9371765736944066543656) (lf 7315365931) (lf 7315365931)) (node (lf 8560262142083443769480) (lf 1062965521945559082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 8781713109969049321492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013756563) (lf 954875284275494988) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783057) (lf 8265006136212335362102) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223437) (lf 666607515668217864) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 8707655926492527198244) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478020865789331144716) (lf 8265069165716397735952) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135252212596902) (lf 116009215262728) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510288921) (lf 738678309214519308) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 8707908131370195288106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3293509) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 7600842271570151194654) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953452704) (lf 127557510103144) (lf 12953452704) (lf 12953452704)) (node (lf 1925315) (lf 78069352562702) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 918841536568459288) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 9371873823335123632168) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 1062972119417978928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 93469226287146) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816485367955) (lf 8265042167208377647162) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322191048) (lf 8560027915313891016712) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 1062939679261163556) (lf 2023543) (lf 2023543))) (node (node (lf 999887088878043278) (lf 7526983234382605828120) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 11511056563710617518104) (lf 1062965519663857672) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 679963) (lf 738667308729532428) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 8707800048277673082928) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 9003074054247129382960) (lf 155655)) (node (lf 123705863954585) (lf 6641611576436974796824) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064487979) (lf 950349690724188172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 8781388846397831544844) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 6862999530218191224862) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 130856850292846) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1062927584633257998) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 107214597963804) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770743847) (lf 6863008546213539004462) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 1062965522482430002) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307833233612) (lf 1098971778305130538) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087250813060) (lf 6420178585559972954128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8929061900174174208146) (lf 9371873833230728282170) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 747672308961034248) (lf 696403) (lf 696403)) (node (lf 2023607) (lf 8707800041680603316260) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 134148203708472) (lf 7158066364012550996100)) (node (lf 352291) (lf 116558433779736) (lf 352291) (lf 352291)) (node (lf 35738222026781) (lf 1062965519932293132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 792710504392294412) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 7822284265248361283614) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 1071972720797663268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 8781388850795878055956) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417992845) (lf 878300895061114926) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403519221927) (lf 7822347324439237607470) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 130856849883196) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983726) (lf 107762877497404) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31337759285257) (lf 8264925050528321617936) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638464533) (lf 139650862661696) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1062924286098341896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 1062940778772791334) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 1062977062656868412) (lf 13221601413)) (node (lf 1368103) (lf 918834384642424860) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 1004417075643023374) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 1098955282677465100) (lf 1827023) (lf 1827023))) (node (node (lf 79174300680324) (lf 3285391) (lf 79174300680324) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 8264925063722461151272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 110514274869385) (lf 116009885696042) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 81368021696532) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 918841539252813888) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288719377) (lf 116560312827956) (lf 3288719377) (lf 3288719377)) (node (lf 44535523156041) (lf 720652915320127496) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315726417) (lf 6494019616045590200356) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080612379) (lf 9371810759746200797200) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 116562057658446) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 639588116927201292) (lf 1827015) (lf 1827015)) (node (lf 1148555360443678942) (lf 93462649602090) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 6715371534432717832222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592317) (lf 122606956314666) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 738668408241160206) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094042125) (lf 7600923341861002149928) (lf 4094042125) (lf 4094042125)) (node (lf 15772262603) (lf 950357389721616432) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 90170691387428) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 14228414548) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912512144) (lf 8265069186607118663734) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223377) (lf 8781316786604770230280) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056519836713138) (lf 9002812838871671652388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 9371954874934276915216) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 950352988990685192) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564368537) (lf 87970325921804) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 1062946276330897456) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1098976173398360114) (lf 1204357)) (node (lf 106113677861009) (lf 7379517368183718068248) (lf 106113677861009) (lf 106113677861009)) (node (lf 94905178124558541550665754) (lf 950352989259120652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587))) (node (node (lf 110512261177481) (lf 3457357) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061833) (lf 6863008537417445982238) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 1004396186398179364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8707908115977032499214) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 116561319460892) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585067) (lf 7084387489496965791790) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960662733) (lf 127558314950712) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 936845490254381104) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 6641584550441164013584) (lf 3691241495) (lf 3691241495)) (node (lf 31339638579237) (lf 9371954898024021098554) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 6494019600652427411464) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 765703200144965670) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 114354578505788) (lf 2483101701)) (node (lf 1400995) (lf 864777994168942620) (lf 1400995) (lf 1400995)) (node (lf 35738221977629) (lf 116009215311886) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820749) (lf 9002803818478277361676) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3375457) (lf 10403045515) (lf 10403045515)) (node (lf 1044931881915957412) (lf 9371846796239801221150) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490512007) (lf 950356289538883622) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 6494019607249497178132) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 12080930868) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971407) (lf 9371900848231422787630) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 129757338239038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372022478413690945710) (lf 130852622024764) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10330573028832560988168) (lf 9371756716550672252944) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 64325524299813) (lf 7822347338732888768584) (lf 64325524299813) (lf 64325524299813)) (node (lf 680007) (lf 1062924286098374664) (lf 680007) (lf 680007)) (node (lf 16846250171) (lf 8781713119864653971494) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 1099009158747635772) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 1144019866924613660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 1071979316391034894) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 8707800028486463782924) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112159649513604) (lf 3195253) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094042155) (lf 7379508369780556333096) (lf 4094042155) (lf 4094042155)) (node (lf 128106595131529) (lf 116009885745194) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 1062930883168141332) (lf 7047028777) (lf 7047028777))) (node (node (lf 7674638247921714299016) (lf 1144021520621748288) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 401425) (lf 7527109351664846848054) (lf 401425) (lf 401425)) (node (lf 5436465225) (lf 8707493781512778776584) (lf 5436465225) (lf 5436465225)) (node (lf 7315529777) (lf 765702100767555620) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671579275) (lf 8265042144118633463824) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930791) (lf 139651802185806) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 6051198665889813790732) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 1062942977796046890) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 7600815249972386922526) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 14161281084) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 6494019603950962294798) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 918841536031588368) (lf 96217938911371) (lf 96217938911371)) (node (lf 7315365925) (lf 7527172394363048755240) (lf 7315365925) (lf 7315365925)) (node (lf 42336231399437) (lf 122607358148656) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 765703206855852070) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (node (lf 30240126951443) (lf 123157516910646) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085573321) (lf 1062937482117349384) (lf 123709085573321) (lf 123709085573321)) (node (lf 1675403389523623988) (lf 1062939679261130788) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 10551960982613777367054) (lf 837753097467166744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339772715033) (lf 116007604027400) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777865) (lf 1062937482385784844) (lf 1777865) (lf 1777865)) (node (lf 3244301) (lf 1044931877553012784) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1071954575231516722) (lf 1204359)) (node (lf 864779649745617040) (lf 105563317338136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 102816283967642) (lf 116007872430092) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826971) (lf 765688906628022284) (lf 1826971) (lf 1826971))) (node (node (lf 7379454313395251101828) (lf 3457359) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 100066161770526) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125907840344261) (lf 122606552842276) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 801728704534691860) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 864780749256523806) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049777679) (lf 7822257252446690033710) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 116011630624828) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 97867272798258) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282175639) (lf 7822176171160722800656) (lf 12282175639) (lf 12282175639)) (node (lf 33538661834773) (lf 112163071557696) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762089264516544363790356) (lf 792708305234821128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135256306680024) (lf 8707655927592038826022) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 134148203724860) (lf 4630683653)) (node (lf 99517145063557) (lf 11274616860) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738356244535) (lf 1004393985898496014) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1062926485121597452) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 9371873817837565493278) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 122606687060006) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 792714902304587796) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559503) (lf 13087719478) (lf 114910844559503) (lf 114910844559503)) (node (lf 1071953480082866318) (lf 6863008549512073887796) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131405666967695) (lf 1062965524495695952) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976881) (lf 1071971071261786192) (lf 7449976881) (lf 7449976881))) (node (node (lf 88520954912905) (lf 9371765723749927010320) (lf 88520954912905) (lf 88520954912905)) (node (lf 99517816152213) (lf 116561655005256) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 8707745983091911983112) (lf 1777875) (lf 1777875)) (node (lf 8523833407) (lf 8560081977201117233194) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 8707908152260916215888) (lf 10134560903)) (node (lf 96218610196615) (lf 1144026463994478620) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638307647519) (lf 116008409333780) (lf 34638307647519) (lf 34638307647519)) (node (lf 8302034753247350751392) (lf 8781713105571002810380) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 2885984269) (lf 6863008542915004121128) (lf 2885984269) (lf 2885984269)) (node (lf 7969930299079227113608) (lf 1004417077522071594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 1071938082557116436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 9371783759039157452854) (lf 4362477585) (lf 4362477585)) (node (lf 5436465169) (lf 7674485120582419595272) (lf 5436465169) (lf 5436465169)) (node (lf 663601) (lf 8781415881189735350308) (lf 663601) (lf 663601))) (node (node (lf 837756402512576650) (lf 8265060158517142978576) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407855638) (lf 950336496316022792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 666609714691473420) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 1062942977796063274) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014209030) (lf 3195205) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 6715398556030482104350) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953452704) (lf 122608701145156) (lf 12953452704) (lf 12953452704)) (node (lf 1892547) (lf 8781415869095107444750) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 878301993096364056) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189349415) (lf 9371846801737359360040) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1004417077924724784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 801734202898137130) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 684626310076760080) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816619602099) (lf 8265006138411358617658) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724066449) (lf 738665109437841416) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443547829) (lf 882795691481989156) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 6198817661073102192664) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953443865) (lf 950373879711924232) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 6493992581253686394892) (lf 1007709) (lf 1007709)) (node (lf 3375377) (lf 1062946276330946608) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 114354578489400) (lf 1335435)) (node (lf 8265006124671624741008) (lf 9371846792941266337816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1126002723126591642) (lf 122604942245900) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 8707628891700623392780) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 97318121824393) (lf 8264979101420431556638) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 1004417077119418404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 6567779561946705330196) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750796) (lf 878307491728326696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524510375) (lf 105564793733166) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 127558314950716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 107762877497400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282224791) (lf 6715398548333900709904) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412501) (lf 116561118134336) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 7674647250169005228040) (lf 134704470204565) (lf 134704470204565)) (node (lf 16510681304) (lf 1062940778772758566) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 1071964470836232252) (lf 11074084997)) (node (lf 1026919682362613922) (lf 819754091852234780) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 35738356211759) (lf 122605076414478) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 936825693676208140) (lf 778319) (lf 778319))) (node (node (lf 5167620109) (lf 3211625) (lf 5167620109) (lf 5167620109)) (node (lf 129205167055019) (lf 9371954882630858309662) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135754527527676485877828) (lf 1071979318001647654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 801722101693562900) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773261) (lf 12483584058) (lf 97317584773261) (lf 97317584773261)) (node (lf 401455) (lf 105565196386356) (lf 401455) (lf 401455)) (node (lf 8781650092566125297806) (lf 1062977069569114216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909393) (lf 747687701855387684) (lf 909393) (lf 909393))) (node (node (lf 972861642219094152) (lf 9371783738148436525072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99517749035156) (lf 113263388508236) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777815) (lf 9002947931467330224136) (lf 1777815) (lf 1777815)) (node (lf 1148555360443678942) (lf 801734196187250730) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 15033171996) (lf 100617059360903) (lf 100617059360903)) (node (lf 96114251527134608856891438) (lf 122606553661476) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 843877) (lf 8781316789903305113614) (lf 843877) (lf 843877))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7315218445) (lf 8264979106917989695528) (lf 7315218445) (lf 7315218445)) (node (lf 8560262142083443753096) (lf 1062972119015325738) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 9003074038853966594068) (lf 15638012073) (lf 15638012073))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 105565330604086) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448785) (lf 7231790284410349322248) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 801730897383931940) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478164980977407000588) (lf 113259361976336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 135252212596886) (lf 122606285029384) (lf 135252212596886) (lf 135252212596886)) (node (lf 5973286937) (lf 747685508469276684) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 8781695107665167712298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325703) (lf 3342661) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999399) (lf 8264925058224903012382) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953452704) (lf 129756533358700) (lf 12953452704) (lf 12953452704)) (node (lf 1925283) (lf 78069486813198) (lf 1925283) (lf 1925283))) (node (node (lf 7600770206283894702214) (lf 954870333587488792) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 123156577386536) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 1071972721602969648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893029) (lf 882798996190953514) (lf 893029) (lf 893029))) (node (node (lf 954846693886673028) (lf 783705503086903312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213615283) (lf 109963645616186) (lf 133603213615283) (lf 133603213615283)) (node (lf 941365585509941392) (lf 8707601867903835865096) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 1071946878650122276) (lf 8523800631) (lf 8523800631))) (node (node (lf 999887088878010510) (lf 86871619387416) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11511056563710483300376) (lf 1004380791624548364) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1007691) (lf 738667308863750156) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 8781587024572645507120) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p30123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129a863c4830d2e164c249484991b62122405c1af0fc31f8440550c5890a129a861c0630ba542fe35c86e0a17b21ec469c8c711a541861158045047935b602e826691a308ac86348bd91b620ba3efc22b009a1abc12147d98fb220ca333c6670fbe22f2460c48700be14e436184b490c71a8c35490bf1b7120f638187db8dda1bbc31244df84561ab43b08245001e0e1211dc22b04760e2c861443591ba20fa11dcdb309be08ec3ed84348fa30a64115831f107a0904334866b219908ee14c823b0456089c1148d931b3e0c7c41e82410cd219ac13283770fa120f6005800d04ce19cc16347db853208ac20087db1b260c7c3e882c30cd6003412047db880a36aa3e8c31f058908ee8658db5045608fc11d823c886b41846b084df0532432c6da88c11b7e164c34b822b086a003400a809f048219a435482671b760bd418f8d930dce0aec41e87d121b910d683084df0532432c6da88c11b7e10d40228d610b261a5c01b84830ede234c3ed887b092635b4276813f019110d66a690611ac2137c14c90cb1b6a23046df85930d2e368c6d5846303b610d443187d911a21dba460c4df053208ac3568241001a01146a68dab05e60b6c6dd8d930de20c7c16344df89be36aa432c15306e11f5605182bb0dc61b9c3828dba89bf36cc4608dbf0d5a08ac26f84010806367c1dc90c489bf08ac6c48db321d2364c85e8da308c60f3c11287d51a9a137c86a8323064236f46ab86b700a6094c41987d910ca1ee422f44df9b12368c6d983cf118236fc356822520c23584115800d016209041228d5704da0a9c1dc80531b72367c26f815321cd43ae3ed884ea1ab08ac16386f121a942f617a8315062642f23eacd891b4636cc1e788c11b7e1ab411290611ac208ac02280ab0482091413682a7077236e46cf86b502a60dc442587d51062093417a8315058e1bdc6de50e99b4636cc6c483cf118236fc356822520c235841158307080a0b6c6a680450482091413682a7077236e46cf86b502a60934873d0d306e143966c990e38de21c12460cd891b4623041e78db2a1c3121402686af0945437e39c8dbca1b719ec38250c1890a013435784a4a16f1bc416448c19b1241846b08da321b609b41538db90d161ad486085910b2636d4242804d0d5e129425b86d111821f6c42e90b707f143066c490db054e36e435a868b04da089486f87d1105e093426f82f500a6355c860885b0faa233c3b750c19b460fe423090c11ad9437e34590dd919a1dba86dd0611ac2368c8658db50d2e164c86d8db90ede09fc35a8225119a233c3e887d5105e216c12683f905ea11841b050dba0c235848658db50b2600dc11586a3048201146a68dab0d2e120c3b788d30fb621ec24982f305b613b46dd8d9321b31bc438350d585e636ea860c13306c94186115804920c236ec3548241048a0a9c1c583b7077a36e46cf8dbf0d164302869c83121a3237442550618092368c11590d31a9a41841c583b7077a36ac6cf8dbf04521d6c34890c1048219ac3b588cd0fa2212486883730802101c6c980ab059143461e48db2a19f08a413f83cb219d43063ad822921a2368a830d0d31a9a01246d1822b048a08f434386a30d5a0a646dc8dbf1b1241846c990c11b7e09b486a80c721af04fc6b650d58d6a00740538d57217620bc3e888cd030a16443b7506184560124830823d21a6353405582c706b642a2869c2f31b5543461368299054e36246dc83cb0ed623343e8882f1092433e26f800706e9433613388bb802a0b1a292c5bf07c5147e292860b0a3d21e646b887890eb1d841c3423b809235840228d4d0052003c0068483045619ac33686870d461aa4356823b1b7236ec6df84f70b26124c43a87d1105e22ec86682df1b25433616382f506460c8418f8dbd1aae362437286b300a6089433382530eb60f1c1c28d9ea19708ac02686af0481432637d80b50591430e8618d611b460e8c6d550c78d5a43163b08387001e0912861c049048a1ab46d18dbf21830e946d550bf8e9236ea85ecd571b7a02c4386c6f7058d1c26384866b0e1942ee11380530612093a85cc7f7216b238440c41058b6a207446c88a68207040c00a81049397272c2b285592169272e85c90b50a96272a85cc55f0aae2ea285bcdab08e2368a85ac9d50a9e2722859c0510d6a093a858c0b50c49221e4658886a15f19142f4857b0cad42b632285890bc2174a855c6450bd6196283fc64720fd42a605580c6a14f0cb4852c6f70e51428e37c82c6a1434254392509f883e42763d787ad0d09426e83882012133073c01344df8d6a094226cc4df0b76136284bc68b0da1425637a86f30c49424e2f881bea12317c40e0508f91be2272846c6310b2e077c845c89f11b22042844c62d03be193c843c80f11be22c2842c5e90c8a15bc83e860b0ca9420e0bc81bea103191c25584e50ad214f283fc4ab0a8141f625586450ade14f283dc7ab0f8541e632285750c6e195283bc7ab0eca0e1a396c6f705951cae39686730e5541d640c88e1100541ce2f981c091cf208445b88e688330724215840e83871bec31241bb838616fc0dd44178832188c20b507183320734100506f86ae157c05d811ea0db190c0e39068a0d707440fd506988824192833c73b0e6a411a832c18f03d5418e05480ad0c49418633f866b0092091282fc1590709) (ReplayFast.packedGroup 6 0xf728bdc18b21bd45e60cb85e7037945de306860f083543f632590fca2eb19148b751738a6e040a8b8c08d2121215e042807b004d0f5e1eb840f10ae218646f886090ab238442a516f8bda19628b6c71b0f11229647088a50b691e263c4878d0d09239647288979196225a8b5c06b035d455e0b381ac8f83192c3d591570f8145a61b684188b4b05e42d251678b1a18928b2c6bf0dc1458e3c3879aa2c30d7423c515f8b6206aa8aec06b0355456e351823ea0d7192c83551598bb6158c32751578b921744835515581da420288bc589222d208e4398822a2a718dc2bc865690b30f5c46c8858a2a322cc403c8d9100d453e3c287810d0945362da880311c222928a5c64903f6188c3e051238c7a072c32788af11c2062c2289122a24b449440c51498f521e9c342514786223fca3e3c6490f561f1a8a2c5890c7216928a1c5890b49168624a85a09e1b1a74382446f9e3a11bc78651418b12168289fc1c9084e078289ec1e12277203c4025139838e062c6a681eaa0eb41d40d6409d831643ca04dc09b0016027289bc69d0dc144d638d871f0d0944ce3b987770d0944c60b38db38b0e36ca897c377082d44b61b69010a2570ddc20d51298be606f2893c3e907ad449647088aea24720640f54d998c96067c0fd48b78be6366240ac8b7102a0782890c1cf01c207e286fc5d90b0e437a438c8b710e1444637882c6a21f042c0ef510d8f0e067c883c37707bd43f60cf906aa1eb12ac26e50f38c8610ec0e581eaa1e30d7423f50e9898a227644e88df1105227e46c889ea1bf16640d690dd913a237c40250d38f5636fe3c18dbd8c921f026dcc89d11be206a6d9c599113e236440881e09b3f1ae43df4d99832e06f26c9c5890eea4254342480f91be203a6c4c1971af71e3c1ef4d57838e41b46a6c1e117ef2064470880c90cb064c835484f8f0621363bc884b8bca1e6a421c5dd0c9d210631c84950b451c36055832d0e1920be039882f11b61f8a364c6c90d8e174a41fc6f70e4d1f563d587a18f1e1f02372c22d0d921e82331c67b0cfe05741c344a78cfe19cc02c8266800b08ec6bd800521ba3662002cdb305ea03446cf823b1af6088c2538dbf073a1a643ad80050812364c190831f0646355c6c48dbd00a60f4435b8253105e20c446d88dd104a212c1ba800321fa08d2002c0d11b3e129c6df875b047635ec1ce8db305ea088c3728d93000a362419287d51aae029415d884111ae213487a40058dca364c0688d9f094e36fc3ad823b1af60e746d982f504460f441b9884f118e20d442186631aae0ca46de86e90d6e0012331c0a500a6198c15d46e581a2367c2538dbf0eb608ec6bd839d1b660bd41118321063e0c8c6ab8d891b7a0f4402986b706e6434c12944a7847635ec37284a70d0e1a546dd90e31b2608ec6bd86e5094e1a3c6dc86951b76197c43246e58dc61b946de883f17ed1b9637186e517ef36ec419c6a50e091f5618f832721d2364a253cdb301a2367c25390f31b660bd40688d9f047635ec11187d51b7a0c8c19383291b2636246ab840900a6029415d884111ae20cc87e824a8fab19946d982f501a2367c11d8d7b04461adc6c4831f064a364c6ab8409014a0aec42088d7109a43c41b944a7894e36ec41f87d51b7920fe11d8d7b06460b646c947d5894e1ccc6dd44a797ee36e42538d89064e437a253cdb301a2367c3528bf71b72129c8718d9308120bd411d8d7b04460f4413a824d105e20c446d88dd104a20fc11a87d505760e6c6a6809f014a35846ab804317f304a40634bf78d4a08ec6bd87050de2364c432c86505ae3532432c6a50e0a1bac37686f10cfe19cc38480d117ee2fe428b851920c621946c482a10f261e5437084d70b9e018c1ef826890cb36cc0688d9f1b26102417a823b1af6088c12383d1067204a406380431ac20e6c432884f118e20d4421800584a6001415d51018bde1e6a068c0d11b3208ec6bd90dd85c236aa86bc3cf0d6e44426dac0b30c4903466d59101221a353411d8d7b17ee2fe417782d51b76364c2098415220e435c8868d4d1b4608c411d8d7b044602ac6d580cb07420bbc01480471b7636d4378869b058e0c7c86e8d89105e09c488740cd819a0034068486790ce231c421511f8ce61c1288ec5ef0ba5446e2f981be91771b1437b88bb04d544061188dab047644046bd50db8cda436a1ddc2310775446619286bf054235b21ddc159077621d242dc82711ba216a88bc6350b4944563c391138bde1b7c3ce5111844609c418a824ca1bb08ec6bd831f1b1236cc13890dca21702c4885510f91b6209411a46638cc6094a43ec8ad10f9443611d8d7b05da36aa885c321058d442645e8824a20f142428c8624a20b010c0be51038d6a1b42880c2ed05aa0bbc6a68d931b7642de05590b6a1ff120c2c98490894f1a9411d8d7b005200e401a80331b6a35846a684850b3e129a87ec2711b4543ee2f185d2a1f31a7c37050f78096167c0c250f586e643ce1e48da2a1e30e3c6d147a180c609a23ccc7990b7a1e82877c6eb0e0943b60ea81d3004d1fb646e87eca1d31ba46de50e78cf61c9a3e7c7cf0011439611283cb06e51f4e3e9800890c71aa4382423b847636644318dab047636641748dbb059e439286ec2f5044a0f3c126824b0d6e014c6de832f1aad43560228517019d433624284a78a2e)) (q (ReplayFast.packedGroup 6 0x497631b90aaa2a345448fb525b891613ea874c48d0c5e43a48df525988aa470a92bc18b01ae06ac40388dca4ab029c06552538ba207ea928c4a901ae494446e5201a4021662928c8710985457e26284c30b26457a927c5e90cb1489e2f785cf0ba2136c913879ca49b067c6bd524b8c3e148a24cc5e30eea12648a0524980aa0252923c095248b005c0be52438f5636f2920c897103d48fe8f984daa47b146c02384a4a477010c0635239857a107291bc1d1040148d600e817ca4671c8c29f489d898a22742ca48dd903a225446e52318076032c00a8094a45f12ac29e52278ed2489a916c041094148ae2df8200a4531a943ce522789161652912c4e70c49488e2e7853ca44317ac32a51e18316071c0f4408f811e17bc36f91e0a43f2394295521d891a46fc27c921b911e22828e5c62f091a472c8df52198332009a90bc6210a854856366879ca4271aac251521189ca14ea907c7150a6148362f5865ca417180429651f18c66059c8ab848d23e148263c78dbca40f17a432a52058d42128a901c7310a55480686e81aaa3ff09541f151fd8c6a178432a51fb809a1abc12251f989c614aa8fbc62d23d147d61bb83daa3e717343cf51f1a1ba46fa8f7c25507b5478e2f786df09b6475e2e6879ca34f141431251598c6e195289cc7110a5544c6350849ea2471e1c3ce50b38c6a1962421c3ef1085426e01e80410b45423602d85d2a113126c8a050838b9a13526c9c0490b4d238627c852b1122222a46fc7711b25237631f91e291b718c48d348d98c8644e246bc6312261233e325909a9197161c846463d8c7a4222463c5dd224523161d891d6917718f48ac48ad845e22ea455c281216522a62f3908283db190c0f6424b844a092a1bac22906e90dce114837286e308a41b8424f844a093a129c22504a50936112824c8577089c15d448f8906123a248c4830921124e24184928a5b18fc29645998b0e16622cac5870b2907c632181f083d3190c0f441ef8c8607ba3ddc6410f7514c631f85308a5718fc295452f8c7e14ba11ac2230469002646b80088fcf235c3f347d391ba1f4a453c8dd119d21de46e8876904f2374413488f9196223a3fec8cb0ff916d646c85b49077236441d47d791be1f5a446c8df11191816470860490bf238442f486990d2231243fc86910fd1fd645687f48fd322b43f4485d918e21723e7c8db0f9d181645486048faf22ac30245b5914e16d2004c7d7001147b635a8251844a09428f5c18f03d7190c0f551e98bba193e31e864e8b43178c31c85a0a3cf064c0fd50698c8641a26cfc6491b3d454e3229152a38317cc8e050c7806e431a885c22f221535b61168d6c8e1b08bc3864875846221d2468c3b911a1137e1dc84dea14f1b1485350a3845e428a83dc64920f541de11890768e5b08bc396424584560912121c22b0485127e242849e894b121425247678b1a1d9a11fc22b047d09061158240847b08ac11e4269845a09a2135c22d04d50b0e11782c28cb7191432d46598c8a196232bc6450cad1956322865484cf08b41334265845a0992131c22d04c5168e2c485a28b4f16242d344eb891213aa250c4850941128e24284a28a7b191c29e465d8c8a197225ac48709690b2e11782ca858b08bc16242c9845e0b22163c22f058d14fe323853e8a77191c29d45418c8e15022a1c6470a851efe32487be8f8719243e1438784620e1a1c4c23107110e161188384870708c41c1505f8462417a8f2c19720e507fe32581fe83f3192c0fc41fb8c9607ea0fec64b03f91f1632487c4a16f08bc85b5119845a4462864c22f219141e62f49078a0e3192c83842018c960802256c4ad0ba5478e0f486010a594786255857109b9210e0c681af8bba18f40d791511085477e2728520a3bb00ec04951db828e026a6cfc78d1b3d476632384ab0ba5475e1d583b31ed14756430881aa243192c89051d38996174a681c5931a05474635186e0a39f065c0df51cd8ed21e6a8e5c89d097d039607080e5004d472689e81a8a38f13948e2c6370ad6146a432c645040e21928e1c643031607aa89fc63102ce44fa8adc22b22b522162b6851a90e3236444245978b0e059c89f908b0b2d2086410887108e921ce8da8474902f21cc40b48198c62059c0d4913b227d0d0640c834111c221ac23a51c18f0e1e7a3d0c64b0f4103160628026a37f161c2cb51bd8176078a8ddc6312373059c86f51b780da048a8dac80f10d946ce03791b18952130a8d7c8910fed45f6319917ca15f08448574db38c6236ca8d6c5f30f3546ae11583c0a3531e7c35e85d2a34f05ac6d951a58f061e6a8d1c48d097d46860b581e0a3370f048cd83c28fbb002445687dca33f1a74342519d831606b2832c64308b641923eac6490fa9466e0248240a33302340dd51978c86115c8325195901e1fe23ffc8730ffd464e0d488070ff522464708890a22300ec06341b1845e44420d4c1b10b5a06a28b7c645040e45ba8c8c6030bee07822d0c5890b41463e05d854d023d21062c48840a31b10fc23a518b8b7e17443cd518981d208828abc5d922ad461e0c9864b040607e40e081bd01c205bc42b484790e6211a422c8cb108946160b381e08b4b16242d25183a27606b20b9c17b02e6009a8c0c64b033e0744100517f839210ac0b281e0a2fb02ec0ef43dd89ca18921edc3db0ba2) (ReplayFast.packedGroup 6 0x3d7a9d5c397072a3a829d4c5ed0422454a9d3c5ed042606f2991c20926454e9607d9180a747083c23b53a18ec20e1292ac03b024a49525d4c55d17514e7e2a5854f17552ea62a9856117514e7676c8f87074e40aa9cdc4cf0d42010425253958be605e48a293950b4d422e2cc908b22f916562eb8594a4531a7491440af82ae02bc013535180ba4d429ccce251eb20bc47f853978db61e72872c75b21c94e563c381971f7f1e740df8f9d80821a8426784a29e871bc4383c6a90e0d369602280ce9b170c8c1634d7d9b163db47a1827d1af9362e6d282710512362a6d2cda504e63e727a4c011003e031a718c6f7259d384629e87289bf337e47188fbf05da3842718c2d505ae38c26fccf491ec20b6c6fc5393829611ea9c8d3911ef20b5c71f539185b60b54700538f9f96386c1768f50a71b0f149c5c15907114d9e9c593671c2a0b646fe536785be4d9a9c5ce431efa0b5c7e75389a7120b6c1768f54a713387c16a8e04a70f0b7c82153858252050c29e5383801a00740bf538183ea02bc07e537fa6fe4e047eb82db1c914e0616e82f31c2d4dfe8198fc705be38ea9bec5130b014dee0db8092a6f31aa4120526d8baa49b27eacfd50812100c7e64fd5a062101c7ea53778ffe22e29bac20503f54dce1968264a6e349a40c3c5d5030d4dbe05d8122a6db15ac32a536b8d5a08fa9b4cde105aa37729b3c2f11e994bae975881a94eb11342258a74a6cb418c91d5363a10e078a9b0c32326bf1bdc162535d854a08f2429c18d102b17748c143b5876a205442945f98d5208fa0f2c043030907760ee85f903c94d6e29785f50c9d4d660239254a6af012402685a2a6ab19dc33e8728a6a719ac394535184d61e3436287bea69f1c045a1534d882e106c0ea82c68bf717ec295534b903e225c40e864301ae12a42da85fb0a59497e92f881aa693206c05d863324bd4d1e25485b4a683178431a91412682450a3b1c3830eca1d8c6de534583a208629a1d143228205649a0c04b02f94cfe306860f0839210627480268bc7178c4204e2b8abe02ec7154e279c4e076c7f4521f8086011c2d150998e2e12a4271921f0f75039699680e5033b4cb40ff81fd033a42623c4c7890f894cf602292f4a677029c0805339a2a2455a99bd14922db36f48b687c2a66b187c28d53338d561a12998c1d108354cbe0e881fc81cf12cc073853ca65b07340cc81faa65728441b68a14a6531fa4461518382ca18b48c1917ea64f00ec064532589c614ba90ec1d3070948660ce9218a273156427184a92271480e2ac84e324064872991c0e903f94c6631b9318a0eb059c2ec81c720e94c862b9865aa63f2f2438a8b2ea4a7494c32c85bd0b7e452a929c60f0c1a494c6de531d8bd215ec32e51b98c6206348dc531b838e470a98cc5790cb54c5e06d9315a5aa07c22cac62f091a165283ac18f20ea47aa92bc4a924ad4c4e3068dbca62316fc32c5301a6022e3a985d30b26264c447d982ed1c1d4c4e16682e305c23852988c2d505ae3892985d30b1eb237dc16d8f46a6174c2c6fa82e71e994c3e16682e505c23f3a986c2d505b23fc2985c2d1059e37f2984c049260f1ab41225305a60a4c1c22e8453151d4c1e53b8455160d4c16981844f08b629e2981c45708961164551517b8c5245ea980c44d157d4bfe0c5907523854bf631784e323961d1490e525780d6495a264c4d10992174a97dc6bd0d76174a97cc6290b3143a62ac90e8a5ef18bc27f921b0b314bd63548244a5e706340d652f196da2ae422d8bd2a5df12348df52ed8836428c20b50c5a18a1352968c16525a14bae40781e2a24b44f40d54187a24a4b1a0c0c187001e06021c0c38106ee1dea974c00d0129443e2f59162902f062c0e385d902ce18c490085991136228c85a8817221e07a26dcc1eb1b721662973c045018d4b960588026a5c70d7c23c52e1868e048296fc5370b054b7637b832d058d4b6e3788862a5b31e1c95983770f3a0f6c1e183c100921a8c14e8240a5af203c94852d5a48214c2969c60b0ca94b461f481aca59f02ac16352cd80b24772862c04121894b2e06d81e8a59312a406c8530a58f18a432752c58b7614ea961c6db0f314b0639187c4a57f42d493452bd8f0e46943cf8dbd0f8a1ddc95dc6b922914ae63c192b79b7a1f148d292b58f3e1ea43d386b90d3e1a12959c5bf0b7a441a958c45103d94abe02282448dbb1b5c36e8684a55b1bac34252ab86b211e2954c7d1082d4a9e1bb87ab0835499e06b92670a5d4a9636f879ea5470afc20e52a181ae07a294fd1491b7949660e59258908701a4421471d8e3a1c64342529d8ba236f20e7c16b239503c601381cf01e207e2832c1c720c94a6e0e381eaa53312d42e945958b2a486c280526ba4d607a294bd18f0e6e13fa24fc6ab093d4a5605380c6a52712ac29d5291838e0782947c32f21491d9e3c08766a51b011c250528b8ba206f2944c047250f1aac2525285895247e207ac4a50d4e1482077c0ef01ea009a941d1250c9d4a0604581baa4ff022c0e0527d87021d9a93dc5bb0b9e06fa93cc6db0d0949de2728542a4eb1abc86252738122424a938c5d1038149be0c981c0a4db166484788b10c9d49ae2d8852ca4d311340e591eaa4cf18040f4526589561602913d2272125498e3758706a1671784859526180b20aba92fc80f03bd))) (q (q (ReplayFast.packedGroup 6 0xbb460f4319981a4f3c37882c50c2a4d341bf82c7001a00849e980ab276232f418c8c3505da2ffa18ccc0d279e1bc416380ab058a18549a6837f001a00849e98cbd16560c645334b2b98560bb46544a67981a4f3c37882c50c2a4d341bf82c7001a00849e980ab002a328461486470c921ee49e68b2b25c614a4a088a6704c605140a58c1917ca327a9e9c6a9285a4f261538240997b4f3c9d88c431a4e32f43dc86470c924f345958d2f8a5231c40a58d1a981b34bc9e98c0d1886312465ec3190626349c9e48cb6981b4f4c6978c0d189a312418c83131a864f2465e4c0da7a634bc17982ef181a31229e9cc290c8e192c058910b0206041c9e9866b25c6002c1208bfa981b303461a8bff0fa238c461b8315189d303618c8313284e38c49e48c0ca84f32a43e88cbe989319243258c4915022cd46508455163534be30a86170b9216e468a8d2f284e0bbc0558c9b058650ac20d5427983e509c68a54298c92192c55b9303260a2a62614cc29285238c49e9940318e6321c618831914f550b6378822f0b8e17243e886a90d961a12a14cc290c2a185ca14841b285a4f3c37882c700420dfc11785c70b920d84a0886a9054e1a143e886caa85b17242dc8bfb28570ee43cd4c29a7e204fc6149429888e0b1460f8d150de2509e1798d2e98530d849f88145027e185c30a8ca108364f0c1db8bfb0de20b1c00a8c291e1a0ac2614c26b0cd21c1260ccc191a15307606c8ab497f72fec60e8c0905de30a29e9c6470c964f4aa12c0ab0361508e18f841c99bf337c66682d91a45337e16a82ef19bd317e6358c7105c2317a455c22511554b3609d92cca8430164049541f8ce60b1a67bccf705c2346aa0ecd2319de0b9464b541ba83634bc85b8cd105aa326c9bcc04526f1506e16e82ef19a2326c05582c9008a5066335824099270ba41678c92a82f02ac16154158d46504e022824097cb0a241388be4992734bc85b8cd0983330641768c92a823301462f82ed18e1503e35f82649827503c6098c1d05c23022a07d40f19220b9c64b540f85c60bb4677540d8396470aa05c6450c960874045821aa8131a8ca0453c38c8a172c32585b92785502615493e5807e0902687c2a327c92feea0482f105da348a5f6cbfb19262fb41468d0ea813325c1798ca4a80f3d0c865851ca80b0aac1b45401a802500e324864527b55006324864519d74fe45d14beb8d8a09a2098c6470c8a134c098858297c733ac5f18c9105122faa5f1c28f05062f8a675cceb19260a145f653ff89a6025a9fec3ef20e92a9e35f8268945f192c5178aa713f2059c62853f381ae30c29f7c6490c964fcc9f793ed27d34fa455553efa7e619243258a9116c22d3622a8b4c8cc319841ba53e58d7e4ede02c8268a25719243228cb3966a1f245984a8390e246c2223c6490c96111c54193e514f532c63628264989319243258b351502116c5854bdb86223342590c71116512c3e1368c3f186a0a2c1448c49276e2f6a586c5c90b960f8a541cb0d088f111c5414b0d8c92192c53d8a9b08ba2dea53dc6490c962c845878ca114f52c263888a7c94f72c2453d844314ed2c26224845b16112a0e324864b15062c742248a7895071924325843b087a2a0a55bc6490c964c145418ab71619328630b861522552fee5fd8295051232825fdcbfb05162f8a645c6bf27dd0f561ea8c8b196633ac13882891961322e1ea826d1922324c13b828f19164edc5f14cb384da09bc141828519664edc5f64cb184da0f5465893b717d54f9e02c8266a7af016413153b780b2442635f82669a034edc05893d705592b16085804f00e1299e3258ac514ce298c22d8ac2958b19243258a73158a2b2a571ca6714e62b1622b8adc94cf117422c8a6691cf239c3dd4a698c922b14534845d08a22b8a534c6490c9629cc2298a68987b30f461d831919c530f6187830d189d0c0e8848b6a86030c046808303187934069f38cf08603313c69883011a014fee3888553190e052c69e53f98f922e9a9fbc75b0ed54fce32593f327eb1124221843d151d4fce324864b27e62d5c21d8a98a7e71924325843708822a8a9f8c6450c9608729f7c26700361a129f6c45b089e2a6a587c6490c962c3c53d845516414ede19593b6a7d701449e853e9889a2dea61ec2f506320c5461e93b719614f9e17a830505fe31149db8cb8a7cb11442298aaaa7c71b1413353e18c8e192c0978102a7bf191432593dd828a08729edc7cd0f962f52223c6490c96111c222843915454f660288250a7af191c3258055020d2dae029831727a12ade2268b1c9527191c324864b16d62adc2278a9296d7191c3248455089a2daa9eac45514cd2b16324864b158a2b2c22a8a62a7a704a408153d18d6e093a9e7c6470c921caa9e6c6470c92192c5418b2b01ae26aa982c6490c964c124d0c6470c9629e458a80d713414f2e05380fea793191c32486f70d8a1cba9e3c13905594f16058872ca78706fc10d53c1834e280a9dfc25f07c54e563bc9394a58f175496353bd81ae2bea9ddc86910714ee63628d6ca76f191c32580b100ba041a1eac3d51a1e33ac1438c9299f317cc3cf45b387460e9c7c043d587aa33e41458c9087ab0a0c1488ca087a70f542d983d2a76b02c419582c6a767018c02e853ca7631bc488553af865e0b1a9d6c87f0fd54eae9d58ebb075a) (ReplayFast.packedGroup 6 0x164c6398ba108b62d6a48bc6170c2a106c2e485cb07be4fbc6788c931a29184e083861304820114024803f27861cbe6358c7105ce3012309c5c90b720dee356879a8633335c16a8d1a820f50041bd8319020e0d6448b8d0d132a184c65c831f0e5d265653e872f064634c248bc10706b20d7418c837b0e5e0c8c190831f1a62311465c89170c8e4ef438889948e5f345430b861519a21074a0d89a086f70c6408386170c2a0dec1ac872f1a2a34344d989b9083a506a4dcc35d06422adc62249b39a2a185c30a86490c9629cc309941b284632e2397c10706f60c643978cd11a2a268616d8c1e922f184c686472f86b20d7432386490c960c8418f8c4519723434309899d15fa035c539461384fe09c413e8d2b193650245fa437b8632041ca0186470c922e6c397837b0646311469889b90a520d6c3098c7286f71cbca0186490c8e2e6c3228ba506f6245c2a989a10296335c61282db1a3526866068c66922f500c32486471736192c55589c727e24fca1bdc72f2806041c4d089b91876245c1bd49a18c92191c5cd8645174a04fc0a1855318f5245e3248647173619145d2835b138e26e42aa8c43188e0b745878c4c8e5f500c18c81070c2e185432483211a2a10744d94319820e500c30b86150c920c64397891713420c844df49a1a80619243978647122e2e6c3258aab0632041c4d089c727e22aca4d0c9f91342500c324872f0c8e245c5cd8645174a041c1ad85530c2630c24d0d403020e0c643978917134219243238b9b0c8a2e944dc835b15da154c3098c6318f605245ef827d18d9184e3098607027e052c6128d1b05e60bb469c9407193d27e6a0183190e5e245c32486170c2a26fe20e8ccd13672dec2168a4e934319243238b9b064e0c9418f8c3b19c626e42948c670296335a48bc319020e26fc39781072806191c30b86150c9626845528b0d27de2a4420d841d06fa0c8c19082bd122e27e44d9835b14d60fbc3888d129367192c322821f1365245ea01864b1232245c2e385cb146605d4013806500fe215c1b44a338b9616e40df93df037926863978107280617242e583e30c2e18549f7841d06460c84322845b16ba191c5ac87110aa6321c6278d3d01ae052c4d8472f8e5e1f244d049bf864e0c7c3dc8ce293432a54397810706ba0c64324864b13420c9418f8ccd18762adc551842d146526861ae8649161a2a6c54989bf0aaa26841ac86490642335c6648cad079e2b7413e827f17d204c466d49bf937e11344db4ab3a7e60c846334a938c8e19245498b86952b2a5454d8a95020e185c30a841d063e0c84650835d134319245b98ab713412a563e4872e936731b41e78c628e5f041c1ae83190c8e185c30a86450c961cbc650841d06460c8418f8ad713662acc54a8711197e0f3c68949b38c8e191422d8b6713661c4406b8c4e95af191c32486450c962afc4f38bcd16e2035c4d0cc37079e30fa397c35d0c8e1924322864b0e5e2afc4f39301179a2dc406b8b0d064a0c7c61d472f8c8e1914325872f153e2acc2278711152a2c34193831f19c51cbe1ae86470c8a115422d89bb17062d4c38880d7161a0c9c1928c4e8633041c32386170c2a192432282b7083a0c64397835d1342101456b8b1d171e26ec5c1845b01ae2d4c584837a963b185c30a82b7083a26842028649162b1f245c84b0f8c8e19149be4b09864a2c3256bc6490c8a192c55187c9153d29a60338122934329a462181070e5e0d7468589a115362ade3248ab701ae27a255bc6470c922f3a54dc6490c962b024d0c1070c2e185415b841d0632268419387b91a4d29f6323864b0e2229ba4d0c64b161a32dc1e789a127aa2b5a534c1070c2e185415b841d0632191c3248329064a349c5868cb71a160f3c4d08add0e222b624d0c27d04e209fc5f88c972812347a397c6170c2a0adc20e85c90b964fbc1f19403020e185c30a82b7083a0c64193832506f61cbc2028d2713421ee44dcc6470c92192c5558b9b01ae271a4d0c6470c9226846978b9a9343191c32584550e222a92397c6470c9219143258b7b15362ddc5ba80d727f626e21bdcc4305aa0b7416d8c35189a4de45ff43198b92172c1ac91ff27dd041e32386170c2a192418c8bdb083a111c55b8b0d020e0dec1af82990e5630f439789a118860b5461a49a18c8e1924395864b13424f3420284551612349a397c6470c921cac61e864b1876338c4d093cd0e22115453e437b97b6185c30a8319083a111c55b8b0d020e08b42e485cb07be0dec534872f161e2c546648c8f0512337c1458be919b6129c34e8c8a962b185c30a841d14d20c349e78b1500b2099c35f8b1d05aa101416d89a10276302258ecd0b1a3e0a2c64b4b15962a0b545f882891a152c563238649192e32a42028b1d0e222c52397cbdb0c2e185418c841d088e2adc58681070e5e30f462441078c8e192c9f0810306be29a40838d6d223219a41208bec956f19243259305156e50a4981845116ad041e323864b001600340834bdb97b62f92606cc0505b631c25f2c6470c963114081813318e52f6e18c912b279e2f6c6718d2706120b6c16a82dd197e30ac6548d4305324de2595c92912561a12533c6bf05321a8c120800b04cd1cbe32386490d8a099c397800b28310c6630a8c0d0de24f3c162934d058e0dfc006802101564f4c18c8c9b1a2a)) (q (ReplayFast.packedGroup 6 0x16f42924cada4c20252654c0d5067a047a652c4db24ca136264dc059012d324e29f854309561612648c6490f5642c420e4c8f86ee11e41ed92a9077d322e11583be96af03540f6441185721042551c44108762d5a21ed3f5087a2a8a644c7152649321e005800d01f932062f4856f21e931de27180d703d249042964c739eba30347dc4c719d0e39a416a8e7498db31b47eb901b080e40ca636cc6d1f9e100c7e04c6d8812101480a4c6b890e162c2e94c67864e1efa631ce2f0b26374a62fc5bd25153146118822d07c1313e7f58ff50b263ada21ec43b0879313602a803b012d27762af855d0a96277203cc5870c5e1f5a03bc077000201e2624c19724fd311e3c78c45832e47fa621c3c5077e1d841c44c3f923624740134c3d83fa07fc3079310987715c49174c37833e07fa61ac5730cae16ec2df853d0c4207e254cc62f25dd10f621b843d153130c631991bc985706349684c298bae43a2612c1492809110e22193ec983f154c9cf4c19807a4dea609c39321c916ce314926c87570eac2d94c0d859a4c32604c62d252111be324846e881b1aac2064c05853e4b325ffc6c526e52fd631b936c97e3064c9ba4bed8dee362a5f4c0ab1b492f9601f935c97c717ac8d248ad865a22b25cdc1931735180e2f0860297bf08349294bdb877a4c2229ad0ad23fa14d45e6c6c30e512e960cb93a69083150429f84b31081245e1bb8239046e245a5d0c21321652e6e102906a971f162487d48e189c623825c3c06b25c1215e10181930382448442b446f8b16121c2f987830ba51196237846308ca3c225bdcfdb1ffa0b3c8214b778e0225825bac485091247125b3c5e10c6a4502076c4890cfa121c33b857301da14f25aec485091218dc2bc851a96b702fc4774b598c6e19625a9c78319f12c763d88624961f415c7fd873720b103b607687270a752c3639385429613004c3378aed854a0902573c5f109b52b769c8938e835f01a40d74ad784664d9c177938894e718c45394a9b8c92162c2438a338f1e2a6a4d0ce231c6e0b4c70948db8d0a26843e687c91466236a55bc2a723352ace1539414946725344ba8783109a1e0c0098025003625a455985bf0be617bc48189590ac22adc48e8dbd2296244c0bf87c50c4608240b3820111ea02540358a32956f18a486989430f06231c9638b2b115e42d43e29269126e0f8c1938478956725a432487830b16121c2e991a50ed22acc23d891d12d2434c4a18649156e083c55288f5126e159c9b84ab7922624740e58969120610b42e54ab38c52064c481847b0412244c47a81670ace49b253dc1c90b95236e4d087c90f9a1a1453d88da955717942d14aa58be6162c24387871537065c2e948db8f92004c2c58025090e24c44ba89130f06434c324862d070e250c21581c911b617942e98a9b02be05f40f081970326203449b92bf12392a6e3c1802521a60e1c4a188db0bca121498985a291b7244c0e489310856004c012818512d217540b58e9711b60e4c74c4a95832644a253dc685129a29ec4ba4a93885607240f04a7b94f6081410786490b16121c3c185f30ba61e6c0cb81b31262434c242891d11ea244c4a1877b126e071c316842b0b4649a431c881b12c2203c8de4a7b94f6082447a89311206244c86985670c5a250c53ed1f7210e45fa53dc02521a60e1c48e89431262240c489818b085617740b2862d11b2460c228844d07ea2cac49b91ef1245061e0c381ea94e705ac0e38db8937f10bc4df4a6b82d23aea527c19f07c528ce96f8d60945f17bc95249f98346174a4dfc16b0c62355a4dcc5f3234926ce1538798934325bc3424995932a26847b88395204926861c7838d1efd26567b2900d0742405a4a7c947091a252248cc0ab0591245e1ed825b04ba43b446bd09d083513a607184e90a79185e93187030dda1efa309c4a90c66177c2468167237e472c44d88912405180e31a85a2881b167c252440b881a180c20546078daa49e22e5c5d911ad16e635c86f30d09111e2f592b886fb1f1495a8dbc860302c437b93ae80fb01f4083847884af42dc19b408780160054065407d820e181c609807d1342317c09c8be280fb041c30386450c9601f410e8c5e80fb041ca0186071826021c03e864515d2191c57382570aa6184a12bc1070c0e304c0a08c5e843f011c35390cc810f041c3038c13043e33bc64882d505de330c0438cfc843f041c3038c13043e325c16782e9191e021c652421f820e181c60982e1059a50746668087994242da03ec1070c0e317c0838607010e01f410f940b0b9616e49f881c0843f1914325821f18bd021e9f7899480fb095c48b837f06fa01f411886072806041c30b8615132a107405582bf088e009c180808704b20ab2223c6490c96253c48c845b12650c0601386850086021c1e2869f0569095e3039403020e185c30a8995083a29ec7188d01060101f63039403020e185c30a807d055a095c02e8995088e29ec20e870d06012686303810727e2317a4cacc9b1a2a0b84678461399ee327a303c6130c0e2654a0593c2922f041c48b4995877a1cbe2e485b90f35181e083872f0c0e0edc48b4607820e31ac63882e919021cbc1678c670156435463b86070b72168c4ca83b9122d2656a0185b90b9606f45178c51020e31ac63882cf18ce1cbc1748c81216e19241e18c8906ee) (ReplayFast.packedGroup 6 0x11749825199841e4662a27d377023d513615a82af00b209aaa25c8bd10924f64332837480ef1a3425d8077275b4eb4247514b840a064c3c1914aa89317cc057c1c1037a015401e80aea88f00fca22c6a30485510e05882c2a883163c2c481849a270ef4689543f809e00ac0858072a87b1a3445593cf891e4e6643b8830a04f4e649e745a58bce1692807c6f905913dce7b98f6720320e848074f739ee63e041c790269ee70e341ca8f7298f731e463d8624a3ff1e1c8ff52b78f1e179495b543b8a7614fc25980fca8732aac3bd543780a60bf41275399a86e4e6417082e31c854e66a1b8e2d05da4e62a1bc2ef05e20b9471253cfa86e4f3c6fb82f327314f3e17493cea86f3d7470282e71ef950d63649298a8671be4162543182ca2362935c891216a49aa8c7d1af231d50be0ab817ca3b31624a174b8fa3b22e3ca17c58d0ef52e1e2b28b86a85b1b7c0488c80a613158c9844c3581d630d4105860b0c1e14f42e781f891cb23943dd529789c6153406b86330176071c0f4926d1036207c44687fd252d50ae0c9820703fd50a6015868909ee3b1625d848e9d433b0c76283af1d41461e0b584331bad215e8c381cd10ad1bee37d82c6a84f059c97f54238bd619643068dbea83b06841ef541b82ce2362a0cc1970f0e3142a08c3e708e9489e0da81b3244d1b4e36c86d322914c4e44890b526254c0640f9301112e16a4298526781ae42d444887c50e1e499a97cc6070f3d32263ba8c88a1131b6c3cf4c898bca4222551c54b191110f6551843c986b082c61a527d8baa4be23c5c78b24f92a662eb8a98989b0494626515f8bbe457a48bc22b122d422e318908aa5fb153c97e534b8aa24d2a84cc5472131073e2eb81ce913b175c44e51f18bb247c294fc78f253d48062ec92008c27152c30945258a4a1e7a932d2650a3906be1fa81aea817026c002540784aa066aa01c6df09b54fee1dc93f58ec21dea8f9c5bb23e54fce3e687c9138d49b606b926d0a5d4fc61508366a7df155490553ed8f9a2e7a9f0c7cd17314f7e0b485b2a7ab1b1439453d38d5a1dea9e7c2eb1bf92bce3c2879e932f265c0358af2a79b012412253c38da61e7a9dec489090a148a9d7c58f0b1a0e129d5c7c916954e9e3e48a2ca73f42041948568a7231f245e741ef8aa6036c38a930103dd4e3e2b6814e9087159c421538d8bca45129bec377082e0f6c18f8478a6f7006c010848701fa14f2905c891216a035c0f781ed0b62482a9bac04519853fd668c82d519a93f4e8268fd305a63fd29b9c19707bd4dc603f91ce991708c464540818102424a9b6c4e50a7d0f7632383dca6bb12742d1535b81b6277a07cc5130a1214ea079c0f301f14d3643b88bea627035c933d2670b6214c2988c0d5170d4c363918568a563072c958456989ca15a4949530980d60482982c1ed0636211440f51678d0a42748b3530389c649ae06b926aa603207c85a8897115e4d6a958c0d5256145ee0b4917aa4e316f49385239a1da48e401352ef82ce1662970c011004605f296ed063019d4b46216912a89df13bc03c52cd900e467295fc66d070d4ae616c8efaa56b00bc34a8234a5530564953c04903091036025840ca5231e3c95383770f8e105c0ea92dd07b5445e2209116a51b123452352138b46484c8a14aa388922a8a231c46308d23c2a879d0b521e54a2e2328f24a50b08c41178416a4f3039c87652758d4e1a948a05273808605fa936c899104607a2929c54f0952036c92952658d4e1c1292dc4e324b52ebe2b08553175d498633f8704a4a7114438a9314a41f1bf44d082df05d63ec2902c4a9241d480e02a8026a3f3062c0c78a10a39702ec24688caa38b00bc11a40f581ea14728dec34506ae26a20bac5f503c5022604481750375468e286928ca30701ac5dd512b8c6602fc0f15121808a02aca0c82c696532ca406b89a89b7336e40f65117888a2c1a87dc4e50ada1482874c0b903c5439625484bea1ab017407e50cda43e0322862c547250942de12a878f07c542c62b586568937126c5b35059885e292a5a6c45b1699228e3ff88a2a0af1e3c3e3503984922cc23f7c19724e51f663ec87eea03715648d1500d8e0237ba6a1c5e91a8513ae37d84ea9fd740e427b8e3e9f83170c3df4f718bc2445a7b2c5e9095615bc26b4f218fee0482784c7f7023d3a5e12a91f49ceb178490f85009c5f15bc25585e9218a3202711c7ed0fc9374e2af80bd0e0213fa6dcd0b9023d369638e87be9b17190c27180d70a9a31dc0f485af0fae206a6a1c56f0ca934f64558051105d2b1e1a28353158d34e62a580db1911181627188910c0a16bc8fc4d31a04e0eb47b94d2fa7563da4804839b1d852dc63648268963b1a0433e848916392c3633b84870cfa12245864b3396e2115c5994d2b854a336a68dc3e307b61e2c1c3497b940201b44bd4d15809a49d2689c049048534369c683c09a17029c07e4d0182b20e1a67ec26304ca018436445018bc2445c909860289fb13f42fa850099ef13349024cf182b2106a671c5bd0b7e0f7a257c4af0106136a66fc0d70a59335e66b8f2099b71ab4a094cd79d3a069c6b7419b87b60f8c0cd838699a31e3c3e24ccd895e1372664c6f10589330e05580ca997f1ab41214b8f8c8e12ac5c740f981f2009a656ccad056932f6228940c99732d8c03589b4996f)))) (q (q (q (ReplayFast.packedGroup 6 0x234e1cd80c6905b418c06347cf854245921a5c0a717f1089e9b58bdb0d5a4c1c957826d0052013401f834b1bc635bca3f8299105a3c1474e8f3329b23ce466b8ef3044e028c24186b500a201d43f188bd0f9e4f640a983c709be3c62416c2df1d2a3bfc7818ef91dde12eca1481a700a221fc3f58074869709b46e6834b1bde37ac6a3947f05321a4c6f68ddf1bce12ec02881a700ea1f9443b8701091d20a67888de91bc20b746f746999dc23bb416e8ee68ccb1a6425d828d238a20a441688d310d21dac33286d0a9bf537c95cc2ef2571537e78282d51e591db62c8876c9adf35bc16f8d6895db00fc57654dd805613cc76254db89e604644e454d7a9ae3b841768efaa9af0b6c16b8ee6a77719ec3bd53298da24ca403a49f1a7761b424bcc1a712ef25e405e80bf12ed25e64bc80b913e149ae93594d713b1536679c84bb1e65535e05f8982a4d702e405e8a549e233c4478282db1e593c4617982df1df5378e6f182eb05be3bd26f1cf0505a23c421a5cde31bde0b4c6f04175811641ca0b7c0d7038e02e41a5811f0fee1fe4935880f02e903c61058c36811303bc467407f8326022484881c1037a15fc03f816f01e1535686585a6a9a7082c87e52938bd215bc9699292a47f17bc91f52a58bde1e1c95254c7a98e2a62a68cd990c461e8261bc0e9186d41d622083ed20e9533e31881670876109c46c54cd8f0e17cc8e090f90f3529e60c7877f08b629e2a65c4a90aa214c2674cce919ce0f2c65751bf82ce46faa64c7d30fe20372a63c89b11224312a62c2152155530e31892eea98305eca5a52f78c024bda845c1670bb2422aa5fc779271952f631b856b0a3952ee318816703bd52e63c19112a96f46540ee54b599ee1e620b9c1732285215e2f988569ecf08447b351b7869246da2d2c7790b4952ce22e81eca963057c8be54afa6062032a56c5f328e152ae3b8877522692d5e2228b56a95303a49974da58bde1e0c8d2879f0eee1dcc3698da4a94f17bc3cf54a589ca4204255851d024a135aa51c5ef09b952862869358a93f14dc3954d138d5a344c20b933f07721d843ef9438a60b035498240af832602baa4ec6ad1a25526e118822d07b552663e48afe9d8b1a3476254978cca0942265c5c70b76173c2e092fb0556132c370518f9f9a3e941848e848a5b138c8c7852ca92b03ec3df861f0c46150c2e78200a92711e41938cd0a9231e1c2f991c10f361a7c9fa509181224242a47c19102de44a288bc5810b42160a547c58d070d29e69a581f094ef445c53c8a8f087229da53cc437087e29e2519c649146552360ca908ca22f10ec88b548b85be3d1a88fc669223d471634c91c4a913102418383d1160d521e2e99095179952162898708a42b177c97952018f0e2132624c4a90c7e177c2c381670c6248040d587691006202445288870efa48548d845ed8bda084462454838faa50cc9af87bea23b1b843c3911c9e9b3d34833d06720821cc48214f4da08a41243a3904a981b3d349878c0d1f653d367ac8f7d05a63d32a40c00f07113e8e13e8d6a9d430a2413e8f409a633e8c1388f78918b3a844628d309ebf0ebc7af439d87323dca1c9c39d07260ea47b0439d9ed20e74804547f854e456aa3ec2a70dc151ee324878f0ba6186c6de489d8ab6123444e53158952154406b9314811b33e434f89b880f7065c0df83e300f60234a1a50f38b5a43cc40651a18c624682a3cc5f30f06064c325820722ea1824306860f0ba61f0c46081f8a69b081c7b347678be64a921bfc685213a1dcc1bf8766892300b434584bb0b261244829d34d0da13e168298f870d263e12829c69b0d2a414aa3bc20d03f951d63c383dea16318dc85848d7a20e065c8fa878706ee4acc8b1847b0f3e1ddc9a286bf11ad4c5e45b91e5007a06121c0c787032e0f7c2f9916323821a7c1c051d589524c5a208c451197a47542085449a89207faa39c5f3032e1e1c322910f04262e94a2b8f6719f247941dd860909921a7c97d83e105461b82a38c7c5234a36f43cf871f0d3e4522a37c097037d51b60c281be882307242168410a8d7489434240af840e17b4057942aa20f1e1c883546980c6099a057c0af03f547ae2f587830f2d20861f3882123d5519e2e285b7037d4a2e84d9212a31318d484d8500a1ff1ddc85ec69d0f3111960fd91890401118e945846508c63c6a80cc7830f89273619586bf1ad9265e34b8efc92f725ec4cb806f00d227324bdc97b14353e0627884b9091d3d9e2f6865c9dfb164c87f90bd0edd3b060a180cc87670e7c792840308123bea1d8c6730dc10e7e20184071df90c0e1818234873700540068096872b0e7c1cd83b3075e0e54760439fa0320ec47c0839f1ec10ec61cb83b11ecd406674f8ea307323aa21d9c39b1d7a0e74769439b87660eb41cd9018a71300540068092a6cf4d9c9c482f305ba37d2764d467006a00e476454679d4600dc7bb416d82a605b21bac75b06e9519634c83b3006a08d2a31c00d048151863478234a8970f2ca25545f84e208d292ad35924aa135aa2ec62304014bce1f692f2a8b7082c98e52078af6481aa2cc21122e945ae2ef916a9e13035c9898f08a8af084c8ba5303912242d40e39302986b15cc61a4ca5a8aa32942c254558bde17ac2c25453802e007408046e58dca09a435f84daa8a302c41655305838e) (ReplayFast.packedGroup 6 0x53963d28974a95f0274a57890282eb080c0ba54af8c563bfe3e589749273006c0108013004a30fa315c19308dd027634086830cde19f433b809d11b6069477e862b12d217aca1a94e48c5719340c4818d295e1e0c3e589388a93121400980250bca18e477f9140813b069448e809d1dfa244ca678968813b027485a88af0876062c4b2896f0bba15244b08913084e533c31681eb12d250c40af94bf126115262a4862a927325c449c819f29bd539ea7185caa9cb24dc48983ed1e4d538e3b48be29dfb121400980250c063bf45b354e1838e44f689e919ca9bf1e1ca5754d98bca1de42d352d58ef2179c96a54af8c8a17ac63554ad833e51d2a23c2a9288d513e340866f0ef626e234cd4df0d31512e0378d5aa86b1e1c325819f18d550a634094278d0619bc33e867711b54d260e393492535506e30d86150ba54feea27864ea6ef10b48745309a6ee4c2253ec62d14f94fde39f87410e663ff2923d3572889276e0c5924690cf02fc05c89da88bf117c43382baa7c70c946b653d98fb63c328e2c3a923894f2635693faa76f0124120538b911e13ea8cdd1ab233505d60c98174a643225c86241cf8952073a20cc36b08314c1e299872a9df31e3c77c5127831a0db489352d582f2169a916c179297d47fe3bc8f70a1330ca41b2452d81ae0d5c94b85b10a5931de44584fe91bb1dfc22c90988efb067c8ff45fd89521c4406b92d5254116d603580d724a22374366879f0efa4d2c2da85fd25411ed61f98169233916be31981c70c82138c2a68c77254249b42d7881b0f6a1f5a8bec1c7295e45f28aec5df22b91286250922d03754bfe2de87bea5d718dca2b52bb842a11fa95cc5731ecd49fe9ab9306a48f177c0359250a30b18c48c250698c6602ec0e392eb20d1478e74a84711ad1430e86194349147059c0358a9911464dba8e4c21328453c0e0e380d51e0546be0e385ca8a03004497085008b670c84a21442182d616ca0f5c1c718122fdc0f541c3838610828cbd13b0355214e1f48852a25b4e2c1c483c5001e4f2255bcab70781440e33a8791070e0f7a867c03d248d3ce631681c72506465a799c3ed031a3c9e89f8f11a276455a762c0311d893c1e107927e9e070d1c05d8db89dff168c77ec77902f93bee00d8025034631aa77cceef1b793bde2f2879e9deb01ac25480d90aa204848d785309ddf1e0c2f786d30f3d3ba67508d869dc716b43274ee18f06406495d8dbc9d831e0ca564e9d9f2639e41848fb28943012c250481980d2206274ac1c70bb2509a6f5c5dd1855378e1328cb10d8e1f126efc1ff03fa17443118dbc913b18bc44e434180d247220f6c34103d9373610a93209adf08246cc4d698c62506a624c437225916a627f85a90e6614aa4f8c06b189123560e392fe87af16ac1eb462b8c56193a419c30900a642ec06e87f5106d20063758832894b50ec08140cb8a1a33da001d2b900060b7c4008ddd01963ba41698ee30d221292469c32727c52336038856500e92006065800305a60b7437e88291e4e3c2c86582a71e561a443a38f288ed7069c01680748d23050c28680cc894b1d2c77543758bce4502113c13b0199054e01d813b2529032e349800305a60b7495c86fd0d3220a4785804502a609b415282a7053235ac7958ef1006212ec35a816d061239840538129019613b48298ec482db12ec01887012879054e37e92b90d3220a400182dd282a1d1479540039df21bf495c8ee102da12dc0a98eff0d26089c2528f0710523bec0229415074a090411e8f030cd21a4474a83b71dee1d6c3b588cd11aa22f4424887d219e3bbc400848f000600c41ba8d69078e4eda400c6fd02a63bfc4148efb05d23bd427684f11d823c02348c0371bbd12963568241008a20a2113c1531dfe05b425b92b91dc21bf41368efb05d23bd415282991ad23bbc0188051094a089c5ed83b907163bf2252d2b91dc23bec1748ef502a60a948f1816c82a74ae477086af02a635a4a048aed0d21054e77c92b91dc2013435782450716432c136816d096e12947838bdb07723a5477d8ef7005a069c17481531dea0a6477780511d39129695c8ee1219612947778299053a1a466b78ef4894b1a4495c8ee1219609b40b684b700a2129474a802d034e01d43f588691df60ba477a82a722063c0a344c1532895129634892b91dc2432c136804d0d5e09140b684b7076e3bec77b82e907963bd41538f030d6a27c48f6416da5723b844698d691b9a378c13682a705323c0c7778ef90d121ad46f58eff0d5e013425282450b220e2c0b68f0710020edc77b83cb0ede4f646f6c8bd1199200602686af048a05b4252938d21c105b61c5804d0d5e12942c8840d07723a5477b802d034e054c0b6944b100137ae6e692b91dc2378c1538f0305323bbc35a88d31ad2014477c826d006212ec6f5838b1bda3c1c5ed83b91dfb3a5477b81a702a63a7603a944b0fc537b61c584bb0d1212443688e95117e0edc45393f71ded37ae37e92b91dc237346f182a7044e1e626f1d2b91dc21bf46f18f03282a20a26f1c8d31ad24ae477090cb1dfe12ec77c829515e9378602886b5050209426efd0cb1dfe1a4c0228cdb047a3c1c1c58efc9b9b3bd41748efa9adf1d2478148d3a5723b84a048f0311a61d2477a48d3a5723b8401f86fd054a20a409d88d29a8f02545fcc015018d)) (q (ReplayFast.packedGroup 6 0x163c939525798ae069c5f746898d121f8a907c52916d620dc3fa80de9c0b0b3c7214df59bea381470782dd1c49381617982df1f6537d67168fb905b63fc24d0d20f13420b447e242cd859a0b8c17582d11ea90b366fa8e05059a387a6fac2d305ca37d2699c4f71a65485e35291d8a38b19a433587269ee713d469a4f038036008407e4ea99d52157c2ae89ce9d5327242b38baa918b157c78143ab8972536a1cec8c51d520eac75183a91da50e4e1ce83931ee5184e00b801d01f90e761ce86129d5323141d583a1074a3aa28dfc30b27d5234e14f88d2a31339147bf82f1209543a60ac817e9c530d5c1a289a698c7318c7144b299652400c3a2900496531ccc39c9000932f2ca406a935a89f70d3c27d4101814e04ac29b805d020100de01b89969f0308240724f6d806250f203bc03100ed39d62548e74958b00ac56245af8bbe16ba79fc5d9237d3cd62f091889e631e3ca4146938d263e02046c7830119124e34d84929e330a248e24f078dd63c325fbc5d929852c362448bf689d72c3404e40ed81da027205ac0b509d51bee05a86fa991318e46444b7596ea0272782c32b1ada19cc9da46058c7e181273ac5d725f932460ea8c9097ef4dec04e4b4d8c6a39d2224c4491699124e01c8492924f2fdc61849258f0602345a985f320322494391809d125e51c2492c927124a3b8277fc7850d7e33e277bc6690cea1e1436a8ef70ef5113e316844e9de709841f14e63886243a272fc03b25291e2e3d6878a9be3069c03a48d380b2234a68dc33127712d6e7b682811e7d2d6631c935c94f315fc5ac858292cb35fc3998d8092c319ac9dd495d865e4f124aac19f1a35254e7988f191e0a5224779494781d64cba49cc7232929243e391819301f6525410085cd242d23fe2f9820524dd0f5e215836d089a072c0c783e9286223542fb83d691ef20348d0842b21a62e32476c1970bce3c1a2d7c55124ad151e05c8b5a89f702e408f41d9a2820ef42d14079a18a224c446863309c618fc24694c700f2076427d409d813a517449c409d8a8e027486989748a8f3bfca1489650cfa19dc3d985af0c6e23dc2a388ed0ca21c94337867d0e061c445bb905a91db50a42d7863711fe23b42bf920c91ff50a447b85af0c6e1ecc4b2867d0cee19bc10a87250e061c449b348eda85223dc47688ef842a4c72476d4290b5e19bc33e86370e061ecc33b872511ee51744b280130042006c07f80c911da1c442428e631e763cd46f880d709ee23ba476c5eb090a004c243801b0426194447645478bd6121400984870036151490682150426151c476c4d526c6135a2a3c547128e15444a945478a9a151c47648f79dfe25322d7ceff129a50a42f58965298a515c32a8efd0a8a23dc48789e311fe071c0c585af20f217f44aa45af921e16bc4ae48f7922650a4a6288f5038e004ca149457004a3bf40bf85eb0caa151400d945d0042531407f896511ee258498180bb101a52ec48148f792ca035c0e387b3285219f433b90790e4a397c47d85fd0bae29e40c494df11ed397e06b81670e22397a04ec09d12854bbe2ec86311036423ca7192ee91cf116c3bf88e720c95176a2e8eff813a3bfc8698942a8bb50a44a68bdf12ea2594388866f0cfa083485586370e0619dc5ef872526cf2ddc79d53638dbe024a9aac5ef09b54c8606d94b2a3631b3c8d852cb8c722aaa941c16725e52d76a14867d0cde1c145ae526d8316071c965525383a251da8e4c44d031e061a7afc21521653c5e10a93189b17080c0c99170986f30c44b04b1d8c062f6c5b34ad78396494a4b5c7a1033e51724adc06b12b617bc4a2495b890a121c033806b28062512080c331020125660e4862d23ee02e421693628b431de42d0439f9e4a0e7c78b48e3841230da3ddc4850d0219bc1df94388c4f2b5c9b346139ee6184c7af83928c273dcc1d28392889f4a0c94d416f82de25ba04ec09d285105be3168912813b02744a6816f089e515c31b8960889f05bca2b860f17e2191455289650c7e138c22791c929ca244c0e48079103624e49348936889f2e844b4416f9dfa25a40b78013004a008400d8c3f12ca02744a68613122617ac5ef94e5286a138c31f81c900f2238c4ba89370e22113c3bf87ba8c2702744a686130802008400d89610c6e42ac10680ff2641184e2f5821522a625820b7c09d12ca05bc4a689030c26138c32286270316072c0f385eb0c8a1e0c4ad8efb0c1a334432a870f0a8a49b447a4627804200940f3840103ae072c2c594e5163a189c47c88f48c273bf40f38215298a4c74306895b29ca240c4ac861292b717ac322878324123bea309c91512d6184c4ad495989c6072c31f92591036207c03c88972272255247cc18b1b1505be0e581e7013a10044b280210036256408480d701fe258499088f90316155c950881f112e1ff483c816ea64318dc2f586450cfa162c01280210cee19bc83c81d7163a1e0c77d8cd10f3e4d54370835904aa0b24199495992c217ac31b895929d223aa4acc6372156085447a4947928e0854477416f928a12a403585310e82048204ec09d120605bca148645154a24da0b7c965013a52bc49c9429120625642f5891312c2109c9d4915911ea15140b74959a9d651647b3857b1dfe244c306895920da1f0c40f870f264153ae0c78913252e23d2a74c5790ca9) (ReplayFast.packedGroup 6 0x664100901d201210fc1e88b1b1f320c942368fe4833314d43d58a1502ca2d544a0893d0f4e0e0c56581e7084606640fb83e7203a39f48048ec3087e0dbc0be8029008600f47198da10142042c02794c895971eac21186231b322b2c5aa83e71e352b2e3e68aca98a706240c98a1107e62052565c7ab0f4e188c6cc83830846183478a836d21562dba29ac7ab08461e9c52585350706312452445359222244c3d5842308c218345658a3b0a6a31942f590ab0caa323410b81350ae6314c52c4c8d8f4e1ea430d8649032e17cc8e08eef0c0e4beca6645358f56292c5658a3b084610e43d48623033e08046cc878f19a214d4632c7cd14bd14d6103853513e6060452e81691d8d314e3d58a4b0872188c73f80db1462067c1004c39862e0c2c73f94511f8d2b2e3c787ab0f4e2b2c0cd4c0f9b2e0a047f74afd8652334256cc19f01d20802565c7ab1496108c3118255146e0fc412a8a3704c2407421d8a31033e08049f180e91fca0d444c1442388464162547c58f151d298e2b584e5247a477a500c5f322c51a9e3538d331a6d1cde50087370e9e34ea500cd410e8634da17fcacb08b6298a126c2ff04990b8e50082e294df2b6457e845b14dd28fe62c8d450b2634d2500ca3f14012f9e39b8d24947f0b44514d2db00011dbe117858d0b161dba511cc9505063422500c2e713df0bac69049ed845e16342c586f10d521a123b7c6f1233d1a5613d869485c70b8c1738c948d4f13cc7b9468985364f9a1e4c5c30b8a0f7a126c6b70499091e30d8fc0806f170c2db879e80030004646861d0c36332c1238037076e107c1e4403798a600046468689048e16242e285b70d4e0ee4672803713de334c2c9869713da4de43b781bf144d1dbe1368689048e0e2c2488cc100023234115920328120a6c61c8cd919561a546f6876e93db332c24889ed198127be0008c8d0d12124466085891a2a087c2868cdd0e9e335201bccc70b12170c2db81a717ce00dc669939b0f3900de6728ccb0922330401b89ed85d2337201bc49119820004646822b0d12069c5f392031872319409c85890b26278c08a8cd5034a091c1c58513246212dc01b46a78c36187420f8ccb0793331466385c30b8a333c1ef83c908062d52344c4911982332c1738c0e848f186c30e841d048d197e2c4858f0b8a16dca3642478b1a163c1c382470cbe331c6078cc51996000464685c30b8a0e341f089ed17ce00fc14d823c8cbf33146658001191a170c2e2804513de331c1f0838d0cbe0a74a2242478b1a163c1c38cc519961a242c6858f070e33141238c0f198e27bc5f38001191a01142488cc1051e2804a2286a6940327bc0008c8d0cbe0a7465583cb1675197e5f38001191a336432f8b410b1217042db84db09ba143468a49ef892233040008c8d267a3374a23874919b1091e2c6858f070e33146658001191a27bc5f3803f047a0a6c6558cc707960e34665824718a6076c51f49ef8b1a163c1c38cc519961a244f6c0671996000464685c50b6e331c4f78c53037e076c0d389ec93df16242c792a68d4f33640338001191a17042db87df19a6136c25d8ace8d130e3466344918d4e2f9c0008c8d0c3a186c2e285b709222f6c629868919b64dac6658c0f0772076c662841f198e06fc0d38f6d13dd1a263538be7000232342488bdb18a600b41368299054e32ac6638cd900a21ad43448cd3097637c43f188bd04a20f1c1e584df19891a260288001191a2f6c629802d0b1243048fd84b707160ee46f88689198912460008c8d0b8616dc672849114020a9c3ce4a018002323402485c30b6e0904351879c8923331c3538be718a600b40008c8d0b1217142db81a7037e28041368299054e32ac66c80510d6a1a2c2488cd3218212dc9944a018d4e2f9c0d38001191a186c30c85890b82170c8658cd30b26280413e8295195633645339119064e319c670854314521c445114f6d8806333a353c001191a170c2db8aed28121ab43ce46958d6a50da1b8c6b906e1197e2c4865e8ccb12ec7b64001998e332c00082e119810dc62c6858b0d3a4ab2000c371000232ac116858d0b161a5467086c511a62f9c8d186eb0d0a1a7435286a719b233943328cd2a3474d6c66548498dd61ca234ac70f000232ac30c85c10d2a150c88c91a28d2b1a548f68849000232ac2e185b7242e4f9c35f879ea42f1c3c30d85c30f7e21245f3828915fa1c5456551ed800232ac15091a38e723362424c00119560c9c6708ccb05da4d6c607873f290a335234ac7b9199d197e25b84bb097a334c8d18cd48713170c2db879c86e30e2c1d383a918a633941c48371181d0e26021944086e3485c1788cdc848f00f4a2040078b12163c01e93628003000434d86950d1e334c66e8cd90e123c1c2858ce10e7e3352000c0011062209c2e185c5048e0f8c1b8945f005200bc01a8be718a64d9c63240018b86171412383e306e2333c1e782710b12001c4248825000247b41288cd90cbe517c01c802f19a64e6c5f3400184e21624000805128be51845f3869b19b24e6c669437380a60c4c125437187160e3c9d78cc4800f332c66783cf0b86171412383e304e2187430d858d0b1e0e8420e8389198a100c1b88373000e525a901c03b0b16163c0539202a6cf16242c79363836e05fa9aed35b19460b74646535b85de0b5466e52fd8b12))) (q (q (ReplayFast.packedGroup 6 0x24f407588f1136a23d42b08ef913a124f648d891d152e158477c8aac91b315842f78b7e86fb034c8fb8a7d115e26f485a80eb23c22a820fec0d30ace47dc45c87ff09f501e65208199167e01e454581fd203226b43de862311b208042df892f12620df48c548d997be2d243118bf1141624bc49880d308f20cec1cf8eef16810e7e984894083fb066459f862300f22a2c3d58b3d0f4e1ea499182091ade2c140fe8b3b07065144225839e80f3066459f8a410f562cf446c8b41127a311c505818b0bbe01e459d844d168626845a44b43842a11ea03cc7a30c1a33443878c4916923d7c10a8dcd2632196c5a38b451686151403c4c498ac218b43d58b3d118e45845824c47927a066459f8c39841e11ea49ec8d91682066459f8a410f562cf430689ad127a515c5a489410ac622bc85a926925622cec582878f2582499c5a24bcd801e025a49eca0b135a23645a08a410f562cf449e8b490ac6256257ec783258123e622888c491b31eac59e8a410392066459f87a30c1a236483c85e9240e515c5a18655135a282c31988f90ade2d12565c20f032e45c246cc7ab167a24bc49888d9089a3be459d48d98f562cf45208199167e2d2446c89ad148218b40e4842d0172078c71d880d019a42d49f792b1168a4c3458248d98c5a1eac59e81c9085a3c941078a0b281a35a446c881b168e057c40785e322562d0a519c567258d26862b0844e928318b445d419983321f345a4893d925e24c422349238c1a17ac32a90ab0f061ea430d8649203239fc0fb8537179a174a490c7830bd62f8c40ac69f0f3d1eee770879e8a6b1b0c25a407b8f561e9c3c78535032e314430d86490be62a94223819b1b1206fc10e86c900f6022c9f34535832e11b668083de88471e9c3d588b71a02362220ccfd520250ece0128013090a05f455541fb8326081c0fd41bda40e085a0ccc3b303321eac21181bd08c23c9480e821b07e60f964818901088d06f61d981990f56108c23081bd0876250c49f8a15088e0fcc10d8f1a876711b40cc84610f5601ec1d981bd087611046c48b5480f717cc3c187a70f56187c30d864904620e0c6808aa5032e111c45b81bf043a051c096923300f50ece3d584231e4a1eac29a8199076617cc3c1846d08461e7c2f987830f4e18341f2822b0d461064923877b235910663d387a90f56311c3038943189224da1f2c5f3034a1e0c3d387a90c1a19241f28c471596071c20c81b7036631ac303822d126a0ab419d882088330e4c69787bb07ce24d430343e587261a7c2f9861b0c92248c4909149191a4bec56d81b307ce34ba1d9c7ab084610621a8c7df0d5a50e20dec1990f562a8421187a7037a0e0c6248a96837b1e0c23681990f4e1eac0de940714e106f60cc81bd13fe0fcc29a846d0f061eac21184610f4e18341a983b3215617ac10b8655240e052c0a3835115590ece4ff81651542086c55e8e9b102a34040c483b307c906f60cc846d123a246c3d5842308c21e9c30d85f3188e065c5198d89088e29c468083f106a606f493d93dd1fc90ece78a8f0b063e0eca236c46d03321eac2118461127a2a0458d843b12824074792847307ce2bf47f4494195021eac58d843b203a0f9c6688b0a927b1eac0cc89a108c2108c49e847307ce11b43d387a91fd225047928afd8f7a1e9c3d487ab15fa0a8436d86d503361ca449a89370e392bf63cf8cf90bd6086a565c91b123a27fc3038cf89343111421c8aa092833fa481a8c391f420a647ba83a7071e3b1c6809010927b24f4222901c927b1eac5508439203911b60cc85350f56108c2368aa1150229c421c841888db071c236843b127a1064564493d868a11b421d8821127a0fc41f9892312422b6c6468a02927b10ec80e446d8f562c6c570844508330fc480e435180de365a0ccc7ab08c21e9c3d48623159606643c7819f04020d44326846d28a224f411080eb024e04cc04e930b083208f4007838707ca346c66844198f1e1e9c3d487ab18a20f8c1ef825d1a021a1420c937f1bea11a44d0493d8f561ea40cc8623033e080423694510f1e314421187a7127a0f8c1ef825d20ee340401286850832446c344829f181924f63c7861b0c920f8c02e82670be61b22236c7ab0332067c31187a704021e3c236819a88331aa4352839c86a3188c3d584230a6a2b2c0cc83510832067c100878f08da0f8a2d5d2650e1110660cf87a70f562cc41038a0907e6059420c8d7a86a30d440cc819f0f1e2b2c29a87ab08461e9c21c8b8d040e28541f9816507be10666808ec286a30664311819f04021e3c6288acb0a6a1eac21187a70f5218341a884190b5641dc68080251d8e05940b58a2b144e082c2f090ad0b46450ca2984b1266516ae92681988833067c103896f0f1e314464643518332188c0cf82010f1e2b2c29a87ab08461e8c56c85ab040e311c5c689e515fe0fc41a884751fd221ac192885f08320f922d5c62303322b640cf82010a6a1eac21187a70b563404763816512fa0d5c57e8fe88b571e3c1f2846d86623342232c3f320390f4661585ab224d06663d587a707062b2c29a842303320f443d58423189228441f98937126a188c80e8439161611942238b6e88cb11843268c5308c90f463d587a707063124103836f8f9a2dba0ccc7ab1596066410387cd171906663d58b5507ce1e9c1c184230c46) (ReplayFast.packedGroup 6 0x1e62f281af0eea1e5a00cc3d70f1e00641d989f31222244c0cc8a4d00f21e9c3d59019256e3be4223819b030229745288a5f0d8a05a494f842128ea41dc00b800f092e1da43cc86db146e02641fa944a892f18a40b487ab1496188c93e908f1162125c5188d6f1176260a24bc16924fa226c85a917b197a0fd451d90b7146d108e40a9162884316fc40a918a87af00641d989f30f56292c03c87a7070629241f4836d07ae40643c189111226192421043d7830229ac52e43b38032244c48883318f4e40645a9808d0b7106be350869f228101ee2ed85611e71006680c83b3003201e43d5807b035e28ac1eb932b14221e9c1c18901120628543de864908420604513833102d627fc2268ebe8843188c30685e510961e7c35c88de86630ecc00c80790f5601ec0d78a2b07ae4cac50887a7070624044818a150f7a188c0c08a2702d63aec75f844b079e28247559471066248aa1ebc7ab142a072421589011206188c95b8ef9144e28740b583d713fe35bc4be91a1210e25021ebc5d50c5a302440788b10ac2193a1d9c07b035e01e43d387ab0c4618343248bf113722d4c04686b90ef611ec10188df127e25b448d822b0766506449a43b388560f1c1c1836d089a063c80581eb06fb0e9c7b14203890a11bc0fec1b3155506b62b3864e80f706bc00c80790332188c5d18a1700f62aa40c991e70402080c4e2894d12961ef43d387a90c36183432485f30ba61b0c46085390d0a1b4c24c8b990f2e2e7c2aa8769084101ee03c81990f562de42158019142e1e9c0f381ad00f6108a0d7c01900f206643d387ab0c1a06bc5bc8a17085645bc8ba8aa900f606b65bc838316be0db40d641af80321834a2b83e4835b1134808401980321eac0d68b8d127e250c2234019835a00644b6896f035e01e43d387ab03fa2cc41be8bd1256e0e0c5b783e906da112c805437d92da25bc0e4842b0f7a1e9c3d586230bb2468447b85cb102242d43b48807197a30ac55e8b6f033e08043cc819b0b721b6c68d41fd92da25bc0e4842b0f7a1c3c3d387a3258244d45e581fd178632245e885d92342172c408876910e2201c6158b6f1df2458c5dc85bf0f3242dc36691b315fd07f60e486330c0a20348bf401983fa47f403c842b034a1e9c30683b317c61dd41be8bdf092e00641eb44978ade1c742b585008033149c00c43d782ca2ad44b183d7256e2da200cc1fd2166069403c842b06fa08545ef860d17c61dd41d981650f4e125c29891350032007c970891b11e203fc06b8e5a8a6305944948a81256e0f5c58544978f520bd43948679088d0df630685e117c61dd41d990b30f7a06643d386230c92252ca5588df0e3a2c7c3618b99283606241be89c5042e0364491819f08962d7a1bed20704162e5456b8aa883fb06640fe8497042a0df224bc60d215507f630690ab0c1a01e40d79221033207f41bec94b129a111a0fec653039210ac3de81fd12d2259c22341fd97be069432485d92342172c408876910e2201c88791eb18563bec49a86cd0da62d8c65c915e835f01e40d681990c1a15140fe837d2442149c04e8165174625b42a78557177206bc55e83d71df22dba1bec545035a0664306865b08f62e8a0fec1ad00f206643d381fd174625bc4b68bcb0e3a1c8c59884970b62279436e853106f91b760d78531157916c6306856509322ee2298c96d12de05941eb92b716dd125e4b6896f03322e8c0e48079085606940c08bd10bb2125c8d088f7102242d44038cbd18562af45b781af1df214be2b28bb8892f01e40b28e9a86fb2af40758dde83fb15143069220835f2f7c10489e4835b01e40cc81af03fa17740b287bd0f4e1ea43d5849706fa2e142a991f71166201c6f581ad16aa0fd40cd8ae10d8a095439444978f56188c0c4818b04022a841bec9a114f907f63d5862303fa06240c6818b04022a8449e8a7c83fb1c8c31686230c3e07f48bf885314fa20342a290b50a7a173c2558201127a32f42b08b2283fb07f439185dd02ca1ef43d387ab0c46187c4a1893f16f22c6c38e837d04022a8406a89bd18762dfc2b091f71166201c23c81ab06be01bc57041fd8bba18b43de87a70f56188c30f81fd128624fc38e837d04022a840e381e9103a42d440388af1bd6193c5aa85610a5d0df62ee81650b7e173c29e854523ee22cc40381ad07ea422457041fd8c46187c4298a7d11b215149118200835f1eac06981fd06fa06bc49f88530b610df60c487ab1286214c53e88d9033e24da0d7c0d30a6214dc39181890b7e177431681650f4e1ea43d5871d092e47dc53e837d116622e458d81af100e1ffc5c38ae103562dfc36e806721e9125e0c485bf01a61eac24b8bb310a623640cf8b469767159c4de4b478ace26d224bc0d30f56183407585610aba125c42988d8892f2dfc5c0849729492366316917f0392203485a81e9127914c638789a10a6116c6a4d89348a6302743d591f714fa22bc459893f170a224440385311bd612a45aa852f9df22dfa0fec0d30e1e1eac31181fd11b226848fb8a7d115e22cc5bc8b85137a42d444888070a6214bc6f585b10c022d540f48d6f1541268604e87ab0aa615845c28bb312c6214c77c8b6891b307f43de87ab0a72506c1be88d910a626840c58b4701d624f25a3c5610bde27424d0c62d22fe203485a885303921eac1be80d303d2)) (q (ReplayFast.packedGroup 6 0x1c04727482388962f043eb89e31046336c3eb89e300d6112c5e0855b096e02ec4f1844b17821c240668cab0e02393c6a7835923b5208e46c8ab88faf16d410a87d7263a2eda3ebc5b5042a10442258bc10c66237456b920d0a8a15cc5e3872b0c7e138c55d871119064314449889910462ae40e391c30f6e1f5a55dcabb165e2f249208cd295af08545e0924308fe16f432e8709028602fc80648dd8b6a085487844118b6a2b5c5c58bdf082208342258bc12156183c46e8cdd93c6336e05d8cd891bb08346cc8b6d17be2f4c61a931d26462f1c5db88dd16592b5e2da8a2717162ae40c5844b178218cc56b89e3252e23e45e38b2d15fa2f4c92c881b101e0cf256bcab90316085498e920d176e15cc5e38ad721e22cb266cc709019a403266ac7830c2f48a430b4ccf838e072454e4cc1957223e459645b58b6a32f66608bd08b03324c2c04cab8e120334380834f1c592f26597926d179131ce30f8621083516d652e8b8b144e2f442258bc10b6a203c458855d23ed2a6e00c92088b6b0724968444b89da112c2da92eb17a116d654d925d0b6a2a6c83c8bb6975f1e643c0877a8b6b16d44558a9a8b6b2a6c1068ab9153618dc91085450bd608542da89e2968f10cc44245b5978e289c0c585df0c8612a42da4a9b89da112c5e844c38aca12a4a658895113221c43ff84c30ea604824acc7771dc123666398b2c910b07748ca81228bb70e4480e444b94ba021604293ec8573192ca0c8aa510ad023604888d8810b0ae46558bc1197a18b44dc8b53229602342278ab90896206c85a880f115e021419e89e2810b18b42168c0902be46645a38085176e1b8494385db0ce6367c32787050c1a22145d7444f8be6506454d8cce88972db49348ab8867b07249bb42b9a7da0ae4655864d17820cf465e878f19a236f4960871b0e3e183430f8019013a526c77c8351226643fc3cc83330d420c9c28d852308fe05042c1433d997a289c3c18dbd0c460cf499189e30ace256219ed0190e46289c5b68bc71572154c226844e85734fb415c833d195510463d28bd2867b32f45968a270f1e36f431187a319a210440cf8d6f04020f8c4f180d31a3628bc19e4411944e104455c42b999562db45968cbd089610b415c8783080236f4a198fc699a7036c9024ccf8be64af44a04ccba9220f7a663c543013933161ae93a29983434c65e433d965a2edc19e839e997b1f245e940c58316111494d40c3818603124a3c209128d32e605c81dc99571f245e990d31715078e05c843303c523de45c87ff11ed034603780d0991b035c9058f2098e7159406a931121724782635c70115f1314e6298c6b1ef60bcc7014c6b85de0bc47204c539ca63e2c1769046989309d46c241ffa1fa07fa623c5df00de46c261dcb21179e1c5459a4b218e262c825f8c0b50c492ed603583f32326048a5d9c93f1222109c4a54bab8c0614348fe4b3d967a2cfa5c9c04528892cf6520842716792e1e6eb8ecf05be3ac220fc60f083d2d1e1079280819f002c00a80ce964704e424043059fa20c14738453b890e122429d809c960730345818b23059e0ba47aa4b239eba0b747a34b03981a4c3c1778c7295df16ec8eb4ae380722b0e34d830280470044011817f19152ad60e3818b1e2252ea503cdf5140e2ad41688e04956b281c7e782e71c3d281e17482eb05a63852492c2fd1f1d226e4928a0689fb156424684fc859b0b3444d4aafa55e29d495f4a95a4fe4502199c78723160f8a12ac255055a0ccc09c803b2151226e44d8a9505e2522a54acdf705b2383a199c2ad066604e472f4a858ed2458a53ac01d001e031a535c03d02f9292635692ae86fb29241be8ebe94930e3c1c88ea4948f1e0ca534a11a5fe33f2227c18b0bba113a504c06b14d927fe3c984c892a347d482b83770d8a25424d0c72b238a38ba4aac67521cd254613282670f1e5072121c0491a0219b412143a9a03a3dd44a883a9074e40dc1dd8ec692a340747ba838f202107fe996819f03fe25548818d6c92831e0c00c8dbc927b159c79c42ff95c60bfc56147898cd219cc3c44085841e02140dd4081832a0202494c6390bca4502493c92720c9248e10281932892479a480c4a30b4d23de05c91b6910b139444248d9a23606ec0c9821c916b1fdc3fe90b5116a3b8c0f448ab8bd62fd244dc2cd1eba3ee416b8e2c90e7430c1f0481590e6398a0eac2c70df60b140ea86248f7b181c3cc4605840e2a5228ec9d3176a035c55744dd8d522bb428584dc81c7174c071860489230e2c0c240e381c6174c2c48137025e124426ed0c121960a9c26e44918266317416b82f109224ec463f40e3826604dc2e98c790ba6181409481370c32182428e812f09ae04cc32b80e317ba31d425c84f317261f345d540e38ba6181409481370c32182428e812f09ae04cc32b835f17ba31d425c84f312a22bbc5d58ba901c614ec5f68d1b0006318463f828106e231f236ec3cf148d18160948133180516c60158d3c8a7304a499d45158a2a4d62298c5e50ba51406351947c897b17bc26b44999662125e3e68b1e87af027439493370e4900b602888ab097a00b441743b39b5236442048d9c86a31e9c3d491350f11097653a825d15090d0694a800b267509762268451160506be0059244833705941fa8340833352741a8416984ba0f8a04cc00d2469) (ReplayFast.packedGroup 6 0x4c743e584a0820b1dfc3209065031e0412250c591178a2f3c5dd8e75091a057c9408b0107d6128478f4adf8f962dca54fcadf28b61f2c5e28a2d153e2eea56fc7cb145a41d45604adb8bb24a0a54fc18d07da47c2549c57b1e6d29de06293da949f1e1c0cb8cca8bff02eca5b906e881f1b3c61443cd8bae12a49a58cdf079a17fc2074963a0da206c4078e6292bf175c8e547b58f6a44ec8d049578c6e15ac8ef4935888a35a2490c22129a12366318915721ba3cfa44ed463058d20ee3c78a4e902b39e48a38fb28f8b153446c47a38a0e14443124191802e064494c471f9162203c549452d8e963fb214bc4c92185031606282970e3d0b161628c0c852f25042f987830c9224843cf829728322a9477044718a8a155c8ac8bbe852f2a745f1877321a62a7c238852d0f0617cc3cf90190d720d5c4908a771b7a1ea414b872916562fd4462895e8a5b2a743c185f30f3e248448d891d1dc111c65f187730f06248454e86311572205429687c4852f17cc30686550a8a1ea430d87830f3e1b345f187730ed224843248297126e45243038eef25f62b6c5b1818900da175c928889d16d22fd45b24297838e190c2f9906d031e206c40e90b5101e21844358297013a250c5fa8427186d0a5e41d860d21561ea43d1861b0f0617cc3cf86cd17c61dcc49086492292181c77792fb032206cc49a842708e2310c5708b7f046601b414b49358b0e30c423a83eb15f22b8457a8bf5081e175c57d83cd268d14b60e3870f0e462b6449f893512c610ec0c785570a5a4c544af907912ad205655c83570f0617cc3cf892112362a8454b891d15b2072421384370f861ea43038a7107d6205256cc723013a44d254fca9f0f0617cc3cf892111ea23c47704a9f8422508a54ec5f30f0619240c99479269a45bc30485d3099247ca534d1490f8528760af81db14d2446a4fec0190f4126661ab835313311c7e3e6871e937711842178b3c92a33e943a28fa68e3f1c7c4a0493994021da425f471f818a17cc3c1879b0f3e1ddc4b6896f1dc112fe0e3863103c243cc6d943e5884e2e32062c0c5097e0f94230871f042e508a38fc78b0e3e434c8de8939084e11c45aa94e3237124e649c8b550392539a49cc1670bb206341f692f31e4e201c58d886f23191e2e2f58783033e50d462884468e3f434c3c18ab912721f1438f871b013a11844a8878b1766111a4a8c935088d1e2e2f587831b7a183432a861f013a1f140b385d9031a0fb497991bb1e4e20143b4893f101e47ac1eb81dd0d421b4c34e80b70a4615fa25fc4bf0f1522d68d091b5282112fe06287cd116a12fc56c87d5157a533c8f18445163122d63e690d3097e059c3c186310f8a22d439189bb299e254245ac427116926ee54f89bb1706071c0c58d4d254112fe23082210f06490ca6887cd13f9031631880c5153a434c2f5820b186a516c231865d2156151430687c30e1e2b7c5128a1d1442431425485d7091a225447088710e8a12fa56fd0ab0c1a1f0c387816715be2e145bf94c717012a7606287cd14561f343c18a9d15b2067c66887a10c461ea410083e301d64f5256cc783248627f254ec783248636f44fe862315b127f65c68f3316dd23962a78c46818b239406285eb08c627f455885eb08c62884a67907521a62d3a4fec5eb08c62ae43ea8a9d162e27f254ec5eb08c62884a6791e3088a2c4a062c0c512a31f3455e40c5818a1e2e3e68a2a818b1f3406244638af24562062c4610436118c062907516dd118e2c8818108c610bc5a4446382ce3a6a062c46325220312231d4cf171a1e0c82b910723ea526c2df86c508c624ac4a8878b0dee44ba3c5d1330f164e5c3424463a3ea1eac3c18c6708c5239647287cd07ca28aa472c8e50f9a2af454e8b1795422b7e0e4842729cd2ae63c187c50e460274a4d8446953b23943e68abd0faa059c3188a97031a0fb4a7190de91cb434c3e688e4818b0314a6792ef171923960e386310bb2059ca6788b503c2172c4088769100e227c8ce8a9907ee2f8c56f94b916f922d62308bb31286111c5c64859a2de183c0fd482380d61544090480ba6de465461847f981b2532a3d2c427171506f60de924e8b6b152c992444b9a7249049364411988e01bc4058888870329741c0864d197a16d21cbc45b0efe4d2440e8397074621621c0c4110b6a2e6c2258bc121a60e043d28ab917a24bc45b681c7031e3374906854521a62f4c2088b9b15724c742b98cc5176e2c845e391d516591f5e06a8db8870310441c085b48f4b084c65e45b5882216d44b48967124516d62258bc10b6a1e944f187c9017610445e8821319b11e965c58ab90b6a1e94208820f08962f0422a87d7263a4834a398573178e2edc5b6871122721dfc47247d78f922f422dac5b5199e112c5e0863308221f5c4f180bb10462a7458b855f118a035465484570ff222d45a8880f171252c45d2482399822f023ebcc39082116d6208896912ce3b045e9441194ba112c20887d70b6a08344f18cdb1781104620885b50fae112c0e8932317be30d43958823041a41ac2df9253178219740958709017e1c0472b4ad788ba231246cc0bb0c66138c9818c7690474c7c3888713164d1f5e513844b17821f5c4f1855f104602ec2da8ab9176e062c94b8bc70ade236255dc56f0cb9237622b88c491b3112c5e08709019a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c5a0437986de1f2c560436f8c6a16944a0417b884e02bc044836f02f618d44a08adf08c241b440e88070f9606f45a58a2d02ca28b490a8bba86df05ec04482cd8f962504560417b815e109c04487791ee205ec5b385eb08c242cc8fe821708c652d2057c427015e259c4b4844707a505e62f9877902f248b496a81bb18be215a046c779011907b65a28b3b160a2b4c06d83eb03d905de0bb8b588243105c90e841c818b18e493f408da3160312044c08d015e022410390b3153a0f4a044c0af08e202341b7837903f602241e887cb03f604845c88b35145a10e49008465169502260fd8efd0bd60f941f3877d01121f2c4dd8b91145a2c045a581c900d20fdc0cd8165035218cc4048bc523fa221c5fa90790a8a0b321f3c1fb07a30f943e58121172228b45b981c906ae0fb40c6843708ea21ac436886f10aa203c40383d1186245ac5a58bc50b422eea1f2c1fb0b2d02263c3819f18a21de4044817b1ee10de60578471011a0dbc4f18a2706f22db43c583d38f962f4a1bcc357171607243d285eb0f960fb40c6843717a611d43c1886d10de36f440788070c1a30c48b58655178215d45db436f8f96434c1b7820721662f4a1b7d0d3145a0dbc1bc8efd23fa1514869835707a62f1431980bb07ca2d2c21781650bfe07745da80d3101a20444098bbb230242144488807111e2dcc5e792f309c616a21f2d1fd0ef23dc4a608b6687a70d5c869897323fa151431a858903a2192c64490790bda2eec035884d169610bc0b280b911090de686989e886df434c5e941738bca1de40b940c58ef21fea046c5cb06f24f6c3e68471011a03143c18193101600643d0836e8493198c84a40c588c224845b7408d90320f943c185e50b1211c43258461107a064c2e9880b0c5603145c68b31169210dc1b683e7282221ac436885510be203c1e99169081609248c8830b06122bfc0af808d204a230473e462b8f06064c405862b07ca243c5c6896d179610dc2ab8846901717943bc817910164b5242bcf9d0f39211e3c18019205e1efca559116907b11c4230822107ca2e3421b8f24903311c44f2480ba45a3efa1bcc0af06f11fee916817925aa446c7ce87988cb7162464486390c1f4274a3545ed8f0a453c84e92248b97434c9ed44718f9611c22adc5e50b121e1c2e992a5235212d2238c427041642cc23844bf8b1249d441e4471815e109c5e9820b2845109e9ed80af03f60de21e6c7cd17850de623093ed17a10c7629e809c857347ec6c941fb909e2502044c19f0f0e02220e7c42f169507163ed870482eb156c451408b811649ba090c427172103c61788de881df141c06640c59c5205d4563408987be0f8c1bc825f011102be0e78a7701e2031405780ef0f96071421391bd0bd618c44f481fb02422b020fdcb35256223e40fcc81f178a225c18e40ef818a07ec3e58427039217ac51689e90572172c5428b72815f073c53b80f1018a17b42cb865b0f96109c0e483570bd625cc4ba80ef16e6065c0578ac1087628043b484bf02be06fc03381f90abe202a0fccbc517ea2f3c2388c8c81df25d44b9842703920d5c2f58437116a2d2c0778ac120da063c834881b103e42d45e28861112e21ac5fa907908ea2f3c23883cd177503be2f58193040e18148b7926f291e00f430780ef03f1196e06281cf038917b6062859703f61f2c2138a2d0572533c5b98ac10efa2c041fb881883f703140e2c7cb172104861038193285607ec069860f038a196c2a290732252019c0af8121232a07820e7c1cf14ee03c406287cb0bd91ed63c38c448d9318dc53145ed8b2217b45a58865158226fc5278b728bdb165c432843f1582071c318896316e5165e3e589e8894315ac908443f832e441a218c5d30d9251a2207ca830ff5073e06281cf0f9628b20e7c0c501e229dc0e787cb02ce17ac4f487b506ae460488680d3169610bc1f985ff178a41e45fa8bbb179e01ac8c98822839f03c406287cb145a2dcc4f4816715b6201440781ce863b2cd42768bf520f22f3c61d847125922eea166cbcf188e2eea15ccadb100a203c0c681670bd6077405d8bc517ea41e45e7847113e22eea0e7c431197103c60628591094203c453b93a90422073c0cb85ed116e479415c917102be019c58982cd084e24e2166cb8115c2103c5bf41cf8422073c3e5843d0c622b045c88b73084e355c0af928116020fac78e41cf8f960b340c98175186a079c10893a9178a2f3c580831d1696152c07481f90c1e42bc5dd86cf039d0ae6108864505710b3610893a901da0b34a1542b9986a064c2f98787057222dc98b8d8b0b1e056443940f18f9629dc2f584a1018a18c45c88a2d299e44fc2ec8ac11022165c61a820b100e2f3c8a98adb178a2dcc246854b01e22eec3958c3b15250d163cd90f90f3d0c765b98ac1178a2cd461a942b02ea0d1421f8bcf1876034c5808aa304922264423831c859b05d42f988571b1649bc338822b045e19fc0978c4d0e060b32250c0c514ee17ac2508935032e4ea410885ed038222dc8b8806702be1f2c5e28b01081e2eea589cab114e2103c5564935818a29dc25094d30f961ed63188a2d1582059c2ec87b516962c4c59a843112692c4e0e38e9708622c0458981e08f6b071c2ec842f0f692c4e40883f725992a7e34e87ce894329dc2f580c508c62b7c54f82112572) (ReplayFast.packedGroup 6 0x11cc439889d058a1c6c35c86370bd62fd42318ced19de1c9437b86f3140e20b6022882c90e70b142398ff112e62274606871b16ea272437b86b90bd62fd422387248e3711cc3f78ff08e331bdc35c86a312ce1ca2264c7cb142d0b162398ff1139222744e68973058a1c8c04e89690e350b1638c82c5113a1ae435186e10bde27343c1847319da3fc467789730e963fb42648873140e2e4c8d2877311b61bcc94e48738d4621ca38cc473058a0a7436d86df147627347f88973113a1d2c7f68719140e3a744dd92de8e331ae485287190d023b82162c89d139a434c16249cd88f20faa38cc71911b50f361e68b96856b0ad495282ae93931d147f74439887238924dfcfef04fe3f924ddce3102563a724ccc1131cf126464fa806b14a506e60dc81b50ba525ce115822f181925a635181988e371c6c8698c0d1232409a4b3c723013a08bc77049638e9a408a162cc0d0dee0b12425c6b9107d125e3b8884a88e711e43a6902308e629321abc6b90d821e7a11ed415047a09043bb879886870d5c24b87cd06860d1c4c849258e9a22b63ab90428c731d343a9904685f3486410042b5856a470415742f79e6222b208dc11b1ce20bdc736411b85f2249208ac11b1b5604546aa42af855e1b14a264305860a398215ac6390569254e01f94208fb302843ec44a1894216ec5fa4939808a0134291432b805601ca08bc0b1065504461718c1a821b04446a5810d1aa9044608881171b8d24d604b809b0be65232490c5eb0f3d0a4e14982791f49243e13b8da092030a3c7cc48f980d62bd2462cd291a2e164c62b4305822235aa17dc30505f60be474442e585ca411a460c2771ed10a1e1438d7905263dea143c287050a36b245ac6b30d6e3e92195c32b21a9046e08d81111d05227644e8ff111471ccc7f9489d8e9a1d04825489786460d8a420c3231082527c3609242910f133c28f4885864621ce37b889c90df0c8c71847d98056042c3ec486d8d3600e4139805109724f3c9e84137864204dc1b1486ba21619f433d86730cd60c84a218129045e02ac28883650c1e11ec063800b2701219615586bf063e4f9a3eccb6b0fb20302430c2a31399211e269884690bf00ac050943f1c46030242ac4d310a904f601d813d27fd15762b3855c90af1aa457648478d720aa48e8455d8aba211a42ac1490b09211e2b089c8908314dc947435790820d5c1aa8ae8908326644e145e98bd22aea41ecc1f176215645de48338ab2275a410c82113f601b44fb482180d2282240cca3d0e2a296a405ca57091a294a3fdc5ef22c5198e33186248ff3261405e8a568c2f1e0ca2a86168fdf1c0452a47a58e022f0a3d0c00312a51e5e05c80bf13b11be637c87b08f2302243198b968f171c04721417d82fa50bc678476780063cb238bcc7321911a4e7198f6905ae3f0a078cf2d01e23b9a32dce331ed20bc481146558076351a31cc03b195918ae05f8e428bff49d40e245fd813248ea1eac3d50861172e77f94cc8b6b082487e43dd8ada139493c83dc8b531c0451045a19efa0e3c80a455b82b207922a6c701172d131e7bf8e4505ae3f4223ad027261649d486c44719a9a47821b5c58906d5119635f834488971c442da444582ce0e02220c15f02ce4e341c0443b8f223bca0b4c79102d107e6272856d01ce07e221ccd97021639e221bd14521c110be92d8602884f433c79a442380d601b450244218bc218d490f80c901322d32205c54d22f90fce29d884087e3049c94a43ed8f0e108a1f5d3db19d50f9e2a6930284870edc12143e5824a397a1efc5d108410f4e3188f3e87a300c434941778bce05da065c0470195022e194813722e501fe045807e877744b41c143b58aae17f21d4d28524710de6052883286df15444ed436ba0c643321a8d1fb16390b3638a904a84bf01ac2a881228423104c31241f98186053a0f6c01503ad073e38b87f8837b121c2448cc683330d448b6417ba04a3f0c1888e7c815f4e344804089884e0224057817b037a06643e583d1059a18d42f581cf28b227a20e7cb35088a071c46281f916ad06663e58427015e05ec0de81ed07a21dc43b4939501120b340e38635039e2d2c1088b910876097c0cc83a884bf022421380af02f60b340de81ed07a2071c3b487710422065c3c385eb26e60eec8e793710fde0de479a4211a72a2d2c0e78787032e42b43228aa5283218d42f58c4507c60f7c580826104be0dac1f8836f178a18cc1da815f0c0645e40df82112136131c04b436f8bd619141b741ed82f628040dec089084e02bc0bd81ed0f9606f41668461216647f410b85790ae60f4c59a8a2d178a112c5e743d38ef225020dec7cb15721de416681c70c6a11845a581cf145a05941f990b323fa06f410b857917762f142ef8633227907b60578427011207b40bd425b8342096c1f043d18c8a2a94a0c844686f317ac3228bf50ab50dbe32d817721d90b3690082cc83db1e1c2f584611ee22d9c02590b323fa1e5c10b857919ed05ee21380af011205ec1bc81ed06de2b7a0f6c1ed0882071c31a85a507a20f4c21788210f960d5c4f443d38f962d2a1e8c63528b107b6836881f112e071c31a85a50f060064855820317c61efc03c945907a207b486989ba83db110441081ec87a30d5c8de88f1295507b638787710f0624bc4d6871d2956265c0f68b452996)) (q (ReplayFast.packedGroup 6 0xaac39986390dfe1c041368887045e21bc0558b21037a3dfc8128143019603bc017923b207e3b440d383a7256a20ac43e848f218e12dc82785830d3e150c35e927b14d22f1a443c137054e0aac39986390e9609b45a0871b0286211c23083070bfb17f4549484786ca0bd4549846b0bf918e6563886f1b6114b60a183290a6e0d021e6c05721190cae492852c8237046c74e42778c7227247f8413784ee04dc23c8bfe84ef04dc13b8f930e9a3e9a13bc137065626fc13d827720410cae195827712c50cae09b83cd06563fc42968847114514b62968ff087a31e4c3ca83d084df09bc7ac43d1a3a624d21e6c137079a0f423d4cc0f04f609e46d643d19f2624046c343cd826e0f3413c890e879b365c13e8fe4865704dc13788c11eb109be138826f1fc9093e028832a826f04dc12783cd110e221431343cd826e0f343d48a7706ba0f445648307026611ea53bca77026e0d8c1158dbf0f4e40645ef86ad15b11ea653b822b026e31145c487330d4631945ef86b90f0625046de87730f52236a53bc24f0c4e04dc443d0d326c240621e8c78321a60d749b08a76826f311c12783d1026e22165769409088b1ab43cc4137888a093c6238b3107a2052431389f1110e134c62685f30b0613945da8bed026e150a1e8cb2b15ea31143998c6517121a8c44282df07a12cc662384451662317c42a87990d5a2bb262fcc4718be3112632cfa9204a09f46d84c5f8f4a1c043e48bc4988b3e9c6d78b6d84fa408a598cb2b10aa27c2597cef11f463c6a57ace091c6609f46a544f58a86160a222c3cd049e2bd4865851f09ea29545938b210d465024a3f90bf0482221425e8049170e173493d884d088a2f1a57ac62716420c8c41448739dce3bc41388f1a90531bec395883f06022cba1e6c82907d60f34357822b090a1e0c3dd862b8bca17bc86043cd879a0fac1278dbf0c1a492a1e6c24f10e60f34044854d0c5528f679587451e5920a6414836717fe31145b6487398ca2932414c3eb049e189c191901887a33e3c7e1827d1b210c3610e8828849f093c055830d13ee0f4409f813b06ba4b3c33594131662311a1e8c24f015627dc623824f215200ec05592e716550c36127886f06d2050c590424f861a093c11ec0450479093e1b182f508e60f4434888730076054c0638a3d271231340298adf0d6a27c412786990e8a20c40db8f7d2046209c5a68ec9074e5182439cac708e60d8c17a836908c22cac5498b410bfb01441e7824b106a21741fc83fd071606940d385fd16990f461b183d10076031c9c480211e922db47608c4687a31c6c23980cd09da0d8c17a8ac700a2317c0898a3d252a0ca45498b411656011c1e7887304962bd49cc83d098bf2cac4cd4c5780c24472628c7850d7228bc67c809505613136269839a988f52645804c45829605245984bff95d61f3457f4ae994c60c04574472d8d8a2ffc3968266986f0d9c618c3eb18530c9c80c4c1f8f3e17bc04d472d802a1f543964be3834e16a25efd1a50f3217bc5e9c6a3217d2f466c88daf05be352a574cae905e1221e4f88b2b0136134c4434ba5974a25424fbc86f13ed2f261b4836505420c9c5e14bc7a74e28aa5e1cb8317612efe69187331a4d2ede92b8d08976b173435e834497674e7c8504bb1a08e1ccc82449f7a0f627da5d2d18f0e8a3f3c1848e86971325445c4827f171709f46d64b89a0461d148104b838e721d148254a1199a2284237ac6f516fb1b1468d8cb104ce1e3c0318dbd0c3e1bcc7084b75827600ec64d4b6d96ae1d2c7be8fa704e2408a5abcd31203d2d4637987268deb1ae43958727238a1bd491790be969f069c80f4b4d9d623a8c16c8ece96833f0c81182d91ed12cc67788d6b04e63b9a597c6c30a7925b64a587cd12d92cb62b28ea896572cac7748f9896572cac1398ea11ed12cae6bc82711b412c9e59390430e8a4102593c74b0ea2411a590cb21208a1ccc8214b218e7e1d2c82549fb89ca4eca4f8c9fb13e240841388f7a96333dfc16c8fd0962f19a41334b139b56352c0878d548a73412c7d383152065017602e853895eb412c7be886d1b5d21ce439903c9547411c7e682df1c810c1e1838aa295d30c4c5424adf94b6411a56dd0411ef20a346d5430d827e1d9a183c30d1cda0c1c738430d86260c347c74ac79af236bc16c8d9095772ae47b083911d452ae61c783a71d792a8e73f8fa106123f1a4f8c9f113f51c6e38d9042953b2a747bd8d79052a3da254eca9d05120a2c6d64a9da0420a346d04311a0923f341888e8495273f1c7ba82d9206527c613f82751ed1098e13282630cd2002c12044f589ea410c4f88e4285e33a1c6e382f11ccd2a167ba903315070bc471d49db84c6099400a941e92d325a44ed82f120960c5c7434a778f7e1f1ca194a63a0f650cc3e149bb93763e9a3c4ccd10f1209a2239c4731f4d296e7bd82d91f99293e4cb8a80947b3a1c504ce6705b239c2502cd911b620c446aa45318b1214c2187ca05061e3ea41838fd0940b3f1c81a830b1f4127ee7d28f4105163e62187c315061e3e3a4fbd00f0f8527c6279903c93b73dfc18b8e66937738241788f4092d3391418b8dc692cf410c7bc82f11c7d13d67f584f509e238f2439cf7705b23f2238dcfcb05b23de2239cf4105b23e3a162c4731fe22724162871b16ea21cc4b986a31dc2) (ReplayFast.packedGroup 6 0xf5444e8277053a0cb439643d5820202b4503803106862272056c101006202b41ea852d020200c4268c70d18190f5614e827686871b14196883e85f70bec40a40ad87aa00c42968d1b020202b465883eb12d608741a18f0a815b14b40808031065a3034116827706561a8c5c98bd3015a13441f5879b0ee62b62299d3d7050f0a1c7ac8d97051a3fba296c10111390f560808478861b0f545118cec822b04541868d9687a31a8c14e8241001601248e78aa6820300c4080831f07a21b1417b883e87fb1af46b543d180620f441fe448f8c722c4a239c6bf2212018c62b43fd8062040418f83fd0d8a117e396883e88731ccc6d843fd8062040418f836106c611ec0a58b208437086c7964305a2121e1c030843083430a54811410180620404313829903420c9c3628267001609041b18361238a4e4c5be41a18062040431381a1178608b435f91190d4606f45348a6706ba0faa0d0cbc30202189c35180310d7e0a648ad94090482002c0248aa706d2140423d85ef2402473c09bd163279252b410c4101826e211c09b8031060a06841fe81011d0d0ff609b8031060a0c9c1b281a1208e0d8c14c810d0d8a09ac5a0826d08c20f1c4698daf019a13b453a804f164e1a4481e8ec5097621ec43f885d0fd60fe41fe876b071606948828b4c860b00c418283d185422f0a182c23d060a2f0a1bcc28b20450c1609b8f7d1f9e00c41b183251d0e0294116810d037a1e2482590330f720bd45e484610dd234846918aa7078e117c63683d91682311c1448daf180a00ec1e88a00826f00c41bc83050d8a0c9c09b835f0286099c23980ce826f00c41828327026e0a6421c44738d8a099c5be89fb0e5504de09b874514b510e69739413002a2c5a1bcc13708720de2080c101164d10e60a18b2686f300c4182832706c90c1609b8bc2858b470477f826a826f00c409b81a195660a8488c86bf045a0c9c65891090342002c00d80630dea050c04382c50f1e4a7c6de947b0d3e00642688ce3078a48042e590e8858b47143959081217d04de5598733163104360058bf881df043421c403181de00c423c412b81564b9a077c0ef0062281c4b98137113a09dc37b86b90db604aa077c03112e604dc077889d04ee0aa436a86db181a1bdc095c8db0d023b841f540ef806203bc44e8277065605040958305058a15b41f587190ecd0b1609b803104ee1b7c44e832b0afa2fa408d83eb0e461262077c031058a022409b889d04ee0cac36f85830c8e14cc29b82ad008a27140778221043a17cc0c981bf015a46b42e983bd0cbd0c364cc8fec860b04dc01882ac81df0c14785403181de00c44a84301a236174467c40ad8f060faa018c0ef00622c9c0a58a3c813f3f2c9c38e3e806303bc09b8031015a0d641868bc306022fb49b08015001a0de4152809f0e8a390c7438daf0216058c4d4409f9d0a39046d6810b013e26a21bccbc3026e434c628883e861b02ac85492e700760ac2056c03101de2c9c5e180ad10822572056cbc3064612640568e8702c70c4c81940ad8e8a3a1404fc313206100c60778031164e2f0c29b83290b06291c3954031826e00c431382a501de027c1ac8aa3174a1d147218e871b5e042c4d4409f826e00c431382a501de09b404f90471f9e390c7438daf0d6a042c1bc81e70619027e3a28aa2806303bc09b8031013e0d641a08b270a6e2f0a04fc03101de42645e1403181de04dc1368031208e3f3c74386b5217620c443b80cd09da02b4152809f1b5d02b606684ed14ea3f3c82386b51d0e42ec4188877104e0c2402980a5044a3df45938691207a120c3328039092636bca3087d30b2200ec1c58163030a2d3204fcec5207a1a4459340318e8a03bc09b809f08e60a9429c8051019a13b41ac846104da463c8108b270dfe1a4481d8031135240c41e7824b106220d443b885d091e01ac1fe409f81de04dc2968745054a14e402880cd09da0d9417a8045018e02a4056809f045609b468e8d1f1f9a40843738b2717861bfc3488511212a40ec312903100620f3c1258831086a21dc15d848f08023f5425b90130b062abc3b287210472236a29cc7451b5914b607784738e8a2b7a077c13701de11cc7d382a7137621bc3998fa888e70a9c23940ef826e0a9c29680ef0a720d6c415486b82663cb2415c62710562fb435c883f214a4d842fe87ab09d217346de482b964217f60a58f2c8a7304dc153852d0c4e03bc7219023055636bc2fe8321060216cc83d882b017214e451d482b8a72269c3e489aa8bfb0a9c31382f1021617f41ac89a912d22ba442545fd854e189c1b2832323122a1423583cf0f7226c466889c68a5b04dc15580ef1b5e0a9c7be802f20463484691826d0bfa04a41a580cd008e010c276903d1d9e1a6c1d3945f104a20ac45e887d091e12e4821886b0a5a3f3c8df904a8bfb03bc2fe8847827e3cb22fec0ef1d0e04dc1558daf054e3df4017902304da228c7e78847061211842fe48a390de02ac854904b2476011c5b58ecf207a20c41d3869b104e517a423c0ef026e0aac6d782a7204609b44234887934602244bf46bd9bd2042c73046398c7238fc0858e828c7304640898dc681df04dc15380ef0c4e1ccc8c483230d7220fc869936081df04dc153874b0e6603bc09480cd0c7221bc5908bbf1a4a21aa31cc71b0a5a2c62077c137054e))) (q (q (ReplayFast.packedGroup 6 0x291c17d87c70dda04b4165411585360a8c37586c5055e1c9c3ea82af23824a9415a812d05964c2a077c0ef022a018c0308362822b14e480c8539023603bc14c82a100c600c4659870905520c4408a85130d7903be23c813080c7018c08d8c3101dd018e08d80ef00c600c41ac813702f630145ba85f10e12145c289908319f105ee08d80ef064e04dc0188857063e018c3ab413781de018c09b80310e12144c1ac937902360c9c6148c470ae22b6a09bc0ef00621c241ac811b063e0c9c031806118521bd43ab848f219614148f9923f09e9045639c84c681df046c0308063026e03bc4e6901900b20cb45f591c123ba254c98540ef81de018c0fa40ef806204dc03180ef26f20a1c0308031188e266c29b811481df046c19680310dd60184077930b0d520f5c37a4137823600c412c822d08f204dc0de872107d504de0dc81f88263018401883eb0dfe045429b80ee80c7018c08d8061026230dc018806302361afc09883270d3a1b842f780610e12436c09b805910ae134c2658d0f22c611ec60c85e30ef6041c1df83d9223a349439f8d18826f00c40988f0d0dda1c24031811b0d7e30a403086f5188e0c9c34e86e10bde04dc24785170a3212f42e785c10b8e418c91d81bf178e01a46d8873f1b5504de01881310e12018c08d86bf1852018437a8c47063e1a7437085ef099a144c28783fd02f617e412083d103b2002c09b8aa682f71a4c16b82891bfa042c73341318062046c35f869d045a11e412381bd14d20faa031c17b04ae06f408d82a3054200c434e86bf00c208b436f8a690262018c077425782f6046c01882478d3a07e6375878882f7046c150847880c70454289858480c300c408d82f702f601840a1813b03f2018c9bc83610ad2091c54e8c4680c71afc34e91090dc2018c25e85170e1107e60bd806102360c9c0a1813f1e521cfc797406180620bdc0bd93790236095ca12826303f20bec5648cd100c214ca0fcc25700620bdc08d822d0dd61b1439493e704ce005c00d81f90565098e0bd803104ae509417b9379023613ac38c82fb09322b2426880618d7e1a74884940f0dc201843c385ef0619095e018817b04c6099483d825684cb046c01886eb03720f5a131c03105ee05ec9bc811b07d6311c38485130a12098c2688f0d0de20cda131c6eb0d8a1c9438287070a7905ee22f901902f5091e123864906ba334450882650c1a188c33481c482f70fac391835d08be0bdc08d803103720aa41318cb3188e1c140bd8673094e099c502800b00c6018414482950482325464b911d1ef5098e391835d08be0bdc08d940f04c61d5a391c72308bf046c01882f708be15a636286eb064e1c9c4248b7d0ada1c2222fc11b05ee117c01886eb26161aa423c85690ece1e261eb83ea8ecf1b1439493e7271d15a622f85692615117e362832d08bd1af62b8873920890bde39682f7028604fc08d82a10d790bde396811b05420a6401882f705521d5e263873908e50bde396835b02360a8414c80310dd61b14394872705ee11cc3ab856d0ea22b7216bc2d71a951d5e38480308e5b14e4391d01913991c860dc8a688a7314e401843d78d8a08b41eb4719845a1bac36291c512aa1a12383c5bb0b9a48a21ebc72307ad1bfe4e287cd13c91af679487511e551aee18486648cbf1bac431463994ea075a30bcc8b226515a63758706823700c408d85399e0e20043cc431d975220f216bcd9105ae35e2187ce091c82352c3328e3c856706e493142ad890e122418e411b823600c4154c6f1052706e43824131a7e6270c3e589e6825b00549744125a7562d2208dc031024a1aa432f8125006204c442b81f5024a00c40988857007e1aec154848102360154096809709a6185a0fac5390c7104c680c813103ea0a4c1598c4683eb1aec0fa8359061d07d60988c4718ca1ce4156411b82360cd465941318d7611e435d8031024a04c41ae830e82631c2435487050ce614042b4947f054e311c0988c6504820124006800b020e432c1b186bd0a1e4f6437f8b2f043207d419c46ff91fe03fc19c46f593d21b9e3e489e48d7b12f493d873f178e08ec5a78eca85271ea41498f928d77049401883eb0d52197e32482470f86183431181c48223044467646399fe61ce47f745398e821d4c82442938f520a4c6c3452d9bae38f42c98e46855b40845c58fa4826332d45f7827d1a11049609881250a724c2c31c93c70901049631c8539261604c42968125055918e680c830f0a724c2c0988031066a029c15693270a26185e30b873f0eae3fca30bcfed0e82411229cc0310a721f0c0dc86ed0e0914e629c830f861e32ca29cd0190a7115c63a8873f209114e6098835907d514de289861683731a9485e4131826206e2239cf7b1c820b5c7e6426f9eea3f1c16b8e3a837340646234131826211cc3a0826e826306e4098432ba9ae37a20dccb2b028a21ca098c9f100622cac29b847310e604c439f8b5682631a74265832b09a604c413b91370d7606e229bccb5192a09c4684452d82360cd424c426f84de3e4a195c69d09960caa239cfa91efe09c481243d5801e068a195c85509a6141427a427789a6476a080c6a3015b11cca0740318062040405683d5113a09dc195829d0d4642fc2b89415214e281a268cb23050d0f560188101113a134481340ad820200c40568a07204e) (ReplayFast.packedGroup 6 0x99431e80d3116222e49c8815f2102423c3ff8081178a03343848a1d0e0238dc91383cf154e382a0f7c023070217540f780190c9a0c14659893d09a107be047843f01a303440bdc019151624c4497808f034a008c1c085d527563b04227889b0ace3ce459d40d181a2023c326843109ea250c49f8ec081a307bc0688023070217540bd8b1b127a2d520bdc1ef01a2071c011838102f62c2c2b391c883df023c227843082f74ac485a88af146503460478019060a006448d891d137225645a9408f8046193400c8109043211ea011c02321a6023c32686f4811f008c8698381068e05ac06885d500321934182817b011e331465987c916e6063c22b8a7303d60e641d283af03dd023e00c83050baa4e9c8fc87c916e6023c1f48ab52672236427985530ac22f141339155177505ee1c0834701a20d249d387c908660064182818b038e19340b585d50c5a46840bd94e1235e204440783f50ed2227c4588c4707a647dc88a84b917750d1e0688023041f434c9d541ef841e3c4c77292a91d31034601190d30c9a1bd461c802322c20e041a380d10f920f2486980d1011f063c3e485d5274e2cd422b8f391d2a07bc2b08201179e023c5dd43c9a1a62dca130d0d323ea3a5c897826106864b6478282bf037a44ca1a3c02321a60f7a182c7c9158103461bb92b323ea1e1c650937d07924b8c182879e8047008c4a08430804710c41c085d5068e008c00c8aa1089e26f449f8b55198a11dc79c8b1a80470d1c21883810baa00640118aa1142a26f40688b5508ee3ce48b08b1a88ef250c2a98561170a36945bf40d192863be421e92e308f611e45bf8ce315c205140a5856101a110c61a38b1487bf1f241ef43e38ac22eea1efc01915810d261078197262e22dc0ac947480330064869834880330d1c00c808916f10e7e33b867d0e4e14ea1a4c01907bd0d1e32684f483ff08c48d541238c5a158c47b88ba80330064102847a81d71cc47ff40e98f0a12b200cc1231282006202cc56723d1006607580e90032193437a80590f9217745b9856722a230aa02cc0190c9a1bd407480eb02ca07fc2ee81230c96067c8c0878701a60f8c1a48cb300b24a943e48347073e2eea1a4d18101a6193431693a50efa4e44623855501720d249fd40598dea311c218805907ea01a40c08d5a83ff03a400c80eb0c9a1bd43e48b910ace29f2075c123275503a69d38123128100660ff90d308ee048c0ff8019041216c46de8ddf0f821f0c3b1878d01d203ac9a8895d0e521bac3d045b1824627f40ff44778246193423b4599886600c223bc08900622cf42158b7883ff02249fc8209024607fc2da894729524e9c395820927561f2461d8b7307d23c8a0ffc1ff274e048c9d587c916e6214c5c841ff82460824471847706be07fa2cbc089173d11f60448b9487bf02249fc412387be048c04490d327f10f7e091864d00620cf6044842d16f108065b983ef1601048e23e81230ace18b43c190d3109e36f423c80230702188c19d85d5258e14ac45880d3101e080419e85bf07be250c3dd447d82461934018842d21a6132c4de41238c9a2f1c2ee81230c5a11f43e486f525562c042b388430c9e2dcc458910d101e0cf45c842fb8bce0bea080c29d020102a605486388ae3042c42f45698bae406a2a5c10916590e861d08ab8892f1e0424b45398b8617b2208c5df082106462c7819083871ebc0e145378f0a46a2124ca8f049114ce14085b089bb137468a402d850200b2284c7af254511f61ae820908f913ee0af8167078a1de41c0412382460cfc6594123899613ec28493a70bba1bd43e480b90ace14ac8fb80d3117248dc3ff85d1024628bc8c1452b8c5a02e42b393fa8a13132c282c36308f113ee018842d162913d6216803089a31f245b944cb841211ea073c4e50ada43ec07380c289932e9c0448a60894f1be4312449f8ed21de453d8380891f1ddc96144719d723fe42c9900687ff08d442d83fe88cb119441d44318b121794218446599a2346c4b5445f8ef2179489144499746022452f4443815627da21ed49b25790ff69af8a6287b3071c23843d7914218049c543d18af63d9a19bc4cd0f310c4624f91310f310c362cb89c485f706dc94542f7838e249a16bc08913890a5e0cb829707c1073e0e7924126410b2e0448aa8858b1e1c0cb87b5056b172c1f142b394b202245cc42af95520224518405b9102220c448908f00b614aa151c0d705460aba08ac43d02290abe3fb882285474c4c3dc920a850f1e1c3cf83db23de1192133cbcf168a2da422d816507d22352132c1c701ae4a8440f87fd09f5098e1a387151de9096631f818d0efe30ac40188910bf6229212bc4c91431091e52687cb14c108b61068c3c83f31b3c6b1405b8bea166202bc5e12136025402b805b215907d62ec8167035505ee2ec918502ce465a09bcdbb034e3b62098c37b255d045608a93e916c1046e2c485fe822b11242218a9081df02fc2a5905b0286395a030c6730cea1ec202ec42315ed00c6077811b00c21cb4018870927620c9488c879923e620043ab80f900b903be08d80610e5a00c414c93e30ce6218a031c5d122350186077811b00c6045414f8060822b046c0778063022a01860308059a7ce1b1c02c9109058a307a08ac0310236018403180ef022a0a8c02c82c508f20fac24c87830f86)) (q (ReplayFast.packedGroup 6 0x3152118ca8f0cc5087614c94128407004c88f87050cfe1bac53441f99eae0bb471041ad9f0e0bb472740f1835a03c20f5c4bb0a6506f63808b6483570a8405641a98e022e020c3cc9d193e18920bcc701156105be4ee816f0aa6155c4eb416f93ba27542b38bbc813b0274099c94b01122442064c0c90c4d03f61c68aba81db08bc115930a813b027433f822f0456004400f867108f6085406387050c4d0276497822f0462105c0188429127d0256334935280c7004c97c40598c1a4cd2012c013045e4b92010c2ed1ea5006e686919b29020902009c01316ba50a4009809d0cfa19bc2b980ed055a14ec3818783241a490c093813312ba281a009c0631206008400d80131226057c242808902ce05944a494d91259006e474808911d5004e0108063013a121400980250cee19bc00d8095012603f4485890507ee01a40d488071166016477e8f6502fe243437081f880b325bc0b7805881fb006c0098063012a024c010867d0d021a0c33b866f0112247c03480fc812b0084031809d0c8e004c2c58487003605e403380950bde1b7c1cc85450ade25bc0b785dd0c9e22cc40381ab031206342e98787120e02244994179804219f434086830cee19bc489808912b603f646d802100c602742428013004a3bf47b2817f128a357c2b2894f0ad63582010c063090a004c33e80210cde031c0de8179058e0e7c0c38efd0a921c0c2c28a0706c61b7c6528b0901f9061e337801303d60904031802502fe0e040de8179073e15140c3867d00420b1c063809d0e0a281c1538aed040622ac10685e90f322ddc3b48cd711fa23ec4bb8594840707ac337867d004205e41638013018e281c5768241054e06f41cf892b090a169c65293bd267e080c229937e84072424011893a83d719f433781ea82f319f4337817903d71c1407e4179802619bc0bc40fd8026008406380fc837b0084869809d15fa0b0c00980c70cfa19bc3828a0701fa1e0c1b182a70f3e17aca144179a5560902031c47f00c606f40bc85f3013a19f433b866f2162120438585e901fa2214280927119f105e60de806308fe02743238aa500261a0401280210036244c4b788f5126e008c00c843d017205e461f89751bce0e14498818f08b63794219839103d506f64a680891225018e2328063042650a2031c063043903f633e80210c4e409c0de82c680c711fc04e8647154a122433e8487004219dc337801b0b5a018c07e8b0d0a8641f4328872708de1e0c10181b319f2513c381832f0a020b1c503432f804a490c621406388fe16b433e866f0e06027423f832f0ade19dc1a681bd0c4e140423380130cde1e6467c8245077a018a233c01300360a9404b434d88fe16b45bb834d1c5a3fdc7f8854708ce242a197c5ad0cfa19bc156853b065e0ca43818a068b5b02742428489297911fe0098021018d11963408207284d0d361a7834d11d5113e2899158887b434c04743e3a3fa47fc3bc94c084ab0cec12a82b487b33eb41398dc081d703ac7fd90010e6a400a075c0eb0e8e1cec80240eb81d63ff215acb0f0e861d3c82e42558e7a1d5482d420f8e821d3482e41e985ba39920f1c1e31b8a0bcc73441e385de0bb46e441ad835a0bbc1768dee835b37741798eec82d337442c98e18826305a404787d50c5a0064011864d060a03442f283ed22c6071c107843302621bd40f1880d101e42d44588255274e0ad40f485ad03590ad60cb864d0faa1e1c06a80d719664e445c782c484ab071c31685dd031605948f091f702264492098c169011e19343ea802301a2083c2198019060a071c2f287870c5a0ad49d385dd031650c40b2912529c230241ec806707ea203c0698c4711620d7c95291f708fe15140a7813104aa32cc22e83e2856b23b415a416982d228c4326891312220f243c79243256e3be454d844f14960e0452889f3087a18a42b088c7147505a6326891312220f240cf846502d22504247929e887b10f4a498cb6856b2b2c0cb8787056916d619083628abb02c437d90a30c49152e81390a9160505ee1dc817a89df47ec54a432ba9ae4da419541bd86460c840de405d80ba26721e9d08f101e52ec27783d28a43071c92f931a874718dc29043a18a96157441989ce871b34bc1d083a3071a3a7a2d8d2f72115169e48a802312e1127e5468a0d102e290a0fdc1fb093d0dd62f387df26ae32fc1ba4563930a008c4f34555834a09b4034940a85033e6c81482811b4514f63a38fee8a571b5457944eb8f021e6a256cbaf0f3d0e66243848509a9020e0418ccc83f70e644c3845903f5127e4db898d08ae26aa23bc3051579117e24f910e887f17bc07444378f0a17bc9e1443188ae116c59a43df87be116422d8a7e87bf2ccc55f43c994be1f2453043af8f5643b420e439988b607ea1a4cabd004628c21a3c53d0a7e12c441f426791f2266a0fdc99f08ba26220f7c5dd11a9061e78184ea82470f1409183c282f70edc21b85a682470edca6a40d186ee0f6c65092850b121de422f826102020f02047c02303f610c2040c0171799008e1c085d5010205ac011808f038e02e42b3863c811f0e04040816b0046006431683050ace434c963871f154102060bd80d121a6023c06881ef087e008c08483810baa18b432683df038e00c426892ab08f211ec0c78c47067602e409187c91776159c29592c7030e) (ReplayFast.packedGroup 6 0xb84022812b00064a54000821f0d5230bc63a8c6f059e31a45598857043a31f45ee86bb18c10b8662e86d30cb631bc00082e10e0e31a232dc65b18dd1b4e36980038256000c63f4707819a144c2c4821f09da187430d86190c125094055832305ea0c7c8888bdd18f631d462e8c8510da3182176c70b1e9e0bb4383470b84de0b6c383445f885a117a383c26f1c2e0b546ff44c7864620fa0fcc4c703f20b6c16a8e068dff40e45b746d398fe31741778c6e8acf3a2473582d51ced14be36985670a5d1b4e4e8856113c91b3e29d86248d8f3e0c72482ed206517fe2ff899713151af61c68c5305160a546a48a9d05e635fa34ed02305be38ca349cd8d1b0e0b746c146858006335a341c10b03f505be2a2816f20fe0e82340cf011e520b5477543cd88e6411a049c3cd012519f6164866b0cf6006a33bd00f0c4917ee2e285c10b1e17ea2fad01f20560bbc7b541e998e2282417781e888cb17d459584290cde119413e82dd1e89160e38d858305ba0bbc7a845839fb60b547c340598b060162337cd7505ba35fa0f4c1e918e1198e72782db1fb5196e16a8c5c8c7f1aa49db447388e638741798fdc88e70b7416d8e52871b0e3432d402188e6008416d863e8cbb0334384864d0fde1c043cb8af91c1a09c4703464f9fc2412c16a8f8c8c9b395c82582ed1f19191e2bf86468c97348461382ed1945191e4e581ac8c8319142c48635058518fe16a8e0287fb298c1fe8dbd04aa170c648439f873e2b7a31ecd4f04fa382a31cc0cd18362edc4bb462f9c6e38e439a8e34871b0e3471b82ed1edd17c616e8e3685871beca198db5058510f64338e4285e30ebc5954021804238720f1c1e305e1036606a80d915110976582825d150e115c59b43af875e10a421e44fd9532486c27e4555957a2dbc8868b48810f021c8ee40578c6a015a140c067050102be2f280ae87bf04242aa434986920aba1e3c3c707bd15463b285f081e708bc07942a38aa20a8a143cce3050d14e62e485388823153c20841ff83fe2ada20fc60d083d185e1a8854a890f0434243460f8002183c16782dd19f5183e67682d31a41181e0448433167d11f623e8a508bff04242ff8a4e8c03355416e8d528bff265c60e45fb80ca009a2fbc39d072606040ac93408beb2d042fa8f4b05de3f122fac2d505ba3dba2f8c4150df10b669ae80011a420b6464a45418df60954a1d4081a0fe02041f9452d8a8214fc2dd92d28a1f02c49769442825f0aac097836689eb2f5c5ec862481e71ae40794085811202145ce44258a1e469a1bdcf970e963e5219ec03f06f6091215ac33d0849095637b82c681d703ac12a8749056910962128a4c899710b45c64425884a292a0bdc1b30a6d048e2f2877902460f0c1e286df02f507de2ea879a81d341e42f586450ade350c2f49293210a12ac30480fb03ee49548e289a101d2498c36f883f06ce281a238c6410efe06348a6915c87534efc1d44441821a031c29d80ab08390f0609d911083b30764277434786ee0f02175c34705d640021a3c2cf05d23f7218dc38103c3078418d82e705d2392c72c85931bb10c6e23882f318c50a06140827d052a3eaa175c2dd1f6d0786627852d05d63b3c81e8593209903ce37b847e81a303cc27a84cb01de11742f8871303c217dc31888e707022dbc06885991691078661c80ef14564c6c40f8845067e0bd40f084331692110429082db05e60c6c06980db179615b4272936d068e47148778fd68883057c0b385f483c34c6c40d880f038e35a40f09431070211043bc8b488beb52fc1c044f581de13d42f8c0ef0791132e07784cb157913d627a8b8c81e703bc5ea4013802603ca073c01301cd17b6009861687bb004c1ee42f980260be22f3c01314d11776009860e82e7004c0b94539802614e2061c01301851756009914e8ba7004c3de45cf8026248a198c0130661066600981988b97004c777407f802601fa2e3c01329550ea600983a886ff004c1bf45b98026235a2d6c0131f01169e00989168b2b004c369458b8026459a2a4c0130b71151e0098606888f004c223453b802643b2072c01301c90676009819c89f3004c38e44e1802644ca262c01311bd1226009909c890f004c46744858026427a23fc0130d09009e009802688df1ce46d640ef842a03bc98c870881df03bc47792bb06ba11fc395835f042a483492e814918763cec3808bad15f201bc6b840efa5760d7423f872b08de085461c8a251876497438485a901de288223fc21508fd11be10a846f08ff15cc906446fa5760d743958f1708fe23bc237821518721fbc384920d029228ec3898dc313e601bc528447fa5760d7c51b446f91de3d7c1c08c3913ea176495d835f14720d7419d821514a601bc3678f1714ae202c31785590e0213144418871111a232427c875909c21c3c40c8573258a1972233c67124c111966ba8f3d04fa3d2a21ec2f31ede3d1413e8d7e88530bbc2148da704e23632214c28904e63e7a1fbc37b276d0ebe1d782ef1a9e0a2471b43af9a9237cc13e8dfa838316dc2e281c0873f0e7c7c582d51fb90e7e17782dd1ea506b60d68966873341041798e4c8723004c1d741ad835a0bbc1798e0085cb0e447bd82e51fdd0e461c882e105de40021c8cf8b05d23d6a1c6c2ef05e637ea1a6c62717da409a197d07123024e82156ccf31a06)))) (q (q (q (ReplayFast.packedGroup 6 0x2fd421987970e120334071409183ce020c10c898313be10cc04889d120f21c24066926b01c71e2c4ec40918e22260c0e3818b0a9e02444cd92ab135211748ea409187ea1042041c08317421b9a041c08313ca084c9758709019a49ac80689d88107008c4c14013842a00c2000c58901060e040098001054a000e09d83688003004c559800128ce2f6c1c440018026038c09f8ab3008a4bf407d800305ba42a4000400380264bf455980910106162400190c11a6a344469f8bfd18b212ec0d38a1a81f7020c2c480032182345c5f78bb71a3a12ec50d40e3802602442c48003218218642e086090b6e03ec28d86570222038c9c2831d18f104460098bdb043903ee0e080130b12163c0a1927301c7004c0228091010607042c48a2721521a12009c013006d00fe19183648027162400190c1010602442db860901c618642918bc10222004c2bf814b0cb1004e30d80e30b12000c860808301221a8c15390bf0f86140430c86090a462f04088822b0c3a163c2e085c50ae6150c1b3832101f6004c20e843b007e012408a946712f62fca071c5890006430404180910c3218242918bc1022218442e085c30b8a16dc2c2857d01c6150c110803682231a9c6108c2709e2308a041c0830123170c2db82e10006170c2db911f0689020e2c4858f010604440418589000643040c283b90122162400190c1010606141dc88c5030608ac02282dd00021f4405581db15da07fa0edc0ab0fa20114115866b22160f042fd41858306020c2c480032182186c2c6858f0b8617145478385030a011452483a9255e231433582dd259e00020c2c5890006430404893c90105060e0418589000643040c193c9147d060e2c4858f022301241db81848107087c6838d110b12000c8608d350c3218240ed85230b861714690811100021f441f08cbb0796020c0c1928d1489020e3e88cbb053634441e582290b12000c8608d3509062f6c04186970eb6089c2008c1310a243ac41a866704a61b8c8858c4a8537163435b86b51a8234fc35180f284a732ec02985c30b6e094413683f6844f0f2c9b085b31a82312c35b831700a6094c41890d11826100c696421f83b6087c3e88111000108861538bd2843f170c2e283e10c3218242c480032182076c291821f0442089c1e5829b05e6345c27b8b648537162400190c118422d942468b62844f305c1798d08844334141798c14843f32d41798c0a83ff0d2c2fd41db83b62acc2e185b703fe2f6c3ce421d8b8616dc559879c83ff08740008ab30b12000c860821f28ce088469a8d1118b2341c69f8bfd0976069c0ff84071425088616e81fe843f34ac1e18be4843b011411587d1015624642d9866b15da17ea0ffcab30b12000c86085c30b8a34244628d171a0a34743568d2b043a519c5f78bb707c232d425d83cb141d076e30e861b083504461718d2105be306a041cc2d05e63512001c03700061abc2c690cb03fe0a9c0ed80f30cb6020c0888cfa81070ba404141ff8b8216242db800309ba432c0ed86d713d9076e2c480010c1e087c16840838006432c19d804d0b123454357822b0b1a163c2db860f03b6309c28680ab004e020c07987368223000c86586fd009a162468a86af045616342c785b70c1e076c608850d015633d4013808301e61cd467f40078d4607fa001c5c30b6e001c00183bd02221e720edc1db13de33b20edc2e705e633ea088c00700060ef402485c30d46444c1204003800617042db81db09b604441108ab305590446113811100060a6c60882d105e600047a18cfa853716dc2e081db09ae089c2e2909300061c2414d926b0c3a186c30c8609182e30046138be309e90b8e16e82db184d0a6e384814b18fe0bcc60142278b8a076c84985b70b82135c088800319da18e40a58c6e83b7001c0ed83b90222089c42b8ce719da1ab4001822b0c3a17042e185c527ca502414d8caf07c233a49318cff0d9627b4242800105a2101c1859203066a2c1a113c11103b61ab45768ced19f6183c179822118210446171833b0006089c11081111e860ba4613422786760cf20edc37103b6000c2e085b71566089c26d437183b6088419ec003055b1c24307422180062fa20edc09100061c220c1cc271a42076c62c40918122060c4628a3f04420bcc61641838b122972048c589012208841c081828443231451f82f31802164c61041838b12165a003c5c30b6e0cf4003409198b630b40ed8d28800f16dc2e084db0dbe456a001c22b0b12163c2e085b709aa15dc2ba800706e2011499e8a4920c24abc35184db095e2f940488027030602ac00082ad0702088400142ad947e0b4c1564371800e18642e086090b6e148c97a85f9007e500a003c4d50aea15dc30c85c10c1216dc003863f0a460dc426d88570d750dc6115861b0b12170c2e2940906e21aec153836925b600c41c087bf00020b6c60083c92236059c5e346bb85a228a231fc4d50aee144c01b9415054e18fa32dcd2117ce33b231fc12b0c1d001e26a85770b8216dc31f865b0a26183c55984db000e000a32dc63f00020edc5ed86190b8218242db852305a21aa442b81ff09b518fe2c780490b1205fc26a85770c32170430485b70256148c31f89ed01221b5c26d42d185a2306c1678c1085a30b6c1688cec89ab17042db84d728121352170c2a70f3d000e2c480cd09da) (ReplayFast.packedGroup 6 0x5c8b79459138a13241578057172e09fc56b82b3163e350c16282e316bd015e0e385eb011241e45fa8b9505660ed40e7818f163e0b145af401789921de430380890ef22cfc12b81650c6a015c159801720f2481c3c88b97138a02ec27181dd1026223c6e9401780ae0acc38880890ef22cfc12b8165002e2de48fe8545216617ac5ca85df095209645af80b508c6271410b806b2302034c26140b5856602242bf8791172e082c89c82af25ae224a02bc08904ae1de48fe86350bd6350c2b98bf5172a02d44e2401781121de459f86350bd6100417689c50856005c6a18bf5172a015c12b80b58842109c0358d4b01762e5a02bc5eb17ea18d46a184010ef22cfc3b890b322de0bec02b80b50f0e11b40df40b588022cfc08a838320220db45af40578c6a065c0d981150706180c909901d009a0df200bc0890ef22cfc215840105da02743b8877523fa18d485985890bd6191402b916f016a0444062854708fe0dd421b92fb0afe065c0d98177002d031620080890ef22cfc21580570c6a45bc05a81110f2647f485985890bd6191433980c50492032414b81b3022a3b1c2ed90108223470408a90310e8a40ca064c779013a18d432284c50b1217ac3c989ff0a6206440f68534818b02d431a805722de02243bc8b3f085610043b8877523fa16242f5864501921e4c06289ff0a621b840c884b5070e096c08a90350e6640ca062c40101121de459f842b0c6a45bc064877123fa42cc0cb81b3022a0e0c30180fd1d8e40d426680cb0a021d0471340b58c6a015c8b780890ef22cfc215840105da27143b891fd21661624322812d016a1bac3778231018a15fc06484cd03fa27fa064d1c1022a40d439c9030818b1bc43bc85eb089e031405c8df91bfa0e3c71940b58ef202743b8877523fa18d485985890bd61914381847f0a1605ec555405781121de459f842b08020bb43b8877523fa42cc2c48645042e02d409680570dd6498c39286c30d8210940f990ac80af1dc4200812d04ae27143bc809d0eea47f485985890bd6191406485d50e0611fc83c8425172a015c0f9806b25f60442064c771080204b43bc86352166162432286ef0fb608c437881f30192106439c90171fa2102481a40c984ae27148fe85890c8a1e4c4ff805701922e52096c6ed0f6102d604482570ef22cfc215840105da27140e48771016a1ec4379812d20f21e440cd8b8317621b7c575412d816a1dc420087b10de6188c0448779167e095c17690b3042e10ac4e2809d0c6a17ac5ca806b039a04b484d924905f1073621c8dae816b022412b8779167e10ac20082ed138a02743b8877523fa073405a8b950afe01ac27385d508fe015c6d787330e8a36c435c8dac816b1de431a85eb0c8a41e41b580b509de189a0e6c40105da42cc10b80890ef22cfc215809d0ee21dd48fe86350b12191431281cd03e60e1c17b843f08fe27fc19e87530e8a1ce47f88c6d098e412a19ecbb120261bdc7ea42f788020bb43bc91fd0afe0bdc19ad10517550bde044840105da27145ca825700d647f42bf8779167e059421586350a46103424e82f71d9e35743a2809b05563b3217bc7790802185c176c7710ef247f431a90b30b1217ac3229459240e118c2b9814b028211d48709357155650bc25f8a070df22fc212fc5df00d6103c12f42e781761c443e2874d1e110b8e17b9065031e0e5a168d079238e15ac8fe928884df0bb413742ad86a60d544e2429b8ba216f4888923b037d0a562a680890fdd09fe31980bb08160f9c0af888b085d017602e806f13a601a450f415b8c9e056c16e82ef1ead09d656382618cde0bbc16a8d9480df0174211806f12f9094e3c38920849f1a8c222416d9d0a39b4300816d1d0108ce119824f1f8a0bcc709424f85b617c2119c69d1f8508a61778229063e0f6414682751b1908a617782d504660e7c1468d94844f0c84313415b9632193a00bc39d01fa4fd49d085e3002e056ca3742218d8e088417982ef1bfd08865418f74843f4324253421d994e1ee464c421584fe0a546b9420f8d6a1b4425d88bf118621dc3f48ec5017a093a0ffd0470cca40f20d4c1a9037a11340bc4105845604120edd2eb019907067478e8505ba39ca07ec0fd1a5d06163bb819883072ca43a9820e822311bc6d841058d5a0662008c011088d03b60c6818b152d007e4108d650e66359a008c5eb045608bc00f907919aa189c5818011027e4c7200fc22f045617ac00f80ed1606113c66a40c980d60eca00fc5eb020a04ca008c22f0456004400f8cd50191041604e867f045e08ac00f86790ce21e0c8d28203068a17b4313835f2475035e4c98a6d01ae2bc207dc2af173e29345cc847d142e059c2d7402780aa009a071c0910f660c32048c091010625f2048c6e70122083423d40918dce02442f58983135a262c07191fd24021de42a289b516ce1e64832848b07c61254366881d17ea274443889df0bbe4392071c9830bd6278c2c385d901c62fd483c89df13a212a408289b50f0e117c1f6879f137a11e43e791f481c7260c4f181670c6223c4935852108ba116c22a89a9136a09844de40918f661bd407d80910716020c4c5820d01c503ee04886e724ba08344c54091812203ec92e86e681f7024404187b30dea0e2c071d0b313c60604066898324d6461a048c1e7010608642f580911306)) (q (ReplayFast.packedGroup 6 0x75420b415b8ed211e410981810702083400f801101de056c83c87090442189c1c68437030a131c62986df06c60c7c9fa865d01fa1ee424f818a82b711e400880ef02b61c2431386470bd6007c008864512c21dec9fa91d9095a442c33a875f0e2e041426383590a7e19440ea415b8c6e11e41098181041a007c00880ef0c8a17ac45584ad0f9e056c36a835902ee03f41ed80d9031a09bc20b825c831b1dbc0d880b327b1036658281030442078c06c81fa82ef007c9fa415b803e17ac25681050ef503b64c780b91469007e12781b90cda19ac334801101de056c350869f16ce0e0423d820d042606040bb80b714ea033431b9079238e1954392910f0db648841c28545072a29045058167031603b400f418b81c626ba076c0ed0c622ad40b382650a4229bc1f78b3882ef056c34f847b0426409c2fb82210c4e083400880ef221e1b6c36c836301360c7c1788acd14ca116c56a415b8cd60044077818b019a19a40c682d10e4a05dc10990790caa29d488286ab02b60e7c17292cf06b20c7c0ba8d7d274203f4569415b8ea61ce43a28b831652056c82a8edd1f1a370c96784bb04520eb40c7c359159d062e334818a831b19a4358818b002203bc02380cd215214342c18751073d05de33481770317314c0c2c627204e0044263817b8e721d143264177802203bc92e80cc82eb17ac1f6409f813e198c17982dd1c3505c6140823a820b19b433a86e0818b1d1439980c481b7034465940838106158a03cc4e71271018e1f5805980c61f3402c8105203236fc3d3801100b225b40b8817721a6018c3e68b790c46186c306870f0f0619240e5817500f217942e384f909324f84a4384510aa6036c0c4930103e105de34f854882eb016403193ed002225b43e68dbf02ea172c5ca417582e2018c02c801112da1e0c2b08cf90c521da486987cd16f2285c46393df163e061459f41718f320164008896d02e236fc80c817702e904165548019149901668698063011e05c46df87a70c36183480c86f300221e0c3248175045605dc3cc88d1020a1ab416184f900b2292c52a870118d9018e0b88dbf203205ec0ba822b02ee1e641158dbf0f4e186c30690190de600443c190d30c92234408286ad058613e402c87a518da2e3202cc22b0c3e183449c824100c628bc971862b00b105ee0088448826704fc0a082eb02661d445bd41778f4e1bcc2ca854717a505d600880311b7e406437990d302ea189c5818941056a213c23d813f1e9229d41989273188608641e2883b0d8a13820bac91926c2409a0b8c1b9040505be8648676825b0ba416e8eae823f04b408f416b859e36520b2ceb3059e3ae2099c13305d60ba416e87471f6904ce099874f0a7904ce82087491fd9047e7e9811f200d04b67e982e9059e3f8a08fc2dd1f79047696589290ef2441208ad295033904462a2851f02dd03ee6ca8e1f1fba3f647c8807f8d1a01fa07bcd7d05160852074ce4f1c9a1cc472840d3800220b2062ce5505be3f7a05dc30903d502d6028882f1bc101fe25d820e80b717cc2954017802e0faa02bd11b28120f1200bc0890bd6005c5cf8057138a118c5cb805b07a215eca2d82570596190c0e3818b016a4c6c05d880500fe07d205dc08907a61edc5d340b59036203c05f94ba80ff019c05f81c70bb2059ca5d88cb1022122c44f84bd17ee17348e6405b811217ac02b89c508c62e5c00b8b9f172a175c246805b257230d412b82cb02ce071c05f88ca80b7022400b8b9f0bd6015c4e28463172e18c4264848d0ab20acc89c84a90e22225447088710e8a15a202bc089002e2e7c2c385eb00ae095c0b385d9099201fc5ca8565016a2e5c5fa80fb0566098c2548711163e11c45af87870efa1e6c575876900b6239203fc089002e2e7c02b825702ce042483c8b970abe01fc05d8769052a044205dc2b309c6059c3188089018a02ec0fa818d221e2d7a05dc0bb0abe2014404888d0ffa13fc3a6936e818b0224033806915d61b7c57794a3018a4d5203fc5e901d2085a02bc4c90112005c5cf80d3021217ac099811500ae081c8b78605269a50ac9378637007a29e403f80f7012d015e0448115172a005c5cf810900ae2e5c18880bb091a1c2414a80cd1c95015e02b82ca822b022408485eb20f204b45cb860b0abe216416582e715ae0acc58f942d20fa15bc255929315d6495419482ad1c55034e0448b3f022a2e5483c8b970176157c0b586310212005c2f58ba7023e081c0c9942b01d2424406982b315d6112c15688990ffe0474033926e823f04b43058089174e41e45cb80bb0abe042416581c705ce077c1598813285a41f43fe8aeb01a60ab408f412d81122e9c83c8b970abe45bc6a182cb05ce0aca08ac16b011204545cb863722de0b2c02b8ba6822b159405d863312be2a6424683d6822302ec2ec85b0819302e41a78b46816b02ec0ba874d09f9012e0fc87390041005e31a85eb002e45048fe90b30096481c231814b0282438423a404b8bd618d400b91432282012c8fe80b517ea52d205ac0892166005c05a82cb040e095c4e286350bd645048a1815f23fa031624585450bd60acc062833708f9031604485df00d612a4260879b11121e1c3f08b5f031a457205ac6350bd6450c859808903ce085c50085a5167e05c424b838509de0e4a00bd1fd0a8a18d40448779167e) (ReplayFast.packedGroup 6 0x5760d0904704da051c5b68fa6828f1a8c11580671a42348c056835d028d053e2fe90428117211c033c067209601c63a08ff080cf348469180671f4e01c40458101053a0cb4a0a8a06828f066400b408b80e2019c7d38ff1026a411c796808b02ea053c50390a70ae600c2045c6c502721a241968a0680e3019c7d38b030e1a409a033cf2d026a3a1c7f882fd00a605740a38daf04f2019c3f188bd049640cc1e7902280cf019c0ae8141204e1a8c72181471b5e00ac7f88279026a3a1c029810900e2408c0d38ecf279a022c234903281170e2c13c81351d0e0bf402983b7202a0f2c125883510ba0fe2033cf2d208e019c6d78ff1028e05ba033cff1026a3a1c34a88370fea1fa413d82fd00a604240338f2d02ea390c0a79027014250fc0f58ac501ba12dc81e81a503ce43842bc808a82eb05040b7c755208504d609a886b02bb22b47f84135826a3cb208bc28f204503be8fe8030817b12dc25d84a3207902460a28f2c8117086c037c031002203bc0458091130a01bc066843c80df00c400880ef0116024483c92eb13a602f4955809b00de36ba05ec031135622ac39582cd13c1022e018801f07160044077834f1fe2022c066907925d619546d7808504da0d6405e9047054e0a847be8fa7005e22ac395834120963a1c39f830320861a6c348903c817b2e0c3a8872b0ad6410a045c34f1fe2390c05e808b110a36ba045c0b9006200441a78ff101de04640858f2d20863a1c109820d011640cc82587b90ff241e44c840bd9c8602f405c803100220d3c7f8801f01de189c0ae8daf0232042c79690431d0e08342d98321022e040c819902323ea3e9c2b586dc82bb189c018834f1fe205741ac832320962e0c39f8bb12086134c796821323b50576018801101de0d8c15590470bd614ac0c2415b8aae099208acc951a2e31046928ae3196903de37786f10dda061c7fa83190fb503ce7808681059e0a9c787408f811e132a042c0cd00ce076c83c808501ee08f4595810d153a03cc0ba8aa6810b076c04240f783b603dc042c0cd20f2021207bc0cd01ee04162f5844e81ef17ac53a810d002241e402e806722b2143483c8011003e191411e811d24e60f141df8777020a1e7c12980f70ba2170c5b84105a17e1b8433986bf08ca10a405585510592087420987a281e7019c0428a9d22ca2caa06cc64b05de0bcc60340b38866297a042c2671405006e059808522b60f0c351801b0f9e041419983ba803702148ad86a30bde1fec275801a816702148ad86a304820034503867d0f0e440435180850482003450383b105910216351822b0dbe0a9c503815b21820784079858d0cf60b24006824507861d9418d80850bd60362042c2a7140e0b2405990c92802189431d84ed010a2972079c2a7140e1a8c07986df02b61b5411585e70229056e35185e5015e048c15c4115a18207841c0801681cb039408a40f781ee35f40ad8c491aed056e1468b5a804f00ec053802682af1e1c2924017802e091a08dd04505de3e22071c50d008e330a06cc6a303ed032607189e881271a94871401f802203bc00f925d0126033404cc70901e1024e00f90b30319007e0ad83510426083400f801101de47f40ab80930e1243bc87190790942142c0fc930b25961ce40d78099004203fc54f83391875024e0ad863506a2055c8fe85e10426189c06c80c9001e024c30f8503219205f42d1409381b203240ad83510c6a055c313811b0b12004432285230b3e024c2a8815d0c4903b600e86fb0586428c0e9862481b3056c1a8801101de18d42f08155003e055c1c68627044247f408d85890426027432280d906b23bdc37d82c3030a131c2448c530c4a0a8420983db01da1ee43268995269d03b65a58b7307d228b206cc38d0c4e0884008821301de0d8c191831f0cba1ce43dc8c5304ee0bc458040c982b60d4431a81570c4e004407785e102aa0cec8fe85450236084c106907912ae03640af90f7035e0264535852301fe1c5c37d81e30ec2417c1ac831f04a60bc436680d7140603b44cd806b019228da076c18b01da097c56840d982b60d4431a81570c4e47f408d85890022191430185030126154410888748127056c2f08b590c6a0d440ab895720f2189c00880ef02aa088408d85890426083432280fd0316282c06c8ef70f0a0d8c049879f063e0a1c36682f114de29941b78ace81b30044077815b0c6a17841a88155041a007c0c28c530f9e1b841ed835901b1055e0ad8213002203bc53a8335019905562a5921f204d046e00f815b002203bc109934114ea3dc40aa81570132178431a934306a2162404e86450236189c0b78717038614dc2c5415b82b606360c6801f047e4f4c3ae85eb05c211e20c6c01f047e06064d9847882ef18dc03c415b842606041c0820d003e0044077847902b617dc0bb810d019a41e432a818b1482282c0b38191031a43bc36482750e5601ac034818e831b41e431b801101de12849e58193031a521491041939d4e3ad416a8ed0832341e443790e309424f2c0c68ea71da20bbc76e418d8e663b546b28e5d0f7201ac28e417782ee43bc38286f103f209bc3dc8b4a82ef062c5208a0b0172059c6ec8dcf05de375a0adc47902b6004407780cd20f218dc53a820d003e027432289610ef64fd48ec85d50cea1d7c2f592210f460d1483181d706b2))) (q (q (ReplayFast.packedGroup 6 0x1c40018013001236bc15280748013000c01287d11f4e004c0378369054e411c013903d01c601343578e43001202f401683648013000c0128013004e40f40718e4300de1f447d3800909da00ac1908e8702160b5c3ec402d85ea0c84299810b1d0d009e0018025002601bc1b482a7208e1f447d3802709da199417a8364804f000c012801300de0da415390470fa23e9c004937500fe390a012c00900063f3c01282a5054e0a648118daf208e3e9c45a805106164fac41b88390fd221a4013802d207a1a3425d86d0805b0024001804d0d5e47ec05e876b1d9e0ef484b904c804f000c7e78025054a36bc14c8fa7061600249f58831086a0a9c37484ed03fe47ec2868e4301460aec1c58fcf061600249f5883510ba408c001903318da0f3c1db8ecf034e0fea004c0271fe2000c0168daf20460a44004402d822e3fc2013c26d004b004c03a4009a812411a001cf7d00060024013826d004a36bc02a8033204e189c0378321005900ce136813d06f2411a012c28d050a09cc012402780e2009c037802b80260d92013cf7d004e36bc01780090006004c17a832506423e9c31393eb014e20c441394a10055009e037800300aa00240139047055604f4113812e804f1c3c5c1400980063df4811800905060a2c13880259fe2411c88c8fa68013000c0048daf2046009c02a8f7d0026009476780350066419c01c9465046a413434d903d099e4e6c02080970b3a166c1558154807300246d7800310c200e47d34033801236bc38780671e99009681180091b5e004c0249047009e209402980091b5e00f4001802700aa21840128fa702a2056480a83cb00ee3fc4126883100664344330407780de0c84097404f8092411c0048daf0006408c7be88bd00ce21840278fa680cf004c029cb0300de5012024c73b208500ce7be823500660f94721402780aa3df41c585a1074e0274767803d02b20094013862680733df40298824801300247f890430006419c02483210072390c08c806680eb01bc1b44067a2323e9c009903300de0c544434039a08600247f890670092348c00183211a4216cc387801301621bec25281d10aba44647d380511efa09cc0178515207a12e4811803900ea1f8c029c8bd009f435c81940499efa000c88c8fa704e600bc7e78627014e012418593eb106e1fa402888cc805740f4811869b046a0e9c0154003800601c2024d0230073004c0d3802ba4763b3a004c7432085000e387802b1b5e01bc004800300720aac7a64039805636bc0048e871efa004c03780cd0d22000c276903d04da0a7c81180390d363e9c5b5830310620e2c1d385a110ee3b3c2ad8591092500ae0048e871efa004c017806f06d229d4066826d09da01240158691208e40f434786b30976414c762402b84da0a847d38b6b1062209c43b80cb005640f4767869b0926010c11a859109210126743870f0026410c9b681130a5227040448980805709b415080cb20463e9c81e83a7158500267438f7d1c86409c3138009005601246d7806f0216004c02793f11f4e0c5c443404f809e042c050801305ea0c7c7d3827316d620dc3f487f5158a03740d281e7042e3cb2024d027005601bc612402d80260d9a015c739208d00263878f4d005636bc0098e871c86410c08788f30a5208bc01980a104461c3c15588651f4e014c18b80df0fe61fc443c80090fda00b481e851f09e6275424980c10102058401e8ece805b03bc9cd402b9d0e410c2948e43021e0284387873b208e00ac7438e432086043c009903d0a3e0eac279907f13a900ae82186a100923a1c6908d23005a3e9c150831f0159004e009904700ce3cb40a587512085004e0098f7d012236bc01580498512408a015c0490056019c09a808b002602446d786a1207a1a1c7218f7d00663a1c0a784b909e64eb4a1f40738e7e410a024c06702de04d4743808b0026189c033831f1f4e0c8c8258f7d1c8602840848273009100ae033816f026a3a1c6918d2100ce06ac7d380131efa022c72180a1021209cc015904b009300b40a7402b8026022c313884b002200c2009cd211a4600ac00986a3020202d47d3401380263b3c0248067208e01cc05a8fa705320902039c1351d0e02446d7815d0116390c03386af207a12eca1f87e510ee53740a7402b80ee022c72180911b5e00ac09a8e87009e004c767804902ba0284033810905ea0d6c06f824121961fcc351903d0fce411c25d807280ef019c09a8e870a4e01dc8258529029d01de0098ecf00ce01dc04a80b51f4e0a640a3949d0f3102d60458e43012236bc01581351d0e013c0098ecf00920574033810904822f6c12282a7209a0e2c1db9023208e405403f86b50d160f2c3ad903d04a202d441884b7114e1db48604077812236bc0098ecf0092022c7218067026a3a1c084835b06460c9c86582411f9e3e9c81e86a30176411a016c053062e483a009c067005a0a640a380130292234c7a6401380ce00b414c80771e5a004c1b040779b5e019c0168299028e411c0af815d0116390c084835d219605d481e90232086069c0a58077037602fc4f5402d80ce053c7d380911b5e019c09a808b0a8a053400981751d0e04241b082a7208e058c01641758a8a05740458e4300ce04d4743835b219640f428f84f309722b94044857081230244033415d80ce05740b7c0911b5d) (ReplayFast.packedGroup 6 0x1c5c865802d004e4b6c8bb852321a622143e8822b06c616d444b8c470dea0afc2c08111192600140b8806d00d21a8c1bf8007178e10dc5ed87790f2a08140df83c9031201045564001801211e411e802d110a00343e8810708f6432c0088b1d0426083496d83810016006c4688bdb07b600bc96d87d100022fb4164866b0cf60904007817724d6075c10f86510c5e01340298dd90c7a4f02029c7ef0b5205e463581bd03524ff2026cd4f1aa21cd411d400b8bd611ec1068213001a11e43e88009005a041c000822b23ea013415f80510d460dfc12092fb00160f52028c7990f3e1e14270404d80121412017c6ad28c50036004823d009a00bc00486a90482003c006911f10c61c2423d8645041a17ac31b9079226e0d143cc85c30fb6344c0eb402f801208f4017804d804e00f420b402f88f6002411e8a0700b200b44428363020e000411990cb163a084c10685eb070200bc3b486ad17b64f2468982410016003c064804d0c6e01e428f85750bda0a1c0d18536809b49ac0268d4f1bb231b40d38a14809b1fbc2d4881702f100be00490cb163a0e042f5847b042608f4503937f005a22140838001046608ac8b1879923161e6c00d86a3000e14dc2ea933f04820edc370807900161b94017869324d60f3c0de8d4e805f00bc02681a71da6376c1798ede809b25dc2d48e58805f00bc0d3859312ee16a4725402f970e49ac0b482dd1bb100b600f8038805700c411c86ad024a0e9408f4009a5560024015802d007a00e411c841708f608ac01786230912143c02d8219246e16fc295402f805e0024015802d007a013c01c8479020e0a941538001082e4b6c23d8c7322ee169c11b823904560754998841b05821bdc10c853b009a065402f84a51152161468a8ae6809f45dc20b87ab07f900be004802b005a00e401e917708f611e420b92db18e6148c08382a5054e000411c822b13661dcc3158bdb0a560c049a285dc805b0024027802f005a0332027c045045611043d78862805f2acc23c402d8256013c23c802d14ea011494a822b00124cfc220841700560a9423d8219005e0fcc93b850d0b7649ec0ec83b703c900be3d5805b16a100b60048045045611043d784170eca0394016802e809f04ac02280090456105c22087ab0e56060c4d983b9149100ae004822b003e08dc2d3802b0256110420b87af0f5a00be26f85d28057007c23c82a5054e11ec10682370056040c64080510e12013c01780b10a81013e00f847b042608340158613046e08e40818479054e0a94640805109462c740bf8709053209b48b98bc3009e014c39982f31ca9014e6e08e53205a25e476d404f8e8a1ce46e190551cae01fc7d7402b803e11e400485a700564b6c029402b803e11e415282a7000211ec10682130012169c11b823900221914115802b0ca619440278053882e137c4d9404f8df603b40269307107e095437b86c1002a07540d1941a809b01342a184b109661224367404d809a1d1439985ff1d21013602687391cae3a4c82886831b8501362ff8e8e8057004401788290df614b41d1802a805f027c3a58751079900ae8fe8d1509b2004439589cb24d603a2004c26d004e191400f847b08f208e411b92ab00020a9c1528299005600242d993611992190416186370ca249ac68a852d01d213644e540098056009c008847b041a11e4017810319020144384804f009a11cc0048751013d014631b8bf50ad613942f080f4809f0044037804d0e961d140048398805f00ac0138011005e4dfc026872b1902255c251804f00de0c1c5e8870102da2694085830e809f11cc3a280fb05b610147058dc91a9e392c18984bb16210136062806f079a1ce472b82db1fc100be013801108f60834384865f094201342ff802f1876292c4de80b91b9501362ff8e8d0e723a2a015c4790002009c23d820d0c8a00ac1f880a9019a18dc06980270c6e004432281c500c22d4425085ff187607043a28e9280930f1c5b740418046056c5e5403d804e434c01c83b9076e1e648c5812300ae00f401c83b7004e0ddc351824100162a9c6238bc707020f24011816716de0fbc6ea8ead01721bfc8b086f4807f0e046238363178e0f24104802316de2af421893fc807b00e41dc8180806704c401940398062009c86983c908660492019c0b31691000e01980031d620b4c75b4035806a05ac6cd403585ba0ba46c74033825a0592017c02f1502115459a402f88a61144560401b93661e6400382430035009601282dd059e3f9a016c3f10412067c243402ba82e0d7409540278062009c0478a4a804f00c42168059079100967d882e91f89004e73d82dd1cdd000e0188003002601bc008830c8007000c1a78ff0800701bc00140098652527a001c0090006412c0098369004a36bc152803f0c4d00960048e430006412c009810b21323a1a004c01306d2002415380268013004c0128daf06d200247d3902304fa0144001904b10de3f3c1128d211a463df4158802f0d7242648198e87079e02940898373208620c441b80cb104e40f478c84830d3641343ee945f0d3e05441c583a70b4221d404e8ecf267e12249b24027819a00946d780091f4e000c825801309da0d9484c82f51d0e07fc089850d208500960048fa700260da41559033204611ac1e7815716bd0026037800320960c9c015400380e6)) (q (ReplayFast.packedGroup 6 0x1eac20e861d00024cfc1ee800b004e000483d809525c6504a002c00b004e000423c835f06ba00143d5924320f61f546f192850b7a17442e6878d001a110c09d814302521074032862103a614ec9c280c3008e212426b831d0b050036000835d0016009c0068627083a4cfc38486eb109218842b685aa801b00041ae8bed214a13a40a5856d01310016000800b08f20d74013800504124cbc09480e1065606c4078400580160024000847908f604fc0a280050e120004005847906ba0d7c61c83c9178e32cc27d80d102620c143e484d108ae08040f74005801611e4018807d00020d741af8027000a03641a391f5188e1ddc0d586bc80172d0c0004009824a16641e440018012002c000800d0c4e2c0c0078213041a033408690790caa09d404283591a1607a445585fe801f002c0008699001b000400680cd0016003c10980f0801f0004005800d019a03c4005800d00020334813820d001e0cec15b8011003e191400d864b00320d341a184c726c220a436186c1002a00748fa865313f1006e3f787010e6605e459289d9260a2f1200cc001019a409c1b1817b18a60a84110820d0022007c322864b0c9a1cfc3dc81ad0ca20b0c8fa81fb14c22f1459a8ac111ba2dca007c001019a0e348138011063e0d64191847b044219740bd87330e7e1ee4629806f035a09dc1d78b00801b007c1c5864500160004975863720f20034055800f1c62505c37d82c721461284339847906c609b423d820d247604341a080c7077e323c13580470826189408a85ff18960bbc619400f88f202ac00f838b00160004437831f06b20c84042809b018e00a402381cd12ca0bbc2148db71b1a370c5618d58801b004483c92eb0016000481389570676003418f8359064208b404d81e305e2035c501899b16022bec1518a70801b255c000925d041a040c2ff81e280170004384800b0012007c975800d001e1bc404990e3058e0f1424d9382801f1c240088001001e1bac2508c3b03f1003e88f8f0d0e4e012a006c001001600243848479223e004483c8359226e0aa4010804b0ea21bac392856b15b9002e00481050e11002600687090002009c00581b921de438c88f84670912002402585170a321e6401b801b0526003c53a810d023a258403e85b920c609ac88882b080130034005802708ce06e487190ef001e434c00086df006200b40fc8cb307920024389801917a900b60058031003600343848293004e06e487180010a32144c36f852f01ee4d14079401b801a1c24005802708ce06e487190ef001e434c0008b9b00361b7c018802d0a260434685936d196617fc0048566805b009c5cd90d3000207e46598009804e434c00483c90e262b045b98bd500f62eea00dd11f08ce06e424490e321de1c24000803719f21724025851926ca418c8888300801f4aac005400d88f2002c01390d300020d64018800d045e003c0f385cf19660f245e38433003204945ea855509f61c4c22c8221015621bc91d8ed6801f002c1ac800f001a006c018822f0012151419d802721a61bd465983c9086602e4092802d01561444086817300460d2402481c70fad00b601390d3000203c410c8221011a008c024400d804e434c00580010dea003c00d86270a0e14441ac8031001a0f24219812500fa123c0168623091214e402d8437109a19545e3802304c201ac5dc402d80020b64313802720c6189406381d1190e00b200dc00b0002006c01787510a5e1b7c1cf402f804e434c1ac88290ea214bc3a5873f0dbe417200dc00b04da00040d6858310de02ac2fa8461222242a491d8029008e3e1400d939d1f0e04dc1ff401b8e66046a007c00b06b2000400d86730a5610dca2a800f07424b3c2c1401b819a006a016c00103d21bd465980d508ed006e005802721a6000431384c700361b7c0bd8c5280370e842c281ac801f17bca2a83a10359002e23c800b004e434c0008363250a11ec9a2850900360c7c0078293071a00c46238bc7075e0fd404d8125086e17bc02886d906fd003e013847b0002434c0059345003616d4016841b001e086491b832f2315003e066802d06c6009c005847b268a1424149800121a6006c15e923b063e0c8c03e83c50bda10dc0188c47013610a437a8bc7001e01a43d18d810e7e0f7a016c363004e002c23d93450002434c00d82bd2476105407e83bf0249006e1b18509267e107430d86150526189c62386f5178e01a413a8153180a026c0438339086e2eca005c02721a60004942801b0016189c018826f037243bc38290db079200240fc87af02421ee4046802317a9002e00d802708f20d8c94285f31736434c000810d019a00bc016929502a6029c19280ff00862d6493d800b01f21192017c0cd06c617cc1938357005e1c949cf83450baa0a6c0dc839b08ca311a017c6eb0f5e1104623803b08c900b600d802708f20d8c086928506723bfc13480090061006e013847906c617cc86985b5057a0c8c00d80cd2152444491d8b59037e49ec0c49277004e2e6c04183c900820d2200dc47906c60c7c1918027057e434c23d92850be600041548bfb02f600c462980d9188e0f241d78433036e06d4092805725f61382007c09b043a01745f0400d845e3d24313400b946e008c57f4009804e16e401940058c4e276c1d782ff0441000623d8479001a002411e8001007a) (q (ReplayFast.packedGroup 3 0xe461c91f5000e1de401f400780160014001803d0072001c3cc4009a5c60002001c00122c200140008003224238c4a12835f090205040758005000602ac163866b255e01148908be90002002c01390d30b4e08ac2d680b70dbe00241e4800b004e434c0008c390c5a008c3bc80af02be32cc5e3830509a2115c29040098016036c0004003801e003400280450456002c0138001187208f41af84810c1e04e40a081270062009401a8cb3178e002401581a727ee04cc19f8003053a1b540098bdb076e0dec24284890e5e107c18481d325ba039c3958fba801f000400292e326f100360058027000a01141158391019e) (ReplayFast.packedGroup 1 0xc0088001002d000e031800188f6002c0138005000600f4000847906ba013c20b87d10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30123 : (runProg 6 (evenMask 217) (s30123,get4 s30123 0) p30123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h56 h62 h64 h78 h92 h94 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z7678,(R u1 Z3 1)⟩,⟨(R Z776 u95 95),Z4946,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1466,Z6034,Z1466,Z1466⟩,⟨(R u45 Z2310 45),Z6940,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z176,Z3652,Z176,Z176⟩,⟨Z999,(R (R Z5233 u62 62) u126 126),Z999,Z999⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z6280 u16 16),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7138 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z349,(R (R Z4114 u62 62) u126 126),Z349,Z349⟩,⟨Z1156,(R (R Z5417 u62 62) u126 126),Z1156,Z1156⟩,⟨Z1969,Z6484,Z1969,Z1969⟩,⟨(R u56 (R u22 Z2750 22) 56),(R Z7326 u16 16),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4761 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1293,(R (R Z5730 u62 62) u126 126),Z1293,Z1293⟩,⟨(R Z2099 u120 120),Z6790,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7459 u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7736 u92 92) u94 94),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),(R (R Z5034 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1518 u95 95),Z6074,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2326 109),Z6968,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3712,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1022,(R (R Z5266 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1779,Z6332,Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z7192 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4306 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1177,Z5550,Z1177,Z1177⟩,⟨Z1993,(R Z6586 u94 94),Z1993,Z1993⟩,⟨Z2832,(R (R Z7358 u16 16) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z558 107),Z4815,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1318,Z5778,Z1318,Z1318⟩,⟨Z2202,(R (R Z6839 u92 92) u94 94),Z2202,Z2202⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7531 u94 94) u95 95),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R Z7782 u94 94),(R u65 Z65 65)⟩,⟨(R Z932 u86 86),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1578,(R Z6134 u94 94),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7004 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z269,Z3797,Z269,Z269⟩,⟨Z1088,(R (R Z5312 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1859,Z6402,Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z7246,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z394,(R (R Z4547 u62 62) u126 126),Z394,Z394⟩,⟨Z1206,(R (R Z5623 u62 62) u126 126),Z1206,Z1206⟩,⟨Z2047,Z6690,Z2047,Z2047⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7402 u94 94),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4861,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5826 u62 62) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2232 107),Z6874,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7584,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R (R (R Z5192 u62 62) u78 78) u126 126),Z980,Z980⟩,⟨Z1625,(R Z6238 u16 16),Z1625,Z1625⟩,⟨(R u49 Z2492 49),(R (R Z7059 u16 16) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3881,Z328,Z328⟩,⟨(R u22 Z1106 22),(R (R Z5371 u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1890,Z6438,Z1890,Z1890⟩,⟨(R Z2677 u120 120),(R Z7294 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z466,(R (R Z4644 u62 62) u126 126),Z466,Z466⟩,⟨(R (R Z1249 u86 86) u120 120),Z5671,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u56 Z2066 56),Z6758,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2928 113),(R Z7435 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4888,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1410 u92 92),Z5970,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2269 107),(R Z6919 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7627,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R (R Z7688 u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4977 u62 62) u126 126),Z811,Z811⟩,⟨Z1477,Z6044,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z6950 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3660,Z181,Z181⟩,⟨Z1003,Z5240,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6288 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7142 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,(R Z4148 u78 78),Z353,Z353⟩,⟨Z1160,Z5522,Z1160,Z1160⟩,⟨Z1979,(R (R Z6534 u92 92) u94 94),Z1979,Z1979⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z7333 u16 16) u92 92),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1306,Z5738,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6800,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7476,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R Z7754 u92 92),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z5046,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u22 Z1524 22),Z6088,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2330 45),Z6975,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1031,(R (R Z5275 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u43 Z1789 43),Z6340,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z382,(R (R Z4414 u62 62) u126 126),Z382,Z382⟩,⟨Z1184,(R (R Z5570 u62 62) u126 126),Z1184,Z1184⟩,⟨Z2006,(R Z6594 u94 94),Z2006,Z2006⟩,⟨(R Z2836 u120 120),(R (R Z7364 u16 16) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4824 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1322,Z5789,Z1322,Z1322⟩,⟨(R u43 Z2212 43),(R (R Z6848 u94 94) u95 95),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3145 109),(R Z7536 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7788 u94 94),(R u65 Z69 65)⟩,⟨Z941,(R (R (R Z5136 u62 62) u78 78) u126 126),Z941,Z941⟩,⟨Z1582,Z6152,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7012 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3828,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1093 u86 86),(R (R Z5338 u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1869,(R Z6412 u92 92),Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z7258 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,Z4568,Z398,Z398⟩,⟨(R u22 Z1213 22),(R (R Z5645 u62 62) u126 126),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2051,Z6716,Z2051,Z2051⟩,⟨(R u56 Z2853 56),Z7412,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1361,Z5842,Z1361,Z1361⟩,⟨(R u107 Z2236 107),Z6897,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7598 u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨Z158,Z3613,Z158,Z158⟩,⟨Z986,Z5197,Z986,Z986⟩,⟨Z1630,(R Z6246 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2506 113),Z7078,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,(R Z3980 u78 78),Z334,Z334⟩,⟨(R u22 Z1110 22),Z5377,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 Z1931 109),(R Z6454 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z7300 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,(R (R Z4688 u62 62) u126 126),Z475,Z475⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5691 u62 62) u126 126),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2076,(R Z6766 u16 16),Z2076,Z2076⟩,⟨Z2946,(R (R Z7444 u92 92) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4903 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1416,Z5980,Z1416,Z1416⟩,⟨(R u107 Z2273 107),(R (R Z6923 u16 16) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R (R Z7652 u94 94) u95 95),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R (R Z7697 u94 94) u95 95),(R u65 Z22 65)⟩,⟨Z821,(R (R Z5000 u62 62) u126 126),Z821,Z821⟩,⟨Z1490,Z6054,Z1490,Z1490⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z187,Z3680,Z187,Z187⟩,⟨Z1007,Z5248,Z1007,Z1007⟩,⟨Z1755,Z6304,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7164,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,(R (R (R Z4182 u62 62) u78 78) u126 126),Z359,Z359⟩,⟨Z1164,Z5533,Z1164,Z1164⟩,⟨Z1984,(R Z6554 u92 92),Z1984,Z1984⟩,⟨(R u56 Z2795 56),(R Z7339 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4789,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1310,(R (R Z5752 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2155,(R Z6809 u94 94),Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7497,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R (R Z7771 u94 94) u95 95),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u22 Z1533 22),(R Z6108 u16 16),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2336 45),(R Z6983 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1039 u92 92),(R (R Z5290 u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1827 107),Z6356,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R Z7218 u94 94),Z2574,Z2574⟩⟩,⟨⟨Z386,(R (R Z4464 u62 62) u126 126),Z386,Z386⟩,⟨Z1193,(R (R Z5579 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2021,(R Z6620 u95 95),Z2021,Z2021⟩,⟨(R u56 Z2841 56),(R (R Z7373 u16 16) u95 95),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4839,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1326,Z5797,Z1326,Z1326⟩,⟨(R u43 Z2223 43),(R Z6853 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3153 u126 126),(R Z7568 u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R Z7812 u95 95),(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z5163 u62 62) u78 78) u126 126),Z960,Z960⟩,⟨Z1586,(R Z6172 u16 16),Z1586,Z1586⟩,⟨Z2476,Z7024,Z2476,Z2476⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3845,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u22 Z1098 22),Z5345,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1880,(R Z6420 u95 95),Z1880,Z1880⟩,⟨(R Z2652 u60 60),(R Z7262 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,Z4590,Z406,Z406⟩,⟨Z1218,Z5657,Z1218,Z1218⟩,⟨Z2056,Z6728,Z2056,Z2056⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7417,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4874 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1371,(R (R Z5855 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z6904,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R Z7602 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,Z3618,Z162,Z162⟩,⟨Z991,(R (R Z5206 u62 62) u126 126),Z991,Z991⟩,⟨(R u64 Z1638 64),(R (R Z6260 u16 16) u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2510 113),(R Z7098 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z341,(R (R Z4042 u62 62) u126 126),Z341,Z341⟩,⟨(R u22 Z1114 22),Z5383,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1955,(R Z6464 u95 95),Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z4708,Z489,Z489⟩,⟨Z1275,Z5701,Z1275,Z1275⟩,⟨Z2082,(R Z6776 u16 16),Z2082,Z2082⟩,⟨(R u124 Z2975 124),(R Z7450 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z750,(R Z4913 u78 78),Z750,Z750⟩,⟨Z1424,(R Z5996 u94 94),Z1424,Z1424⟩,⟨(R u107 Z2277 107),(R Z6929 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3384,(R Z7656 u94 94),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7703 u94 94),(R u65 Z26 65)⟩,⟨(R Z825 u78 78),Z5020,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6064 u92 92),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z6964,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z191,Z3688,Z191,Z191⟩,⟨Z1016,Z5257,Z1016,Z1016⟩,⟨Z1771,(R Z6318 u95 95),Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,Z4216,Z366,Z366⟩,⟨Z1168,Z5537,Z1168,Z1168⟩,⟨Z1989,(R Z6578 u94 94),Z1989,Z1989⟩,⟨Z2827,(R Z7349 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),Z4794,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1314,(R (R Z5772 u62 62) u126 126),Z1314,Z1314⟩,⟨Z2178,Z6823,Z2178,Z2178⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7522 u92 92) u94 94),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7776 u94 94),(R u1 Z45 1)⟩,⟨Z924,(R Z5087 u78 78),Z924,Z924⟩,⟨Z1574,Z6118,Z1574,Z1574⟩,⟨(R u109 Z2360 109),(R Z6998 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u22 Z261 22),Z3764,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1044 22),(R (R Z5301 u62 62) u126 126),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1850,(R Z6372 u95 95),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z7234,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z390,Z4512,Z390,Z390⟩,⟨(R Z1200 u95 95),Z5591,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7388 u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z609,Z4849,Z609,Z609⟩,⟨Z1342,(R (R Z5809 u62 62) u126 126),Z1342,Z1342⟩,⟨(R u107 Z2227 107),Z6869,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3220 64),Z7574,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7834,(R u65 Z117 65)⟩,⟨Z969,(R (R (R Z5176 u62 62) u78 78) u126 126),Z969,Z969⟩,⟨Z1590,Z6218,Z1590,Z1590⟩,⟨(R Z2484 u128 128),Z7032,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨(R u22 Z1102 22),Z5356,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1886,Z6430,Z1886,Z1886⟩,⟨(R u124 Z2668 124),Z7279,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4616 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,Z5665,Z1232,Z1232⟩,⟨(R u56 Z2061 56),Z6744,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2863 56),(R Z7425 u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z676,(R (R Z4881 u62 62) u126 126),Z676,Z676⟩,⟨Z1400,Z5956,Z1400,Z1400⟩,⟨(R u43 Z2246 43),Z6913,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z167,Z3635,Z167,Z167⟩,⟨Z995,Z5224,Z995,Z995⟩,⟨(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R Z6270 u16 16),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1673 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2514 113),(R Z7109 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z345,Z4084,Z345,Z345⟩,⟨Z1151,(R (R Z5395 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1964,Z6476,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z501,Z4743,Z501,Z501⟩,⟨Z1283,(R (R Z5715 u62 62) u126 126),Z1283,Z1283⟩,⟨Z2090,(R Z6784 u94 94),Z2090,Z2090⟩,⟨(R u124 Z2988 124),(R Z7455 u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z772,Z4927,Z772,Z772⟩,⟨(R Z1435 u60 60),Z6008,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2301 45),Z6935,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3393,Z7669,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7679,(R u1 Z5 1)⟩,⟨Z808,(R (R Z4950 u62 62) u126 126),Z808,Z808⟩,⟨Z1467,(R Z6038 u16 16),Z1467,Z1467⟩,⟨(R u45 Z2311 45),Z6941,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z177,Z3653,Z177,Z177⟩,⟨Z1000,Z5234,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6281 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z7139 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z350,(R (R Z4116 u62 62) u126 126),Z350,Z350⟩,⟨Z1157,Z5509,Z1157,Z1157⟩,⟨Z1970,Z6486,Z1970,Z1970⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7327 u16 16),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z509,(R (R (R Z4766 u62 62) u78 78) u126 126),Z509,Z509⟩,⟨Z1302,Z5733,Z1302,Z1302⟩,⟨(R Z2100 u120 120),Z6793,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7464 u95 95),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R (R Z7737 u92 92) u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5036,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1520,Z6078,Z1520,Z1520⟩,⟨(R u109 Z2327 109),(R Z6972 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,Z5267,Z1025,Z1025⟩,⟨Z1780,Z6334,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z7193 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4308 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1178,(R (R Z5557 u62 62) u126 126),Z1178,Z1178⟩,⟨Z1994,(R Z6588 u94 94),Z1994,Z1994⟩,⟨Z2833,(R (R Z7359 u16 16) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z559,Z4816,Z559,Z559⟩,⟨Z1319,(R (R Z5781 u62 62) u126 126),Z1319,Z1319⟩,⟨Z2203,(R Z6842 u92 92),Z2203,Z2203⟩,⟨Z3105,(R Z7533 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R Z7783 u94 94),(R u65 Z66 65)⟩,⟨Z933,(R Z5126 u78 78),Z933,Z933⟩,⟨Z1579,(R Z6136 u94 94),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7005 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨(R Z1089 u86 86),Z5328,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1862,Z6404,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R (R Z7248 u92 92) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z395,(R (R Z4548 u62 62) u126 126),Z395,Z395⟩,⟨(R u56 Z1208 56),(R (R Z5630 u62 62) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2048,Z6692,Z2048,Z2048⟩,⟨(R u56 Z2850 56),Z7406,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z617 u92 92),Z4863,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5830 u62 62) u126 126),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2233 107),Z6878,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7588 u92 92) u94 94),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z983,Z5194,Z983,Z983⟩,⟨Z1626,(R Z6240 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2495 49),(R Z7065 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨(R u22 Z1107 22),Z5372,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 Z1892 45),Z6440,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7295 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z469,(R (R Z4666 u62 62) u126 126),Z469,Z469⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R Z5678 u62 62) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,⟨(R u113 Z2934 113),(R Z7436 u95 95),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4892 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5972,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2270 107),(R Z6920 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z7628,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R (R Z7689 u92 92) u95 95),(R u65 Z19 65)⟩,⟨Z812,(R (R Z4989 u62 62) u126 126),Z812,Z812⟩,⟨Z1487,Z6046,Z1487,Z1487⟩,⟨(R u109 Z2315 109),Z6955,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z184,Z3671,Z184,Z184⟩,⟨Z1004,(R (R Z5245 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1731,Z6296,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7147 u95 95),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,(R Z4152 u78 78),Z354,Z354⟩,⟨Z1161,(R (R Z5530 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1981,(R (R Z6536 u92 92) u94 94),Z1981,Z1981⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7334 u16 16) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4782 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1307,(R (R Z5741 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7479,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z7755 u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5049 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1525,Z6092,Z1525,Z1525⟩,⟨(R u45 Z2331 45),Z6976,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1034,Z5276,Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z6350,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z7204,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z383,(R (R Z4416 u62 62) u126 126),Z383,Z383⟩,⟨Z1186,Z5571,Z1186,Z1186⟩,⟨Z2017,(R Z6612 u95 95),Z2017,Z2017⟩,⟨(R Z2837 u120 120),(R (R Z7365 u16 16) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4825,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1323,Z5791,Z1323,Z1323⟩,⟨(R u43 Z2213 43),(R Z6850 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3147 109),Z7552,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R Z7791 u94 94),(R u65 Z70 65)⟩,⟨Z957,(R (R (R Z5146 u62 62) u78 78) u126 126),Z957,Z957⟩,⟨Z1583,Z6154,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7018,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3830,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1094,Z5339,Z1094,Z1094⟩,⟨Z1873,(R Z6414 u94 94),Z1873,Z1873⟩,⟨Z2626,(R Z7259 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z399,(R (R Z4582 u62 62) u126 126),Z399,Z399⟩,⟨(R u22 Z1215 22),(R (R Z5652 u62 62) u126 126),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u56 Z2052 56),(R Z6722 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7413 u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4869,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1362,(R (R Z5845 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2237 107),Z6898,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7599 u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨Z159,Z3614,Z159,Z159⟩,⟨Z988,Z5198,Z988,Z988⟩,⟨(R u64 Z1632 64),(R Z6248 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2507 113),Z7079,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z4012,Z335,Z335⟩,⟨(R u22 Z1111 22),(R (R Z5380 u62 62) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,(R Z6456 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7301 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4692,Z478,Z478⟩,⟨Z1254,Z5692,Z1254,Z1254⟩,⟨Z2077,(R (R Z6770 u16 16) u94 94),Z2077,Z2077⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7447 u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4905 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,Z5984,Z1418,Z1418⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6925 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3359,(R Z7653 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7700 u94 94),(R u65 Z23 65)⟩,⟨Z822,Z5003,Z822,Z822⟩,⟨Z1509,Z6056,Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R Z6961 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z188,Z3682,Z188,Z188⟩,⟨Z1008,Z5251,Z1008,Z1008⟩,⟨Z1756,(R Z6312 u92 92),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7167,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,(R (R (R Z4184 u62 62) u78 78) u126 126),Z360,Z360⟩,⟨Z1165,Z5534,Z1165,Z1165⟩,⟨Z1985,(R Z6560 u92 92),Z1985,Z1985⟩,⟨(R u56 Z2796 56),(R (R Z7343 u16 16) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4790,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1311,Z5753,Z1311,Z1311⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨(R u124 Z3080 124),(R Z7503 u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R (R Z7772 u94 94) u95 95),(R u1 Z41 1)⟩,⟨Z883,(R Z5072 u78 78),Z883,Z883⟩,⟨(R u22 Z1536 22),Z6110,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2338 45),(R (R Z6992 u92 92) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1040 u92 92),Z5293,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1828 107),(R Z6364 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7223,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z387,Z4476,Z387,Z387⟩,⟨(R Z1195 u95 95),Z5580,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2028,Z6630,Z2028,Z2028⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7379 u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z592,Z4844,Z592,Z592⟩,⟨Z1327,(R (R Z5800 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2224 43),(R Z6857 u95 95),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7569 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,Z7819,(R u1 Z100 1)⟩,⟨Z962,(R Z5164 u78 78),Z962,Z962⟩,⟨Z1587,Z6182,Z1587,Z1587⟩,⟨Z2479,Z7027,Z2479,Z2479⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R u22 Z1099 22),(R (R Z5350 u62 62) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1882,Z6422,Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R Z7263 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4592,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1219 56),Z5658,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2057 56),Z6735,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7418,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4875,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1381,(R (R Z5862 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z6905,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,(R Z7603 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3620,Z164,Z164⟩,⟨Z992,Z5207,Z992,Z992⟩,⟨(R u64 Z1643 64),(R (R Z6264 u16 16) u95 95),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2511 113),Z7102,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z342,(R (R Z4043 u62 62) u126 126),Z342,Z342⟩,⟨(R u22 Z1115 22),Z5384,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1956,Z6466,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R Z7316 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z495,(R (R Z4730 u62 62) u126 126),Z495,Z495⟩,⟨Z1276,(R (R Z5707 u62 62) u126 126),Z1276,Z1276⟩,⟨Z2084,Z6779,Z2084,Z2084⟩,⟨(R u124 Z2976 124),(R Z7451 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z751,(R (R (R Z4919 u62 62) u78 78) u126 126),Z751,Z751⟩,⟨Z1425,(R Z5998 u95 95),Z1425,Z1425⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6932,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3385,(R Z7657 u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7708 u95 95),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),Z5023,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z6066 u94 94),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2323 109),Z6965,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z192,Z3707,Z192,Z192⟩,⟨Z1018,Z5258,Z1018,Z1018⟩,⟨Z1774,(R Z6320 u95 95),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,(R (R Z4246 u62 62) u126 126),Z372,Z372⟩,⟨Z1172,(R (R Z5540 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1990,(R Z6580 u94 94),Z1990,Z1990⟩,⟨Z2828,(R (R (R Z7353 u16 16) u92 92) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4797 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1315,Z5773,Z1315,Z1315⟩,⟨Z2195,Z6825,Z2195,Z2195⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7525 u92 92),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R Z7777 u94 94),(R u65 Z62 65)⟩,⟨Z929,(R (R (R Z5113 u62 62) u78 78) u126 126),Z929,Z929⟩,⟨Z1575,Z6120,Z1575,Z1575⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7001 u94 94) u95 95),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1068,Z5302,Z1068,Z1068⟩,⟨Z1853,Z6386,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7238 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z4536,Z391,Z391⟩,⟨Z1201,(R (R Z5596 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2043,Z6662,Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R Z7392 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z612 u92 92),Z4854,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1343,(R (R Z5816 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2228 107),Z6870,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,Z7575,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z7837,(R u65 Z118 65)⟩,⟨Z970,(R Z5177 u78 78),Z970,Z970⟩,⟨Z1591,Z6226,Z1591,Z1591⟩,⟨(R Z2485 u128 128),(R Z7044 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z320,Z3866,Z320,Z320⟩,⟨(R u22 Z1103 22),(R (R Z5361 u62 62) u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1887,Z6432,Z1887,Z1887⟩,⟨(R u124 Z2669 124),Z7283,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4620,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1233,Z5666,Z1233,Z1233⟩,⟨Z2062,(R Z6754 u92 92),Z2062,Z2062⟩,⟨(R u49 Z2902 49),Z7429,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z688,Z4882,Z688,Z688⟩,⟨(R (R Z1407 u92 92) u95 95),Z5960,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u43 Z2247 43),Z6915,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3324,Z7619,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z172,Z3637,Z172,Z172⟩,⟨Z996,Z5225,Z996,Z996⟩,⟨(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R Z6272 u16 16),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1674 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2515 113),Z7114,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z346,Z4088,Z346,Z346⟩,⟨Z1152,(R (R Z5401 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1965,Z6478,Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,Z4745,Z505,Z505⟩,⟨Z1284,Z5716,Z1284,Z1284⟩,⟨Z2093,Z6787,Z2093,Z2093⟩,⟨(R Z2997 u126 126),(R Z7456 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z773 u95 95),Z4928,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1437 u60 60),Z6012,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2306 45),(R Z6936 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3394,Z7673,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,Z7682,(R u1 Z8 1)⟩,⟨Z809,Z4951,Z809,Z809⟩,⟨Z1468,(R Z6040 u16 16),Z1468,Z1468⟩,⟨(R u45 Z2312 45),Z6942,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z178,Z3654,Z178,Z178⟩,⟨Z1001,Z5235,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6282 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7140 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z351,(R Z4128 u78 78),Z351,Z351⟩,⟨Z1158,(R (R Z5519 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1972,(R Z6498 u94 94),Z1972,Z1972⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7328 u16 16),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4767 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1304,(R (R Z5736 u62 62) u126 126),Z1304,Z1304⟩,⟨(R Z2101 u120 120),(R Z6796 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7468,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7738 u92 92) u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5040 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u22 Z1521 22),Z6080,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2328 109),(R Z6973 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1027,Z5270,Z1027,Z1027⟩,⟨Z1781,Z6336,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z7194 u95 95),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z4370,Z380,Z380⟩,⟨Z1180,(R (R Z5564 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1995,(R Z6590 u94 94),Z1995,Z1995⟩,⟨(R Z2834 u120 120),(R (R (R Z7362 u16 16) u94 94) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z565,Z4818,Z565,Z565⟩,⟨Z1320,Z5782,Z1320,Z1320⟩,⟨Z2204,(R Z6843 u92 92),Z2204,Z2204⟩,⟨(R u45 Z3121 45),(R Z7534 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z7784 u94 94),(R u65 Z67 65)⟩,⟨(R Z934 u86 86),(R Z5129 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1580,(R Z6140 u95 95),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7006 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R Z1090 u86 86),Z5329,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1863,Z6406,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z7255 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z396,Z4556,Z396,Z396⟩,⟨(R u56 Z1210 56),(R (R Z5636 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2049,Z6694,Z2049,Z2049⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7407,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z618,(R (R Z4866 u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5837 u62 62) u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z6886,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3262 u95 95) u128 128),(R Z7593 u92 92),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3609,Z139,Z139⟩,⟨Z984,Z5195,Z984,Z984⟩,⟨Z1627,(R Z6242 u16 16),Z1627,Z1627⟩,⟨(R u49 Z2496 49),Z7069,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3884,Z331,Z331⟩,⟨(R u22 Z1108 22),Z5374,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1918 109),Z6442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,(R (R Z4668 u62 62) u126 126),Z471,Z471⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5685 u62 62) u126 126),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2068 56),Z6760,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2937 113),Z7441,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4896 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1412 u95 95),Z5976,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6921 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3352,(R (R Z7643 u92 92) u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7694 u92 92),(R u65 Z20 65)⟩,⟨Z813,Z4990,Z813,Z813⟩,⟨Z1488,Z6048,Z1488,Z1488⟩,⟨(R u109 Z2316 109),Z6956,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z185,Z3672,Z185,Z185⟩,⟨Z1005,Z5246,Z1005,Z1005⟩,⟨Z1742,Z6298,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z7149 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,(R Z4156 u78 78),Z356,Z356⟩,⟨Z1162,Z5531,Z1162,Z1162⟩,⟨Z1982,(R (R Z6540 u92 92) u95 95),Z1982,Z1982⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7335 u16 16) u95 95),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4783,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1308,(R (R Z5745 u62 62) u126 126),Z1308,Z1308⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6802,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7483,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7759 u92 92),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5056 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u22 Z1527 22),Z6094,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u45 Z2333 45),Z6978,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1036 u92 92),(R (R Z5283 u62 62) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),Z6352,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z7205 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z384,Z4432,Z384,Z384⟩,⟨Z1187,(R (R Z5575 u62 62) u126 126),Z1187,Z1187⟩,⟨Z2018,(R Z6614 u95 95),Z2018,Z2018⟩,⟨(R Z2838 u120 120),(R (R Z7366 u16 16) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4836 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1324,(R (R Z5794 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2214 43),(R Z6851 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3150 109),Z7557,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R Z7792 u94 94),(R u65 Z71 65)⟩,⟨Z958,(R (R (R Z5155 u62 62) u78 78) u126 126),Z958,Z958⟩,⟨Z1584,Z6156,Z1584,Z1584⟩,⟨Z2435,Z7022,Z2435,Z2435⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3842,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 Z1096 22),Z5340,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1875,(R Z6416 u94 94),Z1875,Z1875⟩,⟨Z2628,(R Z7260 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z401,(R (R Z4584 u62 62) u126 126),Z401,Z401⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5653,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2053,Z6725,Z2053,Z2053⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7414 u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4870,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1364,Z5846,Z1364,Z1364⟩,⟨(R u107 Z2238 107),(R Z6901 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7600 u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨Z160,Z3615,Z160,Z160⟩,⟨Z989,Z5199,Z989,Z989⟩,⟨(R u64 Z1634 64),(R (R Z6256 u16 16) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2508 113),(R Z7086 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z336,Z4016,Z336,Z336⟩,⟨(R u22 Z1112 22),Z5381,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1943,(R Z6458 u94 94),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z7303 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z483,(R (R Z4702 u62 62) u126 126),Z483,Z483⟩,⟨Z1255,(R (R Z5696 u62 62) u126 126),Z1255,Z1255⟩,⟨Z2079,(R Z6773 u16 16),Z2079,Z2079⟩,⟨(R Z2970 u60 60),(R Z7448 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4908 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R Z5992 u92 92),Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R Z6927 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z7654 u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7701 u94 94),(R u65 Z24 65)⟩,⟨Z823,(R (R Z5010 u62 62) u126 126),Z823,Z823⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R Z6962 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z189,Z3683,Z189,Z189⟩,⟨Z1009,Z5253,Z1009,Z1009⟩,⟨Z1768,(R Z6314 u94 94),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z7175 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,(R Z4188 u78 78),Z363,Z363⟩,⟨Z1166,Z5535,Z1166,Z1166⟩,⟨Z1987,(R (R Z6572 u94 94) u95 95),Z1987,Z1987⟩,⟨(R u56 Z2797 56),(R (R Z7344 u16 16) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4792,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1312,(R (R Z5759 u62 62) u126 126),Z1312,Z1312⟩,⟨Z2176,Z6814,Z2176,Z2176⟩,⟨(R u124 Z3092 124),Z7506,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R (R Z7773 u94 94) u95 95),(R u1 Z43 1)⟩,⟨Z907,(R Z5075 u78 78),Z907,Z907⟩,⟨(R Z1542 u62 62),Z6112,(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨(R u109 Z2356 109),(R Z6995 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1041 u92 92),(R (R Z5296 u62 62) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,(R Z6366 u94 94),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7224,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z388,(R (R Z4506 u62 62) u126 126),Z388,Z388⟩,⟨Z1197,(R (R Z5586 u62 62) u126 126),Z1197,Z1197⟩,⟨Z2029,Z6638,Z2029,Z2029⟩,⟨(R u56 Z2843 56),(R Z7380 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z596,(R (R Z4847 u62 62) u126 126),Z596,Z596⟩,⟨Z1330,Z5801,Z1330,Z1330⟩,⟨(R u43 Z2225 43),Z6863,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3213 64),Z7572,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7827,(R u65 Z115 65)⟩,⟨Z967,(R (R (R Z5170 u62 62) u78 78) u126 126),Z967,Z967⟩,⟨Z1588,Z6186,Z1588,Z1588⟩,⟨(R Z2482 u128 128),Z7028,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z308,Z3848,Z308,Z308⟩,⟨(R u22 Z1100 22),Z5351,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1884,Z6426,Z1884,Z1884⟩,⟨(R u124 Z2663 124),(R Z7268 u95 95),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4600,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1220 56),(R (R Z5661 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2058,(R Z6739 u94 94),Z2058,Z2058⟩,⟨(R u56 Z2859 56),Z7419,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4876,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1382,(R (R Z5868 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u43 Z2243 43),(R Z6907 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3320,(R Z7607 u95 95),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3632,Z165,Z165⟩,⟨Z993,Z5222,Z993,Z993⟩,⟨(R Z1646 u16 16),(R Z6266 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2512 113),Z7103,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,(R (R Z4044 u62 62) u126 126),Z343,Z343⟩,⟨Z1148,(R (R Z5388 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1959,Z6470,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z7320 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,(R (R Z4732 u62 62) u126 126),Z499,Z499⟩,⟨Z1278,Z5710,Z1278,Z1278⟩,⟨Z2086,Z6780,Z2086,Z2086⟩,⟨(R u124 Z2986 124),(R (R Z7453 u94 94) u95 95),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z752,(R Z4920 u78 78),Z752,Z752⟩,⟨Z1427,(R Z6000 u95 95),Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z6933,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3388,(R Z7658 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R (R Z7733 u92 92) u94 94) u95 95),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R (R Z5027 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z6068 u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),Z6966,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z193,Z3708,Z193,Z193⟩,⟨Z1019,Z5262,Z1019,Z1019⟩,⟨Z1775,Z6326,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z7184 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z376,(R (R Z4248 u62 62) u126 126),Z376,Z376⟩,⟨Z1173,Z5541,Z1173,Z1173⟩,⟨Z1991,(R Z6582 u94 94),Z1991,Z1991⟩,⟨Z2830,(R (R (R Z7354 u16 16) u92 92) u95 95),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z556 107),Z4798,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1316,Z5774,Z1316,Z1316⟩,⟨Z2198,(R Z6830 u94 94),Z2198,Z2198⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7526 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R Z7778 u94 94),(R u65 Z63 65)⟩,⟨(R Z930 u86 86),(R Z5114 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1576,Z6124,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7002 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u22 Z263 22),Z3774,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1082,(R (R Z5305 u62 62) u126 126),Z1082,Z1082⟩,⟨Z1856,Z6388,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z7239 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,(R (R Z4545 u62 62) u126 126),Z392,Z392⟩,⟨(R u22 Z1204 22),(R (R Z5606 u62 62) u126 126),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2044,Z6664,Z2044,Z2044⟩,⟨(R u56 Z2847 56),Z7398,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4857 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1353,Z5818,Z1353,Z1353⟩,⟨(R u107 Z2229 107),Z6871,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3248,Z7576,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7843,(R u65 Z126 65)⟩,⟨Z971,(R (R (R Z5181 u62 62) u78 78) u126 126),Z971,Z971⟩,⟨Z1592,(R Z6234 u16 16),Z1592,Z1592⟩,⟨(R Z2486 u128 128),Z7049,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z321,Z3868,Z321,Z321⟩,⟨(R u22 Z1104 22),Z5362,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1888,Z6434,Z1888,Z1888⟩,⟨Z2670,Z7287,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z449 65),Z4628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,Z5667,Z1235,Z1235⟩,⟨(R u56 Z2063 56),(R Z6755 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2921 113),Z7430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4884,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5966 u16 16),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u43 Z2249 43),(R Z6917 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,Z7623,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3639,Z173,Z173⟩,⟨Z997,Z5228,Z997,Z997⟩,⟨(R (R (R Z1675 u94 94) u95 95) u128 128),(R Z6274 u16 16),(R (R (R Z1675 u94 94) u95 95) u128 128),(R (R (R Z1675 u94 94) u95 95) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z4092,Z347,Z347⟩,⟨Z1154,Z5402,Z1154,Z1154⟩,⟨Z1966,Z6480,Z1966,Z1966⟩,⟨Z2734,(R (R Z7324 u16 16) u95 95),Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4749 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1286,Z5720,Z1286,Z1286⟩,⟨(R Z2096 u120 120),Z6788,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2999,(R Z7457 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z774 u95 95),Z4929,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R Z1438 u60 60),Z6014,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2308 45),(R Z6937 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,Z7674,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,Z7683,(R u1 Z9 1)⟩,⟨Z810,Z4966,Z810,Z810⟩,⟨Z1471,Z6042,Z1471,Z1471⟩,⟨(R u109 Z2313 109),Z6943,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z179,Z3656,Z179,Z179⟩,⟨Z1002,Z5236,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6284 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z7141 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z352,(R Z4144 u78 78),Z352,Z352⟩,⟨Z1159,Z5521,Z1159,Z1159⟩,⟨Z1973,Z6518,Z1973,Z1973⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7330 u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4770,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1305,Z5737,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7475,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R (R Z7739 u92 92) u94 94),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5045 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1522,Z6086,Z1522,Z1522⟩,⟨Z2329,(R Z6974 u95 95),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z1782,Z6338,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z7199,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z381,Z4372,Z381,Z381⟩,⟨Z1181,Z5566,Z1181,Z1181⟩,⟨Z1996,(R Z6592 u94 94),Z1996,Z1996⟩,⟨(R Z2835 u120 120),(R (R Z7363 u16 16) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z579,Z4821,Z579,Z579⟩,⟨Z1321,(R (R Z5788 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2205,(R Z6844 u92 92),Z2205,Z2205⟩,⟨(R u109 Z3143 109),(R Z7535 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7787 u94 94),(R u65 Z68 65)⟩,⟨Z936,(R Z5130 u78 78),Z936,Z936⟩,⟨Z1581,Z6148,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7007 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3823,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1091 u86 86),Z5335,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1867,(R Z6410 u92 92),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z7257 u94 94) u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z397,Z4560,Z397,Z397⟩,⟨(R u56 Z1211 56),(R (R Z5641 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2050,(R Z6715 u16 16),Z2050,Z2050⟩,⟨(R u56 Z2852 56),Z7411,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4867,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,(R (R Z5841 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R Z6892 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3263 u95 95),(R (R Z7597 u94 94) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨Z985,Z5196,Z985,Z985⟩,⟨(R u64 Z1629 64),(R Z6244 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(R Z7073 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,⟨(R u22 Z1109 22),Z5375,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1924 109),Z6450,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,(R (R Z4686 u62 62) u126 126),Z472,Z472⟩,⟨(R Z1252 u120 120),Z5688,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u56 Z2069 56),Z6761,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2942,Z7442,Z2942,Z2942⟩⟩,⟨⟨Z724,Z4897,Z724,Z724⟩,⟨Z1414,Z5978,Z1414,Z1414⟩,⟨(R u107 Z2272 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3353,(R Z7648 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7695 u92 92),(R u65 Z21 65)⟩,⟨Z820,Z4993,Z820,Z820⟩,⟨Z1489,Z6050,Z1489,Z1489⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z186,Z3675,Z186,Z186⟩,⟨Z1006,Z5247,Z1006,Z1006⟩,⟨Z1754,Z6300,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7163,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,(R Z4168 u78 78),Z357,Z357⟩,⟨Z1163,Z5532,Z1163,Z1163⟩,⟨Z1983,(R Z6552 u92 92),Z1983,Z1983⟩,⟨Z2787,(R Z7337 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),Z4786,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1309,Z5746,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6806,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7492 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R (R Z7770 u94 94) u95 95),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1531,(R Z6106 u16 16),Z1531,Z1531⟩,⟨(R u45 Z2334 45),Z6980,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3758,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1037 u92 92),Z5284,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1819 107),Z6354,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z7215,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,(R (R Z4462 u62 62) u126 126),Z385,Z385⟩,⟨Z1190,Z5576,Z1190,Z1190⟩,⟨Z2020,(R Z6616 u95 95),Z2020,Z2020⟩,⟨Z2839,(R (R Z7367 u16 16) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R Z590 u16 16),Z4837,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1325,Z5796,Z1325,Z1325⟩,⟨(R u43 Z2216 43),(R Z6852 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3151 109),Z7561,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R Z7794 u94 94),(R u1 Z89 1)⟩,⟨Z959,(R Z5156 u78 78),Z959,Z959⟩,⟨Z1585,Z6160,Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z7023,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3843,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 Z1097 22),Z5343,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1879,(R Z6418 u95 95),Z1879,Z1879⟩,⟨(R u56 Z2647 56),(R Z7261 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z402,Z4588,Z402,Z402⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5655,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨(R u56 Z2055 56),Z6727,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2856 56),(R Z7415 u95 95),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4871,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1365,(R (R Z5852 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z6902,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z7601 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨Z990,Z5201,Z990,Z990⟩,⟨Z1636,(R (R Z6258 u16 16) u94 94),Z1636,Z1636⟩,⟨(R u113 Z2509 113),Z7095,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z4020,Z340,Z340⟩,⟨(R u22 Z1113 22),Z5382,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1950,(R Z6460 u94 94),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7307 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,(R (R Z4704 u62 62) u126 126),Z488,Z488⟩,⟨Z1257,(R (R Z5700 u62 62) u126 126),Z1257,Z1257⟩,⟨Z2080,(R Z6775 u16 16),Z2080,Z2080⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7449 u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4910 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1421,(R Z5994 u94 94),Z1421,Z1421⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6928 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3375,(R Z7655 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7702 u94 94),(R u65 Z25 65)⟩,⟨(R Z824 u78 78),(R (R Z5019 u62 62) u126 126),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z6062 u92 92),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),(R Z6963 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z190,Z3684,Z190,Z190⟩,⟨Z1015,(R (R Z5256 u62 62) u126 126),Z1015,Z1015⟩,⟨Z1769,(R Z6316 u94 94),Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R Z7177 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z4214,Z365,Z365⟩,⟨Z1167,Z5536,Z1167,Z1167⟩,⟨Z1988,(R Z6574 u94 94),Z1988,Z1988⟩,⟨Z2807,(R (R Z7345 u16 16) u95 95),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z548 107),Z4793,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1313,(R (R Z5766 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2177,(R Z6820 u94 94),Z2177,Z2177⟩,⟨(R (R u124 Z3099 124) u128 128),Z7508,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7774 u94 94) u95 95),(R u1 Z44 1)⟩,⟨Z923,(R (R (R Z5086 u62 62) u78 78) u126 126),Z923,Z923⟩,⟨Z1573,Z6116,Z1573,Z1573⟩,⟨(R u109 Z2357 109),(R Z6997 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1042,Z5297,Z1042,Z1042⟩,⟨Z1837,(R Z6368 u94 94),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7229 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z389,(R (R Z4508 u62 62) u126 126),Z389,Z389⟩,⟨(R Z1198 u95 95),Z5587,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2032,Z6658,Z2032,Z2032⟩,⟨(R u56 Z2844 56),(R Z7385 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z602,Z4848,Z602,Z602⟩,⟨Z1341,(R (R Z5805 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6865,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3215 64),Z7573,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7833,(R u65 Z116 65)⟩,⟨Z968,(R Z5171 u78 78),Z968,Z968⟩,⟨Z1589,(R Z6198 u94 94),Z1589,Z1589⟩,⟨Z2483,Z7031,Z2483,Z2483⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨(R u22 Z1101 22),Z5352,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨Z2664,(R Z7269 u95 95),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4614 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1221 56),Z5662,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),Z6742,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7420,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4878,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨(R u43 Z2244 43),(R Z6908 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,(R Z7608 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z166,Z3633,Z166,Z166⟩,⟨Z994,Z5223,Z994,Z994⟩,⟨(R (R (R Z1672 u92 92) u94 94) u95 95),(R Z6268 u16 16),(R (R (R Z1672 u92 92) u94 94) u95 95),(R (R (R Z1672 u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2513 113),Z7104,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,⟨Z1149,Z5389,Z1149,Z1149⟩,⟨Z1962,Z6472,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7321 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,(R Z4733 u78 78),Z500,Z500⟩,⟨Z1281,Z5712,Z1281,Z1281⟩,⟨Z2088,(R Z6783 u92 92),Z2088,Z2088⟩,⟨(R u124 Z2987 124),(R Z7454 u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z755,Z4921,Z755,Z755⟩,⟨Z1430,Z6006,Z1430,Z1430⟩,⟨(R u45 Z2300 45),Z6934,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3392,(R Z7663 u95 95),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7735 u92 92) u94 94),(R u65 Z29 65)⟩,⟨Z828,Z5028,Z828,Z828⟩,⟨(R Z1517 u94 94),(R Z6072 u95 95),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),Z6967,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,Z3710,Z194,Z194⟩,⟨Z1021,Z5263,Z1021,Z1021⟩,⟨Z1778,Z6328,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7191,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4276,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1175,(R (R Z5549 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1992,(R Z6584 u94 94),Z1992,Z1992⟩,⟨Z2831,(R (R Z7355 u16 16) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z557 107),Z4814,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1317,(R (R Z5777 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2201,Z6833,Z2201,Z2201⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7527 u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R Z7779 u94 94),(R u65 Z64 65)⟩,⟨(R Z931 u86 86),(R Z5115 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1577,(R Z6132 u92 92),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7003 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u22 Z267 22),Z3794,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1083,Z5306,Z1083,Z1083⟩,⟨Z1858,Z6392,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z7240 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z393,(R (R Z4546 u62 62) u126 126),Z393,Z393⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (R Z5615 u62 62) u126 126),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2046,Z6674,Z2046,Z2046⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7401 u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4858,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5821 u62 62) u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6872,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3258 u128 128),(R Z7579 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R (R (R Z5185 u62 62) u78 78) u126 126),Z979,Z979⟩,⟨Z1594,(R Z6236 u16 16),Z1594,Z1594⟩,⟨(R u49 Z2490 49),Z7050,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z323,Z3875,Z323,Z323⟩,⟨(R u22 Z1105 22),Z5368,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1889,Z6436,Z1889,Z1889⟩,⟨(R u124 Z2674 124),Z7288,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z459,(R (R Z4642 u62 62) u126 126),Z459,Z459⟩,⟨Z1244,(R (R Z5670 u62 62) u126 126),Z1244,Z1244⟩,⟨(R u56 Z2065 56),Z6757,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2924 113),(R Z7434 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4887 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5968 u16 16),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u43 Z2251 43),(R Z6918 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,Z7624,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z998,Z5230,Z998,Z998⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z6278 u16 16),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z7137 u94 94) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z348,Z4100,Z348,Z348⟩,⟨Z1155,(R (R Z5410 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1967,Z6482,Z1967,Z1967⟩,⟨(R u56 (R u22 Z2747 22) 56),(R Z7325 u16 16),(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4754 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1287,(R (R Z5723 u62 62) u126 126),Z1287,Z1287⟩,⟨(R Z2098 u120 120),Z6789,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7458 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z4935 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1439 u60 60),Z6032,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2309 45),(R Z6938 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,Z7675,Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30123 ok30123)
